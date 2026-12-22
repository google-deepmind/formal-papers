module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Entire-Parameter Tricomi Function, Complex Kummer Asymptotics, and Whittaker Functions

This module extends `Hypergeometric.Kummer` and `Hypergeometric.ConfluentAsymptotics` to arbitrary
complex parameters and develops the complex and real theory of Whittaker's functions `M_{κ, μ}` and
`W_{κ, μ}`:

1. **Entire-parameter Tricomi function** (`Complex.tricomiU`): analytic continuation of
   `Complex.kummerU` across `a.re ≤ 0` on `{z : ℂ | 0 < z.re}` via iterated three-term recurrence,
   global contiguous relations, complex derivative, Kummer's ODE, positive-real asymptotics,
   reality on `ℝ`, and closed-form values at `b = a + 1`, `a = 0`, and `a = -1`.
2. **Complex-parameter Kummer asymptotics and differential-contiguous relations**: positive-real
   asymptotics of `Complex.regularizedHGFun {a} {b}` and `Complex.kummerM a b` for `0 < a.re`,
   rising/falling differential-contiguous relations, reality on `ℝ`, and `kummerM (-1) b z`.
3. **Whittaker functions `M_{κ, μ}` and `W_{κ, μ}`** (`Complex.whittakerM`, `Complex.whittakerW`,
   `Real.whittakerM`, `Real.whittakerW`): complex and real definitions, positive-real compatibility,
   parameter-shift first derivatives, Whittaker's ODE, large-`x` asymptotics, constant Wronskian
   `-Γ(1 + 2μ) / Γ(μ - κ + 1 / 2)`, benchmarks, and an exponent-sharpness counterexample.

## Main declarations

* `Complex.tricomiU`, `Complex.tricomiU_def`, `Complex.tricomiU_eq_kummerU`,
  `Complex.tricomiU_ofReal_im`, `Complex.tricomiU_recurrence`, `Complex.hasDerivAt_tricomiU`,
  `Complex.deriv_tricomiU`, `Complex.tricomiU_add_one_middle_sub`, `Complex.tricomiU_ode`,
  `Complex.tendsto_cpow_mul_tricomiU_ofReal_atTop`, `Complex.tricomiU_ofReal_isEquivalent_atTop`,
  `Complex.tricomiU_add_one_middle`, `Complex.tricomiU_zero_left`, `Complex.tricomiU_neg_one_left`.
* `Complex.tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun`,
  `Complex.tendsto_kummerM_ofReal_div_asymptotic_complex`,
  `Complex.kummerM_ofReal_isEquivalent_atTop_complex`, `Complex.mul_deriv_kummerM_add_self`,
  `Complex.mul_deriv_kummerM_add`, `Complex.kummerM_neg_one_left`, `Complex.kummerM_ofReal_im`.
* `Complex.whittakerM`, `Complex.whittakerM_def`, `Complex.whittakerW`, `Complex.whittakerW_def`,
  `Complex.hasDerivAt_whittakerM`, `Complex.deriv_whittakerM`, `Complex.hasDerivAt_whittakerW`,
  `Complex.deriv_whittakerW`, `Complex.whittakerM_ode`, `Complex.whittakerW_ode`,
  `Complex.tendsto_whittakerM_ofReal_div_asymptotic`,
  `Complex.whittakerM_ofReal_isEquivalent_atTop`,
  `Complex.tendsto_whittakerW_ofReal_div_asymptotic`,
  `Complex.whittakerW_ofReal_isEquivalent_atTop`, `Complex.wronskian_whittakerM_whittakerW`,
  `Complex.whittakerM_add_half`, `Complex.whittakerM_one_half`, `Complex.whittakerW_add_half`,
  `Complex.whittakerW_half_zero`, `Complex.whittakerW_zero_half`,
  `Complex.whittakerM_wrong_exponent_deriv_ne`.
* `Real.whittakerM`, `Real.whittakerM_def`, `Real.whittakerW`, `Real.whittakerW_def`,
  `Real.ofReal_whittakerM`, `Real.ofReal_whittakerW`, `Real.hasDerivAt_whittakerM`,
  `Real.deriv_whittakerM`, `Real.hasDerivAt_whittakerW`, `Real.deriv_whittakerW`,
  `Real.whittakerM_ode`, `Real.whittakerW_ode`, `Real.whittakerM_one_half`,
  `Real.whittakerW_half_zero`, `Real.whittakerW_zero_half`.

## References

* Nam H Nguyen, Marek Kimmel, *Stochastic Models of Stem Cells and Their Descendants under
  Different Criticality Assumptions*, arXiv:2204.11941 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics Polynomial
open scoped Interval Nat Topology Real

/-! ### Part 1: Entire-parameter Tricomi confluent hypergeometric function `Complex.tricomiU` -/

namespace Complex

private lemma eq_of_hasDerivAt_zero_of_tendsto_atTop {f : ℂ → ℂ} {L : ℂ}
    (hf : ∀ w : ℂ, 0 < w.re → HasDerivAt f 0 w)
    (hlim : Tendsto (fun x : ℝ ↦ f (x : ℂ)) atTop (𝓝 L)) {z : ℂ} (hz : 0 < z.re) :
    f z = L := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconst : ∀ᶠ x : ℝ in atTop, f (x : ℂ) = f z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine (convex_halfSpace_re_gt 0).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hf w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_)
      (by simpa [U] using hx) hz
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hw) (hf w hw).differentiableAt,
      (hf w hw).hasFDerivAt.fderiv]
    ext; simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hlim

private lemma one_add_rpow_le_exp_mul {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
      Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]
  · let s : ℝ := r / c
    have hs : 0 < s := div_pos hr hc
    let M : ℝ := max 1 s⁻¹
    have hM1 : 1 ≤ M := le_max_left 1 s⁻¹
    have hMs : s⁻¹ ≤ M := le_max_right 1 s⁻¹
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M ^ c, Real.rpow_pos_of_pos hM_pos c, fun t ht ↦ ?_⟩
    have hlin : 1 + t ≤ M * Real.exp (s * t) := by
      have h1 : 1 + t ≤ M * (s * t + 1) := by
        have hst : t = s⁻¹ * (s * t) := by field_simp [hs.ne']
        have hmul := mul_le_mul_of_nonneg_right hMs (by positivity : 0 ≤ s * t)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s * t)) hM_pos.le)
    calc (1 + t) ^ c ≤ (M * Real.exp (s * t)) ^ c := Real.rpow_le_rpow (by linarith) hlin hc.le
      _ = M ^ c * (Real.exp (s * t)) ^ c := Real.mul_rpow hM_pos.le (Real.exp_pos _).le
      _ = M ^ c * Real.exp (r * t) := by
          rw [← Real.exp_mul]; congr 2; dsimp [s]; field_simp [hc.ne']

private lemma integrableOn_kummerU_kernel {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := one_add_rpow_le_exp_mul (half_pos hz) (b - a - 1).re
  have hcont : ContinuousOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) (Ioi 0) :=
    (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
      (continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
        Or.inl (by simpa using ht))).mul
      ((continuousOn_const.add continuous_ofReal.continuousOn).cpow_const fun _ (ht : 0 < _) ↦
        Or.inl (by simp; linarith))
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hz)).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : ‖exp (-z * (t : ℂ))‖ = Real.exp (-(z.re * t)) := by rw [norm_exp]; simp
  rw [norm_mul, norm_mul, hexp, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, one_re]
  calc Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1)
      ≤ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (C * Real.exp (z.re / 2 * t)) := by
        gcongr; simpa [sub_re, one_re] using hbound t ht
    _ = C * (t ^ (a.re - 1) * (Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t))) := by ring
    _ = C * (t ^ (a.re - 1) * Real.exp (-(z.re / 2 * t))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma kummerU_add_one_middle_sub {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU a (b + 1) z - kummerU a b z = a * kummerU (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [kummerU_def, kummerU_def, kummerU_def, ← mul_sub,
    ← integral_sub (integrableOn_kummerU_kernel ha hz) (integrableOn_kummerU_kernel ha hz),
    Gamma_add_one a ha0]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b + 1 - a - 1) -
          exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) =
      ∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (b + 1 - (a + 1) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have hpow1 : (1 + (t : ℂ)) ^ (b + 1 - a - 1) =
        (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1) := by
      rw [show b + 1 - a - 1 = 1 + (b - a - 1) by ring, cpow_add _ _ h1t, cpow_one]
    have hpow2 : (t : ℂ) ^ (a + 1 - 1) = (t : ℂ) ^ (a - 1) * (t : ℂ) := by
      rw [show a + 1 - 1 = (a - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
    rw [hpow1, hpow2, show b + 1 - (a + 1) - 1 = b - a - 1 by ring]; ring
  rw [hcongr]; field_simp [ha0, hΓ]

private lemma kummerU_recurrence {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU a b z = z * kummerU (a + 1) (b + 1) z - (b - a - 1) * kummerU (a + 1) b z := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hode := kummerU_ode ha (b - 1) hz
  have hd1_ev : deriv (kummerU a (b - 1)) =ᶠ[𝓝 z] fun w ↦ -a * kummerU (a + 1) b w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    simpa [sub_add_cancel] using deriv_kummerU ha (b - 1) hw
  have hd2 : deriv (deriv (kummerU a (b - 1))) z =
      a * ((a + 1) * kummerU (a + 1 + 1) (b + 1) z) := by
    rw [hd1_ev.deriv_eq, ((hasDerivAt_kummerU ha1 b hz).const_mul (-a)).deriv]; ring
  rw [hd2, deriv_kummerU ha (b - 1) hz, sub_add_cancel] at hode
  have hc1 := kummerU_add_one_middle_sub ha1 b hz
  have hc0 := kummerU_add_one_middle_sub ha (b - 1) hz
  rw [sub_add_cancel] at hc0
  apply mul_left_cancel₀ ha0
  linear_combination -hode - a * z * hc1 + a * hc0

private def stepTricomi (F : ℂ → ℂ → ℂ → ℂ) (a b z : ℂ) : ℂ :=
  z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z

private lemma stepTricomi_iterate_succ_eq (m : ℕ) {a : ℂ} (b : ℂ) {z : ℂ} (hz : 0 < z.re)
    (hm : 0 < a.re + m) :
    (stepTricomi^[m + 1] kummerU) a b z = (stepTricomi^[m] kummerU) a b z := by
  induction m generalizing a b with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, Function.iterate_one, Function.iterate_zero]
      at hm ⊢
    exact (kummerU_recurrence hm b hz).symm
  | succ m ih =>
    have hm' : 0 < (a + 1).re + m := by simp only [add_re, one_re, Nat.cast_succ] at hm ⊢; linarith
    rw [Function.iterate_succ_apply' stepTricomi (m + 1) kummerU]
    nth_rw 2 [Function.iterate_succ_apply' stepTricomi m kummerU]
    dsimp only [stepTricomi]
    rw [ih (b + 1) hm', ih b hm']

private lemma stepTricomi_iterate_add_eq (m d : ℕ) {a : ℂ} (b : ℂ) {z : ℂ} (hz : 0 < z.re)
    (hm : 0 < a.re + m) :
    (stepTricomi^[m + d] kummerU) a b z = (stepTricomi^[m] kummerU) a b z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, stepTricomi_iterate_succ_eq (m + d) b hz
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]), ih]

/-- **Entire-parameter Tricomi confluent hypergeometric function** `U(a, b, z)`, defined for all
`a, b, z : ℂ` by iterating `F(a, b, z) ↦ z * F(a + 1, b + 1, z) - (b - a - 1) * F(a + 1, b, z)`
`⌈max 0 (1 - a.re)⌉` times starting from `Complex.kummerU`. -/
def tricomiU (a b z : ℂ) : ℂ :=
  ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[
    Nat.ceil (max 0 (1 - a.re))] kummerU) a b z

/-- Defining iterated-recurrence formula for `Complex.tricomiU`. -/
theorem tricomiU_def (a b z : ℂ) :
    tricomiU a b z = ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[
      Nat.ceil (max 0 (1 - a.re))] kummerU) a b z := (rfl)

private lemma re_add_ceil_pos (a : ℂ) : 0 < a.re + Nat.ceil (max 0 (1 - a.re)) := by
  linarith [(le_max_right 0 (1 - a.re)).trans (Nat.le_ceil _)]

private lemma tricomiU_eq_stepTricomi_iterate {a : ℂ} (b : ℂ) {z : ℂ} (hz : 0 < z.re) (k : ℕ)
    (hk : 0 < a.re + k) :
    tricomiU a b z = (stepTricomi^[k] kummerU) a b z := by
  let n : ℕ := Nat.ceil (max 0 (1 - a.re))
  change (stepTricomi^[n] kummerU) a b z = (stepTricomi^[k] kummerU) a b z
  rcases le_total n k with hnk | hkn
  · rw [← Nat.add_sub_of_le hnk, stepTricomi_iterate_add_eq n (k - n) b hz (re_add_ceil_pos a)]
  · rw [← Nat.add_sub_of_le hkn, stepTricomi_iterate_add_eq k (n - k) b hz hk]

/-- Compatibility with Tricomi's Laplace integral: when `0 < a.re` and `0 < z.re`,
`Complex.tricomiU a b z = Complex.kummerU a b z`. -/
theorem tricomiU_eq_kummerU {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    tricomiU a b z = kummerU a b z :=
  tricomiU_eq_stepTricomi_iterate b hz 0 (by simpa using ha)

/-- For all real `a`, `b`, and `x`, `Complex.tricomiU a b x` has zero imaginary part. -/
theorem tricomiU_ofReal_im (a b x : ℝ) : (tricomiU (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  suffices ∀ m : ℕ, ∀ a b : ℝ, ((stepTricomi^[m] kummerU) (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 from
    this (Nat.ceil (max 0 (1 - (a : ℂ).re))) a b
  intro m; induction m with
  | zero => intro a b; exact kummerU_ofReal_im a b x
  | succ m ih =>
    intro a b
    rw [Function.iterate_succ_apply' stepTricomi m kummerU]
    dsimp only [stepTricomi]
    have h1 := ih (a + 1) (b + 1)
    have h2 := ih (a + 1) b
    push_cast at h1 h2
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, one_im, zero_mul, add_zero, h1, h2, mul_zero,
      sub_self]

/-- Three-term recurrence for `Complex.tricomiU` across all complex parameters `a, b : ℂ` on
`0 < z.re`: `U(a, b, z) = z * U(a + 1, b + 1, z) - (b - a - 1) * U(a + 1, b, z)`. -/
theorem tricomiU_recurrence (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    tricomiU a b z = z * tricomiU (a + 1) (b + 1) z - (b - a - 1) * tricomiU (a + 1) b z := by
  let k : ℕ := Nat.ceil (max 0 (1 - a.re))
  have hk : 0 < a.re + k := re_add_ceil_pos a
  have hk1 : 0 < a.re + (k + 1 : ℕ) := by push_cast; linarith
  have ha1k : 0 < (a + 1).re + k := by simp only [add_re, one_re]; linarith
  rw [tricomiU_eq_stepTricomi_iterate b hz (k + 1) hk1,
    Function.iterate_succ_apply' stepTricomi k kummerU,
    tricomiU_eq_stepTricomi_iterate (b + 1) hz k ha1k,
    tricomiU_eq_stepTricomi_iterate b hz k ha1k]
  rfl

/-- Complex derivative of `Complex.tricomiU a b` for all `a, b : ℂ` and `0 < z.re`:
`HasDerivAt (tricomiU a b) (-a * tricomiU (a + 1) (b + 1) z) z`. -/
theorem hasDerivAt_tricomiU (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (tricomiU a b) (-a * tricomiU (a + 1) (b + 1) z) z := by
  suffices ∀ k : ℕ, ∀ a b : ℂ, 0 < a.re + k →
      HasDerivAt (tricomiU a b) (-a * tricomiU (a + 1) (b + 1) z) z from
    this (Nat.ceil (max 0 (1 - a.re))) a b (re_add_ceil_pos a)
  intro k; induction k with
  | zero =>
    intro a b ha; simp only [Nat.cast_zero, add_zero] at ha
    have ha1 : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
    have hev : tricomiU a b =ᶠ[𝓝 z] kummerU a b := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      exact tricomiU_eq_kummerU ha b hw
    rw [tricomiU_eq_kummerU ha1 (b + 1) hz]
    exact (hasDerivAt_kummerU ha b hz).congr_of_eventuallyEq hev
  | succ k ih =>
    intro a b hak
    have ha1k : 0 < (a + 1).re + k := by
      simp only [add_re, one_re, Nat.cast_succ] at hak ⊢; linarith
    have hev : tricomiU a b =ᶠ[𝓝 z]
        fun w ↦ w * tricomiU (a + 1) (b + 1) w - (b - a - 1) * tricomiU (a + 1) b w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      exact tricomiU_recurrence a b hw
    have hd := ((hasDerivAt_id z).mul (ih (a + 1) (b + 1) ha1k)).sub
      ((ih (a + 1) b ha1k).const_mul (b - a - 1))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id_eq]
    have hrec := tricomiU_recurrence (a + 1) (b + 1) hz
    rw [show b + 1 - (a + 1) - 1 = b - a - 1 by ring] at hrec
    linear_combination (a + 1) * hrec

/-- Derivative formula `deriv (Complex.tricomiU a b) z = -a * Complex.tricomiU (a + 1) (b + 1) z`
for all `a, b : ℂ` and `0 < z.re`. -/
theorem deriv_tricomiU (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (tricomiU a b) z = -a * tricomiU (a + 1) (b + 1) z :=
  (hasDerivAt_tricomiU a b hz).deriv

/-- Middle-parameter contiguous relation for `Complex.tricomiU` across all `a, b : ℂ` on
`0 < z.re`: `U(a, b + 1, z) - U(a, b, z) = a * U(a + 1, b + 1, z)`. -/
theorem tricomiU_add_one_middle_sub (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    tricomiU a (b + 1) z - tricomiU a b z = a * tricomiU (a + 1) (b + 1) z := by
  suffices ∀ k : ℕ, ∀ a b : ℂ, 0 < a.re + k →
      tricomiU a (b + 1) z - tricomiU a b z = a * tricomiU (a + 1) (b + 1) z from
    this (Nat.ceil (max 0 (1 - a.re))) a b (re_add_ceil_pos a)
  intro k; induction k with
  | zero =>
    intro a b ha; simp only [Nat.cast_zero, add_zero] at ha
    rw [tricomiU_eq_kummerU ha (b + 1) hz, tricomiU_eq_kummerU ha b hz,
      tricomiU_eq_kummerU (by simp only [add_re, one_re]; linarith) (b + 1) hz]
    exact kummerU_add_one_middle_sub ha b hz
  | succ k ih =>
    intro a b hak
    have ha1k : 0 < (a + 1).re + k := by
      simp only [add_re, one_re, Nat.cast_succ] at hak ⊢; linarith
    have h5 := tricomiU_recurrence (a + 1) (b + 1) hz
    rw [show b + 1 - (a + 1) - 1 = b - a - 1 by ring] at h5
    linear_combination tricomiU_recurrence a (b + 1) hz - tricomiU_recurrence a b hz +
      z * ih (a + 1) (b + 1) ha1k - (b - a - 1) * ih (a + 1) b ha1k - (a + 1) * h5

/-- **Kummer's confluent differential equation** for `Complex.tricomiU` across all complex
parameters `a, b : ℂ` on `0 < z.re`: `z * U''(z) + (b - z) * U'(z) - a * U(z) = 0`. -/
theorem tricomiU_ode (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z * deriv (deriv (tricomiU a b)) z + (b - z) * deriv (tricomiU a b) z -
      a * tricomiU a b z = 0 := by
  have hd1_ev : deriv (tricomiU a b) =ᶠ[𝓝 z] fun w ↦ -a * tricomiU (a + 1) (b + 1) w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact deriv_tricomiU a b hw
  rw [hd1_ev.deriv_eq, ((hasDerivAt_tricomiU (a + 1) (b + 1) hz).const_mul (-a)).deriv,
    deriv_tricomiU a b hz]
  have hr1 := tricomiU_recurrence (a + 1) (b + 1) hz
  rw [show b + 1 - (a + 1) - 1 = b - a - 1 by ring] at hr1
  linear_combination -a * (a + 1) * hr1 -
    a * (b - a - 1) * tricomiU_add_one_middle_sub (a + 1) b hz - a * tricomiU_recurrence a b hz

private lemma tendsto_ofReal_inv_atTop : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.congr
    fun x ↦ ofReal_inv x).trans (le_of_eq (by simp))

/-- **Positive-real large-argument asymptotic of `Complex.tricomiU`**: for all `a, b : ℂ`,
`(x : ℂ) ^ a * Complex.tricomiU a b x → 1` as `x → ∞` in `ℝ`. -/
theorem tendsto_cpow_mul_tricomiU_ofReal_atTop (a b : ℂ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ a * tricomiU a b (x : ℂ)) atTop (𝓝 1) := by
  suffices ∀ k : ℕ, ∀ a b : ℂ, 0 < a.re + k →
      Tendsto (fun x : ℝ ↦ (x : ℂ) ^ a * tricomiU a b (x : ℂ)) atTop (𝓝 1) from
    this (Nat.ceil (max 0 (1 - a.re))) a b (re_add_ceil_pos a)
  intro k; induction k with
  | zero =>
    intro a b ha; simp only [Nat.cast_zero, add_zero] at ha
    refine (tendsto_cpow_mul_kummerU_ofReal_atTop ha b).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [tricomiU_eq_kummerU ha b (by simpa using hx)]
  | succ k ih =>
    intro a b hak
    have ha1k : 0 < (a + 1).re + k := by
      simp only [add_re, one_re, Nat.cast_succ] at hak ⊢; linarith
    have hlim : Tendsto (fun x : ℝ ↦
        (x : ℂ) ^ (a + 1) * tricomiU (a + 1) (b + 1) (x : ℂ) -
          (b - a - 1) * (x : ℂ)⁻¹ * ((x : ℂ) ^ (a + 1) * tricomiU (a + 1) b (x : ℂ)))
        atTop (𝓝 1) := by
      simpa using (ih (a + 1) (b + 1) ha1k).sub
        ((tendsto_ofReal_inv_atTop.const_mul (b - a - 1)).mul (ih (a + 1) b ha1k))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hpow : (x : ℂ) ^ (a + 1) = (x : ℂ) ^ a * (x : ℂ) := by rw [cpow_add _ _ hx0, cpow_one]
    rw [tricomiU_recurrence a b (by simpa using hx), hpow]; field_simp [hx0]

/-- Asymptotic equivalence `Complex.tricomiU a b (x : ℂ) ~ (x : ℂ) ^ (-a)` as `x → ∞` in `ℝ`
for all `a, b : ℂ`. -/
theorem tricomiU_ofReal_isEquivalent_atTop (a b : ℂ) :
    (fun x : ℝ ↦ tricomiU a b (x : ℂ)) ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ (-a) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  · refine (tendsto_cpow_mul_tricomiU_ofReal_atTop a b).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    change (x : ℂ) ^ a * tricomiU a b (x : ℂ) = tricomiU a b (x : ℂ) / (x : ℂ) ^ (-a)
    rw [cpow_neg, div_inv_eq_mul, mul_comm]

/-- Closed-form evaluation `Complex.tricomiU a (a + 1) z = z ^ (-a)` for all `a : ℂ` and
`0 < z.re`. -/
theorem tricomiU_add_one_middle (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    tricomiU a (a + 1) z = z ^ (-a) := by
  suffices ∀ k : ℕ, ∀ a : ℂ, 0 < a.re + k → tricomiU a (a + 1) z = z ^ (-a) from
    this (Nat.ceil (max 0 (1 - a.re))) a (re_add_ceil_pos a)
  intro k; induction k with
  | zero =>
    intro a ha; simp only [Nat.cast_zero, add_zero] at ha
    rw [tricomiU_eq_kummerU ha (a + 1) hz, kummerU_add_one_middle ha hz]
  | succ k ih =>
    intro a hak
    have ha1k : 0 < (a + 1).re + k := by
      simp only [add_re, one_re, Nat.cast_succ] at hak ⊢; linarith
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
    rw [tricomiU_recurrence a (a + 1) hz, show a + 1 - a - 1 = 0 by ring, zero_mul, sub_zero,
      ih (a + 1) ha1k]
    calc z * z ^ (-(a + 1)) = z ^ (1 : ℂ) * z ^ (-(a + 1)) := by rw [cpow_one]
      _ = z ^ (-a) := by rw [← cpow_add _ _ hz0]; congr 1; ring

/-- Zero first-parameter evaluation `Complex.tricomiU 0 b z = 1` for all `b : ℂ` and `0 < z.re`. -/
theorem tricomiU_zero_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) : tricomiU 0 b z = 1 :=
  eq_of_hasDerivAt_zero_of_tendsto_atTop
    (fun w hw ↦ (hasDerivAt_tricomiU 0 b hw).congr_deriv (by ring))
    ((tendsto_cpow_mul_tricomiU_ofReal_atTop 0 b).congr fun x ↦ by simp) hz

/-- Negative-one first-parameter evaluation `Complex.tricomiU (-1) b z = z - b` for all `b : ℂ` and
`0 < z.re`. -/
theorem tricomiU_neg_one_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) : tricomiU (-1) b z = z - b := by
  rw [tricomiU_recurrence (-1) b hz, show (-1 : ℂ) + 1 = 0 by ring,
    tricomiU_zero_left (b + 1) hz, tricomiU_zero_left b hz]; ring

/-! ### Part 2: Complex-parameter Kummer asymptotics and differential-contiguous relations -/

private lemma eval_ascPochhammer_succ_left_complex (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma rpow_sub_one_le_max_two (r : ℝ) {t : ℝ} (ht_half : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    t ^ (r - 1) ≤ max 1 ((2 : ℝ) ^ (1 - r)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht_half
  rcases le_or_gt 0 (r - 1) with hr | hr
  · exact (Real.rpow_le_one ht0.le ht1 hr).trans (le_max_left _ _)
  · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) ht_half hr.le
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub] at hle
    exact hle.trans (le_max_right _ _)

private lemma tendsto_euler_left_half {a q : ℂ} (hq : 0 < q.re) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ q *
        ∫ s in Ioc (0 : ℝ) (1 / 2), exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) *
          (1 - (s : ℂ)) ^ (a - 1))
      atTop (𝓝 (Gamma q)) := by
  let M : ℝ := max 1 ((2 : ℝ) ^ (1 - a.re))
  let B : ℝ → ℝ := fun u ↦ M * (Real.exp (-u) * u ^ (q.re - 1))
  have hB_int : IntegrableOn B (Ioi 0) := (Real.GammaIntegral_convergent hq).const_mul M
  let F : ℝ → ℝ → ℂ := fun x u ↦
    (Ioo (0 : ℝ) (x / 2)).indicator
      (fun u ↦ exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) * (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1)) u
  have hlim : Tendsto (fun x : ℝ ↦ ∫ u in Ioi (0 : ℝ), F x u) atTop (𝓝 (Gamma q)) := by
    rw [Gamma_eq_integral hq, GammaIntegral]
    have hconv := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (l := (atTop : Filter ℝ)) (F := F)
      (f := fun u : ℝ ↦ exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) B ?_ ?_ hB_int ?_
    · exact hconv.trans (le_of_eq (congrArg 𝓝
        (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [ofReal_exp, ofReal_neg])))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hcont : ContinuousOn
          (fun u : ℝ ↦ exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) * (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1))
          (Ioo 0 (x / 2)) :=
        (((continuous_exp.comp (continuous_neg.comp continuous_ofReal)).continuousOn).mul
          (continuous_ofReal.continuousOn.cpow_const fun u (hu : u ∈ Ioo 0 (x / 2)) ↦
            Or.inl (show 0 < (u : ℂ).re by simpa using hu.1))).mul
          ((continuousOn_const.sub (continuous_ofReal.comp
            (continuous_id.div_const x)).continuousOn).cpow_const fun u (hu : u ∈ Ioo 0 (x / 2)) ↦
              Or.inl (show 0 < (1 - ((u / x : ℝ) : ℂ)).re by
                have hlt : u / x < 1 / 2 := (div_lt_iff₀ hx).mpr (by linarith [hu.2])
                simp only [sub_re, one_re, ofReal_re]; linarith))
      exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hcont.aestronglyMeasurable measurableSet_Ioo)).restrict
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [F, B]
      by_cases hmem : u ∈ Ioo (0 : ℝ) (x / 2)
      · rw [indicator_of_mem hmem, norm_mul, norm_mul, norm_exp, neg_re, ofReal_re,
          Complex.norm_cpow_eq_rpow_re_of_pos hu,
          show (1 : ℂ) - ((u / x : ℝ) : ℂ) = ((1 - u / x : ℝ) : ℂ) by push_cast; rfl]
        have hux_lt : u / x < 1 / 2 := (div_lt_iff₀ hx).mpr (by linarith [hmem.2])
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, one_re, sub_re, one_re,
          mul_comm M]
        exact mul_le_mul_of_nonneg_left
          (rpow_sub_one_le_max_two a.re (by linarith) (by linarith [div_pos hu hx])) (by positivity)
      · rw [indicator_of_notMem hmem, norm_zero]
        have : 0 ≤ M := zero_le_one.trans (le_max_left _ _); positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1 : Tendsto (fun x : ℝ ↦ (1 : ℂ) - ((u / x : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_id))
      have h2 : Tendsto (fun x : ℝ ↦ (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((continuousAt_cpow_const (a := 1) (b := a - 1) (Or.inl zero_lt_one)).tendsto.comp h1)
      have h3 : Tendsto
          (fun x : ℝ ↦ exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) * (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1))
          atTop (𝓝 (exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1))) := by
        simpa using (tendsto_const_nhds (x := exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1))).mul h2
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (2 * u)] with x hx
      have hmem : u ∈ Ioo (0 : ℝ) (x / 2) := ⟨hu, by linarith⟩
      change _ = (Ioo (0 : ℝ) (x / 2)).indicator _ u
      rw [indicator_of_mem hmem]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
    show x / 2 = x * (1 / 2 : ℝ) by ring]
  have hcomp := intervalIntegral.integral_comp_div
    (fun s : ℝ ↦ exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)) hx.ne'
    (a := 0) (b := x * (1 / 2))
  have hx_half : 0 ≤ x * (1 / 2 : ℝ) := mul_nonneg hx.le (by norm_num)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [zero_div, mul_div_cancel_left₀ _ hx.ne', intervalIntegral.integral_of_le hx_half,
    intervalIntegral.integral_of_le hhalf, Complex.real_smul, integral_Ioc_eq_integral_Ioo]
    at hcomp
  have hcongr : ∫ u in Ioo (0 : ℝ) (x * (1 / 2)),
        exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) * (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1) =
      ((x : ℂ) ^ q * (x : ℂ)⁻¹) * ∫ u in Ioo (0 : ℝ) (x * (1 / 2)),
        exp (-(x : ℂ) * ((u / x : ℝ) : ℂ)) * ((u / x : ℝ) : ℂ) ^ (q - 1) *
          (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hexp_eq : -(x : ℂ) * ((u / x : ℝ) : ℂ) = -(u : ℂ) := by push_cast; field_simp [hx0]
    have hdiv_pow : ((u / x : ℝ) : ℂ) ^ (q - 1) =
        (u : ℂ) ^ (q - 1) * ((x⁻¹ : ℝ) : ℂ) ^ (q - 1) := by
      rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hu.1.le]
    have hx_q1 : (x : ℂ) ^ q * (x : ℂ)⁻¹ = (x : ℂ) ^ (q - 1) := by
      rw [← cpow_neg_one (x : ℂ), ← cpow_add _ _ hx0]; congr 1
    have hx_cancel : (x : ℂ) ^ (q - 1) * ((x⁻¹ : ℝ) : ℂ) ^ (q - 1) = 1 := by
      rw [← ofReal_mul_cpow hx.le, ← ofReal_mul,
        mul_inv_cancel₀ hx.ne', ofReal_one, one_cpow]
    rw [hexp_eq, hdiv_pow, hx_q1]
    linear_combination
      -(exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) * (1 - ((u / x : ℝ) : ℂ)) ^ (a - 1)) * hx_cancel
  rw [hcongr, hcomp]; field_simp [hx0]

private lemma integrableOn_euler_kernel {a q : ℂ} (ha : 0 < a.re) (hq : 0 < q.re) (x : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)) (Ioc 0 1) := by
  have hc : ContinuousOn (fun s : ℝ ↦ exp (-(x : ℂ) * s)) (uIcc 0 1) := by fun_prop
  have h1 : IntervalIntegrable
      (fun s : ℝ ↦ exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)) volume 0 1 :=
    ((betaIntegral_convergent hq ha).mul_continuousOn hc).congr fun s _ ↦ by ring
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1

private lemma tendsto_euler_right_half {a q : ℂ} (ha : 0 < a.re) (hq : 0 < q.re) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ q *
        ∫ s in Ioc (1 / 2 : ℝ) 1, exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) *
          (1 - (s : ℂ)) ^ (a - 1)) atTop (𝓝 0) := by
  let I_tail : ℝ := ∫ s in Ioc (1 / 2 : ℝ) 1, (1 - s) ^ (a.re - 1)
  have hI_int : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (a.re - 1)) (Ioc (1 / 2) 1) := by
    have h2 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (r := a.re - 1) (by linarith)).comp_sub_left 1).symm
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h2
  let M : ℝ := max 1 ((2 : ℝ) ^ (1 - q.re))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Tendsto (fun x : ℝ ↦ (M * I_tail) * (x ^ q.re * Real.exp (-(1 / 2 * x))))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q.re (1 / 2)
      (by norm_num)).const_mul (M * I_tail)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, integral_Ioc_eq_integral_Ioo]
  have hpt : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      ‖exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)‖ ≤
        (M * Real.exp (-(1 / 2 * x))) * (1 - s) ^ (a.re - 1) := fun s hs ↦ by
    have hs0 : 0 < s := lt_trans (by norm_num) hs.1
    have hexp : ‖exp (-(x : ℂ) * (s : ℂ))‖ = Real.exp (-(x * s)) := by rw [norm_exp]; simp
    rw [norm_mul, norm_mul, hexp, Complex.norm_cpow_eq_rpow_re_of_pos hs0,
      show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hs.2), sub_re, one_re, sub_re, one_re]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    rw [mul_comm M]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.1]))
      (rpow_sub_one_le_max_two q.re hs.1.le hs.2.le) (by positivity) (Real.exp_pos _).le
  have hsub_set : Ioo (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun _ hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hle := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on ((integrableOn_euler_kernel ha hq x).mono_set hsub_set).norm
      ((hI_int.mono_set Ioo_subset_Ioc_self).const_mul _) measurableSet_Ioo hpt)
  have hItail : ∫ s in Ioo (1 / 2 : ℝ) 1, (1 - s) ^ (a.re - 1) = I_tail :=
    integral_Ioc_eq_integral_Ioo.symm
  rw [integral_const_mul, hItail] at hle
  calc x ^ q.re * ‖∫ s in Ioo (1 / 2 : ℝ) 1,
          exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)‖
      ≤ x ^ q.re * ((M * Real.exp (-(1 / 2 * x))) * I_tail) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (M * I_tail) * (x ^ q.re * Real.exp (-(1 / 2 * x))) := by ring

private lemma tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun_of_re_pos {a b : ℂ} (ha : 0 < a.re)
    (hba : 0 < (b - a).re) :
    Tendsto (fun x : ℝ ↦ exp (-(x : ℂ)) * (x : ℂ) ^ (b - a) * regularizedHGFun {a} {b} (x : ℂ))
      atTop (𝓝 (Gamma a)⁻¹) := by
  let q : ℂ := b - a
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGq : Gamma q ≠ 0 := Gamma_ne_zero_of_re_pos hba
  have hsum := ((tendsto_euler_left_half (a := a) hba).add
    (tendsto_euler_right_half ha hba)).const_mul (Gamma a * Gamma q)⁻¹
  rw [add_zero, show (Gamma a * Gamma q)⁻¹ * Gamma q = (Gamma a)⁻¹ by field_simp [hGa, hGq] ]
    at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [regularizedHGFun_singleton_eq_exp_mul_integral ha (by simpa [sub_re, sub_pos] using hba)
    (x : ℂ)]
  have hsub : ∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1) * exp (-((x : ℂ) * s)) =
      ∫ s in (0 : ℝ)..1,
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [neg_mul]; ring
  have hf_int := integrableOn_euler_kernel ha hba x
  have hsplit : ∫ s in (0 : ℝ)..1,
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1) =
      (∫ s in Ioc (0 : ℝ) (1 / 2),
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)) +
      (∫ s in Ioc (1 / 2 : ℝ) 1,
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (q - 1) * (1 - (s : ℂ)) ^ (a - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int.mono_set (Ioc_subset_Ioc_right (by norm_num)))
        (hf_int.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  dsimp only [q] at hsub hsplit ⊢; rw [hsub, hsplit]
  have hexp_cancel : exp (-(x : ℂ)) * exp (x : ℂ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination (Gamma a * Gamma (b - a))⁻¹ * (x : ℂ) ^ (b - a) *
    ((∫ s in Ioc (0 : ℝ) (1 / 2),
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (b - a - 1) * (1 - (s : ℂ)) ^ (a - 1)) +
      ∫ s in Ioc (1 / 2 : ℝ) 1,
        exp (-(x : ℂ) * s) * (s : ℂ) ^ (b - a - 1) * (1 - (s : ℂ)) ^ (a - 1)) * hexp_cancel.symm

/-- **Positive-real large-argument asymptotic of `Complex.regularizedHGFun {a} {b}`** for complex
parameters with `0 < a.re` and arbitrary `b : ℂ`:
`exp (-x) * x ^ (b - a) * regularizedHGFun {a} {b} x → (Gamma a)⁻¹` as `x → ∞`. -/
theorem tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ exp (-(x : ℂ)) * (x : ℂ) ^ (b - a) * regularizedHGFun {a} {b} (x : ℂ))
      atTop (𝓝 (Gamma a)⁻¹) := by
  suffices ∀ k : ℕ, ∀ a b : ℂ, 0 < a.re → 0 < (b - a).re + k →
      Tendsto (fun x : ℝ ↦ exp (-(x : ℂ)) * (x : ℂ) ^ (b - a) * regularizedHGFun {a} {b} (x : ℂ))
        atTop (𝓝 (Gamma a)⁻¹) from
    this (Nat.ceil (max 0 (1 - (b - a).re))) a b ha (re_add_ceil_pos (b - a))
  intro k; induction k with
  | zero =>
    intro a b ha hba; simp only [Nat.cast_zero, add_zero] at hba
    exact tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun_of_re_pos ha hba
  | succ k ih =>
    intro a b ha hbak
    have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
    have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
    have ha1 : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
    have hk1 : 0 < (b + 1 - a).re + k := by
      simp only [sub_re, add_re, one_re, Nat.cast_succ] at hbak ⊢; linarith
    have hk2 : 0 < (b + 2 - (a + 1)).re + k := by
      rw [show b + 2 - (a + 1) = b + 1 - a by ring]; exact hk1
    have hcomb := ((tendsto_ofReal_inv_atTop.const_mul b).mul (ih a (b + 1) ha hk1)).add
      ((ih (a + 1) (b + 2) ha1 hk2).const_mul a)
    simp only [mul_zero, zero_mul, zero_add] at hcomb
    rw [Gamma_add_one a ha0, show a * (a * Gamma a)⁻¹ = (Gamma a)⁻¹ by field_simp [ha0, hGa] ]
      at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hpow1 : (x : ℂ) ^ (b + 1 - a) = (x : ℂ) ^ (b - a) * (x : ℂ) := by
      rw [show b + 1 - a = (b - a) + 1 by ring, cpow_add _ _ hx0, cpow_one]
    have hpow2 : (x : ℂ) ^ (b + 2 - (a + 1)) = (x : ℂ) ^ (b - a) * (x : ℂ) := by
      rw [show b + 2 - (a + 1) = b + 1 - a by ring, hpow1]
    rw [eq_add_of_sub_eq' (regularizedHGFun_singleton_sub_mul a b (x : ℂ)), hpow1, hpow2]
    field_simp [hx0]

/-- **Complex-parameter positive-real ratio asymptotic of `Complex.kummerM`**: for `0 < a.re` and
`b + n ≠ 0` for all `n : ℕ`,
`kummerM a b x / ((Gamma b / Gamma a) * exp x * x ^ (a - b)) → 1` as `x → ∞` in `ℝ`. -/
theorem tendsto_kummerM_ofReal_div_asymptotic_complex {a b : ℂ} (ha : 0 < a.re)
    (hb : ∀ n : ℕ, b + n ≠ 0) :
    Tendsto (fun x : ℝ ↦ kummerM a b (x : ℂ) /
        ((Gamma b / Gamma a) * exp (x : ℂ) * (x : ℂ) ^ (a - b)))
      atTop (𝓝 1) := by
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  have hlim := (tendsto_cexp_neg_mul_cpow_mul_regularizedHGFun ha b).const_mul (Gamma a)
  rw [mul_inv_cancel₀ hGa] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hexp : exp (x : ℂ) ≠ 0 := exp_ne_zero _
  have hxp : (x : ℂ) ^ (a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hpow : (x : ℂ) ^ (b - a) = ((x : ℂ) ^ (a - b))⁻¹ := by
    rw [← cpow_neg, show -(a - b) = b - a by ring]
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a hb (x : ℂ), exp_neg, hpow]
  field_simp [hGa, hGb, hexp, hxp]

/-- Asymptotic equivalence `Complex.kummerM a b (x : ℂ) ~ (Gamma b / Gamma a) * exp x * x ^ (a - b)`
as `x → ∞` in `ℝ` for complex parameters with `0 < a.re` and `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_ofReal_isEquivalent_atTop_complex {a b : ℂ} (ha : 0 < a.re)
    (hb : ∀ n : ℕ, b + n ≠ 0) :
    (fun x : ℝ ↦ kummerM a b (x : ℂ)) ~[atTop]
      fun x : ℝ ↦ (Gamma b / Gamma a) * exp (x : ℂ) * (x : ℂ) ^ (a - b) := by
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  refine (isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_kummerM_ofReal_div_asymptotic_complex ha hb)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hGb hGa) (exp_ne_zero _))
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne')))

private lemma mul_deriv_regularizedHGFun_singleton_add (a b z : ℂ) :
    z * deriv (regularizedHGFun {a} {b}) z + a * regularizedHGFun {a} {b} z =
      a * regularizedHGFun {a + 1} {b} z := by
  rw [deriv_regularizedHGFun_singleton]
  linear_combination -a * regularizedHGFun_add_one_singleton_sub a b z

/-- Rising-`a` differential-contiguous relation for `Complex.kummerM`: when `b + n ≠ 0` for all
`n : ℕ`, `z * deriv (kummerM a b) z + a * kummerM a b z = a * kummerM (a + 1) b z`. -/
theorem mul_deriv_kummerM_add_self (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    z * deriv (kummerM a b) z + a * kummerM a b z = a * kummerM (a + 1) b z := by
  have hd : deriv (kummerM a b) z = Gamma b * deriv (regularizedHGFun {a} {b}) z := by
    rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton a b z (mem_univ z)).differentiableAt]
  rw [hd, kummerM_eq_Gamma_mul_regularizedHGFun a hb z,
    kummerM_eq_Gamma_mul_regularizedHGFun (a + 1) hb z]
  linear_combination Gamma b * mul_deriv_regularizedHGFun_singleton_add a b z

/-- Falling-`a` differential-contiguous relation for `Complex.kummerM`: when `b + n ≠ 0` for all
`n : ℕ`, `z * deriv (kummerM a b) z + (b - a - z) * kummerM a b z = (b - a) * kummerM (a - 1) b z`.
-/
theorem mul_deriv_kummerM_add (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    z * deriv (kummerM a b) z + (b - a - z) * kummerM a b z =
      (b - a) * kummerM (a - 1) b z := by
  have hfun : kummerM a b = fun w ↦ exp w * kummerM (b - a) b (-w) :=
    funext (kummerM_kummer_transform a hb)
  have hd_neg : HasDerivAt (fun w ↦ kummerM (b - a) b (-w))
      (-deriv (kummerM (b - a) b) (-z)) z :=
    (((analyticOnNhd_kummerM (b - a) hb (-z) (mem_univ _)).differentiableAt.hasDerivAt).comp z
      (hasDerivAt_id z).neg).congr_deriv (by ring)
  have hd : deriv (kummerM a b) z =
      exp z * kummerM (b - a) b (-z) - exp z * deriv (kummerM (b - a) b) (-z) := by
    rw [hfun]; exact (((Complex.hasDerivAt_exp z).mul hd_neg).congr_deriv (by ring)).deriv
  have hrising := mul_deriv_kummerM_add_self (b - a) hb (-z)
  rw [hd, kummerM_kummer_transform a hb z, kummerM_kummer_transform (a - 1) hb z,
    show b - (a - 1) = b - a + 1 by ring]
  linear_combination exp z * hrising

/-- Exact linear polynomial value `Complex.kummerM (-1) b z = 1 - z / b` for all `b, z : ℂ`. -/
@[simp, grind =]
theorem kummerM_neg_one_left (b z : ℂ) : kummerM (-1) b z = 1 - z / b := by
  rw [kummerM_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_zero, ascPochhammer_one, eval_X, Nat.factorial_one, pow_one]
    ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 = (m + 1) + 1 by omega, eval_ascPochhammer_succ_left_complex,
      eval_ascPochhammer_succ_left_complex]
    simp

/-- For all real `a`, `b`, and `x`, `Complex.kummerM a b x` has zero imaginary part. -/
theorem kummerM_ofReal_im (a b x : ℝ) : (kummerM (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  have hpoch : ∀ (c : ℝ) (n : ℕ),
      (ascPochhammer ℂ n).eval (c : ℂ) = (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) := fun c n ↦ by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [kummerM_def]
  have hterm : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ) : ℂ) := by
    ext n; rw [hpoch a n, hpoch b n]; push_cast; rfl
  rw [hterm, ← Complex.ofReal_tsum, ofReal_im]

/-! ### Part 3: Whittaker functions `whittakerM` and `whittakerW` -/

/-- **Whittaker function of the first kind**
`M_{κ, μ}(z) = exp(-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z`. -/
def whittakerM (κ μ z : ℂ) : ℂ :=
  exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z

/-- Defining formula for `Complex.whittakerM`. -/
theorem whittakerM_def (κ μ z : ℂ) :
    whittakerM κ μ z = exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z :=
  (rfl)

/-- **Whittaker function of the second kind**
`W_{κ, μ}(z) = exp(-z / 2) * z ^ (μ + 1 / 2) * tricomiU (μ - κ + 1 / 2) (1 + 2 * μ) z`. -/
def whittakerW (κ μ z : ℂ) : ℂ :=
  exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiU (μ - κ + 1 / 2) (1 + 2 * μ) z

/-- Defining formula for `Complex.whittakerW`. -/
theorem whittakerW_def (κ μ z : ℂ) :
    whittakerW κ μ z = exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiU (μ - κ + 1 / 2) (1 + 2 * μ) z :=
  (rfl)

private lemma hasDerivAt_whittakerGauge (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ exp (-w / 2) * w ^ (μ + 1 / 2))
      ((-1 / 2 + (μ + 1 / 2) / z) * (exp (-z / 2) * z ^ (μ + 1 / 2))) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd1 : HasDerivAt (fun w : ℂ ↦ exp (-w / 2)) (-1 / 2 * exp (-z / 2)) z :=
    ((((hasDerivAt_id z).neg).div_const 2).cexp).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ (μ + 1 / 2)) ((μ + 1 / 2) / z * z ^ (μ + 1 / 2)) z := by
    refine ((hasDerivAt_id z).cpow_const hz).congr_deriv ?_
    dsimp only [id_eq]
    have hpow : z ^ (μ + 1 / 2) = z ^ (μ + 1 / 2 - 1) * z := by
      calc z ^ (μ + 1 / 2) = z ^ ((μ + 1 / 2 - 1) + 1) := by congr 1; ring
        _ = z ^ (μ + 1 / 2 - 1) * z := by rw [cpow_add _ _ hz0, cpow_one]
    rw [hpow]; field_simp [hz0]
  exact (hd1.mul hd2).congr_deriv (by ring)

/-- First derivative of `Complex.whittakerM` in `HasDerivAt` form on `slitPlane` when
`1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (whittakerM κ μ)
      ((1 / 2 - κ / z) * whittakerM κ μ z +
        ((1 / 2 + κ + μ) / z) * whittakerM (κ + 1) μ z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hb0 : 1 + 2 * μ ≠ 0 := by simpa using hμ 0
  have hd := ((hasDerivAt_whittakerGauge μ hz).mul
    (hasDerivAt_kummerM (μ - κ + 1 / 2) hμ z)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (whittakerM_def κ μ w).symm)
  refine hd.congr_deriv ?_
  have hcontig := mul_deriv_kummerM_add (μ - κ + 1 / 2) hμ z
  rw [deriv_kummerM (μ - κ + 1 / 2) hμ z,
    show μ - κ + 1 / 2 - 1 = μ - (κ + 1) + 1 / 2 by ring,
    show 1 + 2 * μ - (μ - κ + 1 / 2) = 1 / 2 + κ + μ by ring] at hcontig
  rw [whittakerM_def, whittakerM_def]
  set G := exp (-z / 2) * z ^ (μ + 1 / 2)
  set M0 := kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z
  set M1 := kummerM (μ - κ + 1 / 2 + 1) (1 + 2 * μ + 1) z
  set M_1 := kummerM (μ - (κ + 1) + 1 / 2) (1 + 2 * μ) z
  have hcontig' : 2 * (1 + 2 * μ) * G *
        (z * ((μ - κ + 1 / 2) / (1 + 2 * μ) * M1) + (1 / 2 + κ + μ - z) * M0) =
      2 * (1 + 2 * μ) * G * ((1 / 2 + κ + μ) * M_1) := by rw [hcontig]
  field_simp [hz0, hb0] at hcontig' ⊢
  linear_combination hcontig'

/-- Derivative formula for `Complex.whittakerM` on `slitPlane` when `1 + 2 * μ + n ≠ 0` for all
`n : ℕ`. -/
theorem deriv_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    deriv (whittakerM κ μ) z = (1 / 2 - κ / z) * whittakerM κ μ z +
      ((1 / 2 + κ + μ) / z) * whittakerM (κ + 1) μ z :=
  (hasDerivAt_whittakerM κ hμ hz).deriv

/-- First derivative of `Complex.whittakerW` in `HasDerivAt` form for all `κ, μ : ℂ` on
`0 < z.re`. -/
theorem hasDerivAt_whittakerW (κ μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (whittakerW κ μ)
      ((1 / 2 - κ / z) * whittakerW κ μ z - (1 / z) * whittakerW (κ + 1) μ z) z := by
  have hslit : z ∈ slitPlane := Or.inl hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hd := ((hasDerivAt_whittakerGauge μ hslit).mul
    (hasDerivAt_tricomiU (μ - κ + 1 / 2) (1 + 2 * μ) hz)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (whittakerW_def κ μ w).symm)
  refine hd.congr_deriv ?_
  have hm := tricomiU_add_one_middle_sub (μ - κ + 1 / 2) (1 + 2 * μ) hz
  have hr := tricomiU_recurrence (μ - (κ + 1) + 1 / 2) (1 + 2 * μ) hz
  rw [show μ - (κ + 1) + 1 / 2 + 1 = μ - κ + 1 / 2 by ring,
    show 1 + 2 * μ - (μ - (κ + 1) + 1 / 2) - 1 = 1 / 2 + κ + μ by ring] at hr
  rw [whittakerW_def, whittakerW_def]
  set G := exp (-z / 2) * z ^ (μ + 1 / 2)
  set U0 := tricomiU (μ - κ + 1 / 2) (1 + 2 * μ) z
  set U01 := tricomiU (μ - κ + 1 / 2) (1 + 2 * μ + 1) z
  set U11 := tricomiU (μ - κ + 1 / 2 + 1) (1 + 2 * μ + 1) z
  set U_1 := tricomiU (μ - (κ + 1) + 1 / 2) (1 + 2 * μ) z
  field_simp [hz0]
  linear_combination 2 * G * (z * hm + hr)

/-- Derivative formula for `Complex.whittakerW` for all `κ, μ : ℂ` on `0 < z.re`. -/
theorem deriv_whittakerW (κ μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (whittakerW κ μ) z =
      (1 / 2 - κ / z) * whittakerW κ μ z - (1 / z) * whittakerW (κ + 1) μ z :=
  (hasDerivAt_whittakerW κ μ hz).deriv

private lemma differentiableAt_deriv_whittakerM (κ : ℂ) {μ : ℂ}
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (deriv (whittakerM κ μ)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hev : deriv (whittakerM κ μ) =ᶠ[𝓝 z] fun u ↦
      (1 / 2 - κ * u⁻¹) * whittakerM κ μ u +
        ((1 / 2 + κ + μ) * u⁻¹) * whittakerM (κ + 1) μ u := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
    simpa only [div_eq_mul_inv] using deriv_whittakerM κ hμ hu
  exact (((((differentiableAt_inv hz0).const_mul κ).const_sub (1 / 2) |>.mul
      (hasDerivAt_whittakerM κ hμ hz).differentiableAt).add
    (((differentiableAt_inv hz0).const_mul (1 / 2 + κ + μ)).mul
      (hasDerivAt_whittakerM (κ + 1) hμ hz).differentiableAt)).hasDerivAt.congr_of_eventuallyEq
    hev).differentiableAt

private lemma differentiableAt_deriv_whittakerW (κ μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (deriv (whittakerW κ μ)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have hev : deriv (whittakerW κ μ) =ᶠ[𝓝 z] fun u ↦
      (1 / 2 - κ * u⁻¹) * whittakerW κ μ u - u⁻¹ * whittakerW (κ + 1) μ u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with u hu
    simpa only [div_eq_mul_inv, one_mul] using deriv_whittakerW κ μ hu
  exact (((((differentiableAt_inv hz0).const_mul κ).const_sub (1 / 2) |>.mul
      (hasDerivAt_whittakerW κ μ hz).differentiableAt).sub
    ((differentiableAt_inv hz0).mul
      (hasDerivAt_whittakerW (κ + 1) μ hz).differentiableAt)).hasDerivAt.congr_of_eventuallyEq
    hev).differentiableAt

private lemma whittaker_ode_of_kummer_ode {U : Set ℂ} (hU : IsOpen U) (hU_slit : U ⊆ slitPlane)
    (κ μ : ℂ) {z : ℂ} (hz : z ∈ U) {g : ℂ → ℂ}
    (hg1 : ∀ w ∈ U, DifferentiableAt ℂ g w) (hg2 : DifferentiableAt ℂ (deriv g) z)
    (hode : z * deriv (deriv g) z + (1 + 2 * μ - z) * deriv g z - (μ - κ + 1 / 2) * g z = 0) :
    deriv (deriv (fun w ↦ exp (-w / 2) * w ^ (μ + 1 / 2) * g w)) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) *
        (exp (-z / 2) * z ^ (μ + 1 / 2) * g z) = 0 := by
  let Φ : ℂ → ℂ := fun w ↦ exp (-w / 2) * w ^ (μ + 1 / 2)
  have hz_slit : z ∈ slitPlane := hU_slit hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hd1_ev : deriv (fun w ↦ Φ w * g w) =ᶠ[𝓝 z]
      fun w ↦ (-1 / 2 + (μ + 1 / 2) * w⁻¹) * Φ w * g w + Φ w * deriv g w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hd := (hasDerivAt_whittakerGauge μ (hU_slit hw)).mul (hg1 w hw).hasDerivAt
    rw [div_eq_mul_inv] at hd; exact hd.deriv
  have hd_coef : HasDerivAt (fun w : ℂ ↦ -1 / 2 + (μ + 1 / 2) * w⁻¹)
      (-((μ + 1 / 2) / z ^ 2)) z :=
    (((hasDerivAt_inv hz0).const_mul (μ + 1 / 2)).const_add (-1 / 2)).congr_deriv
      (by field_simp [hz0])
  have hd_Φ : HasDerivAt Φ ((-1 / 2 + (μ + 1 / 2) / z) * Φ z) z :=
    hasDerivAt_whittakerGauge μ hz_slit
  have hd_sum : HasDerivAt
      (fun w ↦ (-1 / 2 + (μ + 1 / 2) * w⁻¹) * Φ w * g w + Φ w * deriv g w)
      ((-((μ + 1 / 2) / z ^ 2) * Φ z +
          (-1 / 2 + (μ + 1 / 2) * z⁻¹) * ((-1 / 2 + (μ + 1 / 2) / z) * Φ z)) * g z +
        (-1 / 2 + (μ + 1 / 2) * z⁻¹) * Φ z * deriv g z +
        ((-1 / 2 + (μ + 1 / 2) / z) * Φ z * deriv g z + Φ z * deriv (deriv g) z)) z :=
    ((hd_coef.mul hd_Φ).mul (hg1 z hz).hasDerivAt).add (hd_Φ.mul hg2.hasDerivAt)
  change deriv (deriv (fun w ↦ Φ w * g w)) z +
    (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * (Φ z * g z) = 0
  rw [hd1_ev.deriv_eq, hd_sum.deriv]
  set P := Φ z; set G0 := g z; set G1 := deriv g z; set G2 := deriv (deriv g) z
  field_simp [hz0]
  linear_combination 16 * z * P * hode

/-- **Whittaker's differential equation** for `Complex.whittakerM` on `slitPlane` when
`1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem whittakerM_ode (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    deriv (deriv (whittakerM κ μ)) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * whittakerM κ μ z = 0 := by
  have hμ1 : ∀ n : ℕ, 1 + 2 * μ + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hμ (n + 1)
  have hd2 : DifferentiableAt ℂ (deriv (kummerM (μ - κ + 1 / 2) (1 + 2 * μ))) z := by
    rw [funext (deriv_kummerM (μ - κ + 1 / 2) hμ)]
    exact ((analyticOnNhd_kummerM _ hμ1 z (mem_univ z)).differentiableAt).const_mul _
  exact whittaker_ode_of_kummer_ode Complex.isOpen_slitPlane Subset.rfl κ μ hz
    (fun w _ ↦ (analyticOnNhd_kummerM _ hμ w (mem_univ w)).differentiableAt) hd2
    (kummerM_ode (μ - κ + 1 / 2) hμ z)

/-- **Whittaker's differential equation** for `Complex.whittakerW` for all `κ, μ : ℂ` on
`0 < z.re`. -/
theorem whittakerW_ode (κ μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (deriv (whittakerW κ μ)) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * whittakerW κ μ z = 0 := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd1_ev : deriv (tricomiU (μ - κ + 1 / 2) (1 + 2 * μ)) =ᶠ[𝓝 z]
      fun w ↦ -(μ - κ + 1 / 2) * tricomiU (μ - κ + 1 / 2 + 1) (1 + 2 * μ + 1) w := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact deriv_tricomiU _ _ hw
  have hd2 : DifferentiableAt ℂ (deriv (tricomiU (μ - κ + 1 / 2) (1 + 2 * μ))) z :=
    (((hasDerivAt_tricomiU _ _ hz).const_mul _).congr_of_eventuallyEq hd1_ev).differentiableAt
  exact whittaker_ode_of_kummer_ode hU (fun _ hw ↦ Or.inl hw) κ μ hz
    (fun _ hw ↦ (hasDerivAt_tricomiU _ _ hw).differentiableAt) hd2
    (tricomiU_ode (μ - κ + 1 / 2) (1 + 2 * μ) hz)

/-- **Positive-real large-argument ratio asymptotic of `Complex.whittakerM`**: when
`0 < (μ - κ + 1 / 2).re` and `1 + 2 * μ + n ≠ 0` for all `n : ℕ`,
`whittakerM κ μ x / ((Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)) * exp (x / 2) * x ^ (-κ)) → 1`
as `x → ∞` in `ℝ`. -/
theorem tendsto_whittakerM_ofReal_div_asymptotic {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    Tendsto (fun x : ℝ ↦
        whittakerM κ μ (x : ℂ) /
          ((Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)) * exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ)))
      atTop (𝓝 1) := by
  refine (tendsto_kummerM_ofReal_div_asymptotic_complex ha hμ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hexp_eq : exp (-(x : ℂ) / 2) * exp (x : ℂ) = exp ((x : ℂ) / 2) := by
    rw [← exp_add]; congr 1; ring
  have hpow_eq : (x : ℂ) ^ (μ + 1 / 2) * (x : ℂ) ^ (μ - κ + 1 / 2 - (1 + 2 * μ)) =
      (x : ℂ) ^ (-κ) := by rw [← cpow_add _ _ hx0]; congr 1; ring
  rw [whittakerM_def, ← hexp_eq, ← hpow_eq]
  set C := Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)
  set M0 := kummerM (μ - κ + 1 / 2) (1 + 2 * μ) (x : ℂ)
  set E1 := exp (-(x : ℂ) / 2); set E2 := exp (x : ℂ)
  set P1 := (x : ℂ) ^ (μ + 1 / 2); set P2 := (x : ℂ) ^ (μ - κ + 1 / 2 - (1 + 2 * μ))
  have hE1 : E1 ≠ 0 := exp_ne_zero _; have hE2 : E2 ≠ 0 := exp_ne_zero _
  have hP1 : P1 ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hP2 : P2 ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  by_cases hC : C = 0
  · simp [hC]
  · field_simp [hC, hE1, hE2, hP1, hP2]

/-- Asymptotic equivalence
`Complex.whittakerM κ μ (x : ℂ) ~ (Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)) * exp (x / 2) *
x ^ (-κ)` as `x → ∞` in `ℝ` when `0 < (μ - κ + 1 / 2).re` and `1 + 2 * μ + n ≠ 0` for all
`n : ℕ`. -/
theorem whittakerM_ofReal_isEquivalent_atTop {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    (fun x : ℝ ↦ whittakerM κ μ (x : ℂ)) ~[atTop]
      fun x : ℝ ↦
        (Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)) * exp ((x : ℂ) / 2) * (x : ℂ) ^ (-κ) := by
  have hGa : Gamma (μ - κ + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero fun k hk ↦ hμ k (by linear_combination hk)
  refine (isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_whittakerM_ofReal_div_asymptotic ha hμ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hGb hGa) (exp_ne_zero _))
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne')))

/-- **Positive-real large-argument ratio asymptotic of `Complex.whittakerW`**: for all `κ, μ : ℂ`,
`whittakerW κ μ x / (exp (-x / 2) * x ^ κ) → 1` as `x → ∞` in `ℝ`. -/
theorem tendsto_whittakerW_ofReal_div_asymptotic (κ μ : ℂ) :
    Tendsto (fun x : ℝ ↦ whittakerW κ μ (x : ℂ) / (exp (-(x : ℂ) / 2) * (x : ℂ) ^ κ))
      atTop (𝓝 1) := by
  refine (tendsto_cpow_mul_tricomiU_ofReal_atTop (μ - κ + 1 / 2) (1 + 2 * μ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hexp : exp (-(x : ℂ) / 2) ≠ 0 := exp_ne_zero _
  have hxp : (x : ℂ) ^ κ ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hpow : (x : ℂ) ^ (μ + 1 / 2) = (x : ℂ) ^ κ * (x : ℂ) ^ (μ - κ + 1 / 2) := by
    rw [← cpow_add _ _ hx0]; congr 1; ring
  rw [whittakerW_def, hpow]; field_simp [hexp, hxp]

/-- Asymptotic equivalence `Complex.whittakerW κ μ (x : ℂ) ~ exp (-x / 2) * x ^ κ` as `x → ∞` in
`ℝ` for all `κ, μ : ℂ`. -/
theorem whittakerW_ofReal_isEquivalent_atTop (κ μ : ℂ) :
    (fun x : ℝ ↦ whittakerW κ μ (x : ℂ)) ~[atTop]
      fun x : ℝ ↦ exp (-(x : ℂ) / 2) * (x : ℂ) ^ κ := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr (tendsto_whittakerW_ofReal_div_asymptotic κ μ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne')))

/-- **Constant Wronskian of `Complex.whittakerM` and `Complex.whittakerW`**: when
`0 < (μ - κ + 1 / 2).re`, `1 + 2 * μ + n ≠ 0` for all `n : ℕ`, and `0 < z.re`,
`M_{κ, μ}(z) W'_{κ, μ}(z) - M'_{κ, μ}(z) W_{κ, μ}(z) = -Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)`.
-/
theorem wronskian_whittakerM_whittakerW {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2) := by
  let Wr : ℂ → ℂ := fun w ↦
    whittakerM κ μ w * deriv (whittakerW κ μ) w - deriv (whittakerM κ μ) w * whittakerW κ μ w
  have hWr_deriv : ∀ w : ℂ, 0 < w.re → HasDerivAt Wr 0 w := fun w hw ↦ by
    have hslit : w ∈ slitPlane := Or.inl hw
    refine (((hasDerivAt_whittakerM κ hμ hslit).differentiableAt.hasDerivAt.mul
      (differentiableAt_deriv_whittakerW κ μ hw).hasDerivAt).sub
      ((differentiableAt_deriv_whittakerM κ hμ hslit).hasDerivAt.mul
        (hasDerivAt_whittakerW κ μ hw).differentiableAt.hasDerivAt)).congr_deriv ?_
    linear_combination whittakerM κ μ w * whittakerW_ode κ μ hw -
      whittakerW κ μ w * whittakerM_ode κ hμ hslit
  refine eq_of_hasDerivAt_zero_of_tendsto_atTop hWr_deriv ?_ hz
  set a : ℂ := μ - κ + 1 / 2 with ha_def
  set b : ℂ := 1 + 2 * μ with hb_def
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have ha1 : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
  have hb0 : b ≠ 0 := by simpa using hμ 0
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hμ (n + 1)
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun k hk ↦ hμ k (by linear_combination hk)
  have hA1 := tendsto_kummerM_ofReal_div_asymptotic_complex ha hμ
  have hA2 := tendsto_kummerM_ofReal_div_asymptotic_complex ha1 hb1
  have hB1 := tendsto_cpow_mul_tricomiU_ofReal_atTop (a - 1) b
  have hB0 := tendsto_cpow_mul_tricomiU_ofReal_atTop a b
  have hG_step : Gamma (b + 1) / Gamma (a + 1) = (b / a) * (Gamma b / Gamma a) := by
    rw [Gamma_add_one b hb0, Gamma_add_one a ha0]; field_simp [ha0, hGa]
  rw [hG_step, show a + 1 - (b + 1) = a - b by ring] at hA2
  have hlin : Tendsto (fun x : ℝ ↦ (b - a) * (x : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa using (tendsto_ofReal_inv_atTop.const_mul (b - a)).sub tendsto_const_nhds
  have hcomb := ((hA1.mul hB1).const_mul (-(Gamma b / Gamma a))).sub
    (((hA2.add (hlin.mul hA1)).mul hB0).const_mul (Gamma b / Gamma a))
  rw [mul_one, mul_one, neg_one_mul, add_neg_cancel, zero_mul, mul_zero, sub_zero, ← neg_div]
    at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_re : 0 < ((x : ℂ)).re := by simpa using hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hexp : exp (x : ℂ) ≠ 0 := exp_ne_zero _
  have hxp_ab : (x : ℂ) ^ (a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hgauge_sq : (exp (-(x : ℂ) / 2) * (x : ℂ) ^ (μ + 1 / 2)) *
      (exp (-(x : ℂ) / 2) * (x : ℂ) ^ (μ + 1 / 2)) =
      (exp (x : ℂ) * (x : ℂ) ^ (a - b))⁻¹ * (x : ℂ) ^ a := by
    have he1 : exp (-(x : ℂ) / 2) * exp (-(x : ℂ) / 2) = (exp (x : ℂ))⁻¹ := by
      rw [← exp_add, show -(x : ℂ) / 2 + -(x : ℂ) / 2 = -(x : ℂ) by ring, exp_neg]
    have hp1 : (x : ℂ) ^ (μ + 1 / 2) * (x : ℂ) ^ (μ + 1 / 2) =
        ((x : ℂ) ^ (a - b))⁻¹ * (x : ℂ) ^ a := by
      rw [← cpow_add _ _ hx0, ← cpow_neg, ← cpow_add _ _ hx0]; congr 1; rw [ha_def, hb_def]; ring
    rw [mul_mul_mul_comm, he1, hp1, mul_inv]; ring
  have hpow_a1 : (x : ℂ) ^ (a - 1) = (x : ℂ)⁻¹ * (x : ℂ) ^ a := by
    rw [← cpow_neg_one (x : ℂ), ← cpow_add _ _ hx0]; congr 1; ring
  have hcontig := mul_deriv_kummerM_add a hμ (x : ℂ)
  rw [deriv_kummerM a hμ (x : ℂ)] at hcontig
  dsimp only [Wr]
  rw [deriv_whittakerM κ hμ (Or.inl hx_re), deriv_whittakerW κ μ hx_re,
    whittakerM_def, whittakerW_def, whittakerM_def, whittakerW_def, ← ha_def, ← hb_def,
    show μ - (κ + 1) + 1 / 2 = a - 1 by rw [ha_def]; ring,
    show 1 / 2 + κ + μ = b - a by rw [ha_def, hb_def]; ring, hpow_a1]
  set G := exp (-(x : ℂ) / 2) * (x : ℂ) ^ (μ + 1 / 2)
  set M0 := kummerM a b (x : ℂ); set M_1 := kummerM (a - 1) b (x : ℂ)
  set M1 := kummerM (a + 1) (b + 1) (x : ℂ)
  set U0 := tricomiU a b (x : ℂ); set U_1 := tricomiU (a - 1) b (x : ℂ)
  set E := exp (x : ℂ); set Pab := (x : ℂ) ^ (a - b); set Pa := (x : ℂ) ^ a
  have hrhs : G * M0 * ((1 / 2 - κ / (x : ℂ)) * (G * U0) - 1 / (x : ℂ) * (G * U_1)) -
      ((1 / 2 - κ / (x : ℂ)) * (G * M0) + (b - a) / (x : ℂ) * (G * M_1)) * (G * U0) =
      -(x : ℂ)⁻¹ * ((E * Pab)⁻¹ * Pa) * (M0 * U_1 + ((b - a) * M_1) * U0) := by
    rw [one_div, div_eq_mul_inv (b - a)]
    linear_combination -(x : ℂ)⁻¹ * (M0 * U_1 + (b - a) * M_1 * U0) * hgauge_sq
  rw [hrhs, ← hcontig]
  field_simp [hGa, hGb, hexp, hxp_ab, hx0, ha0, hb0]; ring

/-! #### Closed-form benchmarks and exponent-fidelity witness -/

/-- Closed-form specialization `Complex.whittakerM (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2)`
for all `μ, z : ℂ`. -/
@[grind =]
theorem whittakerM_add_half (μ z : ℂ) :
    whittakerM (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2) := by
  rw [whittakerM_def, show μ - (μ + 1 / 2) + 1 / 2 = 0 by ring, kummerM_zero_left, mul_one]

/-- Benchmark evaluation `Complex.whittakerM 1 (1 / 2) z = z * exp (-z / 2)` for all `z : ℂ`. -/
@[grind =]
theorem whittakerM_one_half (z : ℂ) : whittakerM 1 (1 / 2) z = z * exp (-z / 2) := by
  rw [whittakerM_def, show (1 / 2 : ℂ) - 1 + 1 / 2 = 0 by norm_num, kummerM_zero_left,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cpow_one, mul_one, mul_comm]

/-- Closed-form specialization `Complex.whittakerW (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2)`
for all `μ : ℂ` and `0 < z.re`. -/
theorem whittakerW_add_half (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    whittakerW (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2) := by
  rw [whittakerW_def, show μ - (μ + 1 / 2) + 1 / 2 = 0 by ring, tricomiU_zero_left _ hz, mul_one]

/-- Benchmark evaluation `Complex.whittakerW (1 / 2) 0 z = z ^ (1 / 2) * exp (-z / 2)` on
`0 < z.re`. -/
theorem whittakerW_half_zero {z : ℂ} (hz : 0 < z.re) :
    whittakerW (1 / 2) 0 z = z ^ (1 / 2 : ℂ) * exp (-z / 2) := by
  simpa [mul_comm] using whittakerW_add_half 0 hz

/-- Benchmark evaluation `Complex.whittakerW 0 (1 / 2) z = exp (-z / 2)` on `0 < z.re`. -/
theorem whittakerW_zero_half {z : ℂ} (hz : 0 < z.re) :
    whittakerW 0 (1 / 2) z = exp (-z / 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  rw [whittakerW_def, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    show (1 / 2 : ℂ) - 0 + 1 / 2 = 1 by norm_num,
    show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 1 + 1 by norm_num,
    tricomiU_add_one_middle 1 hz, cpow_one, cpow_neg_one, mul_assoc, mul_inv_cancel₀ hz0, mul_one]

/-- Exponent-fidelity counterexample: replacing `z ^ (μ + 1 / 2)` in `Complex.whittakerM κ μ z` by
`z ^ (κ + 1 / 2)` falsifies the Whittaker derivative recurrence at `κ = 1`, `μ = 1 / 2`, `z = 1`. -/
theorem whittakerM_wrong_exponent_deriv_ne :
    deriv (fun z : ℂ ↦ exp (-z / 2) * z ^ ((1 : ℂ) + 1 / 2) *
        kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) z) 1 ≠
      (1 / 2 - (1 : ℂ) / 1) * (exp (-(1 : ℂ) / 2) * (1 : ℂ) ^ ((1 : ℂ) + 1 / 2) *
          kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 1) +
        ((1 / 2 + (1 : ℂ) + 1 / 2) / 1) * (exp (-(1 : ℂ) / 2) * (1 : ℂ) ^ ((2 : ℂ) + 1 / 2) *
          kummerM ((1 / 2 : ℂ) - 2 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 1) := by
  have hfun : (fun z : ℂ ↦ exp (-z / 2) * z ^ ((1 : ℂ) + 1 / 2) *
        kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) z) =
      fun z : ℂ ↦ exp (-z / 2) * z ^ ((1 : ℂ) + 1 / 2) := by
    ext z; rw [show (1 / 2 : ℂ) - 1 + 1 / 2 = 0 by norm_num, kummerM_zero_left, mul_one]
  have hd : deriv (fun z : ℂ ↦ exp (-z / 2) * z ^ ((1 : ℂ) + 1 / 2)) 1 = exp (-1 / 2) := by
    rw [(hasDerivAt_whittakerGauge 1 (z := 1) (Or.inl (by simp))).deriv, one_cpow]; ring
  rw [hfun, hd, show (1 / 2 : ℂ) - 1 + 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℂ) - 2 + 1 / 2 = -1 by norm_num,
    show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 2 by norm_num, kummerM_zero_left, kummerM_neg_one_left,
    one_cpow, one_cpow]
  exact fun heq ↦ exp_ne_zero (-1 / 2 : ℂ) (by linear_combination 2 * heq)

end Complex

/-! ### Real specializations `Real.whittakerM` and `Real.whittakerW` -/

namespace Real

/-- **Real Whittaker function of the first kind** `M_{κ, μ}(x) = (Complex.whittakerM κ μ x).re`. -/
def whittakerM (κ μ x : ℝ) : ℝ := (Complex.whittakerM κ μ x).re

/-- Defining formula for `Real.whittakerM`. -/
theorem whittakerM_def (κ μ x : ℝ) : whittakerM κ μ x = (Complex.whittakerM κ μ x).re := (rfl)

/-- **Real Whittaker function of the second kind** `W_{κ, μ}(x) = (Complex.whittakerW κ μ x).re`. -/
def whittakerW (κ μ x : ℝ) : ℝ := (Complex.whittakerW κ μ x).re

/-- Defining formula for `Real.whittakerW`. -/
theorem whittakerW_def (κ μ x : ℝ) : whittakerW κ μ x = (Complex.whittakerW κ μ x).re := (rfl)

private lemma gauge_ofReal_im (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.exp (-(x : ℂ) / 2) * (x : ℂ) ^ ((μ : ℂ) + 1 / 2)).im = 0 := by
  rw [show Complex.exp (-(x : ℂ) / 2) = ((Real.exp (-x / 2) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
    show (x : ℂ) ^ ((μ : ℂ) + 1 / 2) = ((x ^ (μ + 1 / 2) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hx.le]; push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Complex compatibility for `Real.whittakerM` on `(0, ∞)`:
`(Real.whittakerM κ μ x : ℂ) = Complex.whittakerM κ μ x`. -/
theorem ofReal_whittakerM (κ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    (whittakerM κ μ x : ℂ) = Complex.whittakerM κ μ x :=
  Complex.ext rfl (by
    rw [Complex.ofReal_im, Complex.whittakerM_def,
      show (μ : ℂ) - κ + 1 / 2 = ((μ - κ + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show 1 + 2 * (μ : ℂ) = ((1 + 2 * μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, gauge_ofReal_im μ hx, Complex.kummerM_ofReal_im, mul_zero, zero_mul,
      add_zero])

/-- Complex compatibility for `Real.whittakerW` on `(0, ∞)`:
`(Real.whittakerW κ μ x : ℂ) = Complex.whittakerW κ μ x`. -/
theorem ofReal_whittakerW (κ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    (whittakerW κ μ x : ℂ) = Complex.whittakerW κ μ x :=
  Complex.ext rfl (by
    rw [Complex.ofReal_im, Complex.whittakerW_def,
      show (μ : ℂ) - κ + 1 / 2 = ((μ - κ + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show 1 + 2 * (μ : ℂ) = ((1 + 2 * μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, gauge_ofReal_im μ hx, Complex.tricomiU_ofReal_im, mul_zero, zero_mul,
      add_zero])

private lemma hasDerivAt_re_comp_ofReal {g : ℂ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' (x : ℂ)) :
    HasDerivAt (fun y : ℝ ↦ (g (y : ℂ)).re) g'.re x := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg.comp_ofReal

private lemma ofReal_pole_free {μ : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) (n : ℕ) :
    1 + 2 * (μ : ℂ) + n ≠ 0 := by
  rw [show 1 + 2 * (μ : ℂ) + n = ((1 + 2 * μ + n : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr (hμ n)

/-- First derivative of `Real.whittakerM` on `(0, ∞)` when `1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_whittakerM (κ : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (whittakerM κ μ) ((1 / 2 - κ / x) * whittakerM κ μ x +
      ((1 / 2 + κ + μ) / x) * whittakerM (κ + 1) μ x) x := by
  refine (hasDerivAt_re_comp_ofReal (Complex.hasDerivAt_whittakerM (κ : ℂ)
    (ofReal_pole_free hμ) (Or.inl (by simpa using hx)))).congr_deriv ?_
  rw [← ofReal_whittakerM κ μ hx, show (κ : ℂ) + 1 = ((κ + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_whittakerM (κ + 1) μ hx, show (1 / 2 - (κ : ℂ) / x) * (whittakerM κ μ x : ℂ) +
      ((1 / 2 + (κ : ℂ) + μ) / x) * (whittakerM (κ + 1) μ x : ℂ) =
    (((1 / 2 - κ / x) * whittakerM κ μ x +
      ((1 / 2 + κ + μ) / x) * whittakerM (κ + 1) μ x : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Derivative formula for `Real.whittakerM` on `(0, ∞)` when `1 + 2 * μ + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_whittakerM (κ : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {x : ℝ} (hx : 0 < x) :
    deriv (whittakerM κ μ) x = (1 / 2 - κ / x) * whittakerM κ μ x +
      ((1 / 2 + κ + μ) / x) * whittakerM (κ + 1) μ x := (hasDerivAt_whittakerM κ hμ hx).deriv

/-- First derivative of `Real.whittakerW` for all `κ, μ : ℝ` on `(0, ∞)`. -/
theorem hasDerivAt_whittakerW (κ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (whittakerW κ μ)
      ((1 / 2 - κ / x) * whittakerW κ μ x - (1 / x) * whittakerW (κ + 1) μ x) x := by
  refine (hasDerivAt_re_comp_ofReal (Complex.hasDerivAt_whittakerW (κ : ℂ) (μ : ℂ)
    (by simpa using hx))).congr_deriv ?_
  rw [← ofReal_whittakerW κ μ hx, show (κ : ℂ) + 1 = ((κ + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_whittakerW (κ + 1) μ hx, show (1 / 2 - (κ : ℂ) / x) * (whittakerW κ μ x : ℂ) -
      (1 / (x : ℂ)) * (whittakerW (κ + 1) μ x : ℂ) =
    (((1 / 2 - κ / x) * whittakerW κ μ x - (1 / x) * whittakerW (κ + 1) μ x : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]

/-- Derivative formula for `Real.whittakerW` for all `κ, μ : ℝ` on `(0, ∞)`. -/
theorem deriv_whittakerW (κ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (whittakerW κ μ) x =
      (1 / 2 - κ / x) * whittakerW κ μ x - (1 / x) * whittakerW (κ + 1) μ x :=
  (hasDerivAt_whittakerW κ μ hx).deriv

private lemma real_whittaker_ode_of_complex (κ μ : ℝ) {x : ℝ} (hx : 0 < x) {F : ℂ → ℂ}
    (hF_re : ∀ y : ℝ, 0 < y → ((F (y : ℂ)).re : ℂ) = F (y : ℂ))
    (hF1 : ∀ y : ℝ, 0 < y → DifferentiableAt ℂ F (y : ℂ))
    (hF2 : DifferentiableAt ℂ (deriv F) (x : ℂ))
    (hode : deriv (deriv F) (x : ℂ) +
      (-1 / 4 + (κ : ℂ) / x + (1 / 4 - (μ : ℂ) ^ 2) / (x : ℂ) ^ 2) * F (x : ℂ) = 0) :
    deriv (deriv (fun y : ℝ ↦ (F (y : ℂ)).re)) x +
      (-1 / 4 + κ / x + (1 / 4 - μ ^ 2) / x ^ 2) * (F (x : ℂ)).re = 0 := by
  have hd1_ev : deriv (fun y : ℝ ↦ (F (y : ℂ)).re) =ᶠ[𝓝 x] fun y ↦ (deriv F (y : ℂ)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_re_comp_ofReal (hF1 y hy).hasDerivAt).deriv
  have hre := congrArg Complex.re hode
  rw [Complex.zero_re, Complex.add_re, ← hF_re x hx,
    show (-1 / 4 + (κ : ℂ) / x + (1 / 4 - (μ : ℂ) ^ 2) / (x : ℂ) ^ 2) * ((F (x : ℂ)).re : ℂ) =
      (((-1 / 4 + κ / x + (1 / 4 - μ ^ 2) / x ^ 2) * (F (x : ℂ)).re : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at hre
  rwa [hd1_ev.deriv_eq, (hasDerivAt_re_comp_ofReal hF2.hasDerivAt).deriv]

/-- **Whittaker's differential equation** for `Real.whittakerM` on `(0, ∞)` when
`1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem whittakerM_ode (κ : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (whittakerM κ μ)) x +
      (-1 / 4 + κ / x + (1 / 4 - μ ^ 2) / x ^ 2) * whittakerM κ μ x = 0 :=
  real_whittaker_ode_of_complex κ μ hx (fun _ hy ↦ ofReal_whittakerM κ μ hy)
    (fun _ hy ↦ (Complex.hasDerivAt_whittakerM _ (ofReal_pole_free hμ)
      (Or.inl (by simpa using hy))).differentiableAt)
    (Complex.differentiableAt_deriv_whittakerM _ (ofReal_pole_free hμ) (Or.inl (by simpa using hx)))
    (Complex.whittakerM_ode _ (ofReal_pole_free hμ) (Or.inl (by simpa using hx)))

/-- **Whittaker's differential equation** for `Real.whittakerW` for all `κ, μ : ℝ` on `(0, ∞)`. -/
theorem whittakerW_ode (κ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (whittakerW κ μ)) x +
      (-1 / 4 + κ / x + (1 / 4 - μ ^ 2) / x ^ 2) * whittakerW κ μ x = 0 :=
  real_whittaker_ode_of_complex κ μ hx (fun _ hy ↦ ofReal_whittakerW κ μ hy)
    (fun _ hy ↦ (Complex.hasDerivAt_whittakerW _ _ (by simpa using hy)).differentiableAt)
    (Complex.differentiableAt_deriv_whittakerW _ _ (by simpa using hx))
    (Complex.whittakerW_ode _ _ (by simpa using hx))

/-- Benchmark evaluation `Real.whittakerM 1 (1 / 2) x = x * Real.exp (-x / 2)` for all `x : ℝ`. -/
@[grind =]
theorem whittakerM_one_half (x : ℝ) : whittakerM 1 (1 / 2) x = x * Real.exp (-x / 2) := by
  rw [whittakerM_def, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, Complex.ofReal_one,
    Complex.whittakerM_one_half, show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Benchmark `Real.whittakerW (1 / 2) 0 x = x ^ (1 / 2) * Real.exp (-x / 2)` for `0 < x`. -/
theorem whittakerW_half_zero {x : ℝ} (hx : 0 < x) :
    whittakerW (1 / 2) 0 x = x ^ (1 / 2 : ℝ) * Real.exp (-x / 2) := by
  rw [whittakerW_def, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, Complex.ofReal_zero,
    Complex.whittakerW_half_zero (by simpa using hx),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx.le,
    show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Benchmark evaluation `Real.whittakerW 0 (1 / 2) x = Real.exp (-x / 2)` for `0 < x`. -/
theorem whittakerW_zero_half {x : ℝ} (hx : 0 < x) :
    whittakerW 0 (1 / 2) x = Real.exp (-x / 2) := by
  rw [whittakerW_def, Complex.ofReal_zero, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
    Complex.whittakerW_zero_half (by simpa using hx),
    show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.ofReal_re]

end Real

end

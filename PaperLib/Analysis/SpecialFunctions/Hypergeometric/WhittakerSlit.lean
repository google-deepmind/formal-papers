module

public import PaperLib.Analysis.SpecialFunctions.Whittaker

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Slit-Plane Analytic Continuation of Tricomi's `U` and Whittaker's `W`

Analytic continuation of Tricomi's confluent hypergeometric function and Whittaker's function of
the second kind from the open right half-plane `{z : ℂ | 0 < z.re}` to the slit complex plane
`Complex.slitPlane = {z : ℂ | 0 < z.re ∨ z.im ≠ 0}`:

1. **Three-sector rotated Laplace integral** (`Complex.kummerUSector`, `Complex.kummerUSlit`):
   for `0 < a.re`, the rotated contour integral `kummerUSector θ a b z` converges holomorphically
   on `{z : ℂ | 0 < (z * exp (-I * θ)).re}` for every `θ ∈ (-2π / 3, 2π / 3)`. Differentiating
   with respect to `θ` yields a boundary term vanishing by the improper fundamental theorem of
   calculus, gluing `θ = 0` to `θ = ±π / 2` on the open quadrants `{0 < z.re} ∩ {0 < ±z.im}`
   and giving a holomorphic continuation `kummerUSlit a b` on `Complex.slitPlane`.
2. **Entire-parameter step extension** (`Complex.tricomiUSlit`): iterating the Tricomi
   contiguous recurrence `Nat.ceil (max 0 (1 - a.re))` times extends `kummerUSlit` to all
   complex parameters `a, b : ℂ`, agreeing with `Complex.tricomiU` on `{0 < z.re}` and lifting
   the recurrence, derivative, contiguous relation, Kummer ODE, and closed forms to `slitPlane`
   by the identity theorem on the preconnected domain `Complex.slitPlane`.
3. **Slit-plane Whittaker function `W_{κ, μ}` and ray ODE basis** (`Complex.whittakerWSlit`):
   holomorphic continuation on `Complex.slitPlane` agreeing with `Complex.whittakerW` on
   `{0 < z.re}`, derivative formula, Whittaker's ODE, constant Wronskian
   `-Γ(1 + 2μ) / Γ(μ - κ + 1 / 2)` with `Complex.whittakerM`, linear independence, and full `C^2`
   basis spanning / uniqueness along every ray `s ↦ c * s` (`c ∈ slitPlane`, `0 < s`) via Abel
   variation of parameters.
4. **Closed-form benchmarks and continuation witness**: exact evaluation
   `whittakerWSlit 0 (1 / 2) z = exp (-z / 2)` on `slitPlane`, value `exp (-I / 2)` at `z = I`,
   and contrast `whittakerW 0 (1 / 2) I = 0`.

## Main declarations

* `Complex.kummerUSector`, `Complex.kummerUSector_def`, `Complex.kummerUSector_zero`,
  `Complex.analyticOnNhd_kummerUSector`, `Complex.kummerUSlit`, `Complex.kummerUSlit_def`,
  `Complex.kummerUSlit_eq_kummerU`, `Complex.analyticOnNhd_kummerUSlit`.
* `Complex.tricomiUSlit`, `Complex.tricomiUSlit_def`, `Complex.tricomiUSlit_eq_tricomiU`,
  `Complex.analyticOnNhd_tricomiUSlit`, `Complex.tricomiUSlit_eq_kummerUSlit`,
  `Complex.tricomiUSlit_recurrence`, `Complex.hasDerivAt_tricomiUSlit`,
  `Complex.deriv_tricomiUSlit`, `Complex.tricomiUSlit_add_one_middle_sub`,
  `Complex.tricomiUSlit_ode`, `Complex.tricomiUSlit_add_one_middle`,
  `Complex.tricomiUSlit_zero_left`, `Complex.tricomiUSlit_neg_one_left`.
* `Complex.whittakerWSlit`, `Complex.whittakerWSlit_def`, `Complex.whittakerWSlit_eq_whittakerW`,
  `Complex.analyticOnNhd_whittakerM`, `Complex.analyticOnNhd_whittakerWSlit`,
  `Complex.hasDerivAt_whittakerWSlit`, `Complex.deriv_whittakerWSlit`,
  `Complex.whittakerWSlit_ode`, `Complex.wronskian_whittakerM_whittakerWSlit`.
* `Complex.hasDerivAt_whittakerM_mul`, `Complex.hasDerivAt_whittakerWSlit_mul`,
  `Complex.whittakerM_mul_ode`, `Complex.whittakerWSlit_mul_ode`,
  `Complex.wronskian_whittakerM_whittakerWSlit_mul`,
  `Complex.eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit`,
  `Complex.linearIndependent_whittakerM_whittakerWSlit_ray`,
  `Complex.linearIndependent_whittakerM_whittakerWSlit`,
  `Complex.whittakerODE_ray_iff_eq_linearComb`, `Complex.whittakerODE_ray_iff_existsUnique`,
  `Complex.whittakerODE_ray_Ioi_iff_existsUnique`.
* `Complex.whittakerWSlit_add_half`, `Complex.whittakerWSlit_half_zero`,
  `Complex.whittakerWSlit_zero_half`, `Complex.whittakerWSlit_zero_half_at_I`,
  `Complex.whittakerWSlit_zero_half_at_neg_I`, `Complex.whittakerW_zero_half_at_I_eq_zero`.

## References

* Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
  Time-Dependent Massive Thirring Model*, arXiv:2610.29998 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Part 1: Three-sector rotated Laplace integral -/

/-- Rotated Laplace integral representation of Tricomi's `U(a, b, z)` at contour angle `θ : ℝ`:
`(Γ a)⁻¹ * exp (-I * θ * a) * ∫ s in Ioi 0, exp (-(z * exp (-I * θ)) * s) * s ^ (a - 1) *`
`(1 + s * exp (-I * θ)) ^ (b - a - 1)`. -/
def kummerUSector (θ : ℝ) (a b z : ℂ) : ℂ :=
  (Gamma a)⁻¹ * exp (-I * (θ : ℂ) * a) *
    ∫ s in Ioi (0 : ℝ),
      exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ)) * (s : ℂ) ^ (a - 1) *
        (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1)

/-- Defining rotated Laplace integral formula for `Complex.kummerUSector`. -/
theorem kummerUSector_def (θ : ℝ) (a b z : ℂ) :
    kummerUSector θ a b z =
      (Gamma a)⁻¹ * exp (-I * (θ : ℂ) * a) *
        ∫ s in Ioi (0 : ℝ),
          exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ)) * (s : ℂ) ^ (a - 1) *
            (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1) :=
  (rfl)

/-- At angle `θ = 0`, `Complex.kummerUSector 0 a b z` agrees unconditionally with
`Complex.kummerU a b z`. -/
@[simp, grind =]
theorem kummerUSector_zero (a b z : ℂ) : kummerUSector 0 a b z = kummerU a b z := by
  simp [kummerUSector_def, kummerU_def]

/-- Three-sector holomorphic continuation of `Complex.kummerU` to `Complex.slitPlane` for
`0 < a.re`, stitching the sectors `θ = 0`, `θ = π / 2`, and `θ = -π / 2`. -/
def kummerUSlit (a b z : ℂ) : ℂ :=
  if 0 < z.re then kummerU a b z
  else if 0 < z.im then kummerUSector (Real.pi / 2) a b z
  else kummerUSector (-(Real.pi / 2)) a b z

/-- Defining piecewise three-sector formula for `Complex.kummerUSlit`. -/
theorem kummerUSlit_def (a b z : ℂ) :
    kummerUSlit a b z =
      if 0 < z.re then kummerU a b z
      else if 0 < z.im then kummerUSector (Real.pi / 2) a b z
      else kummerUSector (-(Real.pi / 2)) a b z :=
  (rfl)

/-- On `{z : ℂ | 0 < z.re}`, `Complex.kummerUSlit a b z = Complex.kummerU a b z`. -/
theorem kummerUSlit_eq_kummerU (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUSlit a b z = kummerU a b z := by
  rw [kummerUSlit_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

private lemma exp_neg_I_mul_ofReal (θ : ℝ) :
    exp (-I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma re_mul_exp_neg_I_mul_ofReal (z : ℂ) (θ : ℝ) :
    (z * exp (-I * (θ : ℂ))).re = z.re * Real.cos θ + z.im * Real.sin θ := by
  rw [exp_neg_I_mul_ofReal]
  simp only [mul_re, sub_re, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) : ‖exp (-I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma re_one_add_ofReal_mul_exp (θ s : ℝ) :
    (1 + (s : ℂ) * exp (-I * (θ : ℂ))).re = 1 + s * Real.cos θ := by
  rw [exp_neg_I_mul_ofReal]
  simp only [add_re, one_re, mul_re, sub_re, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma im_one_add_ofReal_mul_exp (θ s : ℝ) :
    (1 + (s : ℂ) * exp (-I * (θ : ℂ))).im = -(s * Real.sin θ) := by
  rw [exp_neg_I_mul_ofReal]
  simp only [add_im, one_im, mul_im, sub_re, sub_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma neg_half_lt_cos_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) : -(1 / 2 : ℝ) < Real.cos θ := by
  have habs : |θ| < 2 * Real.pi / 3 := abs_lt.mpr hθ
  have hcos := Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rwa [Real.cos_abs, hval] at hcos

private lemma one_add_ofReal_mul_exp_mem_slitPlane {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) {s : ℝ} (hs : 0 ≤ s) :
    1 + (s : ℂ) * exp (-I * (θ : ℂ)) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  rw [re_one_add_ofReal_mul_exp] at hre
  rw [im_one_add_ofReal_mul_exp] at him
  rcases hs.eq_or_lt with rfl | hs_pos
  · linarith
  · have hsin : Real.sin θ = 0 := by nlinarith
    have hθ0 : θ = 0 := by
      rcases lt_trichotomy θ 0 with hlt | rfl | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt)
          (by linarith [hθ.1, Real.pi_pos])
        rw [Real.sin_neg] at hpos; linarith
      · rfl
      · have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hθ.2, Real.pi_pos])
        linarith
    rw [hθ0, Real.cos_zero, mul_one] at hre
    linarith

private lemma norm_one_add_ofReal_mul_exp_cpow_le {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) {s : ℝ} (hs : 0 ≤ s) (c : ℂ) :
    ‖(1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ c‖ ≤
      2 ^ |c.re| * Real.exp (Real.pi * |c.im|) * (1 + s) ^ |c.re| := by
  let w : ℂ := 1 + (s : ℂ) * exp (-I * (θ : ℂ))
  have hre_w : w.re = 1 + s * Real.cos θ := re_one_add_ofReal_mul_exp θ s
  have him_w : w.im = -(s * Real.sin θ) := im_one_add_ofReal_mul_exp θ s
  have hcos := neg_half_lt_cos_of_mem_Ioo hθ
  have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have htri : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hns : w.re * w.re + w.im * w.im = 1 + 2 * s * Real.cos θ + s ^ 2 := by
      rw [hre_w, him_w]
      calc (1 + s * Real.cos θ) * (1 + s * Real.cos θ) + -(s * Real.sin θ) * -(s * Real.sin θ)
          = 1 + 2 * s * Real.cos θ + s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 + 2 * s * Real.cos θ + s ^ 2 := by rw [htri, mul_one]
    have h2s : -s ≤ 2 * s * Real.cos θ := by nlinarith
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hw_ge : 1 / 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hw_le : ‖w‖ ≤ 1 + s := by
    calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * exp (-I * (θ : ℂ))‖ := norm_add_le _ _
      _ = 1 + s := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
          norm_exp_neg_I_mul_ofReal, mul_one]
  have hrpow : ‖w‖ ^ c.re ≤ 2 ^ |c.re| * (1 + s) ^ |c.re| := by
    rcases le_or_gt 0 c.re with hcre | hcre
    · have h1 : ‖w‖ ^ c.re ≤ (1 + s) ^ |c.re| := by
        rw [abs_of_nonneg hcre]
        exact Real.rpow_le_rpow hw_pos.le hw_le hcre
      have h2 : (1 : ℝ) ≤ 2 ^ |c.re| := Real.one_le_rpow (by norm_num) (abs_nonneg c.re)
      have h3 : 0 ≤ (1 + s) ^ |c.re| := Real.rpow_nonneg (by linarith) _
      nlinarith
    · have h1 : ‖w‖ ^ c.re ≤ (1 / 2 : ℝ) ^ c.re :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hw_ge hcre.le
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        ← abs_of_neg hcre] at h1
      have h2 : 1 ≤ (1 + s) ^ |c.re| := Real.one_le_rpow (by linarith) (abs_nonneg c.re)
      have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ |c.re| := Real.rpow_nonneg zero_le_two _
      nlinarith
  have hexp : (Real.exp (w.arg * c.im))⁻¹ ≤ Real.exp (Real.pi * |c.im|) := by
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w) (abs_nonneg c.im)
  rw [Complex.norm_cpow_of_ne_zero hw_ne, div_eq_mul_inv]
  calc ‖w‖ ^ c.re * (Real.exp (w.arg * c.im))⁻¹
      ≤ (2 ^ |c.re| * (1 + s) ^ |c.re|) * Real.exp (Real.pi * |c.im|) :=
        mul_le_mul hrpow hexp (by positivity) (by positivity)
    _ = 2 ^ |c.re| * Real.exp (Real.pi * |c.im|) * (1 + s) ^ |c.re| := by ring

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

private lemma norm_rotated_kernel_le {w p q : ℂ} {θ r C : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) (hw : r ≤ w.re)
    (hC : ∀ s : ℝ, 0 < s → (1 + s) ^ |q.re| ≤ C * Real.exp (r / 2 * s)) {s : ℝ} (hs : 0 < s) :
    ‖exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ q‖ ≤
      (2 ^ |q.re| * Real.exp (Real.pi * |q.im|) * C) *
        (s ^ (p.re - 1) * Real.exp (-(r / 2 * s))) := by
  have hexp : ‖exp (-w * (s : ℂ))‖ ≤ Real.exp (-(r * s)) := by
    rw [Complex.norm_exp]; simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcpow := norm_one_add_ofReal_mul_exp_cpow_le hθ hs.le q
  have hC_s := hC s hs
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, sub_re, one_re]
  calc ‖exp (-w * (s : ℂ))‖ * s ^ (p.re - 1) * ‖(1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ q‖
      ≤ Real.exp (-(r * s)) * s ^ (p.re - 1) *
          (2 ^ |q.re| * Real.exp (Real.pi * |q.im|) * (C * Real.exp (r / 2 * s))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hs.le _)) ?_
          (norm_nonneg _) (by positivity)
        calc ‖(1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ q‖
            ≤ (2 : ℝ) ^ |q.re| * Real.exp (Real.pi * |q.im|) * (1 + s) ^ |q.re| := hcpow
          _ ≤ (2 : ℝ) ^ |q.re| * Real.exp (Real.pi * |q.im|) * (C * Real.exp (r / 2 * s)) :=
            mul_le_mul_of_nonneg_left hC_s (by positivity)
    _ = (2 ^ |q.re| * Real.exp (Real.pi * |q.im|) * C) *
          (s ^ (p.re - 1) * (Real.exp (-(r * s)) * Real.exp (r / 2 * s))) := by ring
    _ = (2 ^ |q.re| * Real.exp (Real.pi * |q.im|) * C) *
          (s ^ (p.re - 1) * Real.exp (-(r / 2 * s))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma continuousOn_rotated_kernel (w p q : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) :
    ContinuousOn
      (fun s : ℝ ↦
        exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ q)
      (Ioi 0) :=
  (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
    (continuous_ofReal.continuousOn.cpow_const fun _ (hs : 0 < _) ↦
      Or.inl (by simpa using hs))).mul
    ((continuousOn_const.add (continuous_ofReal.continuousOn.mul continuousOn_const)).cpow_const
      fun s (hs : 0 < s) ↦ one_add_ofReal_mul_exp_mem_slitPlane hθ hs.le)

private lemma integrableOn_rotated_kernel {w p : ℂ} (q : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) (hp : 0 < p.re) (hw : 0 < w.re) :
    IntegrableOn
      (fun s : ℝ ↦
        exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ q)
      (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := one_add_rpow_le_exp_mul (half_pos hw) |q.re|
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp (half_pos hw)).const_mul
    (2 ^ |q.re| * Real.exp (Real.pi * |q.im|) * C)).mono'
    ((continuousOn_rotated_kernel w p q hθ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_rotated_kernel_le hθ le_rfl hC hs

/-- For `0 < a.re` and `θ ∈ (-2π / 3, 2π / 3)`, `Complex.kummerUSector θ a b` is holomorphic
on the rotated half-plane `{z : ℂ | 0 < (z * exp (-I * θ)).re}`. -/
theorem analyticOnNhd_kummerUSector {a : ℂ} (ha : 0 < a.re) (b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) :
    AnalyticOnNhd ℂ (kummerUSector θ a b) {z : ℂ | 0 < (z * exp (-I * (θ : ℂ))).re} := by
  let U : Set ℂ := {z : ℂ | 0 < (z * exp (-I * (θ : ℂ))).re}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  refine (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr fun z₀ hz₀ ↦ ?_
  let r : ℝ := (z₀ * exp (-I * (θ : ℂ))).re / 2
  have hr : 0 < r := half_pos hz₀
  have hre_ge : ∀ w ∈ Metric.ball z₀ r, r ≤ (w * exp (-I * (θ : ℂ))).re := fun w hw ↦ by
    have hdist : ‖w * exp (-I * (θ : ℂ)) - z₀ * exp (-I * (θ : ℂ))‖ < r := by
      rw [← sub_mul, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 : -‖w * exp (-I * (θ : ℂ)) - z₀ * exp (-I * (θ : ℂ))‖ ≤
        (w * exp (-I * (θ : ℂ))).re - (z₀ * exp (-I * (θ : ℂ))).re := by
      have hre := (abs_le.mp (abs_re_le_norm
        (w * exp (-I * (θ : ℂ)) - z₀ * exp (-I * (θ : ℂ))))).1
      rwa [sub_re] at hre
    dsimp [r] at hdist ⊢; linarith
  obtain ⟨C, _, hC⟩ := one_add_rpow_le_exp_mul (half_pos hr) |(b - a - 1).re|
  let E : ℂ := exp (-I * (θ : ℂ))
  let F : ℂ → ℝ → ℂ := fun w s ↦
    exp (-(w * E) * (s : ℂ)) * (s : ℂ) ^ (a - 1) * (1 + (s : ℂ) * E) ^ (b - a - 1)
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    -E * (exp (-(w * E) * (s : ℂ)) * (s : ℂ) ^ a * (1 + (s : ℂ) * E) ^ (b - a - 1))
  let M : ℝ := 2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|) * C
  let bound : ℝ → ℝ := fun s ↦ M * (s ^ a.re * Real.exp (-(r / 2 * s)))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hbase : IntegrableOn (fun s : ℝ ↦ s ^ a.re * Real.exp (-(r / 2 * s))) (Ioi 0) := by
      simpa only [add_sub_cancel_right] using
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith) (half_pos hr)
    exact hbase.const_mul M
  have hF_meas : ∀ w, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := fun w ↦
    (continuousOn_rotated_kernel (w * E) a (b - a - 1) hθ).aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F z₀) (Ioi 0) :=
    integrableOn_rotated_kernel (b - a - 1) hθ ha hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
    ((continuousOn_rotated_kernel (z₀ * E) (a + 1) (b - a - 1) hθ).const_mul (-E)).congr
      (fun s _ ↦ by dsimp [F', E]; rw [add_sub_cancel_right]) |>.aestronglyMeasurable
      measurableSet_Ioi
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (Metric.ball_mem_nhds z₀ hr)
    (Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_
  · have hmul := hder.2.const_mul ((Gamma a)⁻¹ * exp (-I * (θ : ℂ) * a))
    have hfun : (fun w ↦ (Gamma a)⁻¹ * exp (-I * (θ : ℂ) * a) * ∫ s in Ioi (0 : ℝ), F w s) =
        kummerUSector θ a b := funext fun w ↦ (kummerUSector_def θ a b w).symm
    rw [hfun] at hmul
    exact hmul.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) w hw
    have hnorm := norm_rotated_kernel_le (w := w * E) (p := a + 1) (q := b - a - 1)
      hθ (hre_ge w hw) hC hs
    simp only [F', norm_mul, norm_neg, E, norm_exp_neg_I_mul_ofReal, one_mul,
      add_sub_cancel_right, add_re, one_re] at hnorm ⊢
    exact hnorm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) w _
    have harg : HasDerivAt (fun u : ℂ ↦ -(u * E) * (s : ℂ)) (-E * (s : ℂ)) w := by
      simpa using (((hasDerivAt_id w).mul_const E).neg).mul_const (s : ℂ)
    have hs_pow : (s : ℂ) * (s : ℂ) ^ (a - 1) = (s : ℂ) ^ a := by
      nth_rw 1 [← cpow_one (s : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]; congr 1; ring
    refine (((harg.cexp.mul_const ((s : ℂ) ^ (a - 1))).mul_const
      ((1 + (s : ℂ) * E) ^ (b - a - 1)))).congr_deriv ?_
    dsimp only [F']
    linear_combination -E * exp (-(w * E) * (s : ℂ)) * (1 + (s : ℂ) * E) ^ (b - a - 1) * hs_pow

private lemma hasDerivAt_kummerUSector_theta {a : ℂ} (ha : 0 < a.re) (b z : ℂ) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3))
    (hzθ₀ : 0 < (z * exp (-I * (θ₀ : ℂ))).re) :
    HasDerivAt (fun θ : ℝ ↦ kummerUSector θ a b z) 0 θ₀ := by
  let r : ℝ := (z * exp (-I * (θ₀ : ℂ))).re / 2
  have hr : 0 < r := half_pos hzθ₀
  let S : Set ℝ :=
    {θ : ℝ | r < (z * exp (-I * (θ : ℂ))).re} ∩ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3)
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.mul (continuous_exp.comp
        (continuous_const.mul continuous_ofReal))))).inter isOpen_Ioo
  have hθ₀_S : θ₀ ∈ S := ⟨half_lt_self hzθ₀, hθ₀⟩
  let G : ℝ → ℝ → ℂ := fun θ s ↦
    exp (-I * (θ : ℂ) * a) * exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ)) *
      (s : ℂ) ^ (a - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1)
  let G' : ℝ → ℝ → ℂ := fun θ s ↦
    exp (-I * (θ : ℂ) * a) * exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ)) *
      ((-I * a) * (s : ℂ) ^ (a - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1) +
        (I * z * exp (-I * (θ : ℂ))) * (s : ℂ) ^ a *
          (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1) +
        (-I * (b - a - 1) * exp (-I * (θ : ℂ))) * (s : ℂ) ^ a *
          (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 2))
  obtain ⟨C₁, _, hC₁⟩ := one_add_rpow_le_exp_mul (half_pos hr) |(b - a - 1).re|
  obtain ⟨C₂, _, hC₂⟩ := one_add_rpow_le_exp_mul (half_pos hr) |(b - a - 2).re|
  let M₀ : ℝ := Real.exp (Real.pi * |a.im|)
  let M₁ : ℝ := M₀ * ‖a‖ * (2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|) * C₁)
  let M₂ : ℝ := M₀ * ‖z‖ * (2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|) * C₁) +
    M₀ * ‖b - a - 1‖ * (2 ^ |(b - a - 2).re| * Real.exp (Real.pi * |(b - a - 2).im|) * C₂)
  let bound : ℝ → ℝ := fun s ↦
    M₁ * (s ^ (a.re - 1) * Real.exp (-(r / 2 * s))) +
      M₂ * (s ^ a.re * Real.exp (-(r / 2 * s)))
  have hbound_add : IntegrableOn (fun s : ℝ ↦ s ^ a.re * Real.exp (-(r / 2 * s))) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith) (half_pos hr)
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hr)).const_mul M₁).add
      (hbound_add.const_mul M₂)
  have hexp_a_le : ∀ θ ∈ Ioo (-(2 * Real.pi / 3)) (2 * Real.pi / 3),
      ‖exp (-I * (θ : ℂ) * a)‖ ≤ M₀ := fun θ hθ ↦ by
    have hre : (-I * (θ : ℂ) * a).re = θ * a.im := by
      simp only [neg_mul, neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, one_mul,
        sub_zero, zero_sub, mul_im, zero_add, neg_neg]
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_lt.mpr hθ, Real.pi_pos]) (abs_nonneg a.im)
  have hG'_bd : ∀ θ ∈ S, ∀ s : ℝ, 0 < s → ‖G' θ s‖ ≤ bound s := fun θ hθ s hs ↦ by
    let E := exp (-I * (θ : ℂ))
    have hbd1 := norm_rotated_kernel_le (w := z * E) (p := a) (q := b - a - 1) hθ.2 hθ.1.le hC₁ hs
    have hbd2 := norm_rotated_kernel_le (w := z * E) (p := a + 1) (q := b - a - 1)
      hθ.2 hθ.1.le hC₁ hs
    have hbd3 := norm_rotated_kernel_le (w := z * E) (p := a + 1) (q := b - a - 2)
      hθ.2 hθ.1.le hC₂ hs
    simp only [add_re, one_re, add_sub_cancel_right] at hbd2 hbd3
    have hE_eq : exp (-I * (θ : ℂ)) = E := rfl
    rw [hE_eq] at hbd1 hbd2 hbd3
    have hsplit : exp (-(z * E) * (s : ℂ)) *
        ((-I * a) * (s : ℂ) ^ (a - 1) * (1 + (s : ℂ) * E) ^ (b - a - 1) +
          (I * z * E) * (s : ℂ) ^ a * (1 + (s : ℂ) * E) ^ (b - a - 1) +
          (-I * (b - a - 1) * E) * (s : ℂ) ^ a * (1 + (s : ℂ) * E) ^ (b - a - 2)) =
        (-I * a) * (exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ (a - 1) *
            (1 + (s : ℂ) * E) ^ (b - a - 1)) +
          (I * z * E) * (exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ a *
            (1 + (s : ℂ) * E) ^ (b - a - 1)) +
          (-I * (b - a - 1) * E) * (exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ a *
            (1 + (s : ℂ) * E) ^ (b - a - 2)) := by ring
    have hnorm_sum : ‖G' θ s‖ ≤ ‖exp (-I * (θ : ℂ) * a)‖ *
        (‖a‖ * ‖exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ (a - 1) * (1 + (s : ℂ) * E) ^ (b - a - 1)‖ +
          ‖z‖ * ‖exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ a * (1 + (s : ℂ) * E) ^ (b - a - 1)‖ +
          ‖b - a - 1‖ *
            ‖exp (-(z * E) * (s : ℂ)) * (s : ℂ) ^ a * (1 + (s : ℂ) * E) ^ (b - a - 2)‖) := by
      have hn1 : ‖-I * a‖ = ‖a‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
      have hn2 : ‖I * z * E‖ = ‖z‖ := by
        rw [norm_mul, norm_mul, norm_I, one_mul, ← hE_eq, norm_exp_neg_I_mul_ofReal, mul_one]
      have hn3 : ‖-I * (b - a - 1) * E‖ = ‖b - a - 1‖ := by
        rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, ← hE_eq, norm_exp_neg_I_mul_ofReal,
          mul_one]
      dsimp only [G']
      rw [mul_assoc, norm_mul, hE_eq, hsplit]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le (_ : ℂ) (_ : ℂ)) le_rfl).trans ?_
      rw [norm_mul (-I * a), norm_mul (I * z * E), norm_mul (-I * (b - a - 1) * E),
        hn1, hn2, hn3]
    have hinner := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hbd1 (norm_nonneg a))
        (mul_le_mul_of_nonneg_left hbd2 (norm_nonneg z)))
      (mul_le_mul_of_nonneg_left hbd3 (norm_nonneg (b - a - 1)))
    calc ‖G' θ s‖ ≤ M₀ * _ := hnorm_sum.trans
          (mul_le_mul (hexp_a_le θ hθ.2) hinner (by positivity) (by positivity))
      _ = bound s := by dsimp [bound, M₁, M₂]; ring
  have hG_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (G θ) (volume.restrict (Ioi 0)) := by
    filter_upwards [hS_open.mem_nhds hθ₀_S] with θ hθ
    exact ((continuousOn_rotated_kernel (z * exp (-I * (θ : ℂ))) a (b - a - 1)
      hθ.2).const_mul (exp (-I * (θ : ℂ) * a))).congr (fun s _ ↦ by dsimp [G]; ring)
      |>.aestronglyMeasurable measurableSet_Ioi
  have hG_int : IntegrableOn (G θ₀) (Ioi 0) :=
    ((integrableOn_rotated_kernel (b - a - 1) hθ₀ ha hzθ₀).const_mul
      (exp (-I * (θ₀ : ℂ) * a))).congr (Eventually.of_forall fun s ↦ by dsimp [G]; ring)
  have hG'_meas : AEStronglyMeasurable (G' θ₀) (volume.restrict (Ioi 0)) := by
    have h1 := ((continuousOn_rotated_kernel (z * exp (-I * (θ₀ : ℂ))) a (b - a - 1)
      hθ₀).const_mul (exp (-I * (θ₀ : ℂ) * a) * (-I * a))).aestronglyMeasurable (μ := volume)
      measurableSet_Ioi
    have h2 := ((continuousOn_rotated_kernel (z * exp (-I * (θ₀ : ℂ))) (a + 1) (b - a - 1)
      hθ₀).const_mul (exp (-I * (θ₀ : ℂ) * a) *
        (I * z * exp (-I * (θ₀ : ℂ))))).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have h3 := ((continuousOn_rotated_kernel (z * exp (-I * (θ₀ : ℂ))) (a + 1) (b - a - 2)
      hθ₀).const_mul (exp (-I * (θ₀ : ℂ) * a) *
        (-I * (b - a - 1) * exp (-I * (θ₀ : ℂ))))).aestronglyMeasurable (μ := volume)
      measurableSet_Ioi
    refine ((h1.add h2).add h3).congr (Eventually.of_forall fun s ↦ ?_)
    dsimp [G']; simp only [add_sub_cancel_right]; ring
  have hs_pow : ∀ s : ℝ, 0 < s → (s : ℂ) * (s : ℂ) ^ (a - 1) = (s : ℂ) ^ a := fun s hs ↦ by
    nth_rw 1 [← cpow_one (s : ℂ)]
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]; congr 1; ring
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := G) (F' := G') (bound := bound) (hS_open.mem_nhds hθ₀_S)
    hG_meas hG_int hG'_meas ?_ hbound_int ?_
  · have hzero : ∫ s in Ioi (0 : ℝ), G' θ₀ s = 0 := by
      let E₀ : ℂ := exp (-I * (θ₀ : ℂ))
      let h : ℝ → ℂ := fun s ↦
        if s ≤ 0 then 0 else
          -I * exp (-I * (θ₀ : ℂ) * a) * exp (-(z * E₀) * (s : ℂ)) * (s : ℂ) ^ a *
            (1 + (s : ℂ) * E₀) ^ (b - a - 1)
      have hcont : ContinuousWithinAt h (Ici 0) 0 := by
        rw [ContinuousWithinAt, show h 0 = 0 by simp [h], Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        let M_loc : ℝ := M₀ * (2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|))
        have hlim : Tendsto (fun s : ℝ ↦ M_loc * (s ^ a.re * (1 + s) ^ |(b - a - 1).re|))
            (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ ↦ s ^ a.re) (𝓝[>] 0) (𝓝 0) := by
            simpa [Real.zero_rpow ha.ne'] using
              (Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.mono_left
                nhdsWithin_le_nhds
          have h2 : Tendsto (fun s : ℝ ↦ (1 + s) ^ |(b - a - 1).re|) (𝓝[>] 0) (𝓝 1) := by
            simpa using (((continuous_const.add continuous_id).continuousAt.rpow
              continuousAt_const (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).tendsto.mono_left
                nhdsWithin_le_nhds)
          simpa using ((h1.mul h2).const_mul M_loc)
        obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
        refine ⟨δ, hδ, fun s (hs : 0 ≤ s) hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simpa [h] using hε
        · have hexp_le : ‖exp (-(z * E₀) * (s : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp]
            simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
            rw [← mul_re]; exact Real.exp_le_one_iff.mpr (by nlinarith [hzθ₀])
          have hnorm : ‖h s‖ ≤ M_loc * (s ^ a.re * (1 + s) ^ |(b - a - 1).re|) := by
            simp only [h, not_le.mpr hs_pos, ↓reduceIte, norm_mul, norm_neg, norm_I, one_mul,
              Complex.norm_cpow_eq_rpow_re_of_pos hs_pos]
            have h0 := hexp_a_le θ₀ hθ₀
            have h1 := norm_one_add_ofReal_mul_exp_cpow_le hθ₀ hs_pos.le (b - a - 1)
            calc ‖exp (-I * (θ₀ : ℂ) * a)‖ * ‖exp (-(z * E₀) * (s : ℂ))‖ * s ^ a.re *
                  ‖(1 + (s : ℂ) * E₀) ^ (b - a - 1)‖
                ≤ M₀ * 1 * s ^ a.re * (2 ^ |(b - a - 1).re| *
                    Real.exp (Real.pi * |(b - a - 1).im|) * (1 + s) ^ |(b - a - 1).re|) := by
                  gcongr
              _ = M_loc * (s ^ a.re * (1 + s) ^ |(b - a - 1).re|) := by dsimp [M_loc]; ring
          have hlt := hδ_bd hs_pos hdist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          rw [dist_zero_right]; exact hnorm.trans_lt hlt
      have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt h (G' θ₀ s) s := fun s (hs : 0 < s) ↦ by
        have hev : h =ᶠ[𝓝 s] fun u : ℝ ↦
            -I * exp (-I * (θ₀ : ℂ) * a) * exp (-(z * E₀) * (u : ℂ)) * (u : ℂ) ^ a *
              (1 + (u : ℂ) * E₀) ^ (b - a - 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with u (hu : 0 < u)
          simp only [h, not_le.mpr hu, ↓reduceIte]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have hd_exp : HasDerivAt (fun u : ℝ ↦ exp (-(z * E₀) * (u : ℂ)))
            (-(z * E₀) * exp (-(z * E₀) * (s : ℂ))) s :=
          (((hasDerivAt_id (s : ℂ)).const_mul (-(z * E₀))).cexp).comp_ofReal.congr_deriv
            (by dsimp only [id_eq]; ring)
        have hd_sa : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ a) (a * (s : ℂ) ^ (a - 1)) s := by
          simpa [Function.comp_def] using
            ((hasDerivAt_id (s : ℂ)).cpow_const (c := a)
              (Or.inl (by simpa using hs))).comp_ofReal
        have hd_1s : HasDerivAt (fun u : ℝ ↦ (1 + (u : ℂ) * E₀) ^ (b - a - 1))
            ((b - a - 1) * (1 + (s : ℂ) * E₀) ^ (b - a - 2) * E₀) s := by
          have hlin : HasDerivAt (fun w : ℂ ↦ 1 + w * E₀) E₀ (s : ℂ) := by
            simpa using ((hasDerivAt_id (s : ℂ)).mul_const E₀).const_add 1
          refine ((hlin.cpow_const (c := b - a - 1)
            (one_add_ofReal_mul_exp_mem_slitPlane hθ₀ hs.le)).comp_ofReal).congr_deriv ?_
          rw [show b - a - 1 - 1 = b - a - 2 by ring]
        have hd_prod := (((hd_exp.const_mul (-I * exp (-I * (θ₀ : ℂ) * a))).mul hd_sa).mul hd_1s)
        refine hd_prod.congr_deriv ?_
        simp only [Pi.mul_apply]; dsimp only [G', E₀]; ring
      have hG'_int : IntegrableOn (G' θ₀) (Ioi 0) := by
        refine hbound_int.mono' hG'_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact hG'_bd θ₀ hθ₀_S s hs
      have htop : Tendsto h atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let K_top : ℝ := M₀ * (2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|) * C₁)
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re (r / 2)
            (half_pos hr)).const_mul K_top)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
        simp only [h, not_le.mpr hs, ↓reduceIte, norm_mul, norm_neg, norm_I, one_mul]
        have h0 := hexp_a_le θ₀ hθ₀
        have hk := norm_rotated_kernel_le (w := z * E₀) (p := a + 1) (q := b - a - 1)
          hθ₀ (by dsimp [r, E₀]; linarith) hC₁ hs
        simp only [add_sub_cancel_right, add_re, one_re] at hk
        calc ‖exp (-I * (θ₀ : ℂ) * a)‖ * ‖exp (-(z * E₀) * (s : ℂ))‖ * ‖(s : ℂ) ^ a‖ *
              ‖(1 + (s : ℂ) * E₀) ^ (b - a - 1)‖
            = ‖exp (-I * (θ₀ : ℂ) * a)‖ * ‖exp (-(z * E₀) * (s : ℂ)) * (s : ℂ) ^ a *
                (1 + (s : ℂ) * E₀) ^ (b - a - 1)‖ := by simp only [norm_mul]; ring
          _ ≤ M₀ * ((2 ^ |(b - a - 1).re| * Real.exp (Real.pi * |(b - a - 1).im|) * C₁) *
                (s ^ a.re * Real.exp (-(r / 2 * s)))) := mul_le_mul h0 hk (by positivity)
                  (by positivity)
          _ = K_top * (s ^ a.re * Real.exp (-(r / 2 * s))) := by dsimp [K_top]; ring
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hG'_int htop
      simpa [h] using hftc
    have hmul := (hder.2.const_mul (Gamma a)⁻¹).congr_deriv (by rw [hzero, mul_zero])
    have hfun : (fun θ : ℝ ↦ (Gamma a)⁻¹ * ∫ s in Ioi (0 : ℝ), G θ s) =
        fun θ : ℝ ↦ kummerUSector θ a b z := funext fun θ ↦ by
      rw [kummerUSector_def, mul_assoc ((Gamma a)⁻¹)]
      congr 1; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp only [G]; ring
    rwa [hfun] at hmul
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) θ hθ
    exact hG'_bd θ hθ s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) θ hθ
    have hE : HasDerivAt (fun φ : ℝ ↦ exp (-I * (φ : ℂ))) (-I * exp (-I * (θ : ℂ))) θ :=
      (((hasDerivAt_id (θ : ℂ)).const_mul (-I)).cexp).comp_ofReal.congr_deriv
        (by dsimp only [id_eq]; ring)
    have h1 : HasDerivAt (fun φ : ℝ ↦ exp (-I * (φ : ℂ) * a))
        ((-I * a) * exp (-I * (θ : ℂ) * a)) θ := by
      have harg : HasDerivAt (fun φ : ℝ ↦ -I * (φ : ℂ) * a) (-I * a) θ := by
        have h0 : HasDerivAt (fun w : ℂ ↦ (-I * a) * w) (-I * a) (θ : ℂ) := by
          simpa using (hasDerivAt_id (θ : ℂ)).const_mul (-I * a)
        exact h0.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by ring)
      exact harg.cexp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun φ : ℝ ↦ exp (-(z * exp (-I * (φ : ℂ))) * (s : ℂ)))
        ((I * z * (s : ℂ) * exp (-I * (θ : ℂ))) *
          exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ))) θ := by
      have harg := ((hE.const_mul z).neg.mul_const (s : ℂ)).cexp
      refine harg.congr_deriv ?_; simp only [Pi.neg_apply]; ring
    have h3 : HasDerivAt (fun φ : ℝ ↦ (1 + (s : ℂ) * exp (-I * (φ : ℂ))) ^ (b - a - 1))
        ((b - a - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 2) *
          (-I * (s : ℂ) * exp (-I * (θ : ℂ)))) θ := by
      have hmem : 1 + (s : ℂ) * exp (-I * (θ : ℂ)) ∈ slitPlane :=
        one_add_ofReal_mul_exp_mem_slitPlane hθ.2 hs.le
      have hcp : HasDerivAt (fun w : ℂ ↦ w ^ (b - a - 1))
          ((b - a - 1) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1 - 1))
          (1 + (s : ℂ) * exp (-I * (θ : ℂ))) := by
        simpa using (hasDerivAt_id _).cpow_const hmem
      have hbase := hcp.comp θ ((hE.const_mul (s : ℂ)).const_add 1)
      refine hbase.congr_deriv ?_; rw [show b - a - 1 - 1 = b - a - 2 by ring]; ring
    have hd_all := (((h1.mul h2).mul_const ((s : ℂ) ^ (a - 1))).mul h3)
    refine hd_all.congr_deriv ?_
    simp only [Pi.mul_apply]; dsimp only [G']
    linear_combination exp (-I * (θ : ℂ) * a) * exp (-(z * exp (-I * (θ : ℂ))) * (s : ℂ)) *
      (I * z * exp (-I * (θ : ℂ)) * (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 1) +
        (-I * (b - a - 1) * exp (-I * (θ : ℂ))) *
          (1 + (s : ℂ) * exp (-I * (θ : ℂ))) ^ (b - a - 2)) * hs_pow s hs

private lemma kummerUSector_pi_div_two_eq_zero {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ}
    (hzre : 0 < z.re) (hzim : 0 < z.im) :
    kummerUSector (Real.pi / 2) a b z = kummerUSector 0 a b z := by
  have hre_pos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < (z * exp (-I * (θ : ℂ))).re := by
    intro θ hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hsum : 1 ≤ Real.cos θ + Real.sin θ := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [re_mul_exp_neg_I_mul_ofReal]
    have hm : 0 < min z.re z.im := lt_min hzre hzim
    nlinarith [min_le_left z.re z.im, min_le_right z.re z.im]
  have hd : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun φ : ℝ ↦ kummerUSector φ a b z) 0 θ := fun θ hθ ↦
    hasDerivAt_kummerUSector_theta ha b z ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩ (hre_pos θ hθ)
  refine (convex_Icc (0 : ℝ) (Real.pi / 2)).is_const_of_fderivWithin_eq_zero
    (fun θ hθ ↦ (hd θ hθ).differentiableAt.differentiableWithinAt) (fun θ hθ ↦ ?_)
    ⟨by positivity, le_rfl⟩ ⟨le_rfl, by positivity⟩
  rw [fderivWithin_eq_fderiv ((uniqueDiffOn_Icc (by positivity : (0 : ℝ) < Real.pi / 2)) θ hθ)
    (hd θ hθ).differentiableAt, (hd θ hθ).hasFDerivAt.fderiv]
  ext; simp

private lemma kummerUSector_neg_pi_div_two_eq_zero {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ}
    (hzre : 0 < z.re) (hzim : z.im < 0) :
    kummerUSector (-(Real.pi / 2)) a b z = kummerUSector 0 a b z := by
  have hre_pos : ∀ θ ∈ Icc (-(Real.pi / 2)) 0, 0 < (z * exp (-I * (θ : ℂ))).re := by
    intro θ hθ
    have hcos_nn : 0 ≤ Real.cos (-θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
    have hsin_nn : 0 ≤ Real.sin (-θ) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
    have hcos_le : Real.cos (-θ) ≤ 1 := Real.cos_le_one (-θ)
    have hsin_le : Real.sin (-θ) ≤ 1 := Real.sin_le_one (-θ)
    have hsum : 1 ≤ Real.cos (-θ) + Real.sin (-θ) := by
      nlinarith [Real.cos_sq_add_sin_sq (-θ)]
    rw [re_mul_exp_neg_I_mul_ofReal, ← Real.cos_neg θ, ← neg_neg θ, Real.sin_neg (-θ), neg_neg]
    have hm : 0 < min z.re (-z.im) := lt_min hzre (neg_pos.mpr hzim)
    nlinarith [min_le_left z.re (-z.im), min_le_right z.re (-z.im)]
  have hd : ∀ θ ∈ Icc (-(Real.pi / 2)) 0,
      HasDerivAt (fun φ : ℝ ↦ kummerUSector φ a b z) 0 θ := fun θ hθ ↦
    hasDerivAt_kummerUSector_theta ha b z ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩ (hre_pos θ hθ)
  refine (convex_Icc (-(Real.pi / 2)) 0).is_const_of_fderivWithin_eq_zero
    (fun θ hθ ↦ (hd θ hθ).differentiableAt.differentiableWithinAt) (fun θ hθ ↦ ?_)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [fderivWithin_eq_fderiv ((uniqueDiffOn_Icc (by linarith [Real.pi_pos] :
    -(Real.pi / 2) < 0)) θ hθ) (hd θ hθ).differentiableAt, (hd θ hθ).hasFDerivAt.fderiv]
  ext; simp

/-- For `0 < a.re` and any `b : ℂ`, `Complex.kummerUSlit a b` is complex-analytic on all of
`Complex.slitPlane`. -/
theorem analyticOnNhd_kummerUSlit {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    AnalyticOnNhd ℂ (kummerUSlit a b) slitPlane := by
  intro z hz
  rcases mem_slitPlane_iff.mp hz with hzre | hzim
  · let U : Set ℂ := {w : ℂ | 0 < w.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have ha0 := analyticOnNhd_kummerUSector ha b (θ := 0)
      ⟨by linarith [Real.pi_pos], by positivity⟩ z (by simpa [U] using hzre)
    refine ha0.congr ?_
    filter_upwards [hU.mem_nhds hzre] with w hw
    rw [kummerUSector_zero, kummerUSlit_eq_kummerU a b hw]
  · rcases lt_or_gt_of_ne hzim with hneg | hpos
    · let U : Set ℂ := {w : ℂ | w.im < 0}
      have hU : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
      have hU_eq : U = {w : ℂ | 0 < (w * exp (-I * ((-(Real.pi / 2) : ℝ) : ℂ))).re} := by
        ext w
        change w.im < 0 ↔ 0 < (w * exp (-I * ((-(Real.pi / 2) : ℝ) : ℂ))).re
        rw [re_mul_exp_neg_I_mul_ofReal, Real.cos_neg, Real.cos_pi_div_two, mul_zero,
          Real.sin_neg, Real.sin_pi_div_two, zero_add, mul_neg, mul_one, neg_pos]
      have hz_sec : z ∈ {w : ℂ | 0 < (w * exp (-I * ((-(Real.pi / 2) : ℝ) : ℂ))).re} := by
        rw [← hU_eq]; exact hneg
      have ha_sec := analyticOnNhd_kummerUSector ha b (θ := -(Real.pi / 2))
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ z hz_sec
      refine ha_sec.congr ?_
      filter_upwards [hU.mem_nhds hneg] with w (hw : w.im < 0)
      by_cases hwre : 0 < w.re
      · rw [kummerUSlit_eq_kummerU a b hwre, ← kummerUSector_zero,
          kummerUSector_neg_pi_div_two_eq_zero ha b hwre hw]
      · rw [kummerUSlit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hwre,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw.le)]
    · let U : Set ℂ := {w : ℂ | 0 < w.im}
      have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
      have hU_eq : U = {w : ℂ | 0 < (w * exp (-I * ((Real.pi / 2 : ℝ) : ℂ))).re} := by
        ext w
        change 0 < w.im ↔ 0 < (w * exp (-I * ((Real.pi / 2 : ℝ) : ℂ))).re
        rw [re_mul_exp_neg_I_mul_ofReal, Real.cos_pi_div_two, mul_zero,
          Real.sin_pi_div_two, mul_one, zero_add]
      have hz_sec : z ∈ {w : ℂ | 0 < (w * exp (-I * ((Real.pi / 2 : ℝ) : ℂ))).re} := by
        rw [← hU_eq]; exact hpos
      have ha_sec := analyticOnNhd_kummerUSector ha b (θ := Real.pi / 2)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ z hz_sec
      refine ha_sec.congr ?_
      filter_upwards [hU.mem_nhds hpos] with w (hw : 0 < w.im)
      by_cases hwre : 0 < w.re
      · rw [kummerUSlit_eq_kummerU a b hwre, ← kummerUSector_zero,
          kummerUSector_pi_div_two_eq_zero ha b hwre hw]
      · rw [kummerUSlit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hwre,
          ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-! ### Part 2: Entire-parameter step extension `Complex.tricomiUSlit` on `slitPlane` -/

private def stepTricomiSlit (F : ℂ → ℂ → ℂ → ℂ) (a b z : ℂ) : ℂ :=
  z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z

/-- **Slit-plane entire-parameter Tricomi confluent hypergeometric function** `U(a, b, z)`,
defined for all `a, b, z : ℂ` by iterating the Tricomi recurrence step
`F(a, b, z) ↦ z * F(a + 1, b + 1, z) - (b - a - 1) * F(a + 1, b, z)`
`⌈max 0 (1 - a.re)⌉` times starting from `Complex.kummerUSlit`. -/
def tricomiUSlit (a b z : ℂ) : ℂ :=
  ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[
    Nat.ceil (max 0 (1 - a.re))] kummerUSlit) a b z

/-- Defining iterated-recurrence formula for `Complex.tricomiUSlit`. -/
theorem tricomiUSlit_def (a b z : ℂ) :
    tricomiUSlit a b z =
      ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[
        Nat.ceil (max 0 (1 - a.re))] kummerUSlit) a b z :=
  (rfl)

private lemma re_add_ceil_pos (a : ℂ) : 0 < a.re + Nat.ceil (max 0 (1 - a.re)) := by
  linarith [(le_max_right 0 (1 - a.re)).trans (Nat.le_ceil _)]

/-- On `{z : ℂ | 0 < z.re}`, `Complex.tricomiUSlit a b z = Complex.tricomiU a b z` for all
parameters `a, b : ℂ`. -/
theorem tricomiUSlit_eq_tricomiU (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    tricomiUSlit a b z = tricomiU a b z := by
  rw [tricomiUSlit_def, tricomiU_def]
  suffices ∀ m : ℕ, ∀ a b : ℂ,
      ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[m] kummerUSlit)
        a b z =
      ((fun F a b z ↦ z * F (a + 1) (b + 1) z - (b - a - 1) * F (a + 1) b z)^[m] kummerU)
        a b z from
    this (Nat.ceil (max 0 (1 - a.re))) a b
  intro m; induction m with
  | zero => intro a b; exact kummerUSlit_eq_kummerU a b hz
  | succ m ih =>
    intro a b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (a + 1) (b + 1), ih (a + 1) b]

/-- For all `a, b : ℂ`, `Complex.tricomiUSlit a b` is complex-analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_tricomiUSlit (a b : ℂ) : AnalyticOnNhd ℂ (tricomiUSlit a b) slitPlane := by
  suffices ∀ m : ℕ, ∀ a b : ℂ, 0 < a.re + m →
      AnalyticOnNhd ℂ (fun z ↦ (stepTricomiSlit^[m] kummerUSlit) a b z) slitPlane by
    have hfun : tricomiUSlit a b =
        fun z ↦ (stepTricomiSlit^[Nat.ceil (max 0 (1 - a.re))] kummerUSlit) a b z := by
      ext z; rfl
    rw [hfun]
    exact this (Nat.ceil (max 0 (1 - a.re))) a b (re_add_ceil_pos a)
  intro m; induction m with
  | zero =>
    intro a b ha
    simp only [Nat.cast_zero, add_zero] at ha
    exact analyticOnNhd_kummerUSlit ha b
  | succ m ih =>
    intro a b ham
    have ha1m : 0 < (a + 1).re + m := by
      simp only [add_re, one_re, Nat.cast_succ] at ham ⊢; linarith
    have hfun : (fun z ↦ (stepTricomiSlit^[m + 1] kummerUSlit) a b z) =
        fun z ↦ z * (stepTricomiSlit^[m] kummerUSlit) (a + 1) (b + 1) z -
          (b - a - 1) * (stepTricomiSlit^[m] kummerUSlit) (a + 1) b z := by
      ext z; rw [Function.iterate_succ_apply' stepTricomiSlit m kummerUSlit]; rfl
    rw [hfun]
    exact (analyticOnNhd_id.mul (ih (a + 1) (b + 1) ha1m)).sub
      (analyticOnNhd_const.mul (ih (a + 1) b ha1m))

private lemma eqOn_slitPlane_of_re_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (hpos : ∀ z : ℂ, 0 < z.re → f z = g z) : EqOn f g slitPlane := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
    Complex.one_mem_slitPlane ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
  exact hpos z hz

private lemma deriv_eqOn_of_re_pos {f g : ℂ → ℂ}
    (hpos : ∀ w : ℂ, 0 < w.re → f w = g w) {z : ℂ} (hz : 0 < z.re) :
    deriv f z = deriv g z := by
  have hev : f =ᶠ[𝓝 z] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact hpos w hw
  exact hev.deriv_eq

private lemma deriv_deriv_eqOn_of_re_pos {f g : ℂ → ℂ}
    (hpos : ∀ w : ℂ, 0 < w.re → f w = g w) {z : ℂ} (hz : 0 < z.re) :
    deriv (deriv f) z = deriv (deriv g) z := by
  have hev : deriv f =ᶠ[𝓝 z] deriv g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact deriv_eqOn_of_re_pos hpos hw
  exact hev.deriv_eq

/-- Compatibility with the rotated Laplace integral: for `0 < a.re` and `z ∈ slitPlane`,
`Complex.tricomiUSlit a b z = Complex.kummerUSlit a b z`. -/
theorem tricomiUSlit_eq_kummerUSlit {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) : tricomiUSlit a b z = kummerUSlit a b z :=
  eqOn_slitPlane_of_re_pos (analyticOnNhd_tricomiUSlit a b) (analyticOnNhd_kummerUSlit ha b)
    (fun w hw ↦ by
      rw [tricomiUSlit_eq_tricomiU a b hw, tricomiU_eq_kummerU ha b hw,
        kummerUSlit_eq_kummerU a b hw]) hz

/-- Three-term recurrence for `Complex.tricomiUSlit` on `Complex.slitPlane`:
`U(a, b, z) = z * U(a + 1, b + 1, z) - (b - a - 1) * U(a + 1, b, z)`. -/
theorem tricomiUSlit_recurrence (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiUSlit a b z =
      z * tricomiUSlit (a + 1) (b + 1) z - (b - a - 1) * tricomiUSlit (a + 1) b z := by
  refine eqOn_slitPlane_of_re_pos (analyticOnNhd_tricomiUSlit a b)
    ((analyticOnNhd_id.mul (analyticOnNhd_tricomiUSlit (a + 1) (b + 1))).sub
      (analyticOnNhd_const.mul (analyticOnNhd_tricomiUSlit (a + 1) b)))
    (fun w hw ↦ ?_) hz
  change tricomiUSlit a b w =
    w * tricomiUSlit (a + 1) (b + 1) w - (b - a - 1) * tricomiUSlit (a + 1) b w
  rw [tricomiUSlit_eq_tricomiU a b hw, tricomiUSlit_eq_tricomiU (a + 1) (b + 1) hw,
    tricomiUSlit_eq_tricomiU (a + 1) b hw]
  exact tricomiU_recurrence a b hw

/-- Derivative formula `deriv (Complex.tricomiUSlit a b) z = -a * tricomiUSlit (a + 1) (b + 1) z`
on `Complex.slitPlane`. -/
theorem deriv_tricomiUSlit (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (tricomiUSlit a b) z = -a * tricomiUSlit (a + 1) (b + 1) z :=
  eqOn_slitPlane_of_re_pos (fun w hw ↦ (analyticOnNhd_tricomiUSlit a b w hw).deriv)
    (analyticOnNhd_const.mul (analyticOnNhd_tricomiUSlit (a + 1) (b + 1)))
    (fun w hw ↦ by
      rw [deriv_eqOn_of_re_pos (fun u hu ↦ tricomiUSlit_eq_tricomiU a b hu) hw,
        deriv_tricomiU a b hw, tricomiUSlit_eq_tricomiU (a + 1) (b + 1) hw]) hz

/-- Complex derivative of `Complex.tricomiUSlit a b` in `HasDerivAt` form on `Complex.slitPlane`.
-/
theorem hasDerivAt_tricomiUSlit (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (tricomiUSlit a b) (-a * tricomiUSlit (a + 1) (b + 1) z) z := by
  rw [← deriv_tricomiUSlit a b hz]
  exact (analyticOnNhd_tricomiUSlit a b z hz).differentiableAt.hasDerivAt

/-- Middle-parameter contiguous relation for `Complex.tricomiUSlit` on `Complex.slitPlane`:
`U(a, b + 1, z) - U(a, b, z) = a * U(a + 1, b + 1, z)`. -/
theorem tricomiUSlit_add_one_middle_sub (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiUSlit a (b + 1) z - tricomiUSlit a b z = a * tricomiUSlit (a + 1) (b + 1) z := by
  refine eqOn_slitPlane_of_re_pos
    ((analyticOnNhd_tricomiUSlit a (b + 1)).sub (analyticOnNhd_tricomiUSlit a b))
    (analyticOnNhd_const.mul (analyticOnNhd_tricomiUSlit (a + 1) (b + 1)))
    (fun w hw ↦ ?_) hz
  change tricomiUSlit a (b + 1) w - tricomiUSlit a b w = a * tricomiUSlit (a + 1) (b + 1) w
  rw [tricomiUSlit_eq_tricomiU a (b + 1) hw, tricomiUSlit_eq_tricomiU a b hw,
    tricomiUSlit_eq_tricomiU (a + 1) (b + 1) hw]
  exact tricomiU_add_one_middle_sub a b hw

/-- **Kummer's confluent differential equation** for `Complex.tricomiUSlit` on
`Complex.slitPlane`: `z * U''(z) + (b - z) * U'(z) - a * U(z) = 0`. -/
theorem tricomiUSlit_ode (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * deriv (deriv (tricomiUSlit a b)) z + (b - z) * deriv (tricomiUSlit a b) z -
      a * tricomiUSlit a b z = 0 := by
  refine eqOn_slitPlane_of_re_pos
    (((analyticOnNhd_id.mul (fun w hw ↦ (analyticOnNhd_tricomiUSlit a b w hw).deriv.deriv)).add
      ((analyticOnNhd_const.sub analyticOnNhd_id).mul
        (fun w hw ↦ (analyticOnNhd_tricomiUSlit a b w hw).deriv))).sub
      (analyticOnNhd_const.mul (analyticOnNhd_tricomiUSlit a b)))
    analyticOnNhd_const (fun w hw ↦ ?_) hz
  change w * deriv (deriv (tricomiUSlit a b)) w + (b - w) * deriv (tricomiUSlit a b) w -
      a * tricomiUSlit a b w = 0
  rw [deriv_eqOn_of_re_pos (fun u hu ↦ tricomiUSlit_eq_tricomiU a b hu) hw,
    deriv_deriv_eqOn_of_re_pos (fun u hu ↦ tricomiUSlit_eq_tricomiU a b hu) hw,
    tricomiUSlit_eq_tricomiU a b hw]
  exact tricomiU_ode a b hw

private lemma analyticOnNhd_cpow_const_slitPlane (c : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ c) slitPlane :=
  (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr fun z hz ↦
    ((hasDerivAt_id z).cpow_const hz).differentiableAt.differentiableWithinAt

/-- Closed-form evaluation `Complex.tricomiUSlit a (a + 1) z = z ^ (-a)` for all `a : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem tricomiUSlit_add_one_middle (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiUSlit a (a + 1) z = z ^ (-a) :=
  eqOn_slitPlane_of_re_pos (analyticOnNhd_tricomiUSlit a (a + 1))
    (analyticOnNhd_cpow_const_slitPlane (-a))
    (fun w hw ↦ by rw [tricomiUSlit_eq_tricomiU a (a + 1) hw, tricomiU_add_one_middle a hw]) hz

/-- Zero first-parameter evaluation `Complex.tricomiUSlit 0 b z = 1` for all `b : ℂ` and
`z ∈ Complex.slitPlane`. -/
@[simp, grind =]
theorem tricomiUSlit_zero_left (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiUSlit 0 b z = 1 :=
  eqOn_slitPlane_of_re_pos (analyticOnNhd_tricomiUSlit 0 b) analyticOnNhd_const
    (fun w hw ↦ by rw [tricomiUSlit_eq_tricomiU 0 b hw, tricomiU_zero_left b hw]) hz

/-- Negative-one first-parameter evaluation `Complex.tricomiUSlit (-1) b z = z - b` for all
`b : ℂ` and `z ∈ Complex.slitPlane`. -/
@[simp, grind =]
theorem tricomiUSlit_neg_one_left (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiUSlit (-1) b z = z - b := by
  refine eqOn_slitPlane_of_re_pos (analyticOnNhd_tricomiUSlit (-1) b)
    (analyticOnNhd_id.sub analyticOnNhd_const) (fun w hw ↦ ?_) hz
  change tricomiUSlit (-1) b w = w - b
  rw [tricomiUSlit_eq_tricomiU (-1) b hw, tricomiU_neg_one_left b hw]

/-! ### Part 3: Slit-plane Whittaker function `W_{κ, μ}`, Wronskian, and ray ODE basis -/

/-- **Slit-plane Whittaker function of the second kind**
`W_{κ, μ}(z) = exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiUSlit (μ - κ + 1 / 2) (1 + 2 * μ) z`,
providing the holomorphic continuation of `Complex.whittakerW` to `Complex.slitPlane`. -/
def whittakerWSlit (κ μ z : ℂ) : ℂ :=
  exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiUSlit (μ - κ + 1 / 2) (1 + 2 * μ) z

/-- Defining formula for `Complex.whittakerWSlit`. -/
theorem whittakerWSlit_def (κ μ z : ℂ) :
    whittakerWSlit κ μ z =
      exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiUSlit (μ - κ + 1 / 2) (1 + 2 * μ) z :=
  (rfl)

/-- On `{z : ℂ | 0 < z.re}`, `Complex.whittakerWSlit κ μ z = Complex.whittakerW κ μ z`. -/
theorem whittakerWSlit_eq_whittakerW (κ μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    whittakerWSlit κ μ z = whittakerW κ μ z := by
  rw [whittakerWSlit_def, whittakerW_def, tricomiUSlit_eq_tricomiU _ _ hz]

private lemma analyticOnNhd_whittakerGauge (μ : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ exp (-z / 2) * z ^ (μ + 1 / 2)) slitPlane :=
  ((analyticOnNhd_cexp (u := Set.univ)).comp
      (analyticOnNhd_id.neg.div analyticOnNhd_const fun _ _ ↦ two_ne_zero)
      fun _ _ ↦ mem_univ _).mul
    (analyticOnNhd_cpow_const_slitPlane (μ + 1 / 2))

/-- For all `κ : ℂ` and `μ : ℂ` with `1 + 2 * μ + n ≠ 0` (`∀ n : ℕ`), `Complex.whittakerM κ μ` is
complex-analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    AnalyticOnNhd ℂ (whittakerM κ μ) slitPlane := by
  have hfun : whittakerM κ μ =
      fun z ↦ exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z :=
    funext (whittakerM_def κ μ)
  rw [hfun]
  exact (analyticOnNhd_whittakerGauge μ).mul
    ((analyticOnNhd_kummerM (μ - κ + 1 / 2) hμ).mono (subset_univ _))

/-- For all `κ, μ : ℂ`, `Complex.whittakerWSlit κ μ` is complex-analytic on `Complex.slitPlane`.
-/
theorem analyticOnNhd_whittakerWSlit (κ μ : ℂ) :
    AnalyticOnNhd ℂ (whittakerWSlit κ μ) slitPlane := by
  have hfun : whittakerWSlit κ μ =
      fun z ↦ exp (-z / 2) * z ^ (μ + 1 / 2) * tricomiUSlit (μ - κ + 1 / 2) (1 + 2 * μ) z :=
    funext (whittakerWSlit_def κ μ)
  rw [hfun]
  exact (analyticOnNhd_whittakerGauge μ).mul
    (analyticOnNhd_tricomiUSlit (μ - κ + 1 / 2) (1 + 2 * μ))

/-- Derivative formula for `Complex.whittakerWSlit` on `Complex.slitPlane`:
`deriv (whittakerWSlit κ μ) z = (1 / 2 - κ / z) * whittakerWSlit κ μ z - (1 / z) *`
`whittakerWSlit (κ + 1) μ z`. -/
theorem deriv_whittakerWSlit (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (whittakerWSlit κ μ) z =
      (1 / 2 - κ / z) * whittakerWSlit κ μ z - (1 / z) * whittakerWSlit (κ + 1) μ z := by
  refine eqOn_slitPlane_of_re_pos (fun w hw ↦ (analyticOnNhd_whittakerWSlit κ μ w hw).deriv)
    (show AnalyticOnNhd ℂ
        (fun w : ℂ ↦ (1 / 2 - κ / w) * whittakerWSlit κ μ w -
          (1 / w) * whittakerWSlit (κ + 1) μ w) slitPlane from
      (((analyticOnNhd_const.sub (analyticOnNhd_const.div analyticOnNhd_id
          fun _ hw ↦ slitPlane_ne_zero hw)).mul (analyticOnNhd_whittakerWSlit κ μ)).sub
        ((analyticOnNhd_const.div analyticOnNhd_id fun _ hw ↦ slitPlane_ne_zero hw).mul
          (analyticOnNhd_whittakerWSlit (κ + 1) μ))))
    (fun w hw ↦ ?_) hz
  change deriv (whittakerWSlit κ μ) w =
    (1 / 2 - κ / w) * whittakerWSlit κ μ w - (1 / w) * whittakerWSlit (κ + 1) μ w
  rw [deriv_eqOn_of_re_pos (fun u hu ↦ whittakerWSlit_eq_whittakerW κ μ hu) hw,
    whittakerWSlit_eq_whittakerW κ μ hw, whittakerWSlit_eq_whittakerW (κ + 1) μ hw]
  exact deriv_whittakerW κ μ hw

/-- First derivative of `Complex.whittakerWSlit` in `HasDerivAt` form on `Complex.slitPlane`. -/
theorem hasDerivAt_whittakerWSlit (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (whittakerWSlit κ μ)
      ((1 / 2 - κ / z) * whittakerWSlit κ μ z - (1 / z) * whittakerWSlit (κ + 1) μ z) z := by
  rw [← deriv_whittakerWSlit κ μ hz]
  exact (analyticOnNhd_whittakerWSlit κ μ z hz).differentiableAt.hasDerivAt

/-- **Whittaker's differential equation** for `Complex.whittakerWSlit` on `Complex.slitPlane`. -/
theorem whittakerWSlit_ode (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (whittakerWSlit κ μ)) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * whittakerWSlit κ μ z = 0 := by
  refine eqOn_slitPlane_of_re_pos
    (AnalyticOnNhd.add
      (show AnalyticOnNhd ℂ (fun w ↦ deriv (deriv (whittakerWSlit κ μ)) w) slitPlane from
        fun w hw ↦ (analyticOnNhd_whittakerWSlit κ μ w hw).deriv.deriv)
      (show AnalyticOnNhd ℂ
          (fun w ↦ (-1 / 4 + κ / w + (1 / 4 - μ ^ 2) / w ^ 2) * whittakerWSlit κ μ w)
          slitPlane from
        (((analyticOnNhd_const.add (analyticOnNhd_const.div analyticOnNhd_id
            fun _ hw ↦ slitPlane_ne_zero hw)).add
          (analyticOnNhd_const.div (analyticOnNhd_id.pow 2)
            fun _ hw ↦ pow_ne_zero 2 (slitPlane_ne_zero hw))).mul
          (analyticOnNhd_whittakerWSlit κ μ))))
    analyticOnNhd_const (fun w hw ↦ ?_) hz
  change deriv (deriv (whittakerWSlit κ μ)) w +
      (-1 / 4 + κ / w + (1 / 4 - μ ^ 2) / w ^ 2) * whittakerWSlit κ μ w = 0
  rw [deriv_deriv_eqOn_of_re_pos (fun u hu ↦ whittakerWSlit_eq_whittakerW κ μ hu) hw,
    whittakerWSlit_eq_whittakerW κ μ hw]
  exact whittakerW_ode κ μ hw

/-- **Constant Wronskian of `Complex.whittakerM` and `Complex.whittakerWSlit`** on
`Complex.slitPlane`: when `0 < (μ - κ + 1 / 2).re` and `1 + 2 * μ + n ≠ 0` (`∀ n : ℕ`),
`M_{κ, μ}(z) W'_{κ, μ}(z) - M'_{κ, μ}(z) W_{κ, μ}(z) = -Γ(1 + 2μ) / Γ(μ - κ + 1 / 2)`. -/
theorem wronskian_whittakerM_whittakerWSlit {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerWSlit κ μ) z -
        deriv (whittakerM κ μ) z * whittakerWSlit κ μ z =
      -Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2) := by
  refine eqOn_slitPlane_of_re_pos
    (AnalyticOnNhd.sub
      ((analyticOnNhd_whittakerM κ hμ).mul
        (show AnalyticOnNhd ℂ (deriv (whittakerWSlit κ μ)) slitPlane from
          fun w hw ↦ (analyticOnNhd_whittakerWSlit κ μ w hw).deriv))
      ((show AnalyticOnNhd ℂ (deriv (whittakerM κ μ)) slitPlane from
          fun w hw ↦ (analyticOnNhd_whittakerM κ hμ w hw).deriv).mul
        (analyticOnNhd_whittakerWSlit κ μ)))
    analyticOnNhd_const (fun w hw ↦ ?_) hz
  change whittakerM κ μ w * deriv (whittakerWSlit κ μ) w -
      deriv (whittakerM κ μ) w * whittakerWSlit κ μ w =
    -Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)
  rw [deriv_eqOn_of_re_pos (fun u hu ↦ whittakerWSlit_eq_whittakerW κ μ hu) hw,
    whittakerWSlit_eq_whittakerW κ μ hw]
  exact wronskian_whittakerM_whittakerW ha hμ hw

private lemma hasDerivAt_comp_mul_ofReal {F : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ F (c * (t : ℂ))) (c * deriv F (c * (s : ℂ))) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c s := by
    simpa using (ofRealCLM.hasDerivAt (x := s)).const_mul c
  exact ((hF _ (mul_comm (s : ℂ) c ▸
    TauCeti.ofReal_mul_mem_slitPlane hs hc)).differentiableAt.hasDerivAt.comp s
    hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_comp_mul_ofReal {F : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (fun t : ℝ ↦ F (c * (t : ℂ))))
      (c ^ 2 * deriv (deriv F) (c * (s : ℂ))) s := by
  have hev : deriv (fun t : ℝ ↦ F (c * (t : ℂ))) =ᶠ[𝓝 s]
      fun t : ℝ ↦ c * deriv F (c * (t : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (hasDerivAt_comp_mul_ofReal hF hc ht).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c s := by
    simpa using (ofRealCLM.hasDerivAt (x := s)).const_mul c
  have hmem := mul_comm (s : ℂ) c ▸ TauCeti.ofReal_mul_mem_slitPlane hs hc
  exact ((((hF _ hmem).deriv.differentiableAt.hasDerivAt.comp s
    hlin).const_mul c).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Ray derivative of `t ↦ Complex.whittakerM κ μ (c * t)` for `c ∈ Complex.slitPlane`, `0 < s`,
and `1 + 2 * μ + n ≠ 0` (`∀ n : ℕ`). -/
theorem hasDerivAt_whittakerM_mul (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ}
    (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ whittakerM κ μ (c * (t : ℂ)))
      (c * deriv (whittakerM κ μ) (c * (s : ℂ))) s :=
  hasDerivAt_comp_mul_ofReal (analyticOnNhd_whittakerM κ hμ) hc hs

/-- Ray derivative of `t ↦ Complex.whittakerWSlit κ μ (c * t)` for `c ∈ Complex.slitPlane` and
`0 < s`. -/
theorem hasDerivAt_whittakerWSlit_mul (κ μ : ℂ) {c : ℂ} (hc : c ∈ slitPlane) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ whittakerWSlit κ μ (c * (t : ℂ)))
      (c * deriv (whittakerWSlit κ μ) (c * (s : ℂ))) s :=
  hasDerivAt_comp_mul_ofReal (analyticOnNhd_whittakerWSlit κ μ) hc hs

/-- **Ray-scaled Whittaker ODE** for `Complex.whittakerM` along `s ↦ c * s` (`c ∈ slitPlane`,
`0 < s`, `1 + 2 * μ + n ≠ 0`). -/
theorem whittakerM_mul_ode (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ}
    (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (fun t : ℝ ↦ whittakerM κ μ (c * (t : ℂ)))) s +
      c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) *
        whittakerM κ μ (c * (s : ℂ)) = 0 := by
  rw [(hasDerivAt_deriv_comp_mul_ofReal (analyticOnNhd_whittakerM κ hμ) hc hs).deriv]
  linear_combination c ^ 2 * whittakerM_ode κ hμ
    (mul_comm (s : ℂ) c ▸ TauCeti.ofReal_mul_mem_slitPlane hs hc)

/-- **Ray-scaled Whittaker ODE** for `Complex.whittakerWSlit` along `s ↦ c * s` (`c ∈ slitPlane`,
`0 < s`). -/
theorem whittakerWSlit_mul_ode (κ μ : ℂ) {c : ℂ} (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (fun t : ℝ ↦ whittakerWSlit κ μ (c * (t : ℂ)))) s +
      c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) *
        whittakerWSlit κ μ (c * (s : ℂ)) = 0 := by
  rw [(hasDerivAt_deriv_comp_mul_ofReal (analyticOnNhd_whittakerWSlit κ μ) hc hs).deriv]
  linear_combination c ^ 2 * whittakerWSlit_ode κ μ
    (mul_comm (s : ℂ) c ▸ TauCeti.ofReal_mul_mem_slitPlane hs hc)

/-- **Ray-scaled constant Wronskian** of `Complex.whittakerM` and `Complex.whittakerWSlit` along
`s ↦ c * s` (`c ∈ slitPlane`, `0 < s`, `0 < (μ - κ + 1 / 2).re`, `1 + 2 * μ + n ≠ 0`). -/
theorem wronskian_whittakerM_whittakerWSlit_mul {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    whittakerM κ μ (c * (s : ℂ)) * deriv (fun t : ℝ ↦ whittakerWSlit κ μ (c * (t : ℂ))) s -
        deriv (fun t : ℝ ↦ whittakerM κ μ (c * (t : ℂ))) s * whittakerWSlit κ μ (c * (s : ℂ)) =
      -c * Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2) := by
  rw [(hasDerivAt_whittakerM_mul κ hμ hc hs).deriv,
    (hasDerivAt_whittakerWSlit_mul κ μ hc hs).deriv]
  have hW := wronskian_whittakerM_whittakerWSlit ha hμ
    (mul_comm (s : ℂ) c ▸ TauCeti.ofReal_mul_mem_slitPlane hs hc)
  linear_combination c * hW

private lemma ray_wronskian_ne_zero {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) :
    -c * Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2) ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (slitPlane_ne_zero hc))
    (Gamma_ne_zero fun k hk ↦ hμ k (by linear_combination hk)))
    (Gamma_ne_zero_of_re_pos ha)

private lemma hasDerivAt_wronskian_zero {q : ℝ → ℂ} {f g : ℝ → ℂ} {s : ℝ}
    (hf1 : HasDerivAt f (deriv f s) s) (hf2 : HasDerivAt (deriv f) (deriv (deriv f) s) s)
    (hg1 : HasDerivAt g (deriv g s) s) (hg2 : HasDerivAt (deriv g) (deriv (deriv g) s) s)
    (hf_ode : deriv (deriv f) s + q s * f s = 0)
    (hg_ode : deriv (deriv g) s + q s * g s = 0) :
    HasDerivAt (fun t : ℝ ↦ f t * deriv g t - deriv f t * g t) 0 s :=
  ((hf1.mul hg2).sub (hf2.mul hg1)).congr_deriv
    (by linear_combination f s * hg_ode - g s * hf_ode)

private lemma whittakerODE_ray_set_iff_existsUnique {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hS_pos : ∀ s ∈ S, 0 < s) {u : ℝ → ℂ} (hu1 : DifferentiableOn ℝ u S)
    (hu2 : DifferentiableOn ℝ (deriv u) S) :
    (∀ s ∈ S,
      deriv (deriv u) s +
        c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) * u s = 0) ↔
      ∃! p : ℂ × ℂ, ∀ s ∈ S,
        u s = p.1 * whittakerM κ μ (c * (s : ℂ)) + p.2 * whittakerWSlit κ μ (c * (s : ℂ)) := by
  let m : ℝ → ℂ := fun s ↦ whittakerM κ μ (c * (s : ℂ))
  let w : ℝ → ℂ := fun s ↦ whittakerWSlit κ μ (c * (s : ℂ))
  let q : ℝ → ℂ := fun s ↦
    c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2)
  let W₀ : ℂ := -c * Gamma (1 + 2 * μ) / Gamma (μ - κ + 1 / 2)
  have hW₀ : W₀ ≠ 0 := ray_wronskian_ne_zero ha hμ hc
  have hm1 : ∀ s : ℝ, 0 < s → HasDerivAt m (deriv m s) s := fun s hs ↦
    (hasDerivAt_whittakerM_mul κ hμ hc hs).differentiableAt.hasDerivAt
  have hm2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv m) (deriv (deriv m) s) s := fun s hs ↦
    (hasDerivAt_deriv_comp_mul_ofReal (analyticOnNhd_whittakerM κ hμ) hc
      hs).differentiableAt.hasDerivAt
  have hw1 : ∀ s : ℝ, 0 < s → HasDerivAt w (deriv w s) s := fun s hs ↦
    (hasDerivAt_whittakerWSlit_mul κ μ hc hs).differentiableAt.hasDerivAt
  have hw2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv w) (deriv (deriv w) s) s := fun s hs ↦
    (hasDerivAt_deriv_comp_mul_ofReal (analyticOnNhd_whittakerWSlit κ μ) hc
      hs).differentiableAt.hasDerivAt
  have huniq : ∀ {A₁ B₁ A₂ B₂ : ℂ},
      (∀ s ∈ S, A₁ * m s + B₁ * w s = A₂ * m s + B₂ * w s) → A₁ = A₂ ∧ B₁ = B₂ := by
    intro A₁ B₁ A₂ B₂ h
    let A : ℂ := A₁ - A₂
    let B : ℂ := B₁ - B₂
    have hs₀_pos : 0 < s₀ := hS_pos s₀ hs₀
    have hg_ev : (fun s : ℝ ↦ A * m s + B * w s) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
      filter_upwards [hS_open.mem_nhds hs₀] with s hs
      dsimp only [A, B]; linear_combination h s hs
    have hg0 : A * m s₀ + B * w s₀ = 0 := by dsimp only [A, B]; linear_combination h s₀ hs₀
    have hd0 : A * deriv m s₀ + B * deriv w s₀ = 0 :=
      (((hm1 s₀ hs₀_pos).const_mul A).add ((hw1 s₀ hs₀_pos).const_mul B)).unique
        ((hasDerivAt_const s₀ (0 : ℂ)).congr_of_eventuallyEq hg_ev)
    have hW := wronskian_whittakerM_whittakerWSlit_mul ha hμ hc hs₀_pos
    change m s₀ * deriv w s₀ - deriv m s₀ * w s₀ = W₀ at hW
    refine ⟨sub_eq_zero.mp (mul_left_cancel₀ hW₀ ?_), sub_eq_zero.mp (mul_left_cancel₀ hW₀ ?_)⟩
    · rw [mul_zero, ← hW]; linear_combination deriv w s₀ * hg0 - w s₀ * hd0
    · rw [mul_zero, ← hW]; linear_combination m s₀ * hd0 - deriv m s₀ * hg0
  constructor
  · intro hode
    let A : ℝ → ℂ := fun s ↦ (u s * deriv w s - deriv u s * w s) / W₀
    let B : ℝ → ℂ := fun s ↦ -(u s * deriv m s - deriv u s * m s) / W₀
    have hA_deriv : ∀ s ∈ S, HasDerivAt A 0 s := fun s hs ↦ by
      have h0 := (hasDerivAt_wronskian_zero (q := q)
        (hu1.differentiableAt (hS_open.mem_nhds hs)).hasDerivAt
        (hu2.differentiableAt (hS_open.mem_nhds hs)).hasDerivAt (hw1 s (hS_pos s hs))
        (hw2 s (hS_pos s hs)) (hode s hs) (whittakerWSlit_mul_ode κ μ hc (hS_pos s hs))).div_const
        W₀
      simpa [A] using h0
    have hB_deriv : ∀ s ∈ S, HasDerivAt B 0 s := fun s hs ↦ by
      have h0 := ((hasDerivAt_wronskian_zero (q := q)
        (hu1.differentiableAt (hS_open.mem_nhds hs)).hasDerivAt
        (hu2.differentiableAt (hS_open.mem_nhds hs)).hasDerivAt (hm1 s (hS_pos s hs))
        (hm2 s (hS_pos s hs)) (hode s hs)
        (whittakerM_mul_ode κ hμ hc (hS_pos s hs))).neg).div_const W₀
      simpa [B] using h0
    have hval : ∀ s ∈ S, u s = A s₀ * m s + B s₀ * w s := fun s hs ↦ by
      have hAs : A s = A s₀ := hS_open.is_const_of_deriv_eq_zero hS_conn
        (fun t ht ↦ (hA_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hA_deriv t ht).deriv) hs hs₀
      have hBs : B s = B s₀ := hS_open.is_const_of_deriv_eq_zero hS_conn
        (fun t ht ↦ (hB_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hB_deriv t ht).deriv) hs hs₀
      rw [← hAs, ← hBs]
      have hW := wronskian_whittakerM_whittakerWSlit_mul ha hμ hc (hS_pos s hs)
      change m s * deriv w s - deriv m s * w s = W₀ at hW
      dsimp only [A, B]
      field_simp [hW₀]
      linear_combination -u s * hW
    refine ⟨(A s₀, B s₀), hval, fun q hq ↦ ?_⟩
    have h := huniq (A₁ := q.1) (B₁ := q.2) (A₂ := A s₀) (B₂ := B s₀)
      fun s hs ↦ (hq s hs).symm.trans (hval s hs)
    exact Prod.ext h.1 h.2
  · rintro ⟨⟨a₁, b₁⟩, hcomb, _⟩ s hs
    have hdu : ∀ t ∈ S, deriv u t = a₁ * deriv m t + b₁ * deriv w t := fun t ht ↦ by
      have hev : u =ᶠ[𝓝 t] fun y ↦ a₁ * m y + b₁ * w y := by
        filter_upwards [hS_open.mem_nhds ht] with y hy using hcomb y hy
      exact ((((hm1 t (hS_pos t ht)).const_mul a₁).add
        ((hw1 t (hS_pos t ht)).const_mul b₁)).congr_of_eventuallyEq hev).deriv
    have hev_du : deriv u =ᶠ[𝓝 s] fun t ↦ a₁ * deriv m t + b₁ * deriv w t := by
      filter_upwards [hS_open.mem_nhds hs] with t ht using hdu t ht
    have hd2u : deriv (deriv u) s = a₁ * deriv (deriv m) s + b₁ * deriv (deriv w) s :=
      ((((hm2 s (hS_pos s hs)).const_mul a₁).add
        ((hw2 s (hS_pos s hs)).const_mul b₁)).congr_of_eventuallyEq hev_du).deriv
    rw [hcomb s hs, hd2u]
    linear_combination a₁ * whittakerM_mul_ode κ hμ hc (hS_pos s hs) +
      b₁ * whittakerWSlit_mul_ode κ μ hc (hS_pos s hs)

/-- **Uniqueness of ray-scaled Whittaker basis coefficients** on `Set.Ioo a b` (`0 ≤ a < b`) for
any direction `c ∈ Complex.slitPlane`, `0 < (μ - κ + 1 / 2).re`, and `1 + 2 * μ + n ≠ 0`
(`∀ n : ℕ`). -/
theorem eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) {A₁ B₁ A₂ B₂ : ℂ}
    (h : ∀ s ∈ Ioo a b,
      A₁ * whittakerM κ μ (c * (s : ℂ)) + B₁ * whittakerWSlit κ μ (c * (s : ℂ)) =
        A₂ * whittakerM κ μ (c * (s : ℂ)) + B₂ * whittakerWSlit κ μ (c * (s : ℂ))) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := by dsimp only [s₀]; constructor <;> linarith
  have hs₀_pos : 0 < s₀ := by linarith [hs₀.1]
  let m : ℝ → ℂ := fun s ↦ whittakerM κ μ (c * (s : ℂ))
  let w : ℝ → ℂ := fun s ↦ whittakerWSlit κ μ (c * (s : ℂ))
  let A : ℂ := A₁ - A₂
  let B : ℂ := B₁ - B₂
  have hg_ev : (fun s : ℝ ↦ A * m s + B * w s) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
    dsimp only [A, B]; linear_combination h s hs
  have hg0 : A * m s₀ + B * w s₀ = 0 := by dsimp only [A, B]; linear_combination h s₀ hs₀
  have hd0 : A * deriv m s₀ + B * deriv w s₀ = 0 :=
    ((((hasDerivAt_whittakerM_mul κ hμ hc hs₀_pos).differentiableAt.hasDerivAt.const_mul A).add
      ((hasDerivAt_whittakerWSlit_mul κ μ hc hs₀_pos).differentiableAt.hasDerivAt.const_mul
        B)).unique ((hasDerivAt_const s₀ (0 : ℂ)).congr_of_eventuallyEq hg_ev))
  have hW := wronskian_whittakerM_whittakerWSlit_mul ha hμ hc hs₀_pos
  have hW_ne := ray_wronskian_ne_zero ha hμ hc
  refine ⟨sub_eq_zero.mp (mul_left_cancel₀ hW_ne ?_), sub_eq_zero.mp (mul_left_cancel₀ hW_ne ?_)⟩
  · rw [mul_zero, ← hW]; linear_combination deriv w s₀ * hg0 - w s₀ * hd0
  · rw [mul_zero, ← hW]; linear_combination m s₀ * hd0 - deriv m s₀ * hg0

/-- **`ℂ`-linear independence of `Complex.whittakerM` and `Complex.whittakerWSlit` along any ray**
`s ↦ c * s` on `Set.Ioo a b` (`0 ≤ a < b`, `c ∈ Complex.slitPlane`, `0 < (μ - κ + 1 / 2).re`,
`1 + 2 * μ + n ≠ 0`). -/
theorem linearIndependent_whittakerM_whittakerWSlit_ray {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) :
    LinearIndependent ℂ
      (![fun s : {s : ℝ // s ∈ Ioo a b} ↦ whittakerM κ μ (c * (s.val : ℂ)),
         fun s : {s : ℝ // s ∈ Ioo a b} ↦ whittakerWSlit κ μ (c * (s.val : ℂ))] :
        Fin 2 → {s : ℝ // s ∈ Ioo a b} → ℂ) := by
  rw [linearIndependent_fin2]
  refine ⟨fun h ↦ ?_, fun A hA ↦ ?_⟩
  · have heq := (eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ hc ha0 hab
      (A₁ := 0) (B₁ := 1) (A₂ := 0) (B₂ := 0) fun s hs ↦ by
        have h' := congrFun h ⟨s, hs⟩
        simpa using h').2
    exact one_ne_zero heq
  · have heq := (eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ hc ha0 hab
      (A₁ := 1) (B₁ := -A) (A₂ := 0) (B₂ := 0) fun s hs ↦ by
        have h' := congrFun hA ⟨s, hs⟩
        dsimp at h'
        linear_combination -h').1
    exact one_ne_zero heq

/-- **`ℂ`-linear independence of `Complex.whittakerM` and `Complex.whittakerWSlit` on
`Complex.slitPlane`** when `0 < (μ - κ + 1 / 2).re` and `1 + 2 * μ + n ≠ 0` (`∀ n : ℕ`). -/
theorem linearIndependent_whittakerM_whittakerWSlit {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    LinearIndependent ℂ
      (![fun z : {w : ℂ // w ∈ slitPlane} ↦ whittakerM κ μ z.val,
         fun z : {w : ℂ // w ∈ slitPlane} ↦ whittakerWSlit κ μ z.val] :
        Fin 2 → {w : ℂ // w ∈ slitPlane} → ℂ) := by
  rw [linearIndependent_fin2]
  refine ⟨fun h ↦ ?_, fun A hA ↦ ?_⟩
  · have heq := (eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ Complex.one_mem_slitPlane
      (a := 1) (b := 2) zero_le_one one_lt_two (A₁ := 0) (B₁ := 1) (A₂ := 0) (B₂ := 0)
      fun s hs ↦ by
        have h' := congrFun h ⟨(1 : ℂ) * (s : ℂ), mul_comm (s : ℂ) 1 ▸
          TauCeti.ofReal_mul_mem_slitPlane (by linarith [hs.1]) Complex.one_mem_slitPlane⟩
        simpa using h').2
    exact one_ne_zero heq
  · have heq := (eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ Complex.one_mem_slitPlane
      (a := 1) (b := 2) zero_le_one one_lt_two (A₁ := 1) (B₁ := -A) (A₂ := 0) (B₂ := 0)
      fun s hs ↦ by
        have h' := congrFun hA ⟨(1 : ℂ) * (s : ℂ), mul_comm (s : ℂ) 1 ▸
          TauCeti.ofReal_mul_mem_slitPlane (by linarith [hs.1]) Complex.one_mem_slitPlane⟩
        dsimp at h'
        linear_combination -h').1
    exact one_ne_zero heq

/-- **Complete `C^2` solution basis for the ray-scaled Whittaker ODE on `Set.Ioo a b`**
(`0 ≤ a < b`): `u` solves `u''(s) + c^2 * (-1 / 4 + κ / (c * s) + (1 / 4 - μ^2) / (c * s)^2) *`
`u(s) = 0` on `Ioo a b` if and only if there exist unique `(A, B) : ℂ × ℂ` such that
`u s = A * whittakerM κ μ (c * s) + B * whittakerWSlit κ μ (c * s)` on `Ioo a b`. -/
theorem whittakerODE_ray_iff_existsUnique {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) {u : ℝ → ℂ} (hu1 : DifferentiableOn ℝ u (Ioo a b))
    (hu2 : DifferentiableOn ℝ (deriv u) (Ioo a b)) :
    (∀ s ∈ Ioo a b,
      deriv (deriv u) s +
        c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) * u s = 0) ↔
      ∃! p : ℂ × ℂ, ∀ s ∈ Ioo a b,
        u s = p.1 * whittakerM κ μ (c * (s : ℂ)) + p.2 * whittakerWSlit κ μ (c * (s : ℂ)) :=
  whittakerODE_ray_set_iff_existsUnique ha hμ hc isOpen_Ioo isPreconnected_Ioo
    (s₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ (fun _ hs ↦ lt_of_le_of_lt ha0 hs.1) hu1 hu2

/-- Existential linear-combination form of `Complex.whittakerODE_ray_iff_existsUnique` on
`Set.Ioo a b` (`0 ≤ a < b`). -/
theorem whittakerODE_ray_iff_eq_linearComb {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) {u : ℝ → ℂ} (hu1 : DifferentiableOn ℝ u (Ioo a b))
    (hu2 : DifferentiableOn ℝ (deriv u) (Ioo a b)) :
    (∀ s ∈ Ioo a b,
      deriv (deriv u) s +
        c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) * u s = 0) ↔
      ∃ A B : ℂ, ∀ s ∈ Ioo a b,
        u s = A * whittakerM κ μ (c * (s : ℂ)) + B * whittakerWSlit κ μ (c * (s : ℂ)) := by
  rw [whittakerODE_ray_iff_existsUnique ha hμ hc ha0 hab hu1 hu2]
  refine ⟨fun ⟨p, hp, _⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨A, B, h⟩ ↦ ⟨(A, B), h, fun p h' ↦ ?_⟩⟩
  have heq := eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ hc ha0 hab fun s hs ↦
    (h' s hs).symm.trans (h s hs)
  exact Prod.ext heq.1 heq.2

/-- **Complete `C^2` solution basis for the ray-scaled Whittaker ODE on `(0, ∞)`**: `u` solves
`u''(s) + c^2 * (-1 / 4 + κ / (c * s) + (1 / 4 - μ^2) / (c * s)^2) * u(s) = 0` on `Set.Ioi 0` if
and only if there exist unique `(A, B) : ℂ × ℂ` such that
`u s = A * whittakerM κ μ (c * s) + B * whittakerWSlit κ μ (c * s)` for all `s > 0`. -/
theorem whittakerODE_ray_Ioi_iff_existsUnique {κ μ : ℂ} (ha : 0 < (μ - κ + 1 / 2).re)
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {c : ℂ} (hc : c ∈ slitPlane) {u : ℝ → ℂ}
    (hu1 : DifferentiableOn ℝ u (Ioi 0)) (hu2 : DifferentiableOn ℝ (deriv u) (Ioi 0)) :
    (∀ s ∈ Ioi 0,
      deriv (deriv u) s +
        c ^ 2 * (-1 / 4 + κ / (c * (s : ℂ)) + (1 / 4 - μ ^ 2) / (c * (s : ℂ)) ^ 2) * u s = 0) ↔
      ∃! p : ℂ × ℂ, ∀ s ∈ Ioi 0,
        u s = p.1 * whittakerM κ μ (c * (s : ℂ)) + p.2 * whittakerWSlit κ μ (c * (s : ℂ)) :=
  whittakerODE_ray_set_iff_existsUnique ha hμ hc isOpen_Ioi isPreconnected_Ioi
    (by simp : (1 : ℝ) ∈ Ioi 0) (fun _ hs ↦ hs) hu1 hu2

/-! ### Part 4: Closed-form benchmarks and non-extension witness -/

/-- Closed-form specialization
`Complex.whittakerWSlit (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2)`
for all `μ : ℂ` and `z ∈ Complex.slitPlane`. -/
theorem whittakerWSlit_add_half (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerWSlit (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2) := by
  rw [whittakerWSlit_def, show μ - (μ + 1 / 2) + 1 / 2 = 0 by ring,
    tricomiUSlit_zero_left _ hz, mul_one]

/-- Benchmark evaluation `Complex.whittakerWSlit (1 / 2) 0 z = z ^ (1 / 2) * exp (-z / 2)` on
`Complex.slitPlane`. -/
theorem whittakerWSlit_half_zero {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerWSlit (1 / 2) 0 z = z ^ (1 / 2 : ℂ) * exp (-z / 2) := by
  simpa [mul_comm] using whittakerWSlit_add_half 0 hz

/-- Benchmark evaluation `Complex.whittakerWSlit 0 (1 / 2) z = exp (-z / 2)` on
`Complex.slitPlane`. -/
theorem whittakerWSlit_zero_half {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerWSlit 0 (1 / 2) z = exp (-z / 2) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [whittakerWSlit_def, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    show (1 / 2 : ℂ) - 0 + 1 / 2 = 1 by norm_num,
    show (1 : ℂ) + 2 * (1 / 2 : ℂ) = 1 + 1 by norm_num,
    tricomiUSlit_add_one_middle 1 hz, cpow_one, cpow_neg_one, mul_assoc, mul_inv_cancel₀ hz0,
    mul_one]

/-- Imaginary-axis benchmark evaluation `Complex.whittakerWSlit 0 (1 / 2) I = exp (-I / 2)`. -/
theorem whittakerWSlit_zero_half_at_I : whittakerWSlit 0 (1 / 2) I = exp (-I / 2) :=
  whittakerWSlit_zero_half (mem_slitPlane_iff.mpr (Or.inr (by simp : I.im ≠ 0)))

/-- Lower imaginary-axis benchmark evaluation
`Complex.whittakerWSlit 0 (1 / 2) (-I) = exp (I / 2)`. -/
theorem whittakerWSlit_zero_half_at_neg_I : whittakerWSlit 0 (1 / 2) (-I) = exp (I / 2) := by
  simpa [neg_div, neg_neg] using
    whittakerWSlit_zero_half (mem_slitPlane_iff.mpr (Or.inr (by simp : (-I).im ≠ 0)))

/-- Domain-extension contrast: the unrotated integral `Complex.whittakerW 0 (1 / 2) I` vanishes
on the imaginary axis (where the unrotated integral fails to be integrable), whereas
`Complex.whittakerWSlit 0 (1 / 2) I = exp (-I / 2) ≠ 0`. -/
theorem whittakerW_zero_half_at_I_eq_zero : whittakerW 0 (1 / 2) I = 0 := by
  have h1 : (1 / 2 : ℂ) - 0 + 1 / 2 = 1 := by norm_num
  have h2 : (1 : ℂ) + 2 * (1 / 2 : ℂ) = 2 := by norm_num
  have htr : tricomiU 1 2 I = kummerU 1 2 I := by
    rw [tricomiU_def, show Nat.ceil (max (0 : ℝ) (1 - (1 : ℂ).re)) = 0 by simp,
      Function.iterate_zero, id_eq]
  have hint : ¬ IntegrableOn
      (fun t : ℝ ↦
        exp (-I * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((2 : ℂ) - 1 - 1))
      (Ioi 0) := by
    have hfun : (fun t : ℝ ↦
        exp (-I * (t : ℂ)) * (t : ℂ) ^ ((1 : ℂ) - 1) * (1 + (t : ℂ)) ^ ((2 : ℂ) - 1 - 1)) =
        fun t : ℝ ↦ exp (-I * (t : ℂ)) := by
      ext t
      rw [sub_self, cpow_zero, mul_one, show (2 : ℂ) - 1 - 1 = 0 by norm_num, cpow_zero, mul_one]
    rw [hfun]
    intro hint_exp
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) :=
      hint_exp.norm.congr
        (Eventually.of_forall fun t ↦ by dsimp only; rw [Complex.norm_exp]; simp)
    have hiff := (integrableOn_const_iff (C := (1 : ℝ)) (s := Ioi 0) (μ := volume)).mp hconst
    exact absurd hiff (by push Not; simp [Real.volume_Ioi])
  rw [whittakerW_def, h1, h2, htr, kummerU_def, integral_undef hint, mul_zero, mul_zero]

end Complex

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ComplexArcsin
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conformal Mapping of the Semi-Infinite Half-Channel

This module defines the open upper half-channel
`Complex.halfChannel = {z : ℂ | z.re ∈ Set.Ioo (-1) 1 ∧ 0 < z.im}` and develops its canonical
biholomorphism onto `UpperHalfPlane.upperHalfPlaneSet` via the scaled sine map
`Complex.halfChannelToUpperHalfPlane z = sin (π / 2 * z)` and its two-sided inverse
`Complex.upperHalfPlaneToHalfChannel w = 2 / π * arcsin w`.

## Main declarations

* `Complex.halfChannel`, `Complex.mem_halfChannel_iff`, `Complex.isOpen_halfChannel`:
  the open semi-infinite vertical half-channel `(-1, 1) × (0, ∞)`.
* `Complex.halfChannelToUpperHalfPlane`, `Complex.upperHalfPlaneToHalfChannel`:
  forward and inverse conformal maps between the half-channel and the upper half-plane.
* `Complex.re_halfChannelToUpperHalfPlane`, `Complex.im_halfChannelToUpperHalfPlane`,
  `Complex.halfChannelToUpperHalfPlane_zero`, `Complex.halfChannelToUpperHalfPlane_one`,
  `Complex.halfChannelToUpperHalfPlane_neg_one`, `Complex.upperHalfPlaneToHalfChannel_zero`,
  `Complex.upperHalfPlaneToHalfChannel_one`, `Complex.upperHalfPlaneToHalfChannel_neg_one`:
  real-imaginary decomposition and boundary fixed points `0`, `1`, `-1`.
* `Complex.one_sub_sq_mem_slitPlane_of_im_pos`, `Complex.re_I_mul_add_sqrt_pos_of_im_pos`,
  `Complex.I_mul_add_sqrt_mem_slitPlane_of_im_pos`:
  slit-plane membership and positive real-part bounds on the upper half-plane.
* `Complex.hasDerivAt_halfChannelToUpperHalfPlane`,
  `Complex.conformalAt_halfChannelToUpperHalfPlane`,
  `Complex.hasDerivAt_upperHalfPlaneToHalfChannel`,
  `Complex.differentiableOn_upperHalfPlaneToHalfChannel`,
  `Complex.conformalAt_upperHalfPlaneToHalfChannel`:
  complex derivatives and conformality on the half-channel and upper half-plane.
* `Complex.halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet`,
  `Complex.upperHalfPlaneToHalfChannel_mem_halfChannel`,
  `Complex.upperHalfPlaneToHalfChannel_halfChannelToUpperHalfPlane`,
  `Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel`,
  `Complex.bijOn_halfChannelToUpperHalfPlane`:
  domain preservation, two-sided inversion identities, and `Set.BijOn` equivalence.
* `Complex.tendsto_halfChannelToUpperHalfPlane_mul_exp`:
  exponential scaling along vertical rays `x + i y` as `y → +∞`.

## References

* Miguel A. Durán, Giovani L. Vasconcelos, *Interface growth in the channel geometry and
  tripolar Loewner evolutions*, arXiv:1107.1915 (2011) (source licensed under CC BY 3.0).
-/

public section

namespace Complex

open Filter Set Topology UpperHalfPlane
open scoped Real

/-- The open semi-infinite upper half-channel
`{z : ℂ | z.re ∈ Set.Ioo (-1) 1 ∧ 0 < z.im}` bounded by vertical walls at `Re z = ±1`
and horizontal base `(-1, 1) ⊂ ℝ`. -/
def halfChannel : Set ℂ :=
  {z : ℂ | z.re ∈ Ioo (-1 : ℝ) 1 ∧ 0 < z.im}

theorem halfChannel_def :
    halfChannel = {z : ℂ | z.re ∈ Ioo (-1 : ℝ) 1 ∧ 0 < z.im} := by
  rfl

@[simp, grind =]
theorem mem_halfChannel_iff {z : ℂ} :
    z ∈ halfChannel ↔ (-1 < z.re ∧ z.re < 1) ∧ 0 < z.im := by
  rfl

/-- The open upper half-channel `Complex.halfChannel` is an open subset of `ℂ`. -/
theorem isOpen_halfChannel : IsOpen halfChannel :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_const continuous_im)

/-- Forward conformal map `φ(z) = sin((π / 2) z)` sending `Complex.halfChannel` onto
`UpperHalfPlane.upperHalfPlaneSet` while fixing `-1`, `0`, and `1`. -/
noncomputable def halfChannelToUpperHalfPlane (z : ℂ) : ℂ :=
  sin ((π / 2 : ℂ) * z)

theorem halfChannelToUpperHalfPlane_def :
    halfChannelToUpperHalfPlane = fun z : ℂ ↦ sin ((π / 2 : ℂ) * z) := by
  rfl

@[simp]
theorem halfChannelToUpperHalfPlane_apply (z : ℂ) :
    halfChannelToUpperHalfPlane z = sin ((π / 2 : ℂ) * z) := by
  rfl

/-- Inverse conformal map `ψ(w) = (2 / π) arcsin(w)` sending
`UpperHalfPlane.upperHalfPlaneSet` onto `Complex.halfChannel`. -/
noncomputable def upperHalfPlaneToHalfChannel (w : ℂ) : ℂ :=
  (2 / π : ℂ) * arcsin w

theorem upperHalfPlaneToHalfChannel_def :
    upperHalfPlaneToHalfChannel = fun w : ℂ ↦ (2 / π : ℂ) * arcsin w := by
  rfl

@[simp]
theorem upperHalfPlaneToHalfChannel_apply (w : ℂ) :
    upperHalfPlaneToHalfChannel w = (2 / π : ℂ) * arcsin w := by
  rfl

private lemma sin_complex_re (w : ℂ) :
    (sin w).re = Real.sin w.re * Real.cosh w.im := by
  conv_lhs => rw [← re_add_im w, sin_add]
  simp [sin_mul_I, cos_mul_I, sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]

private lemma sin_complex_im (w : ℂ) :
    (sin w).im = Real.cos w.re * Real.sinh w.im := by
  conv_lhs => rw [← re_add_im w, sin_add]
  simp [sin_mul_I, cos_mul_I, sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]

private lemma cos_complex_re (w : ℂ) :
    (cos w).re = Real.cos w.re * Real.cosh w.im := by
  conv_lhs => rw [← re_add_im w, cos_add]
  simp [sin_mul_I, cos_mul_I, sin_ofReal_re, cos_ofReal_re, sinh_ofReal_re, cosh_ofReal_re]

private lemma pi_div_two_mul_re (z : ℂ) : ((π / 2 : ℂ) * z).re = π / 2 * z.re := by
  have hre : ((π / 2 : ℂ)).re = π / 2 := by norm_cast
  have him : ((π / 2 : ℂ)).im = 0 := by norm_cast
  simp [mul_re, hre, him]

private lemma pi_div_two_mul_im (z : ℂ) : ((π / 2 : ℂ) * z).im = π / 2 * z.im := by
  have hre : ((π / 2 : ℂ)).re = π / 2 := by norm_cast
  have him : ((π / 2 : ℂ)).im = 0 := by norm_cast
  simp [mul_im, hre, him]

/-- Real part of `halfChannelToUpperHalfPlane z` in terms of `z.re` and `z.im`. -/
theorem re_halfChannelToUpperHalfPlane (z : ℂ) :
    (halfChannelToUpperHalfPlane z).re =
      Real.sin (π / 2 * z.re) * Real.cosh (π / 2 * z.im) := by
  rw [halfChannelToUpperHalfPlane_apply, sin_complex_re, pi_div_two_mul_re, pi_div_two_mul_im]

/-- Imaginary part of `halfChannelToUpperHalfPlane z` in terms of `z.re` and `z.im`. -/
theorem im_halfChannelToUpperHalfPlane (z : ℂ) :
    (halfChannelToUpperHalfPlane z).im =
      Real.cos (π / 2 * z.re) * Real.sinh (π / 2 * z.im) := by
  rw [halfChannelToUpperHalfPlane_apply, sin_complex_im, pi_div_two_mul_re, pi_div_two_mul_im]

/-- Real-axis restriction of `halfChannelToUpperHalfPlane`. -/
theorem halfChannelToUpperHalfPlane_ofReal (x : ℝ) :
    halfChannelToUpperHalfPlane (x : ℂ) = (Real.sin (π / 2 * x) : ℂ) := by
  rw [halfChannelToUpperHalfPlane_apply]
  have h : (π / 2 : ℂ) * (x : ℂ) = ((π / 2 * x : ℝ) : ℂ) := by push_cast; ring
  rw [h, ofReal_sin]

/-- `halfChannelToUpperHalfPlane` fixes `0`. -/
theorem halfChannelToUpperHalfPlane_zero : halfChannelToUpperHalfPlane 0 = 0 := by
  simp [halfChannelToUpperHalfPlane_apply]

/-- `halfChannelToUpperHalfPlane` fixes the right corner `1`. -/
theorem halfChannelToUpperHalfPlane_one : halfChannelToUpperHalfPlane 1 = 1 := by
  simp

/-- `halfChannelToUpperHalfPlane` fixes the left corner `-1`. -/
theorem halfChannelToUpperHalfPlane_neg_one : halfChannelToUpperHalfPlane (-1) = -1 := by
  simp

/-- `upperHalfPlaneToHalfChannel` fixes `0`. -/
theorem upperHalfPlaneToHalfChannel_zero : upperHalfPlaneToHalfChannel 0 = 0 := by
  simp [upperHalfPlaneToHalfChannel_apply, arcsin_zero]

/-- `upperHalfPlaneToHalfChannel` fixes the right corner `1`. -/
theorem upperHalfPlaneToHalfChannel_one : upperHalfPlaneToHalfChannel 1 = 1 := by
  rw [upperHalfPlaneToHalfChannel_apply, arcsin_one]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- `upperHalfPlaneToHalfChannel` fixes the left corner `-1`. -/
theorem upperHalfPlaneToHalfChannel_neg_one : upperHalfPlaneToHalfChannel (-1) = -1 := by
  rw [upperHalfPlaneToHalfChannel_apply, arcsin_neg_one]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Complex derivative of `halfChannelToUpperHalfPlane` at any `z ∈ ℂ`. -/
theorem hasDerivAt_halfChannelToUpperHalfPlane (z : ℂ) :
    HasDerivAt halfChannelToUpperHalfPlane ((π / 2 : ℂ) * cos ((π / 2 : ℂ) * z)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (π / 2 : ℂ) * w) (π / 2 : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (π / 2 : ℂ)
  have hsin : HasDerivAt (fun w : ℂ ↦ sin ((π / 2 : ℂ) * w))
      (cos ((π / 2 : ℂ) * z) * (π / 2 : ℂ)) z :=
    (hasDerivAt_sin ((π / 2 : ℂ) * z)).comp z hlin
  rw [halfChannelToUpperHalfPlane_def]
  convert hsin using 1
  ring

/-- `halfChannelToUpperHalfPlane` is entire (`Differentiable ℂ`). -/
theorem differentiable_halfChannelToUpperHalfPlane :
    Differentiable ℂ halfChannelToUpperHalfPlane :=
  fun z ↦ (hasDerivAt_halfChannelToUpperHalfPlane z).differentiableAt

private lemma cos_pi_div_two_re_pos {z : ℂ} (hx1 : -1 < z.re) (hx2 : z.re < 1) :
    0 < (cos ((π / 2 : ℂ) * z)).re := by
  rw [cos_complex_re, pi_div_two_mul_re, pi_div_two_mul_im]
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (π / 2 * z.re) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith
  exact mul_pos hc (Real.cosh_pos _)

/-- `halfChannelToUpperHalfPlane` is conformal at every point in the vertical strip
`-1 < Re z < 1` (in particular throughout `Complex.halfChannel`). -/
theorem conformalAt_halfChannelToUpperHalfPlane {z : ℂ} (hx : z.re ∈ Ioo (-1 : ℝ) 1) :
    ConformalAt halfChannelToUpperHalfPlane z := by
  have hd := hasDerivAt_halfChannelToUpperHalfPlane z
  apply hd.differentiableAt.conformalAt
  rw [hd.deriv]
  have hcos_ne : cos ((π / 2 : ℂ) * z) ≠ 0 := by
    intro h0
    have hpos := cos_pi_div_two_re_pos hx.1 hx.2
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hpi_ne : (π / 2 : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  exact mul_ne_zero hpi_ne hcos_ne

/-- `halfChannelToUpperHalfPlane` maps `Complex.halfChannel` into
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet {z : ℂ} (hz : z ∈ halfChannel) :
    halfChannelToUpperHalfPlane z ∈ upperHalfPlaneSet := by
  change 0 < (halfChannelToUpperHalfPlane z).im
  rw [im_halfChannelToUpperHalfPlane]
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (π / 2 * z.re) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hz.1.1, hz.1.2]
  have hsinh : 0 < Real.sinh (π / 2 * z.im) :=
    Real.sinh_pos_iff.mpr (by nlinarith [hz.2])
  exact mul_pos hcos hsinh

private lemma arg_mem_Ioo_of_re_pos {c : ℂ} (hc : 0 < c.re) :
    c.arg ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hc), arg_lt_pi_div_two_iff.mpr (Or.inl hc)⟩

private lemma sqrt_sq_eq_of_re_pos {c : ℂ} (hc : 0 < c.re) : sqrt (c ^ 2) = c := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_re] at hc
    exact lt_irrefl 0 hc
  have harg : c.arg ∈ Ioo (-(π / 2)) (π / 2) := arg_mem_Ioo_of_re_pos hc
  rw [sqrt, cpow_def_of_ne_zero (pow_ne_zero 2 hc0)]
  have hlog : log (c ^ 2) = (2 : ℂ) * log c := by
    have h2 : c ^ (2 : ℕ) = exp ((2 : ℂ) * log c) := by
      have hexp := exp_natCast_mul 2 (log c)
      rw [exp_log hc0] at hexp
      exact hexp.symm
    rw [h2, log_exp]
    · have him : ((2 : ℂ) * log c).im = 2 * c.arg := by simp [log_im]
      linarith [harg.1]
    · have him : ((2 : ℂ) * log c).im = 2 * c.arg := by simp [log_im]
      linarith [harg.2]
  rw [hlog]
  have hsimp : (2 : ℂ) * log c * (2 : ℂ)⁻¹ = log c := by ring
  rw [hsimp, exp_log hc0]

/-- Left-inverse identity `upperHalfPlaneToHalfChannel (halfChannelToUpperHalfPlane z) = z`
for every `z` in the vertical strip `-1 < Re z < 1` (hence on `Complex.halfChannel`). -/
theorem upperHalfPlaneToHalfChannel_halfChannelToUpperHalfPlane {z : ℂ}
    (hx : z.re ∈ Ioo (-1 : ℝ) 1) :
    upperHalfPlaneToHalfChannel (halfChannelToUpperHalfPlane z) = z := by
  set ζ : ℂ := (π / 2 : ℂ) * z
  have hcos_pos : 0 < (cos ζ).re := cos_pi_div_two_re_pos hx.1 hx.2
  have h1 : 1 - sin ζ ^ 2 = cos ζ ^ 2 := by
    have := sin_sq_add_cos_sq ζ
    linear_combination -this
  have hsqrt : sqrt (1 - sin ζ ^ 2) = cos ζ := by
    rw [h1]
    exact sqrt_sq_eq_of_re_pos hcos_pos
  have hexp : I * sin ζ + sqrt (1 - sin ζ ^ 2) = exp (I * ζ) := by
    rw [hsqrt]
    have hm := exp_mul_I ζ
    rw [mul_comm] at hm
    rw [hm]
    ring
  have him_Iζ : (I * ζ).im = π / 2 * z.re := by
    rw [show I * ζ = I * ((π / 2 : ℂ) * z) from rfl]
    simp [mul_im]
  have hpi := Real.pi_pos
  have hlog : log (exp (I * ζ)) = I * ζ := by
    apply log_exp
    · rw [him_Iζ]; nlinarith [hx.1]
    · rw [him_Iζ]; nlinarith [hx.2]
  rw [upperHalfPlaneToHalfChannel_apply, halfChannelToUpperHalfPlane_apply, arcsin_def]
  change (2 / π : ℂ) * (-I * log (I * sin ζ + sqrt (1 - sin ζ ^ 2))) = z
  rw [hexp, hlog]
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : -I * (I * ζ) = ζ := by
    calc -I * (I * ζ) = -(I * I) * ζ := by ring
      _ = ζ := by simp
  rw [hI]
  dsimp [ζ]
  field_simp [hpi_ne]

/-- For every `w : ℂ` with `0 < w.im`, `1 - w ^ 2` lies in `Complex.slitPlane`. -/
theorem one_sub_sq_mem_slitPlane_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    1 - w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hu : w.re = 0
  · left
    have hre : (1 - w ^ 2).re = 1 + w.im ^ 2 := by
      simp [sub_re, sq, mul_re, hu]
    rw [hre]
    positivity
  · right
    have him : (1 - w ^ 2).im = -(2 * w.re * w.im) := by
      simp [sub_im, sq, mul_im]
      ring
    rw [him]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hu) (ne_of_gt hw))

private lemma re_sqrt_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    0 < (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  rw [mem_slitPlane_iff] at hz
  rcases hz with hre | him
  · linarith [norm_nonneg z]
  · have hne : z ≠ 0 := by
      intro h0
      rw [h0, zero_im] at him
      exact him rfl
    have hlt : |z.re| < ‖z‖ := by
      have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
        nlinarith
      nlinarith [norm_nonneg z, abs_nonneg z.re, sq_abs z.re]
    linarith [neg_abs_le z.re]

private lemma re_sqrt_one_sub_sq_gt_im_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w.im < (sqrt (1 - w ^ 2)).re := by
  have hslit := one_sub_sq_mem_slitPlane_of_im_pos hw
  set s := sqrt (1 - w ^ 2)
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hs_re_pos : 0 < s.re := re_sqrt_pos_of_mem_slitPlane hslit
  have hre_eq : s.re ^ 2 - s.im ^ 2 = 1 - w.re ^ 2 + w.im ^ 2 := by
    have h := congr_arg re hs_sq
    simp only [sq, mul_re, sub_re, one_re] at h
    linarith
  have him_eq : s.re * s.im = -(w.re * w.im) := by
    have h := congr_arg im hs_sq
    simp only [sq, mul_im, sub_im, one_im] at h
    linarith
  have hpoly : (s.re ^ 2 - w.im ^ 2) * (s.re ^ 2 + w.re ^ 2) = s.re ^ 2 := by
    have h1 : s.re ^ 2 * s.im ^ 2 = w.re ^ 2 * w.im ^ 2 := by
      calc s.re ^ 2 * s.im ^ 2 = (s.re * s.im) ^ 2 := by ring
        _ = (-(w.re * w.im)) ^ 2 := by rw [him_eq]
        _ = w.re ^ 2 * w.im ^ 2 := by ring
    nlinarith
  have hdiff_pos : 0 < s.re ^ 2 - w.im ^ 2 := by
    by_contra hle
    push Not at hle
    have hsum_pos : 0 < s.re ^ 2 + w.re ^ 2 := by positivity
    have hprod_nonpos : (s.re ^ 2 - w.im ^ 2) * (s.re ^ 2 + w.re ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
    nlinarith [sq_pos_of_pos hs_re_pos]
  nlinarith

private lemma norm_I_mul_add_sqrt_lt_one_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    ‖I * w + sqrt (1 - w ^ 2)‖ < 1 := by
  set s := sqrt (1 - w ^ 2)
  set ξ := I * w + s
  set η := s - I * w
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
  have hprod : ξ * η = 1 := by
    dsimp [ξ, η]
    calc (I * w + s) * (s - I * w) = s ^ 2 - I ^ 2 * w ^ 2 := by ring
      _ = (1 - w ^ 2) + w ^ 2 := by rw [hs_sq, I_sq]; ring
      _ = 1 := by ring
  have hgt : w.im < s.re := re_sqrt_one_sub_sq_gt_im_of_im_pos hw
  have hs_im : s.re * s.im = -(w.re * w.im) := by
    have h := congr_arg im hs_sq
    simp only [sq, mul_im, sub_im, one_im] at h
    linarith
  have hre_ξ : ξ.re = s.re - w.im := by simp [ξ]; ring
  have him_ξ : ξ.im = s.im + w.re := by simp [ξ]; ring
  have hre_η : η.re = s.re + w.im := by simp [η]
  have him_η : η.im = s.im - w.re := by simp [η]
  have hnorm_lt : ‖ξ‖ ^ 2 < ‖η‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    rw [hre_ξ, him_ξ, hre_η, him_η]
    have hcross : s.im * w.re ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hp : 0 < s.re * (s.im * w.re) := mul_pos (lt_trans hw hgt) hpos
      have heq : s.re * (s.im * w.re) = -(w.re ^ 2 * w.im) := by
        calc s.re * (s.im * w.re) = (s.re * s.im) * w.re := by ring
          _ = -(w.re * w.im) * w.re := by rw [hs_im]
          _ = -(w.re ^ 2 * w.im) := by ring
      rw [heq] at hp
      have hnn : 0 ≤ w.re ^ 2 * w.im := mul_nonneg (sq_nonneg _) (le_of_lt hw)
      linarith
    nlinarith [mul_pos (lt_trans hw hgt) hw]
  have hmul_norm : ‖ξ‖ * ‖η‖ = 1 := by
    simpa [norm_mul] using congr_arg norm hprod
  by_contra hge
  push Not at hge
  have hη_le : ‖η‖ ≤ 1 := by
    nlinarith [norm_nonneg η]
  nlinarith [norm_nonneg ξ, norm_nonneg η]

/-- For every `w : ℂ` with `0 < w.im`, `I * w + sqrt (1 - w ^ 2)` has strictly positive real
part. -/
theorem re_I_mul_add_sqrt_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (I * w + sqrt (1 - w ^ 2)).re := by
  have hgt := re_sqrt_one_sub_sq_gt_im_of_im_pos hw
  have hre : (I * w + sqrt (1 - w ^ 2)).re = (sqrt (1 - w ^ 2)).re - w.im := by
    simp; ring
  linarith

/-- For every `w : ℂ` with `0 < w.im`, `I * w + sqrt (1 - w ^ 2)` lies in `Complex.slitPlane`. -/
theorem I_mul_add_sqrt_mem_slitPlane_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    I * w + sqrt (1 - w ^ 2) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (re_I_mul_add_sqrt_pos_of_im_pos hw))

private lemma i_mul_add_sqrt_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    I * w + sqrt (1 - w ^ 2) ≠ 0 := by
  intro h0
  have hre := re_I_mul_add_sqrt_pos_of_im_pos hw
  rw [h0, zero_re] at hre
  exact lt_irrefl 0 hre

/-- `upperHalfPlaneToHalfChannel` maps `UpperHalfPlane.upperHalfPlaneSet` into
`Complex.halfChannel`. -/
theorem upperHalfPlaneToHalfChannel_mem_halfChannel {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    upperHalfPlaneToHalfChannel w ∈ halfChannel := by
  change 0 < w.im at hw
  set ξ := I * w + sqrt (1 - w ^ 2)
  have hξ_re : 0 < ξ.re := re_I_mul_add_sqrt_pos_of_im_pos hw
  have hξ_ne : ξ ≠ 0 := i_mul_add_sqrt_ne_zero_of_im_pos hw
  have hξ_norm : ‖ξ‖ < 1 := norm_I_mul_add_sqrt_lt_one_of_im_pos hw
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have harg : ξ.arg ∈ Ioo (-(π / 2)) (π / 2) := arg_mem_Ioo_of_re_pos hξ_re
  have hlog_re : (log ξ).re < 0 := by
    rw [log_re]
    exact Real.log_neg hξ_pos hξ_norm
  have hre : (upperHalfPlaneToHalfChannel w).re = 2 / π * ξ.arg := by
    have h2pi_re : ((2 / π : ℂ)).re = 2 / π := by norm_cast
    have h2pi_im : ((2 / π : ℂ)).im = 0 := by norm_cast
    rw [upperHalfPlaneToHalfChannel_apply, arcsin_def]
    change ((2 / π : ℂ) * (-I * log ξ)).re = 2 / π * ξ.arg
    simp [mul_re, mul_im, h2pi_re, h2pi_im, log_im]
  have him : (upperHalfPlaneToHalfChannel w).im = -(2 / π * (log ξ).re) := by
    have h2pi_re : ((2 / π : ℂ)).re = 2 / π := by norm_cast
    have h2pi_im : ((2 / π : ℂ)).im = 0 := by norm_cast
    rw [upperHalfPlaneToHalfChannel_apply, arcsin_def]
    change ((2 / π : ℂ) * (-I * log ξ)).im = -(2 / π * (log ξ).re)
    simp [mul_re, mul_im, h2pi_re, h2pi_im, log_re]
  rw [mem_halfChannel_iff, hre, him]
  have hpi : 0 < π := Real.pi_pos
  have h2pi : 0 < 2 / π := div_pos two_pos hpi
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hlt : 2 / π * (-(π / 2)) < 2 / π * ξ.arg := mul_lt_mul_of_pos_left harg.1 h2pi
    have heq : 2 / π * (-(π / 2)) = -1 := by field_simp [ne_of_gt hpi]
    linarith
  · have hlt : 2 / π * ξ.arg < 2 / π * (π / 2) := mul_lt_mul_of_pos_left harg.2 h2pi
    have heq : 2 / π * (π / 2) = 1 := by field_simp [ne_of_gt hpi]
    linarith
  · have hneg : 2 / π * (log ξ).re < 0 := mul_neg_of_pos_of_neg h2pi hlog_re
    linarith

/-- Right-inverse identity `halfChannelToUpperHalfPlane (upperHalfPlaneToHalfChannel w) = w`
for every `w ∈ UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel {w : ℂ}
    (hw : w ∈ upperHalfPlaneSet) :
    halfChannelToUpperHalfPlane (upperHalfPlaneToHalfChannel w) = w := by
  change 0 < w.im at hw
  set s := sqrt (1 - w ^ 2)
  set ξ := I * w + s
  have hξ_ne : ξ ≠ 0 := i_mul_add_sqrt_ne_zero_of_im_pos hw
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg_mul : (π / 2 : ℂ) * upperHalfPlaneToHalfChannel w = -I * log ξ := by
    rw [upperHalfPlaneToHalfChannel_apply, arcsin_def]
    change (π / 2 : ℂ) * ((2 / π : ℂ) * (-I * log ξ)) = -I * log ξ
    field_simp [hpi_ne]
  rw [halfChannelToUpperHalfPlane_apply, harg_mul]
  have hexp_pos : exp ((-I * log ξ) * I) = ξ := by
    have h1 : (-I * log ξ) * I = log ξ := by
      calc (-I * log ξ) * I = -(I * I) * log ξ := by ring
        _ = log ξ := by simp
    rw [h1, exp_log hξ_ne]
  have hexp_neg : exp (-(-I * log ξ) * I) = s - I * w := by
    have hneg_eq : -(-I * log ξ) * I = -((-I * log ξ) * I) := by ring
    rw [hneg_eq, exp_neg, hexp_pos]
    have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_nat_inv_pow (1 - w ^ 2) two_ne_zero
    have hprod : ξ * (s - I * w) = 1 := by
      dsimp [ξ]
      calc (I * w + s) * (s - I * w) = s ^ 2 - I ^ 2 * w ^ 2 := by ring
        _ = (1 - w ^ 2) + w ^ 2 := by rw [hs_sq, I_sq]; ring
        _ = 1 := by ring
    exact inv_eq_of_mul_eq_one_right hprod
  rw [sin, hexp_neg, hexp_pos]
  dsimp [ξ]
  calc ((s - I * w - (I * w + s)) * I) / 2 = (-(2 * w) * (I * I)) / 2 := by ring
    _ = w := by simp

/-- `halfChannelToUpperHalfPlane` restricts to a bijection from `Complex.halfChannel` onto
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem bijOn_halfChannelToUpperHalfPlane :
    BijOn halfChannelToUpperHalfPlane halfChannel upperHalfPlaneSet := by
  refine ⟨fun z hz ↦ halfChannelToUpperHalfPlane_mem_upperHalfPlaneSet hz, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := upperHalfPlaneToHalfChannel_halfChannelToUpperHalfPlane hz₁.1
    have h2 := upperHalfPlaneToHalfChannel_halfChannelToUpperHalfPlane hz₂.1
    rw [← h1, ← h2, heq]
  · intro w hw
    exact ⟨upperHalfPlaneToHalfChannel w, upperHalfPlaneToHalfChannel_mem_halfChannel hw,
      halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hw⟩

/-- Complex derivative of `upperHalfPlaneToHalfChannel` at any `w ∈ upperHalfPlaneSet`. -/
theorem hasDerivAt_upperHalfPlaneToHalfChannel {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    HasDerivAt upperHalfPlaneToHalfChannel ((2 / π : ℂ) / sqrt (1 - w ^ 2)) w := by
  change 0 < w.im at hw
  have hslit_sq : 1 - w ^ 2 ∈ slitPlane := one_sub_sq_mem_slitPlane_of_im_pos hw
  set s := sqrt (1 - w ^ 2)
  set ξ := I * w + s
  have hξ_slit : ξ ∈ slitPlane := I_mul_add_sqrt_mem_slitPlane_of_im_pos hw
  have hξ_ne : ξ ≠ 0 := slitPlane_ne_zero hξ_slit
  have hs_ne : s ≠ 0 := by
    intro h0
    have hpos : 0 < s.re := lt_trans hw (re_sqrt_one_sub_sq_gt_im_of_im_pos hw)
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hd_inner : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * w)) w := by
    convert (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_pow 2 w) using 1
    ring
  have hd_sqrt : HasDerivAt (fun z : ℂ ↦ sqrt (1 - z ^ 2)) (-w / s) w := by
    have hcpow : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (1 - w ^ 2) ^ ((1 / 2 : ℂ) - 1) * (-(2 * w))) w :=
      hd_inner.cpow_const hslit_sq
    have h12 : (1 - w ^ 2) ^ ((1 / 2 : ℂ) - 1) = s⁻¹ := by
      have hexp : ((1 / 2 : ℂ) - 1) = -(1 / 2 : ℂ) := by ring
      rw [hexp, cpow_neg]
      simp [s, sqrt, one_div]
    convert hcpow using 1
    · ext z; simp [sqrt, one_div]
    · rw [h12]; field_simp [hs_ne]
  have hd_ξ : HasDerivAt (fun z : ℂ ↦ I * z + sqrt (1 - z ^ 2)) (I - w / s) w := by
    have hd_Iw : HasDerivAt (fun z : ℂ ↦ I * z) I w := by
      simpa using (hasDerivAt_id w).const_mul I
    convert hd_Iw.fun_add hd_sqrt using 1
    ring
  have hd_log : HasDerivAt (fun z : ℂ ↦ log (I * z + sqrt (1 - z ^ 2)))
      ((I - w / s) / ξ) w := hd_ξ.clog hξ_slit
  have hd_arcsin : HasDerivAt arcsin (1 / s) w := by
    have hmul := hd_log.const_mul (-I)
    convert hmul using 1
    · ext z; exact arcsin_def z
    · have hnum : -I * (I - w / s) = ξ / s := by
        dsimp [ξ]
        calc -I * (I - w / s) = (-(I * I) * s + I * w) / s := by field_simp [hs_ne]; ring
          _ = (I * w + s) / s := by simp [add_comm]
      calc 1 / s = (ξ / s) / ξ := by field_simp [hs_ne, hξ_ne]
        _ = (-I * (I - w / s)) / ξ := by rw [hnum]
        _ = -I * ((I - w / s) / ξ) := by ring
  have hd_psi : HasDerivAt (fun z : ℂ ↦ (2 / π : ℂ) * arcsin z)
      ((2 / π : ℂ) * (1 / s)) w := hd_arcsin.const_mul (2 / π : ℂ)
  rw [upperHalfPlaneToHalfChannel_def]
  convert hd_psi using 1
  ring

/-- `upperHalfPlaneToHalfChannel` is holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_upperHalfPlaneToHalfChannel :
    DifferentiableOn ℂ upperHalfPlaneToHalfChannel upperHalfPlaneSet :=
  fun _ hw ↦ (hasDerivAt_upperHalfPlaneToHalfChannel hw).differentiableAt.differentiableWithinAt

/-- `upperHalfPlaneToHalfChannel` is conformal at every `w ∈ UpperHalfPlane.upperHalfPlaneSet`. -/
theorem conformalAt_upperHalfPlaneToHalfChannel {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ConformalAt upperHalfPlaneToHalfChannel w := by
  have hd := hasDerivAt_upperHalfPlaneToHalfChannel hw
  apply hd.differentiableAt.conformalAt
  rw [hd.deriv]
  change 0 < w.im at hw
  have hs_ne : sqrt (1 - w ^ 2) ≠ 0 := by
    intro h0
    have hpos : 0 < (sqrt (1 - w ^ 2)).re :=
      lt_trans hw (re_sqrt_one_sub_sq_gt_im_of_im_pos hw)
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have h2pi_ne : (2 / π : ℂ) ≠ 0 :=
    div_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero h2pi_ne hs_ne

/-- High-ordinate exponential asymptotic of `halfChannelToUpperHalfPlane` along any vertical line
`x + i y` as `y → +∞`:
`exp (-(π / 2) y) * halfChannelToUpperHalfPlane (x + I * y) → (I / 2) * exp (-I * (π / 2) * x)`. -/
theorem tendsto_halfChannelToUpperHalfPlane_mul_exp (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (Real.exp (-(π / 2 * y)) : ℂ) *
      halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I))
      atTop (𝓝 ((I / 2) * exp (-I * (π / 2 : ℂ) * (x : ℂ)))) := by
  have hrewrite : (fun y : ℝ ↦ (Real.exp (-(π / 2 * y)) : ℂ) *
      halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ (exp (-I * (π / 2 : ℂ) * (x : ℂ)) -
        exp (I * (π / 2 : ℂ) * (x : ℂ)) * (Real.exp (-(π * y)) : ℂ)) * I / 2 := by
    ext y
    rw [halfChannelToUpperHalfPlane_apply, sin, ofReal_exp, ofReal_exp]
    have h1 : -((π / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * I)) * I =
        -I * (π / 2 : ℂ) * (x : ℂ) + ((π / 2 * y : ℝ) : ℂ) := by
      push_cast
      calc -((π : ℂ) / 2 * ((x : ℂ) + (y : ℂ) * I)) * I
          = -I * ((π : ℂ) / 2) * (x : ℂ) - (π : ℂ) / 2 * (y : ℂ) * (I * I) := by ring
        _ = -I * ((π : ℂ) / 2) * (x : ℂ) + (π : ℂ) / 2 * (y : ℂ) := by simp
    have h2 : ((π / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * I)) * I =
        I * (π / 2 : ℂ) * (x : ℂ) + ((-(π / 2 * y) : ℝ) : ℂ) := by
      push_cast
      calc ((π : ℂ) / 2 * ((x : ℂ) + (y : ℂ) * I)) * I
          = I * ((π : ℂ) / 2) * (x : ℂ) + (π : ℂ) / 2 * (y : ℂ) * (I * I) := by ring
        _ = I * ((π : ℂ) / 2) * (x : ℂ) + -((π : ℂ) / 2 * (y : ℂ)) := by simp
    rw [h1, h2, exp_add, exp_add]
    have hexp_cancel : exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((π / 2 * y : ℝ) : ℂ) = 1 := by
      rw [← exp_add]; push_cast; simp
    have hexp_double : exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((-(π / 2 * y) : ℝ) : ℂ) =
        exp ((-(π * y) : ℝ) : ℂ) := by
      rw [← exp_add]; congr 1; push_cast; ring
    calc exp ((-(π / 2 * y) : ℝ) : ℂ) *
        ((exp (-I * (π / 2 : ℂ) * (x : ℂ)) * exp ((π / 2 * y : ℝ) : ℂ) -
          exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp ((-(π / 2 * y) : ℝ) : ℂ)) * I / 2)
        = (exp (-I * (π / 2 : ℂ) * (x : ℂ)) *
            (exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((π / 2 * y : ℝ) : ℂ)) -
          exp (I * (π / 2 : ℂ) * (x : ℂ)) *
            (exp ((-(π / 2 * y) : ℝ) : ℂ) * exp ((-(π / 2 * y) : ℝ) : ℂ))) * I / 2 := by ring
      _ = (exp (-I * (π / 2 : ℂ) * (x : ℂ)) -
          exp (I * (π / 2 : ℂ) * (x : ℂ)) * exp ((-(π * y) : ℝ) : ℂ)) * I / 2 := by
        rw [hexp_cancel, hexp_double, mul_one]
  rw [hrewrite]
  have hlim_real : Tendsto (fun y : ℝ ↦ Real.exp (-(π * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id))
  have hlim_cplx : Tendsto (fun y : ℝ ↦ ((Real.exp (-(π * y))) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (continuous_ofReal.tendsto (0 : ℝ)).comp hlim_real
  have hlim_sub : Tendsto (fun y : ℝ ↦
      (exp (-I * (π / 2 : ℂ) * (x : ℂ)) -
        exp (I * (π / 2 : ℂ) * (x : ℂ)) * (Real.exp (-(π * y)) : ℂ)) * I / 2)
      atTop
      (𝓝 (((exp (-I * (π / 2 : ℂ) * (x : ℂ)) -
        exp (I * (π / 2 : ℂ) * (x : ℂ)) * 0) * I) / 2)) :=
    ((tendsto_const_nhds.sub (hlim_cplx.const_mul _)).mul_const I).div_const 2
  convert hlim_sub using 2
  ring

end Complex

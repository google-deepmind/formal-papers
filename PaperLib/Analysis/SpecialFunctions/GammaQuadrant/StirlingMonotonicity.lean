module

public import PaperLib.Analysis.SpecialFunctions.GammaQuadrant.DigammaQuadrant

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Directional Monotonicity and Right Half-Plane Stirling Limits for Gamma

Building on `PaperLib.Analysis.SpecialFunctions.GammaQuadrant.DigammaQuadrant`, this module
establishes exact horizontal and vertical derivatives and strict monotonicity properties of
`‖Complex.Gamma‖` and `(TauCeti.logGamma ·).im` in the right half-plane, together with explicit
right half-plane Stirling bounds and asymptotic limits along vertical and horizontal lines.

## Main declarations

* `Complex.hasDerivAt_logGamma_re`, `Complex.hasDerivAt_logGamma_im`,
  `Complex.hasDerivAt_log_norm_Gamma_re`, `Complex.hasDerivAt_log_norm_Gamma_im`,
  `Complex.hasDerivAt_im_logGamma_re`,
  `Complex.hasDerivAt_norm_Gamma_im`, `Complex.hasDerivAt_norm_Gamma_re`:
  exact horizontal and vertical partial derivatives of `TauCeti.logGamma`, `Real.log ‖Γ‖`,
  `(TauCeti.logGamma ·).im`, and `‖Γ‖` for `x > 0`.
* `Complex.deriv_norm_Gamma_im_neg`, `Complex.deriv_norm_Gamma_re_pos`,
  `Complex.strictAntiOn_norm_Gamma_im`, `Complex.strictMonoOn_norm_Gamma_re`,
  `Complex.strictMonoOn_norm_Gamma_re_Ici`, `Complex.strictMonoOn_im_logGamma_im`,
  `Complex.strictMonoOn_im_logGamma_re`, `Complex.im_logGamma_pos_of_gammaMinPos_le`,
  `Complex.tendsto_im_logGamma_im_atTop`:
  strict directional monotonicity of `‖Γ‖` and `(TauCeti.logGamma ·).im`, positivity of
  `(TauCeti.logGamma ·).im` on `{z | Real.gammaMinPos ≤ z.re ∧ 0 < z.im}`, and vertical divergence.
* `Complex.norm_Gamma_stirling_bounds_of_re_pos`,
  `Complex.tendsto_norm_Gamma_mul_rpow_im_atTop`, `Complex.tendsto_norm_Gamma_im_atTop`,
  `Complex.tendsto_norm_Gamma_div_exp_re_atTop`, `Complex.tendsto_norm_Gamma_re_atTop`,
  `Complex.tendsto_Gamma_div_im_atTop`, `Complex.tendsto_norm_Gamma_div_re_atTop`:
  explicit Stirling bounds on `{z | 0 < z.re}`, vertical super-polynomial decay, horizontal
  super-exponential growth, and quotient limits against power-law bounded functions.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace Complex

section PartialDerivativesAndMonotonicity

private theorem nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_mul_I_mem_slitPlane {x y : ℝ} (hx : 0 < x) :
    (x : ℂ) + (y : ℂ) * I ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))

/-- Horizontal derivative of `TauCeti.logGamma` in the right half-plane. -/
theorem hasDerivAt_logGamma_re {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.logGamma ((t : ℂ) + (y : ℂ) * I))
      (digamma ((x : ℂ) + (y : ℂ) * I)) x := by
  have hslit := add_mul_I_mem_slitPlane (y := y) hx
  have hL : HasDerivAt TauCeti.logGamma (digamma ((x : ℂ) + (y : ℂ) * I))
      ((x : ℂ) + (y : ℂ) * I) := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).comp_ofReal).add_const ((y : ℂ) * I)
  simpa only [Function.comp_def, mul_one] using hL.comp x hin

/-- Vertical derivative of `TauCeti.logGamma` in the right half-plane. -/
theorem hasDerivAt_logGamma_im {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.logGamma ((x : ℂ) + (t : ℂ) * I))
      (digamma ((x : ℂ) + (y : ℂ) * I) * I) y := by
  have hslit := add_mul_I_mem_slitPlane (y := y) hx
  have hL : HasDerivAt TauCeti.logGamma (digamma ((x : ℂ) + (y : ℂ) * I))
      ((x : ℂ) + (y : ℂ) * I) := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
    simpa using (((hasDerivAt_id (y : ℂ)).comp_ofReal).mul_const I).const_add (x : ℂ)
  exact hL.comp y hin

/-- Horizontal derivative of `Real.log ‖Complex.Gamma (t + y * I)‖` for `x > 0`. -/
theorem hasDerivAt_log_norm_Gamma_re {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖Gamma ((t : ℂ) + (y : ℂ) * I)‖)
      (digamma ((x : ℂ) + (y : ℂ) * I)).re x := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_logGamma_re (y := y) hx)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  exact (TauCeti.logGamma_re (add_mul_I_mem_slitPlane (y := y) ht)).symm

/-- Vertical derivative of `Real.log ‖Complex.Gamma (x + t * I)‖` for `x > 0`. -/
theorem hasDerivAt_log_norm_Gamma_im {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖)
      (-(digamma ((x : ℂ) + (y : ℂ) * I)).im) y := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_logGamma_im (y := y) hx)
  have hd' : HasDerivAt (fun t : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (t : ℂ) * I)).re)
      (-(digamma ((x : ℂ) + (y : ℂ) * I)).im) y := by
    simpa only [Function.comp_def, reCLM_apply, mul_I_re] using hd
  refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  exact (TauCeti.logGamma_re (add_mul_I_mem_slitPlane (y := t) hx)).symm

/-- Horizontal derivative of `(TauCeti.logGamma (t + y * I)).im` for `x > 0`. -/
theorem hasDerivAt_im_logGamma_re {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (TauCeti.logGamma ((t : ℂ) + (y : ℂ) * I)).im)
      (digamma ((x : ℂ) + (y : ℂ) * I)).im x := by
  simpa only [Function.comp_def, imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_logGamma_re (y := y) hx)

/-- Vertical derivative of `‖Complex.Gamma (x + t * I)‖` for `x > 0`. -/
theorem hasDerivAt_norm_Gamma_im {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖)
      (-‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ * (digamma ((x : ℂ) + (y : ℂ) * I)).im) y := by
  have hexp := (hasDerivAt_log_norm_Gamma_im (y := y) hx).exp
  have hgn (t : ℝ) : 0 < ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos (by simpa using hx)))
  refine (hexp.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Real.exp_log (hgn t)).symm)).congr_deriv ?_
  rw [Real.exp_log (hgn y)]
  ring

/-- Horizontal derivative of `‖Complex.Gamma (t + y * I)‖` for `x > 0`. -/
theorem hasDerivAt_norm_Gamma_re {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ ‖Gamma ((t : ℂ) + (y : ℂ) * I)‖)
      (‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ * (digamma ((x : ℂ) + (y : ℂ) * I)).re) x := by
  have hexp := (hasDerivAt_log_norm_Gamma_re (y := y) hx).exp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have hgn : 0 < ‖Gamma ((t : ℂ) + (y : ℂ) * I)‖ :=
      norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos (z := (t : ℂ) + (y : ℂ) * I)
        (by simpa using ht)))
    exact (Real.exp_log hgn).symm
  · have hgn : 0 < ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ :=
      norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos (z := (x : ℂ) + (y : ℂ) * I)
        (by simpa using hx)))
    rw [Real.exp_log hgn]

/-- For fixed `x > 0` and `y > 0`, the vertical derivative of `‖Complex.Gamma‖` is strictly
negative. -/
theorem deriv_norm_Gamma_im_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t : ℝ ↦ ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖) y < 0 := by
  rw [(hasDerivAt_norm_Gamma_im hx).deriv]
  have hgn : 0 < ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos (by simpa using hx)))
  have him : 0 < (digamma ((x : ℂ) + (y : ℂ) * I)).im := digamma_im_pos hx hy
  nlinarith

/-- For fixed `y ≠ 0` and `x ≥ Real.gammaMinPos`, the horizontal derivative of `‖Complex.Gamma‖`
is strictly positive. -/
theorem deriv_norm_Gamma_re_pos {x y : ℝ} (hx : Real.gammaMinPos ≤ x) (hy : y ≠ 0) :
    0 < deriv (fun t : ℝ ↦ ‖Gamma ((t : ℂ) + (y : ℂ) * I)‖) x := by
  have hxpos : 0 < x := Real.gammaMinPos_pos.trans_le hx
  rw [(hasDerivAt_norm_Gamma_re hxpos).deriv]
  have hgn : 0 < ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos (by simpa using hxpos)))
  exact mul_pos hgn (digamma_re_pos_of_gammaMinPos_le hx hy)

/-- For fixed `x > 0`, `y ↦ ‖Complex.Gamma (x + y * I)‖` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_norm_Gamma_im {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun y : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun y _ ↦ (hasDerivAt_norm_Gamma_im hx).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact deriv_norm_Gamma_im_neg hx hy

/-- For fixed `y ≠ 0`, `x ↦ ‖Complex.Gamma (x + y * I)‖` is strictly increasing on
`[Real.gammaMinPos, ∞)`. -/
theorem strictMonoOn_norm_Gamma_re {y : ℝ} (hy : y ≠ 0) :
    StrictMonoOn (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) (Ici Real.gammaMinPos) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici Real.gammaMinPos)
    (fun x hx ↦ (hasDerivAt_norm_Gamma_re
      (Real.gammaMinPos_pos.trans_le hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_norm_Gamma_re_pos hx.le hy

/-- Along any horizontal line `y > 0` in the upper half-plane, `x ↦ ‖Complex.Gamma (x + y * I)‖`
is strictly increasing on `[Real.gammaMinPos, ∞)`. -/
theorem strictMonoOn_norm_Gamma_re_Ici {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) (Ici Real.gammaMinPos) :=
  strictMonoOn_norm_Gamma_re hy.ne'

/-- For fixed `x ≥ Real.gammaMinPos`, `y ↦ (TauCeti.logGamma (x + y * I)).im` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_im_logGamma_im {x : ℝ} (hx : Real.gammaMinPos ≤ x) :
    StrictMonoOn (fun y : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im) (Ici 0) := by
  have hxpos : 0 < x := Real.gammaMinPos_pos.trans_le hx
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun y _ ↦ (TauCeti.hasDerivAt_im_logGamma_ofReal_add_mul_I
      (add_mul_I_mem_slitPlane hxpos)).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(TauCeti.hasDerivAt_im_logGamma_ofReal_add_mul_I (add_mul_I_mem_slitPlane hxpos)).deriv]
  exact digamma_re_pos_of_gammaMinPos_le hx (ne_of_gt hy)

/-- For fixed `y > 0`, `x ↦ (TauCeti.logGamma (x + y * I)).im` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_im_logGamma_re {y : ℝ} (hy : 0 < y) :
    StrictMonoOn (fun x : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_im_logGamma_re hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_im_logGamma_re hx).deriv]
  exact digamma_im_pos hx hy

/-- For `x ≥ Real.gammaMinPos` and `y > 0`, `(TauCeti.logGamma (x + y * I)).im > 0`. -/
theorem im_logGamma_pos_of_gammaMinPos_le {x y : ℝ} (hx : Real.gammaMinPos ≤ x) (hy : 0 < y) :
    0 < (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im := by
  have h0 : (TauCeti.logGamma ((x : ℂ) + (0 : ℝ) * I)).im = 0 := by
    simp [TauCeti.logGamma_ofReal (Real.gammaMinPos_pos.trans_le hx)]
  rw [← h0]
  exact strictMonoOn_im_logGamma_im hx (le_refl 0) hy.le hy

/-- For fixed `x ≥ Real.gammaMinPos`, `(TauCeti.logGamma (x + y * I)).im → +∞` as `y → +∞`. -/
theorem tendsto_im_logGamma_im_atTop {x : ℝ} (hx : Real.gammaMinPos ≤ x) :
    Tendsto (fun y : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (y : ℂ) * I)).im) atTop atTop := by
  have hxpos : 0 < x := Real.gammaMinPos_pos.trans_le hx
  set c : ℝ := 1 / (2 * x)
  have hc : 0 < c := by positivity
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop
      ((TauCeti.logGamma ((x : ℂ) + (x : ℂ) * I)).im - c * x)
      (tendsto_id.const_mul_atTop hc))
  filter_upwards [eventually_ge_atTop x] with y hy
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun u : ℝ ↦ (TauCeti.logGamma ((x : ℂ) + (u : ℂ) * I)).im)
      (fun u : ℝ ↦ (digamma ((x : ℂ) + (u : ℂ) * I)).re) hlt
      (fun u _ ↦ (TauCeti.hasDerivAt_im_logGamma_ofReal_add_mul_I
        (add_mul_I_mem_slitPlane hxpos)).continuousAt.continuousWithinAt)
      (fun u _ ↦ TauCeti.hasDerivAt_im_logGamma_ofReal_add_mul_I (add_mul_I_mem_slitPlane hxpos))
    have ht_ge : x ≤ t := ht.1.le
    have hdig_nn : 0 ≤ Real.digamma x := (Real.digamma_nonneg_iff_gammaMinPos_le hxpos).mpr hx
    have hfrac : c ≤ t ^ 2 / (x * (x ^ 2 + t ^ 2)) := by
      dsimp only [c]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : x ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    have hderiv_ge : c ≤ (digamma ((x : ℂ) + (t : ℂ) * I)).re := by
      linarith [real_digamma_add_le_digamma_re (y := t) hxpos]
    have hsub : 0 < y - x := by linarith
    rw [eq_div_iff hsub.ne'] at hslope
    simp only [id_eq]
    nlinarith

end PartialDerivativesAndMonotonicity

section StirlingAndLimits

/-- Explicit two-sided Stirling bounds on the right half-plane for `‖z‖ ≥ 2`:
`√(2π) / e * ‖z‖ ^ (Re z - 1/2) * exp (-Im z * arg z - Re z) ≤ ‖Γ(z)‖ ≤
e * √(2π) * ‖z‖ ^ (Re z - 1/2) * exp (-Im z * arg z - Re z)`. -/
theorem norm_Gamma_stirling_bounds_of_re_pos {z : ℂ} (hz : 0 < z.re) (hnorm : 2 ≤ ‖z‖) :
    Real.sqrt (2 * Real.pi) / Real.exp 1 * ‖z‖ ^ (z.re - 1 / 2) *
        Real.exp (-z.im * z.arg - z.re) ≤ ‖Gamma z‖ ∧
      ‖Gamma z‖ ≤ Real.exp 1 * Real.sqrt (2 * Real.pi) * ‖z‖ ^ (z.re - 1 / 2) *
        Real.exp (-z.im * z.arg - z.re) := by
  have hgn : 0 < ‖Gamma z‖ := norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos hz))
  have hzpos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have herr : |Real.log ‖Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)| ≤ 1 := by
    rw [← TauCeti.stirlingRemainder_re (mem_slitPlane_iff.mpr (Or.inl hz))]
    calc |(TauCeti.stirlingRemainder z).re|
        ≤ ‖TauCeti.stirlingRemainder z‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / (6 * ‖z‖) := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz.le hz0).le
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  have hmain : Real.exp ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
      Real.log (2 * Real.pi) / 2) =
      Real.sqrt (2 * Real.pi) * ‖z‖ ^ (z.re - 1 / 2) * Real.exp (-z.im * z.arg - z.re) := by
    rw [Real.rpow_def_of_pos hzpos, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  constructor
  · have h := Real.exp_le_exp.mpr (show ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
        Real.log (2 * Real.pi) / 2) - 1 ≤ Real.log ‖Gamma z‖ by linarith)
    rw [Real.exp_sub, hmain, Real.exp_log hgn] at h
    calc Real.sqrt (2 * Real.pi) / Real.exp 1 * ‖z‖ ^ (z.re - 1 / 2) *
          Real.exp (-z.im * z.arg - z.re)
        = Real.sqrt (2 * Real.pi) * ‖z‖ ^ (z.re - 1 / 2) *
            Real.exp (-z.im * z.arg - z.re) / Real.exp 1 := by ring
      _ ≤ ‖Gamma z‖ := h
  · have h := Real.exp_le_exp.mpr (show Real.log ‖Gamma z‖ ≤
        ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
          Real.log (2 * Real.pi) / 2) + 1 by linarith)
    rw [Real.exp_add, hmain, Real.exp_log hgn] at h
    linarith

/-- Vertical super-polynomial decay: for every `x, d ∈ ℝ`,
`‖Complex.Gamma (x + y * I)‖ * y ^ d → 0` as `y → +∞`. -/
theorem tendsto_norm_Gamma_mul_rpow_im_atTop (x d : ℝ) :
    Tendsto (fun y : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ * y ^ d) atTop (𝓝 0) := by
  obtain ⟨_, c₂, _, hc₂, hbounds⟩ := exists_vertical_Gamma_bounds x
  have hdecay : Tendsto (fun y : ℝ ↦ c₂ * (y ^ (x - 1 / 2 + d) * Real.exp (-(Real.pi / 2) * y)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ (x - 1 / 2 + d) * Real.exp (-(Real.pi / 2) * y))
        atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (x - 1 / 2 + d)
        (Real.pi / 2) (by positivity)
    simpa using h0.const_mul c₂
  refine squeeze_zero' ?_ ?_ hdecay
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hypos : 0 < y := by linarith
    have habs : 1 ≤ |y| := by rwa [abs_of_pos hypos]
    have hhi := (hbounds y habs).2
    rw [abs_of_pos hypos] at hhi
    calc ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ * y ^ d
        ≤ c₂ * y ^ (x - 1 / 2) * Real.exp (-Real.pi * y / 2) * y ^ d := by gcongr
      _ = c₂ * (y ^ (x - 1 / 2) * y ^ d * Real.exp (-(Real.pi / 2) * y)) := by
          rw [show -Real.pi * y / 2 = -(Real.pi / 2) * y by ring]; ring
      _ = c₂ * (y ^ (x - 1 / 2 + d) * Real.exp (-(Real.pi / 2) * y)) := by
          rw [← Real.rpow_add hypos]

/-- For every `x ∈ ℝ`, `‖Complex.Gamma (x + y * I)‖ → 0` as `y → +∞`. -/
theorem tendsto_norm_Gamma_im_atTop (x : ℝ) :
    Tendsto (fun y : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) atTop (𝓝 0) := by
  simpa using tendsto_norm_Gamma_mul_rpow_im_atTop x 0

/-- Horizontal super-exponential growth: for every `y, c ∈ ℝ`,
`‖Complex.Gamma (x + y * I)‖ / Real.exp (c * x) → +∞` as `x → +∞`. -/
theorem tendsto_norm_Gamma_div_exp_re_atTop (y c : ℝ) :
    Tendsto (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ / Real.exp (c * x)) atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ x - (|y| * (Real.pi / 2) + 1 - Real.log (2 * Real.pi) / 2))
      atTop atTop := tendsto_atTop_add_const_right atTop _ tendsto_id
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hlin)
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp (2 * |c| + 4)))] with x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp (2 * |c| + 4) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlogx : 2 * |c| + 4 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hlogx_pos : 0 < Real.log x := by linarith [abs_nonneg c]
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hzre : 0 < z.re := by simpa [z] using hxpos
  have hxz : x ≤ ‖z‖ := by simpa [z, abs_of_pos hxpos] using Complex.abs_re_le_norm z
  have hnorm2 : 2 ≤ ‖z‖ := hx2.trans hxz
  have hzpos : 0 < ‖z‖ := by linarith
  have hlog_ge : Real.log x ≤ Real.log ‖z‖ := Real.log_le_log hxpos hxz
  have hst : -1 ≤ Real.log ‖Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2) := by
    have herr : |Real.log ‖Gamma z‖ -
        ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
          Real.log (2 * Real.pi) / 2)| ≤ 1 := by
      rw [← TauCeti.stirlingRemainder_re (mem_slitPlane_iff.mpr (Or.inl hzre))]
      have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
      calc |(TauCeti.stirlingRemainder z).re|
          ≤ ‖TauCeti.stirlingRemainder z‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / (6 * ‖z‖) := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hzre.le hz0).le
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact (abs_le.mp herr).1
  have harg : |z.arg| ≤ Real.pi / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)).le
  have hyarg : y * z.arg ≤ |y| * (Real.pi / 2) := by
    calc y * z.arg ≤ |y * z.arg| := le_abs_self _
      _ = |y| * |z.arg| := abs_mul y z.arg
      _ ≤ |y| * (Real.pi / 2) := mul_le_mul_of_nonneg_left harg (abs_nonneg y)
  have hgn : 0 < ‖Gamma z‖ := norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_re_pos hzre))
  have hcx : c * x ≤ |c| * x := by nlinarith [le_abs_self c]
  have hmain_ge : x - (|y| * (Real.pi / 2) + 1 - Real.log (2 * Real.pi) / 2) ≤
      Real.log ‖Gamma z‖ - c * x := by
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    rw [hre, him] at hst
    have hhalf : (x - 1 / 2) * Real.log x ≤ (x - 1 / 2) * Real.log ‖z‖ :=
      mul_le_mul_of_nonneg_left hlog_ge (by linarith)
    nlinarith
  have hexp := Real.exp_le_exp.mpr hmain_ge
  nth_rw 2 [Real.exp_sub] at hexp
  rw [Real.exp_log hgn] at hexp
  exact hexp

/-- For every `y ∈ ℝ`, `‖Complex.Gamma (x + y * I)‖ → +∞` as `x → +∞`. -/
theorem tendsto_norm_Gamma_re_atTop (y : ℝ) :
    Tendsto (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) atTop atTop := by
  simpa using tendsto_norm_Gamma_div_exp_re_atTop y 0

/-- Vertical quotient decay against any function with a power-law lower bound (in particular, any
nonzero algebraic function). -/
theorem tendsto_Gamma_div_im_atTop {A : ℂ → ℂ} {c d : ℝ} (hc : 0 < c) (x : ℝ)
    (hA : ∀ᶠ y : ℝ in atTop, c * ‖(x : ℂ) + (y : ℂ) * I‖ ^ d ≤ ‖A ((x : ℂ) + (y : ℂ) * I)‖) :
    Tendsto (fun y : ℝ ↦ Gamma ((x : ℂ) + (y : ℂ) * I) / A ((x : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun y : ℝ ↦ (c⁻¹ * (2 : ℝ) ^ max (-d) 0) *
      (‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ * y ^ (-d))) atTop (𝓝 0) := by
    simpa using (tendsto_norm_Gamma_mul_rpow_im_atTop x (-d)).const_mul
      (c⁻¹ * (2 : ℝ) ^ max (-d) 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [hA, eventually_ge_atTop (max 1 |x|)] with y hAy hy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyx : |x| ≤ y := (le_max_right _ _).trans hy
  have hypos : 0 < y := by linarith
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_lo : y ≤ ‖z‖ := by simpa [z, abs_of_pos hypos] using Complex.abs_im_le_norm z
  have hz_hi : ‖z‖ ≤ 2 * y := by
    have h1 := norm_add_le (x : ℂ) ((y : ℂ) * I)
    simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one, abs_of_pos hypos] at h1
    linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hrpow : ‖z‖ ^ (-d) ≤ (2 : ℝ) ^ max (-d) 0 * y ^ (-d) := by
    rcases le_total 0 (-d) with hd | hd
    · rw [max_eq_left hd]
      calc ‖z‖ ^ (-d) ≤ (2 * y) ^ (-d) := Real.rpow_le_rpow hzpos.le hz_hi hd
        _ = (2 : ℝ) ^ (-d) * y ^ (-d) := Real.mul_rpow zero_le_two hypos.le
    · rw [max_eq_right hd, Real.rpow_zero, one_mul]
      exact Real.rpow_le_rpow_of_nonpos hypos hz_lo hd
  rw [norm_div]
  calc ‖Gamma z‖ / ‖A z‖
      ≤ ‖Gamma z‖ / (c * ‖z‖ ^ d) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc (Real.rpow_pos_of_pos hzpos d)) hAy
    _ = c⁻¹ * ‖Gamma z‖ * ‖z‖ ^ (-d) := by
        rw [Real.rpow_neg hzpos.le, div_eq_mul_inv, mul_inv]; ring
    _ ≤ c⁻¹ * ‖Gamma z‖ * ((2 : ℝ) ^ max (-d) 0 * y ^ (-d)) := by gcongr
    _ = (c⁻¹ * (2 : ℝ) ^ max (-d) 0) * (‖Gamma z‖ * y ^ (-d)) := by ring

/-- Horizontal quotient divergence against any eventually nonzero function with a power-law upper
bound (in particular, any nonzero algebraic function). -/
theorem tendsto_norm_Gamma_div_re_atTop {A : ℂ → ℂ} {C d : ℝ} (y : ℝ)
    (hA : ∀ᶠ x : ℝ in atTop, ‖A ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * ‖(x : ℂ) + (y : ℂ) * I‖ ^ d)
    (hAne : ∀ᶠ x : ℝ in atTop, A ((x : ℂ) + (y : ℂ) * I) ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I) / A ((x : ℂ) + (y : ℂ) * I)‖)
      atTop atTop := by
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M : ℝ := C' * (2 : ℝ) ^ max d 0
  have hM : 0 < M := by positivity
  have hexp_ge : ∀ᶠ x : ℝ in atTop, x ^ max d 0 ≤ Real.exp (max d 0 * x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
    rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.mpr (by nlinarith [le_max_right d 0])
  have hlim : Tendsto (fun x : ℝ ↦ M⁻¹ * (‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ /
      Real.exp (max d 0 * x))) atTop atTop :=
    (tendsto_norm_Gamma_div_exp_re_atTop y (max d 0)).const_mul_atTop (inv_pos.mpr hM)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hA, hAne, hexp_ge, eventually_ge_atTop (max 1 |y|)] with x hAx hAne_x hexp hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxy : |y| ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_lo : 1 ≤ ‖z‖ := hx1.trans (by simpa [z, abs_of_pos hxpos] using Complex.abs_re_le_norm z)
  have hz_hi : ‖z‖ ≤ 2 * x := by
    have h1 := norm_add_le (x : ℂ) ((y : ℂ) * I)
    simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one, abs_of_pos hxpos] at h1
    linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hApos : 0 < ‖A z‖ := norm_pos_iff.mpr hAne_x
  have hA_le : ‖A z‖ ≤ M * Real.exp (max d 0 * x) := by
    calc ‖A z‖ ≤ C * ‖z‖ ^ d := hAx
      _ ≤ C' * ‖z‖ ^ d := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hzpos.le _)
      _ ≤ C' * ‖z‖ ^ max d 0 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz_lo (le_max_left _ _))
            hC'.le
      _ ≤ C' * (2 * x) ^ max d 0 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hzpos.le hz_hi (le_max_right _ _)) hC'.le
      _ = M * x ^ max d 0 := by rw [Real.mul_rpow zero_le_two hxpos.le]; dsimp only [M]; ring
      _ ≤ M * Real.exp (max d 0 * x) := mul_le_mul_of_nonneg_left hexp hM.le
  rw [norm_div]
  calc M⁻¹ * (‖Gamma z‖ / Real.exp (max d 0 * x))
      = ‖Gamma z‖ / (M * Real.exp (max d 0 * x)) := by field_simp [hM.ne', (Real.exp_pos _).ne']
    _ ≤ ‖Gamma z‖ / ‖A z‖ := div_le_div_of_nonneg_left (norm_nonneg _) hApos hA_le

end StirlingAndLimits

end Complex

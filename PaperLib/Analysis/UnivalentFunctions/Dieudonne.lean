module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Dieudonné's Lemma, Disc Möbius Real-Part Bounds, and Exponential Schwarz Estimates

This module establishes sharp real-part bounds for the Cayley–Carathéodory Möbius map
`z ↦ (1 + z) / (1 - z)` on `Metric.ball (0 : ℂ) 1` with radial sharpness evaluations, Dieudonné's
derivative-difference inequality (Dieudonné, 1931) for the Schwarz class `Complex.IsSchwarzMap`
together with equality witnesses, and norm and real-part bounds for `Complex.exp ∘ ω` along
Schwarz maps `ω`.

## Main declarations

- `Complex.re_one_add_div_one_sub_eq`, `Complex.re_one_add_div_one_sub_ge`,
  `Complex.re_one_add_div_one_sub_ge_of_eq`, `Complex.re_one_add_div_one_sub_le`,
  `Complex.re_one_add_div_one_sub_neg_ofReal`, `Complex.re_one_add_div_one_sub_ofReal`:
  Poisson-kernel formula, Harnack–Riesz lower and upper bounds, and radial sharpness evaluations
  for `z ↦ ((1 + z) / (1 - z)).re` on `Metric.ball (0 : ℂ) 1`.
- `Complex.IsSchwarzMap.norm_mul_deriv_sub_le`,
  `Complex.IsSchwarzMap.norm_mul_deriv_sub_le_of_eq`, `Complex.IsSchwarzMap.re_mul_deriv_le`,
  `Complex.isSchwarzMap_neg_id`, `Complex.norm_mul_deriv_sub_neg_id`,
  `Complex.isSchwarzMap_sq`, `Complex.norm_mul_deriv_sub_sq_ofReal`: Dieudonné's lemma for Schwarz
  maps, its real-part specialization, and equality witnesses `-id` and `fun z ↦ z ^ 2`.
- `Complex.isNormalizedCaratheodory_exp`, `Complex.norm_exp_comp_schwarz_bounds`,
  `Complex.re_exp_comp_schwarz_ge`, `Complex.re_exp_comp_schwarz_le`: membership of `Complex.exp`
  in `Complex.IsNormalizedCaratheodory` and sharp norm and real-part bounds for `Complex.exp ∘ ω`.

## References

* Pradip Das, Nabadwip Sarkar, *Radii of Concavity for Subclasses of Univalent Functions
  Associated with the Exponential Mapping*, arXiv:2609.26154 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Metric Set

namespace Complex

/-! ### Unit-disc Möbius / Cayley–Carathéodory real-part bounds -/

section CayleyMoebiusBounds

/-- Exact real-part formula for the Cayley–Carathéodory Möbius map: for every `z ≠ 1`,
`((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2`. -/
theorem re_one_add_div_one_sub_eq {z : ℂ} (hz : z ≠ 1) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hns : normSq (1 - z) ≠ 0 := (normSq_pos.mpr h1z).ne'
  rw [div_re, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  field_simp [hns]
  simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
  ring

/-- Sharp lower bound for the Cayley–Carathéodory Möbius map on `Metric.ball (0 : ℂ) 1`:
`(1 - ‖z‖) / (1 + ‖z‖) ≤ ((1 + z) / (1 - z)).re`. -/
theorem re_one_add_div_one_sub_ge {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ ((1 + z) / (1 - z)).re := by
  have h := (isNormalizedCaratheodory_iff.mp
    isNormalizedCaratheodory_cayleyCaratheodoryKernel).1.re_zero_mul_one_sub_div_one_add_le_re hz
  rw [cayleyCaratheodoryKernel_zero, cayleyCaratheodoryKernel_apply, one_re, one_mul] at h
  exact h

/-- Radial lower bound for the Cayley–Carathéodory Möbius map: whenever `r < 1` and `‖z‖ = r`,
`(1 - r) / (1 + r) ≤ ((1 + z) / (1 - z)).re`. -/
theorem re_one_add_div_one_sub_ge_of_eq {r : ℝ} {z : ℂ} (hr : r < 1) (hz : ‖z‖ = r) :
    (1 - r) / (1 + r) ≤ ((1 + z) / (1 - z)).re := by
  rw [← hz]
  exact re_one_add_div_one_sub_ge (by rw [mem_ball_zero_iff, hz]; exact hr)

/-- Sharp upper bound for the Cayley–Carathéodory Möbius map on `Metric.ball (0 : ℂ) 1`:
`((1 + z) / (1 - z)).re ≤ (1 + ‖z‖) / (1 - ‖z‖)`. -/
theorem re_one_add_div_one_sub_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 + z) / (1 - z)).re ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have h := (isNormalizedCaratheodory_iff.mp
    isNormalizedCaratheodory_cayleyCaratheodoryKernel).1.re_le_re_zero_mul_one_add_div_one_sub hz
  rw [cayleyCaratheodoryKernel_zero, cayleyCaratheodoryKernel_apply, one_re, one_mul] at h
  exact h

/-- Radial sharpness evaluation at `-(r : ℂ)` for `0 ≤ r` and `r < 1`:
`((1 + -(r : ℂ)) / (1 - -(r : ℂ))).re = (1 - r) / (1 + r)`. -/
theorem re_one_add_div_one_sub_neg_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((1 + -(r : ℂ)) / (1 - -(r : ℂ))).re = (1 - r) / (1 + r) := by
  have hmem : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hne : -(r : ℂ) ≠ 1 := fun h ↦ by
    have h1 := mem_ball_zero_iff.mp hmem
    rw [h, norm_one] at h1
    exact lt_irrefl 1 h1
  rw [re_one_add_div_one_sub_eq hne, norm_neg, norm_real, Real.norm_of_nonneg hr0,
    show (1 - -(r : ℂ)) = ((1 + r : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by linarith)]
  have hden : 1 + r ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Radial sharpness evaluation at `(r : ℂ)` for `0 ≤ r` and `r < 1`:
`((1 + (r : ℂ)) / (1 - (r : ℂ))).re = (1 + r) / (1 - r)`. -/
theorem re_one_add_div_one_sub_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((1 + (r : ℂ)) / (1 - (r : ℂ))).re = (1 + r) / (1 - r) := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hne : (r : ℂ) ≠ 1 := fun h ↦ by
    have h1 := mem_ball_zero_iff.mp hmem
    rw [h, norm_one] at h1
    exact lt_irrefl 1 h1
  rw [re_one_add_div_one_sub_eq hne, norm_real, Real.norm_of_nonneg hr0,
    show (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by linarith)]
  have hden : 1 - r ≠ 0 := by linarith
  field_simp [hden]
  ring

end CayleyMoebiusBounds

/-! ### Dieudonné's Lemma and sharpness witnesses -/

section DieudonneLemma

/-- **Dieudonné's lemma.** For every Schwarz map `ω` (`Complex.IsSchwarzMap ω`) and every
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z * deriv ω z - ω z‖ ≤ (‖z‖ ^ 2 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem IsSchwarzMap.norm_mul_deriv_sub_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv ω z - ω z‖ ≤ (‖z‖ ^ 2 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hω.map_zero]
  · let ψ : ℂ → ℂ := dslope ω 0
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
    have hω_eq : ω = fun w ↦ w * ψ w := funext fun w ↦ by
      have h := sub_smul_dslope ω 0 w
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      exact h.symm
    have hψ_at : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hω_at : HasDerivAt ω (ψ z + z * deriv ψ z) z := by
      rw [hω_eq]
      simpa [one_mul] using (hasDerivAt_id' z).fun_mul hψ_at
    have hdiff_eq : z * deriv ω z - ω z = z ^ 2 * deriv ψ z := by
      rw [hω_at.deriv, hω_eq]
      dsimp only
      ring
    rw [hdiff_eq]
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
    · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
      have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun w hw ↦ by
        simp only [Function.comp_apply, hnorm]
        exact hω.norm_dslope_le_one hw
      have hconst : Set.EqOn ψ (Function.const ℂ (ψ z₀)) (Metric.ball 0 1) :=
        eq_const_of_exists_max hψ_diff hz₀ hismax
      have hderiv_zero : deriv ψ z = 0 := by
        rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
        exact deriv_const z (ψ z₀)
      rw [hderiv_zero, mul_zero, norm_zero]
      have hω_le : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz
      have hnum : 0 ≤ ‖z‖ ^ 2 - ‖ω z‖ ^ 2 := by
        nlinarith [norm_nonneg (ω z), norm_nonneg z]
      exact div_nonneg hnum h1z2_pos.le
    · push Not at hmax
      have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hw) (hmax w hw))
      have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hmaps hz
      have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
      have h1ψ2_pos : 0 < 1 - ‖ψ z‖ ^ 2 := by nlinarith [norm_nonneg (ψ z)]
      have hd_le : ‖deriv ψ z‖ ≤ (1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
        rw [div_le_div_iff₀ h1ψ2_pos h1z2_pos, one_mul] at hsp
        exact (le_div_iff₀ h1z2_pos).mpr hsp
      have hψz_norm : ‖ψ z‖ = ‖ω z‖ / ‖z‖ := by
        have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        rw [hω_eq]
        dsimp only
        rw [norm_mul, mul_div_cancel_left₀ _ hnz]
      calc ‖z ^ 2 * deriv ψ z‖
          = ‖z‖ ^ 2 * ‖deriv ψ z‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖z‖ ^ 2 * ((1 - ‖ψ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hd_le (sq_nonneg ‖z‖)
        _ = (‖z‖ ^ 2 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
            have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
            rw [hψz_norm]
            field_simp [hnz, h1z2_pos.ne']

/-- Radial form of Dieudonné's lemma: for `ω` in `Complex.IsSchwarzMap`, `r < 1`, and `‖z‖ = r`,
`‖z * deriv ω z - ω z‖ ≤ (r ^ 2 - ‖ω z‖ ^ 2) / (1 - r ^ 2)`. -/
theorem IsSchwarzMap.norm_mul_deriv_sub_le_of_eq {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {r : ℝ} {z : ℂ} (hr : r < 1) (hz : ‖z‖ = r) :
    ‖z * deriv ω z - ω z‖ ≤ (r ^ 2 - ‖ω z‖ ^ 2) / (1 - r ^ 2) := by
  rw [← hz]
  exact hω.norm_mul_deriv_sub_le (by rw [mem_ball_zero_iff, hz]; exact hr)

/-- Real-part consequence of Dieudonné's lemma: for `ω` in `Complex.IsSchwarzMap` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`(z * deriv ω z).re ≤ (ω z).re + (‖z‖ ^ 2 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem IsSchwarzMap.re_mul_deriv_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (z * deriv ω z).re ≤ (ω z).re + (‖z‖ ^ 2 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hre : (z * deriv ω z).re - (ω z).re ≤ ‖z * deriv ω z - ω z‖ := by
    rw [← sub_re]
    exact Complex.re_le_norm _
  linarith [hre, hω.norm_mul_deriv_sub_le hz]

/-- The negated identity map `-id` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_neg_id : IsSchwarzMap (-id) := by
  rw [isSchwarzMap_iff]
  refine ⟨differentiableOn_id.neg, fun z hz ↦ ?_, by simp⟩
  simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz

/-- Equality witness in Dieudonné's lemma for `-id`: for every `z ∈ Metric.ball (0 : ℂ) 1`, both
sides equal `0`. -/
theorem norm_mul_deriv_sub_neg_id {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv (-id) z - (-id) z‖ = (‖z‖ ^ 2 - ‖(-id) z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hd : HasDerivAt (-id) (-1) z := (hasDerivAt_id z).neg
  refine le_antisymm (isSchwarzMap_neg_id.norm_mul_deriv_sub_le hz) ?_
  rw [hd.deriv]
  simp

/-- The squaring map `z ↦ z ^ 2` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_sq : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := by
  rw [isSchwarzMap_iff]
  refine ⟨(differentiable_pow 2).differentiableOn, fun z hz ↦ ?_, by norm_num⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [mem_ball_zero_iff, norm_pow]
  nlinarith [norm_nonneg z]

/-- Nontrivial positive equality witness in Dieudonné's lemma for `z ↦ z ^ 2`: for `0 ≤ r` and
`r < 1`, `‖(r : ℂ) * deriv (fun z : ℂ ↦ z ^ 2) r - (r : ℂ) ^ 2‖ = (r ^ 2 - ‖(r : ℂ) ^ 2‖ ^ 2) /
(1 - r ^ 2)` (with both sides equal to `r ^ 2`). -/
theorem norm_mul_deriv_sub_sq_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(r : ℂ) * deriv (fun z : ℂ ↦ z ^ 2) r - (r : ℂ) ^ 2‖ =
      (r ^ 2 - ‖(r : ℂ) ^ 2‖ ^ 2) / (1 - r ^ 2) := by
  have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (r : ℂ)) r := by
    simpa using (hasDerivAt_pow 2 (r : ℂ))
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hlhs : ‖(r : ℂ) * deriv (fun z : ℂ ↦ z ^ 2) r - (r : ℂ) ^ 2‖ = r ^ 2 := by
    rw [hd.deriv, show (r : ℂ) * (2 * (r : ℂ)) - (r : ℂ) ^ 2 = (r : ℂ) ^ 2 by ring,
      norm_pow, norm_real, Real.norm_of_nonneg hr0]
  have hrhs : (r ^ 2 - ‖(r : ℂ) ^ 2‖ ^ 2) / (1 - r ^ 2) = r ^ 2 := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg hr0]
    field_simp [h1r2]
  rw [hlhs, hrhs]

end DieudonneLemma

/-! ### Exponential bounds for Schwarz maps -/

section ExponentialSchwarzBounds

/-- The complex exponential `Complex.exp` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_exp : IsNormalizedCaratheodory Complex.exp := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨Complex.differentiable_exp.differentiableOn, fun z hz ↦ ?_⟩, Complex.exp_zero⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have him : |z.im| < Real.pi / 2 :=
    (Complex.abs_im_le_norm z).trans_lt (hz1.trans_le (by linarith [Real.two_le_pi]))
  have hcos : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp him)
  rw [Complex.exp_re]
  exact (mul_pos (Real.exp_pos z.re) hcos).le

/-- Modulus bounds for `Complex.exp ∘ ω` along a Schwarz map `ω`: for `z ∈ Metric.ball (0 : ℂ) 1`,
`Real.exp (-‖z‖) ≤ ‖Complex.exp (ω z)‖ ∧ ‖Complex.exp (ω z)‖ ≤ Real.exp ‖z‖`. -/
theorem norm_exp_comp_schwarz_bounds {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.exp (-‖z‖) ≤ ‖Complex.exp (ω z)‖ ∧ ‖Complex.exp (ω z)‖ ≤ Real.exp ‖z‖ := by
  have hre_abs : |(ω z).re| ≤ ‖z‖ := (Complex.abs_re_le_norm (ω z)).trans (hω.norm_le_norm hz)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hre_abs
  rw [Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

/-- Sharp real-part lower bound for `Complex.exp ∘ ω` along a Schwarz map `ω`: for
`z ∈ Metric.ball (0 : ℂ) 1`, `Real.exp (-‖z‖) * Real.cos ‖z‖ ≤ (Complex.exp (ω z)).re`. -/
theorem re_exp_comp_schwarz_ge {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.exp (-‖z‖) * Real.cos ‖z‖ ≤ (Complex.exp (ω z)).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have him_le : |(ω z).im| ≤ ‖z‖ := (Complex.abs_im_le_norm (ω z)).trans (hω.norm_le_norm hz)
  have hre_lo : -‖z‖ ≤ (ω z).re := (abs_le.mp ((Complex.abs_re_le_norm (ω z)).trans
    (hω.norm_le_norm hz))).1
  have hexp_le : Real.exp (-‖z‖) ≤ Real.exp (ω z).re := Real.exp_le_exp.mpr hre_lo
  have hcos_le : Real.cos ‖z‖ ≤ Real.cos (ω z).im := by
    rw [← Real.cos_abs (ω z).im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hz1.le.trans (by linarith [Real.two_le_pi])) him_le
  have hcos_pos : 0 < Real.cos ‖z‖ := by
    have hz_ioo : ‖z‖ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [norm_nonneg z, Real.pi_pos],
        hz1.trans_le (by linarith [Real.two_le_pi])⟩
    exact Real.cos_pos_of_mem_Ioo hz_ioo
  rw [Complex.exp_re]
  exact mul_le_mul hexp_le hcos_le hcos_pos.le (Real.exp_pos (ω z).re).le

/-- Sharp real-part upper bound for `Complex.exp ∘ ω` along a Schwarz map `ω`: for
`z ∈ Metric.ball (0 : ℂ) 1`, `(Complex.exp (ω z)).re ≤ Real.exp ‖z‖`. -/
theorem re_exp_comp_schwarz_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (Complex.exp (ω z)).re ≤ Real.exp ‖z‖ :=
  (Complex.re_le_norm _).trans (norm_exp_comp_schwarz_bounds hω hz).2

end ExponentialSchwarzBounds

end Complex

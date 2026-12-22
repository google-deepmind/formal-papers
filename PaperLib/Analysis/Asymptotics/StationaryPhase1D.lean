module

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import PaperLib.Analysis.Fourier.OscillatoryMonotone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Quantitative Stationary Phase and Non-Stationary Integration by Parts

This module develops reusable one-dimensional oscillatory integral infrastructure in the
`Asymptotics` namespace:

1. **Quadratic phase quotient and Morse coordinate**
   (`Asymptotics.phaseQuadQuotient`, `Asymptotics.morseCoord`): the integral Taylor quotient
   $q(u) = \int_0^1 (1 - t)\,\psi''(t u)\,dt$, its $C^2$ regularity, strict positivity under
   $\psi'' \ge \kappa_0 > 0$, the exact Morse coordinate
   $w(u) = u \sqrt{2 q(u) / \kappa}$ satisfying $\frac{\kappa}{2} w(u)^2 = \psi(u) - \psi(0)$
   when $\psi'(0) = 0$ and $w'(0) = 1$ for $\kappa = \psi''(0) > 0$, and quantitative $C^2$ and
   punctured-$C^3$ derivative bounds.
2. **Fresnel integral with boundary integration-by-parts terms**
   (`Asymptotics.norm_integral_cexp_quad_sub_le`,
   `Asymptotics.norm_integral_cexp_quad_sub_le_of_one_le`): sharp complex estimate for
   $\int_a^b e^{i \alpha y^2}\,dy$ ($a < 0 < b$, $\alpha > 0$) against the stationary Fresnel term
   $\sqrt{\pi/\alpha}\,e^{i\pi/4}$ and endpoint terms $\pm e^{i\alpha b^2}/(2 i \alpha b)$.
3. **Twice-iterated non-stationary integration by parts**
   (`Asymptotics.nonstationaryIBP1`, `Asymptotics.nonstationaryIBP2`,
   `Asymptotics.oscillatory_integral_deriv_phase_mul_ibp`,
   `Asymptotics.oscillatory_nonstationary_ibp2_eq`,
   `Asymptotics.norm_oscillatory_nonstationary_ibp2_le`): exact two-step integration-by-parts
   identity and $O(\Lambda^{-2})$ remainder bound when $\phi' \neq 0$ on $[a, b]$.
4. **Quantitative 1D stationary phase theorem on `[-r, r]`**:
   see `PaperLib.Analysis.Asymptotics.MorseStationaryPhase`
   (`Asymptotics.exists_const_stationaryPhase_Icc`), which combines the Morse coordinate,
   Fresnel estimate, and non-stationary integration by parts from this module.

## Main declarations

* `Asymptotics.phaseQuadQuotient`, `Asymptotics.phaseQuadQuotient_def`,
  `Asymptotics.phaseQuadQuotient_zero`, `Asymptotics.phaseQuadQuotient_ge_of_continuousOn`,
  `Asymptotics.continuousOn_phaseQuadQuotient`, `Asymptotics.continuous_phaseQuadQuotient`,
  `Asymptotics.contDiffOn_phaseQuadQuotient_Ioo`, `Asymptotics.contDiff_phaseQuadQuotient`,
  `Asymptotics.mul_sq_phaseQuadQuotient_eq_sub`,
  `Asymptotics.sq_mul_phaseQuadQuotient_eq_sub_of_deriv_zero`.
* `Asymptotics.morseCoord`, `Asymptotics.morseCoord_def`, `Asymptotics.morseCoord_zero`,
  `Asymptotics.half_mul_sq_morseCoord_eq_sub`, `Asymptotics.continuousOn_morseCoord`,
  `Asymptotics.continuous_morseCoord`, `Asymptotics.contDiffOn_morseCoord_Ioo`,
  `Asymptotics.contDiff_morseCoord`, `Asymptotics.hasDerivAt_morseCoord_zero`,
  `Asymptotics.morseCoord_deriv_zero`, `Asymptotics.morseCoordDeriv1`,
  `Asymptotics.morseCoordDeriv2`, `Asymptotics.hasDerivWithinAt_morseCoord_Icc`,
  `Asymptotics.hasDerivWithinAt_morseCoordDeriv1_Icc`.
* `Asymptotics.norm_integral_cexp_quad_sub_le`,
  `Asymptotics.norm_integral_cexp_quad_sub_le_of_one_le`.
* `Asymptotics.nonstationaryIBP1`, `Asymptotics.nonstationaryIBP2`,
  `Asymptotics.oscillatory_integral_deriv_phase_mul_ibp`,
  `Asymptotics.oscillatory_nonstationary_ibp2_eq_of_Ioo`,
  `Asymptotics.oscillatory_nonstationary_ibp2_eq`,
  `Asymptotics.norm_oscillatory_nonstationary_ibp2_le_of_Ioo`,
  `Asymptotics.norm_oscillatory_nonstationary_ibp2_le`.

## References

* Fedor Kuyanov, Alexey Slizkov, *Feynman checkers: number-theoretic properties*,
  arXiv:2210.07306 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

/-! ### Private Parametric Interval Calculus and Mean-Value Helpers -/

private lemma mul_mem_Icc_of_mem_Icc_zero_one {a b u t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc 0 1) : t * u ∈ Icc a b :=
  ⟨by nlinarith [hu.1, ht.1, ht.2], by nlinarith [hu.2, ht.1, ht.2]⟩

private lemma mul_mem_uIcc_zero {u t : ℝ} (ht : t ∈ Icc 0 1) : t * u ∈ uIcc 0 u := by
  rcases le_total 0 u with hu | hu
  · rw [uIcc_of_le hu]
    exact ⟨mul_nonneg ht.1 hu, mul_le_of_le_one_left hu ht.2⟩
  · rw [uIcc_of_ge hu]
    exact ⟨by nlinarith [ht.1, ht.2], mul_nonpos_of_nonneg_of_nonpos ht.1 hu⟩

private lemma mul_mem_Ioo_of_mem_Ioo_zero_one {a b u t : ℝ} (ha : a < 0) (hb : 0 < b)
    (hu : u ∈ Ioo a b) (ht : t ∈ Icc 0 1) : t * u ∈ Ioo a b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using ⟨ha, hb⟩
  · exact ⟨by nlinarith [hu.1, ht.2], by nlinarith [hu.2, ht.2]⟩

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuousOn_exp_I_mul {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Complex.exp (Complex.I * (f t : ℂ))) s :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))

private lemma continuousOn_integral_mul_comp_Icc {w f : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, w t * f (t * x)) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.bddAbove_image hw.norm
  let W : ℝ := max 1 W₀
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left 1 W₀)
  have hW_bd : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W := fun t ht ↦
    (hW₀ (mem_image_of_mem (fun s ↦ ‖w s‖) ht)).trans (le_max_right 1 W₀)
  have hunif : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * W))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun x hx hxu ↦ ?_⟩
  have hcont_at : ∀ z ∈ Icc a b, ContinuousOn (fun t ↦ w t * f (t * z)) (Icc 0 1) :=
    fun z hz ↦ hw.mul (hf.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ mul_mem_Icc_of_mem_Icc_zero_one ha hb hz ht)
  have hint_x : IntervalIntegrable (fun t ↦ w t * f (t * x)) volume 0 1 :=
    (hcont_at x hx).intervalIntegrable_of_Icc zero_le_one
  have hint_u : IntervalIntegrable (fun t ↦ w t * f (t * u)) volume 0 1 :=
    (hcont_at u hu).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_u]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := W * (ε / (2 * W)))
    (a := 0) (b := 1) (f := fun t ↦ w t * f (t * x) - w t * f (t * u)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htx : t * x ∈ Icc a b := mul_mem_Icc_of_mem_Icc_zero_one ha hb hx ht_Icc
      have htu : t * u ∈ Icc a b := mul_mem_Icc_of_mem_Icc_zero_one ha hb hu ht_Icc
      have hdist : dist (t * x) (t * u) < δ := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht_Icc.1]
        have hle : t * |x - u| ≤ 1 * |x - u| := mul_le_mul_of_nonneg_right ht_Icc.2 (abs_nonneg _)
        rw [one_mul] at hle
        exact hle.trans_lt (by simpa [Real.dist_eq] using hxu)
      have hf_diff : |f (t * x) - f (t * u)| < ε / (2 * W) := by
        simpa [Real.dist_eq] using hδ (t * x) htx (t * u) htu hdist
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (hW_bd t ht_Icc) hf_diff.le (abs_nonneg _) hW_pos.le
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hbd
  refine hbd.trans_lt ?_
  have hW_ne : W ≠ 0 := hW_pos.ne'
  rw [show W * (ε / (2 * W)) = ε / 2 by field_simp [hW_ne]]
  linarith

private lemma hasDerivWithinAt_integral_mul_comp_Icc {w f f' : ℝ → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hw : ContinuousOn w (Icc 0 1))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..1, w t * f (t * x))
      (∫ t in (0 : ℝ)..1, t * w t * f' (t * u)) (Icc a b) u := by
  intro u hu
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.bddAbove_image hw.norm
  let W : ℝ := max 1 W₀
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left 1 W₀)
  have hW_bd : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W := fun t ht ↦
    (hW₀ (mem_image_of_mem (fun s ↦ ‖w s‖) ht)).trans (le_max_right 1 W₀)
  have hunif : UniformContinuousOn f' (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * W))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun x hx hxu ↦ ?_⟩
  rcases hx with ⟨hx_Icc, hx_ne⟩
  have hxu_ne : x - u ≠ 0 := sub_ne_zero.mpr hx_ne
  have hf_cont : ContinuousOn f (Icc a b) := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have hcont_at : ∀ z ∈ Icc a b, ContinuousOn (fun t ↦ w t * f (t * z)) (Icc 0 1) :=
    fun z hz ↦ hw.mul (hf_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ mul_mem_Icc_of_mem_Icc_zero_one ha hb hz ht)
  have hint_x : IntervalIntegrable (fun t ↦ w t * f (t * x)) volume 0 1 :=
    (hcont_at x hx_Icc).intervalIntegrable_of_Icc zero_le_one
  have hint_u : IntervalIntegrable (fun t ↦ w t * f (t * u)) volume 0 1 :=
    (hcont_at u hu).intervalIntegrable_of_Icc zero_le_one
  have hint_d : IntervalIntegrable (fun t ↦ t * w t * f' (t * u)) volume 0 1 := by
    have hcont_d : ContinuousOn (fun t ↦ t * w t * f' (t * u)) (Icc 0 1) :=
      (continuousOn_id.mul hw).mul (hf'.comp (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_mem_Icc_of_mem_Icc_zero_one ha hb hu ht)
    exact hcont_d.intervalIntegrable_of_Icc zero_le_one
  rw [slope_def_field, Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_u,
    div_eq_inv_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hint_x.sub hint_u).const_mul (x - u)⁻¹) hint_d]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := W * (ε / (2 * W)))
    (a := 0) (b := 1) (f := fun t ↦
      (x - u)⁻¹ * (w t * f (t * x) - w t * f (t * u)) - t * w t * f' (t * u)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htx : t * x ∈ Icc a b := mul_mem_Icc_of_mem_Icc_zero_one ha hb hx_Icc ht_Icc
      have htu : t * u ∈ Icc a b := mul_mem_Icc_of_mem_Icc_zero_one ha hb hu ht_Icc
      let s : Set ℝ := uIcc (t * u) (t * x)
      have hs_sub : s ⊆ Icc a b := uIcc_subset_Icc htu htx
      have hs_conv : Convex ℝ s := convex_uIcc _ _
      let g : ℝ → ℝ := fun y ↦ f y - f' (t * u) * y
      have hg_deriv : ∀ y ∈ s, HasDerivWithinAt g (f' y - f' (t * u)) s y := fun y hy ↦ by
        simpa [g] using
          ((hf y (hs_sub hy)).fun_sub ((hasDerivAt_id y).const_mul (f' (t * u)))).hasDerivWithinAt
      have hg_bd : ∀ y ∈ s, ‖f' y - f' (t * u)‖ ≤ ε / (2 * W) := fun y hy ↦ by
        have hy_dist : dist y (t * u) < δ := by
          have hy_le : |y - t * u| ≤ |t * x - t * u| := by
            change y ∈ uIcc (t * u) (t * x) at hy
            rcases le_total (t * u) (t * x) with hle | hle
            · rw [uIcc_of_le hle] at hy
              rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hy.2]
            · rw [uIcc_of_ge hle] at hy
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2), abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hy.1]
          have htx_tu : |t * x - t * u| ≤ |x - u| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg ht_Icc.1]
            have hle := mul_le_mul_of_nonneg_right ht_Icc.2 (abs_nonneg (x - u))
            simpa using hle
          rw [Real.dist_eq]
          exact hy_le.trans_lt (htx_tu.trans_lt (by simpa [Real.dist_eq] using hxu))
        have hlt := hδ y (hs_sub hy) (t * u) htu hy_dist
        rw [Real.norm_eq_abs]
        exact (by simpa [Real.dist_eq] using hlt : |f' y - f' (t * u)| < ε / (2 * W)).le
      have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
        left_mem_uIcc right_mem_uIcc
      have hdiff_id : g (t * x) - g (t * u) = f (t * x) - f (t * u) - t * f' (t * u) * (x - u) := by
        dsimp only [g]; ring
      rw [hdiff_id, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hpt : (x - u)⁻¹ * (w t * f (t * x) - w t * f (t * u)) - t * w t * f' (t * u) =
          w t * ((x - u)⁻¹ * (f (t * x) - f (t * u) - t * f' (t * u) * (x - u))) := by
        field_simp [hxu_ne]
      have htx_tu : |t * x - t * u| ≤ |x - u| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ht_Icc.1]
        have hle := mul_le_mul_of_nonneg_right ht_Icc.2 (abs_nonneg (x - u))
        simpa using hle
      rw [Real.norm_eq_abs, hpt, abs_mul, abs_mul, abs_inv]
      calc |w t| * (|x - u|⁻¹ * |f (t * x) - f (t * u) - t * f' (t * u) * (x - u)|)
          ≤ W * (|x - u|⁻¹ * (ε / (2 * W) * |t * x - t * u|)) := by
            refine mul_le_mul (hW_bd t ht_Icc)
              (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _)))
              (by positivity) hW_pos.le
        _ ≤ W * (|x - u|⁻¹ * (ε / (2 * W) * |x - u|)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htx_tu (by positivity))
                (inv_nonneg.mpr (abs_nonneg _)))
              hW_pos.le
        _ = W * (ε / (2 * W)) := by
            congr 1
            field_simp [abs_ne_zero.mpr hxu_ne]
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hbd
  refine hbd.trans_lt ?_
  have hW_ne : W ≠ 0 := hW_pos.ne'
  rw [show W * (ε / (2 * W)) = ε / 2 by field_simp [hW_ne]]
  linarith

private lemma norm_sub_le_mul_of_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b M : ℝ} (hM : 0 ≤ M) (hf_cont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hbd : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    ‖f y - f x‖ ≤ M * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcx := Metric.continuousOn_iff.mp hf_cont x hx (ε / 2) (by positivity)
  have hcy := Metric.continuousOn_iff.mp hf_cont y hy (ε / 2) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcx
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcy
  let η₁ : ℝ := min ((y - x) / 4) (δ₁ / 2)
  let η₂ : ℝ := min ((y - x) / 4) (δ₂ / 2)
  have hη₁_pos : 0 < η₁ := lt_min (by linarith) (by linarith)
  have hη₂_pos : 0 < η₂ := lt_min (by linarith) (by linarith)
  let c : ℝ := x + η₁
  let d : ℝ := y - η₂
  have hcd : c < d := by
    have h1 : η₁ ≤ (y - x) / 4 := min_le_left _ _
    have h2 : η₂ ≤ (y - x) / 4 := min_le_left _ _
    dsimp only [c, d]; linarith
  have hc_Icc : c ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have hd_Icc : d ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have hcd_Ioo : Icc c d ⊆ Ioo a b := fun z hz ↦
    ⟨lt_of_le_of_lt hx.1 (by linarith [hz.1]), lt_of_lt_of_le (by linarith [hz.2]) hy.2⟩
  have hfc : ‖f c - f x‖ < ε / 2 := by
    have hdist : dist c x < δ₁ := by
      rw [Real.dist_eq, show c - x = η₁ by ring, abs_of_pos hη₁_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    simpa [dist_eq_norm] using hδ₁ c hc_Icc hdist
  have hfd : ‖f d - f y‖ < ε / 2 := by
    have hdist : dist d y < δ₂ := by
      rw [Real.dist_eq, show d - y = -η₂ by ring, abs_neg, abs_of_pos hη₂_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    simpa [dist_eq_norm] using hδ₂ d hd_Icc hdist
  have hmvt : ‖f d - f c‖ ≤ M * (d - c) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (hf z (hcd_Ioo hz)).hasDerivWithinAt)
      (fun z hz ↦ hbd z (hcd_Ioo (Ico_subset_Icc_self hz))) d ⟨hcd.le, le_rfl⟩
  have hdc_le : d - c ≤ y - x := by dsimp only [c, d]; linarith
  calc ‖f y - f x‖ = ‖(f y - f d) + (f d - f c) + (f c - f x)‖ := by congr 1; abel
    _ ≤ ‖f y - f d‖ + ‖f d - f c‖ + ‖f c - f x‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ε / 2 + M * (d - c) + ε / 2 := by
        gcongr
        rw [norm_sub_rev]; exact hfd.le
    _ ≤ M * (y - x) + ε := by
        have hMdc : M * (d - c) ≤ M * (y - x) := mul_le_mul_of_nonneg_left hdc_le hM
        linarith

/-! ### 1. Quadratic Phase Quotient and Morse Coordinate -/

/-- Quadratic Taylor quotient $q(u) = \int_0^1 (1 - t)\,\psi''(t u)\,dt$, so that
$\psi(u) - \psi(0) = u\,\psi'(0) + u^2 q(u)$ for $C^2$ phases $\psi$. -/
noncomputable def phaseQuadQuotient (ψ'' : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * u)

/-- Defining integral formula for `Asymptotics.phaseQuadQuotient`. -/
theorem phaseQuadQuotient_def (ψ'' : ℝ → ℝ) (u : ℝ) :
    phaseQuadQuotient ψ'' u = ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * u) := by rfl

/-- Value of `Asymptotics.phaseQuadQuotient` at `0`: `ψ'' 0 / 2`. -/
@[simp, grind =]
theorem phaseQuadQuotient_zero (ψ'' : ℝ → ℝ) : phaseQuadQuotient ψ'' 0 = ψ'' 0 / 2 := by
  rw [phaseQuadQuotient_def]
  simp_rw [mul_zero, intervalIntegral.integral_mul_const]
  have hint : ∫ t in (0 : ℝ)..1, (1 - t : ℝ) = 1 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      intro t _
      refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hc : IntervalIntegrable (fun t : ℝ ↦ 1 - t) volume 0 1 :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
    norm_num
  rw [hint]
  ring

/-- Strict lower bound `κ₀ / 2 ≤ phaseQuadQuotient ψ'' u` whenever `ψ''` is continuous and bounded
below by `κ₀` on `uIcc 0 u`. -/
theorem phaseQuadQuotient_ge_of_continuousOn {ψ'' : ℝ → ℝ} {u κ₀ : ℝ}
    (hcont : ContinuousOn ψ'' (uIcc 0 u)) (hge : ∀ x ∈ uIcc 0 u, κ₀ ≤ ψ'' x) :
    κ₀ / 2 ≤ phaseQuadQuotient ψ'' u := by
  rw [phaseQuadQuotient_def]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * κ₀) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * κ₀).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * ψ'' (t * u)) volume 0 1 := by
    have hcont' : ContinuousOn (fun t : ℝ ↦ (1 - t) * ψ'' (t * u)) (Icc 0 1) :=
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1)).mul
        (hcont.comp (continuous_id.mul continuous_const).continuousOn
          fun t ht ↦ mul_mem_uIcc_zero ht)
    exact hcont'.intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * κ₀ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * u) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (hge (t * u) (mul_mem_uIcc_zero ht)) (sub_nonneg.mpr ht.2)
  have heval : ∫ t in (0 : ℝ)..1, (1 - t) * κ₀ = κ₀ / 2 := by
    have h0 := phaseQuadQuotient_zero (fun _ ↦ κ₀)
    simpa [phaseQuadQuotient_def] using h0
  linarith

/-- Upper bound `|phaseQuadQuotient ψ'' u| ≤ M / 2` whenever `ψ''` is bounded in absolute value
by `M` on `uIcc 0 u`. -/
theorem abs_phaseQuadQuotient_le {ψ'' : ℝ → ℝ} {u M : ℝ}
    (hle : ∀ x ∈ uIcc 0 u, |ψ'' x| ≤ M) :
    |phaseQuadQuotient ψ'' u| ≤ M / 2 := by
  rw [phaseQuadQuotient_def]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ‖(1 - t) * ψ'' (t * u)‖ ≤ (1 - t) * M := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (hle (t * u) (mul_mem_uIcc_zero ht)) (sub_nonneg.mpr ht.2)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * M) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * M).intervalIntegrable 0 1
  have hbd := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hpos t (Ioc_subset_Icc_self ht)) hint
  have heval : ∫ t in (0 : ℝ)..1, (1 - t) * M = M / 2 := by
    have h0 := phaseQuadQuotient_zero (fun _ ↦ M)
    simpa [phaseQuadQuotient_def] using h0
  simpa [Real.norm_eq_abs, heval] using hbd

/-- Continuity of `Asymptotics.phaseQuadQuotient ψ''` on `[a, b]` when `a ≤ 0 ≤ b` and `ψ''` is
continuous on `[a, b]`. -/
theorem continuousOn_phaseQuadQuotient {ψ'' : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hcont : ContinuousOn ψ'' (Icc a b)) :
    ContinuousOn (phaseQuadQuotient ψ'') (Icc a b) := by
  rw [show phaseQuadQuotient ψ'' = fun x ↦ ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * x) from
    funext (phaseQuadQuotient_def ψ'')]
  exact continuousOn_integral_mul_comp_Icc ha hb
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1)) hcont

/-- Global continuity of `Asymptotics.phaseQuadQuotient ψ''` when `ψ''` is continuous on `ℝ`. -/
theorem continuous_phaseQuadQuotient {ψ'' : ℝ → ℝ} (hcont : Continuous ψ'') :
    Continuous (phaseQuadQuotient ψ'') := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmem : Icc (-|x| - 1) (|x| + 1) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  have hcont_on : ContinuousOn (phaseQuadQuotient ψ'') (Icc (-|x| - 1) (|x| + 1)) :=
    continuousOn_phaseQuadQuotient (by linarith [abs_nonneg x]) (by linarith [abs_nonneg x])
      hcont.continuousOn
  exact hcont_on.continuousAt hmem

/-- `HasDerivWithinAt` on `[a, b]` (`a ≤ 0 ≤ b`) for `Asymptotics.phaseQuadQuotient ψ''`. -/
theorem hasDerivWithinAt_phaseQuadQuotient_Icc {ψ'' ψ''' : ℝ → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hderiv : ∀ x ∈ Icc a b, HasDerivAt ψ'' (ψ''' x) x)
    (hcont : ContinuousOn ψ''' (Icc a b)) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (phaseQuadQuotient ψ'')
      (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) (Icc a b) u := by
  rw [show phaseQuadQuotient ψ'' = fun x ↦ ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * x) from
    funext (phaseQuadQuotient_def ψ'')]
  exact hasDerivWithinAt_integral_mul_comp_Icc ha hb
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1)) hderiv hcont

/-- Interior `HasDerivAt` on `(a, b)` (`a ≤ 0 ≤ b`) for `Asymptotics.phaseQuadQuotient ψ''`. -/
theorem hasDerivAt_phaseQuadQuotient_of_mem_Ioo {ψ'' ψ''' : ℝ → ℝ} {a b u : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hderiv : ∀ x ∈ Icc a b, HasDerivAt ψ'' (ψ''' x) x)
    (hcont : ContinuousOn ψ''' (Icc a b)) (hu : u ∈ Ioo a b) :
    HasDerivAt (phaseQuadQuotient ψ'') (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) u :=
  (hasDerivWithinAt_phaseQuadQuotient_Icc ha hb hderiv hcont u (Ioo_subset_Icc_self hu)).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)

/-- Smoothness (`C^n`) of `Asymptotics.phaseQuadQuotient ψ''` on `(a, b)` (`a < 0 < b`) from
`ContDiffOn ℝ n ψ'' (Ioo a b)`. -/
theorem contDiffOn_phaseQuadQuotient_Ioo {ψ'' : ℝ → ℝ} {a b : ℝ} {n : ℕ∞}
    (ha : a < 0) (hb : 0 < b) (hcd : ContDiffOn ℝ n ψ'' (Ioo a b)) :
    ContDiffOn ℝ n (phaseQuadQuotient ψ'') (Ioo a b) := by
  let f : ℝ → ℝ → ℝ := fun u t ↦ (1 - t) * ψ'' (t * u)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.2 * p.1) (Ioo a b ×ˢ uIcc (0 : ℝ) 1) (Ioo a b) := by
    intro p hp
    rw [uIcc_of_le zero_le_one] at hp
    exact mul_mem_Ioo_of_mem_Ioo_zero_one ha hb hp.1 hp.2
  have hf : ContDiffOn ℝ (n : WithTop ℕ∞) f.uncurry (Ioo a b ×ˢ uIcc (0 : ℝ) 1) := by
    have hmul : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ p.2 * p.1)
        (Ioo a b ×ˢ uIcc (0 : ℝ) 1) :=
      (contDiff_snd.mul contDiff_fst).contDiffOn
    have hcomp : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ ψ'' (p.2 * p.1))
        (Ioo a b ×ˢ uIcc (0 : ℝ) 1) :=
      hcd.comp hmul hmaps
    have hlin : ContDiffOn ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ 1 - p.2)
        (Ioo a b ×ˢ uIcc (0 : ℝ) 1) :=
      (contDiff_const.sub contDiff_snd).contDiffOn
    exact hlin.mul hcomp
  rw [show phaseQuadQuotient ψ'' = fun x ↦ ∫ t in (0 : ℝ)..1, f x t from
    funext (phaseQuadQuotient_def ψ'')]
  exact hf.parametric_intervalIntegral isOpen_Ioo

/-- Global smoothness (`C^n`) of `Asymptotics.phaseQuadQuotient ψ''` from `ContDiff ℝ n ψ''`. -/
theorem contDiff_phaseQuadQuotient {ψ'' : ℝ → ℝ} {n : ℕ∞} (hcd : ContDiff ℝ n ψ'') :
    ContDiff ℝ n (phaseQuadQuotient ψ'') := by
  have hf : ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.2) * ψ'' (p.2 * p.1)) :=
    (contDiff_const.sub contDiff_snd).mul (hcd.comp (contDiff_snd.mul contDiff_fst))
  rw [show phaseQuadQuotient ψ'' = fun x ↦ ∫ t in (0 : ℝ)..1, (1 - t) * ψ'' (t * x) from
    funext (phaseQuadQuotient_def ψ'')]
  exact hf.parametric_intervalIntegral

/-- Integral Taylor identity:
`u * ψ' 0 + u ^ 2 * phaseQuadQuotient ψ'' u = ψ u - ψ 0` for every $C^2$ phase on `uIcc 0 u`. -/
theorem mul_sq_phaseQuadQuotient_eq_sub {ψ ψ' ψ'' : ℝ → ℝ} {u : ℝ}
    (hψ : ∀ x ∈ uIcc 0 u, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ uIcc 0 u, HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ContinuousOn ψ'' (uIcc 0 u)) :
    u * ψ' 0 + u ^ 2 * phaseQuadQuotient ψ'' u = ψ u - ψ 0 := by
  let F : ℝ → ℝ := fun t ↦ ψ (t * u) + (1 - t) * u * ψ' (t * u)
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (u ^ 2 * ((1 - t) * ψ'' (t * u))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htu : t * u ∈ uIcc 0 u := mul_mem_uIcc_zero ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * u) u t := by
      simpa using (hasDerivAt_id t).mul_const u
    have h1 : HasDerivAt (fun s : ℝ ↦ ψ (s * u)) (ψ' (t * u) * u) t :=
      (hψ (t * u) htu).comp t hlin
    have h2a : HasDerivAt (fun s : ℝ ↦ (1 - s) * u) (-u) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      simpa using hsub.mul_const u
    have h2b : HasDerivAt (fun s : ℝ ↦ ψ' (s * u)) (ψ'' (t * u) * u) t :=
      (hψ' (t * u) htu).comp t hlin
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u * ψ' (s * u))
        (-u * ψ' (t * u) + (1 - t) * u * (ψ'' (t * u) * u)) t :=
      h2a.mul h2b
    refine (h1.add h2).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ u ^ 2 * ((1 - t) * ψ'' (t * u))) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ u ^ 2 * ((1 - t) * ψ'' (t * u))) (Icc 0 1) :=
      continuousOn_const.mul ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1)).mul
        (hψ''.comp (continuous_id.mul continuous_const).continuousOn
          fun t ht ↦ mul_mem_uIcc_zero ht))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [intervalIntegral.integral_const_mul, ← phaseQuadQuotient_def] at hftc
  dsimp only [F] at hftc
  simp only [one_mul, sub_self, zero_mul, sub_zero, add_zero] at hftc
  linarith

/-- Quadratic Taylor identity at a critical point `ψ' 0 = 0`:
`u ^ 2 * phaseQuadQuotient ψ'' u = ψ u - ψ 0`. -/
theorem sq_mul_phaseQuadQuotient_eq_sub_of_deriv_zero {ψ ψ' ψ'' : ℝ → ℝ} {u : ℝ}
    (h0 : ψ' 0 = 0) (hψ : ∀ x ∈ uIcc 0 u, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ uIcc 0 u, HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ContinuousOn ψ'' (uIcc 0 u)) :
    u ^ 2 * phaseQuadQuotient ψ'' u = ψ u - ψ 0 := by
  have h := mul_sq_phaseQuadQuotient_eq_sub hψ hψ' hψ''
  rwa [h0, mul_zero, zero_add] at h

/-- Morse coordinate $w(u) = u \sqrt{2 q(u) / \kappa}$ normalizing $\psi(u) - \psi(0)$ to
$\frac{\kappa}{2} w(u)^2$. -/
noncomputable def morseCoord (ψ'' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)

/-- Defining formula for `Asymptotics.morseCoord`. -/
theorem morseCoord_def (ψ'' : ℝ → ℝ) (κ u : ℝ) :
    morseCoord ψ'' κ u = u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) := by rfl

/-- Value of `Asymptotics.morseCoord` at `0`: `0`. -/
@[simp, grind =]
theorem morseCoord_zero (ψ'' : ℝ → ℝ) (κ : ℝ) : morseCoord ψ'' κ 0 = 0 := by
  rw [morseCoord_def, zero_mul]

/-- Morse normalization identity $\frac{\kappa}{2} w(u)^2 = \psi(u) - \psi(0)$ whenever
$\kappa > 0$, $\psi'(0) = 0$, and $q(u) \ge 0$. -/
theorem half_mul_sq_morseCoord_eq_sub {ψ ψ' ψ'' : ℝ → ℝ} {κ u : ℝ}
    (hκ : 0 < κ) (h0 : ψ' 0 = 0)
    (hψ : ∀ x ∈ uIcc 0 u, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ uIcc 0 u, HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ContinuousOn ψ'' (uIcc 0 u)) (hq : 0 ≤ phaseQuadQuotient ψ'' u) :
    κ / 2 * (morseCoord ψ'' κ u) ^ 2 = ψ u - ψ 0 := by
  rw [morseCoord_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hmul : κ / 2 * (u ^ 2 * (2 * phaseQuadQuotient ψ'' u / κ)) =
      u ^ 2 * phaseQuadQuotient ψ'' u := by
    have hκ_ne : κ ≠ 0 := hκ.ne'
    field_simp [hκ_ne]
  rw [hmul]
  exact sq_mul_phaseQuadQuotient_eq_sub_of_deriv_zero h0 hψ hψ' hψ''

/-- Continuity of `Asymptotics.morseCoord ψ'' κ` on `[a, b]` (`a ≤ 0 ≤ b`) when `ψ''` is
continuous on `[a, b]`. -/
theorem continuousOn_morseCoord {ψ'' : ℝ → ℝ} {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hcont : ContinuousOn ψ'' (Icc a b)) :
    ContinuousOn (morseCoord ψ'' κ) (Icc a b) := by
  have hq : ContinuousOn (phaseQuadQuotient ψ'') (Icc a b) :=
    continuousOn_phaseQuadQuotient ha hb hcont
  have hdef : morseCoord ψ'' κ = fun u ↦ u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) :=
    funext (morseCoord_def ψ'' κ)
  rw [hdef]
  exact continuousOn_id.mul (((continuousOn_const.mul hq).div_const κ).sqrt)

/-- Global continuity of `Asymptotics.morseCoord ψ'' κ` when `ψ''` is continuous on `ℝ`. -/
theorem continuous_morseCoord {ψ'' : ℝ → ℝ} (κ : ℝ) (hcont : Continuous ψ'') :
    Continuous (morseCoord ψ'' κ) := by
  have hq : Continuous (phaseQuadQuotient ψ'') := continuous_phaseQuadQuotient hcont
  have hdef : morseCoord ψ'' κ = fun u ↦ u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) :=
    funext (morseCoord_def ψ'' κ)
  rw [hdef]
  exact continuous_id.mul (((continuous_const.mul hq).div_const κ).sqrt)

/-- Smoothness (`C^n`) of `Asymptotics.morseCoord ψ'' κ` on `(a, b)` (`a < 0 < b`) when
`0 < κ`, `0 < κ₀`, `ψ'' ∈ C^n(a, b)`, and `κ₀ ≤ ψ''` on `(a, b)`. -/
theorem contDiffOn_morseCoord_Ioo {ψ'' : ℝ → ℝ} {κ κ₀ a b : ℝ} {n : ℕ∞}
    (ha : a < 0) (hb : 0 < b) (hκ : 0 < κ) (hκ₀ : 0 < κ₀)
    (hcd : ContDiffOn ℝ n ψ'' (Ioo a b)) (hge : ∀ x ∈ Ioo a b, κ₀ ≤ ψ'' x) :
    ContDiffOn ℝ n (morseCoord ψ'' κ) (Ioo a b) := by
  have hq_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (phaseQuadQuotient ψ'') (Ioo a b) :=
    contDiffOn_phaseQuadQuotient_Ioo ha hb hcd
  have hs_cd : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun u ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)) (Ioo a b) := by
    intro u hu
    have huIcc : uIcc 0 u ⊆ Ioo a b := by
      intro x hx
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at hx
        exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hu.2⟩
      · rw [uIcc_of_ge hu0] at hx
        exact ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hb⟩
    have hq_ge : κ₀ / 2 ≤ phaseQuadQuotient ψ'' u :=
      phaseQuadQuotient_ge_of_continuousOn (hcd.continuousOn.mono huIcc) fun x hx ↦ hge x (huIcc hx)
    have hq_pos : 0 < phaseQuadQuotient ψ'' u := by linarith
    have hpos : 2 * phaseQuadQuotient ψ'' u / κ ≠ 0 := by positivity
    have hinner : ContDiffWithinAt ℝ (n : WithTop ℕ∞)
        (fun x ↦ 2 * phaseQuadQuotient ψ'' x / κ) (Ioo a b) u :=
      ((contDiffWithinAt_const.mul (hq_cd u hu)).div_const κ)
    exact (Real.contDiffAt_sqrt hpos).comp_contDiffWithinAt u hinner
  have hdef : morseCoord ψ'' κ = fun u ↦ u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) :=
    funext (morseCoord_def ψ'' κ)
  rw [hdef]
  exact contDiffOn_id.mul hs_cd

/-- Global smoothness (`C^n`) of `Asymptotics.morseCoord ψ'' κ` when `0 < κ`, `0 < κ₀`,
`ψ'' ∈ C^n(ℝ)`, and `κ₀ ≤ ψ''` everywhere. -/
theorem contDiff_morseCoord {ψ'' : ℝ → ℝ} {κ κ₀ : ℝ} {n : ℕ∞}
    (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hcd : ContDiff ℝ n ψ'') (hge : ∀ x, κ₀ ≤ ψ'' x) :
    ContDiff ℝ n (morseCoord ψ'' κ) := by
  have hq_cd : ContDiff ℝ (n : WithTop ℕ∞) (phaseQuadQuotient ψ'') :=
    contDiff_phaseQuadQuotient hcd
  have hs_cd : ContDiff ℝ (n : WithTop ℕ∞)
      (fun u ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)) := by
    refine ContDiff.sqrt ((contDiff_const.mul hq_cd).div_const κ) fun u ↦ ?_
    have hq_ge : κ₀ / 2 ≤ phaseQuadQuotient ψ'' u :=
      phaseQuadQuotient_ge_of_continuousOn hcd.continuous.continuousOn fun x _ ↦ hge x
    have hq_pos : 0 < phaseQuadQuotient ψ'' u := by linarith
    positivity
  have hdef : morseCoord ψ'' κ = fun u ↦ u * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) :=
    funext (morseCoord_def ψ'' κ)
  rw [hdef]
  exact contDiff_id.mul hs_cd

/-- Derivative of the normalized Morse coordinate `morseCoord ψ'' (ψ'' 0)` at `0` equals `1`
whenever `ψ''` is continuous on `[a, b]` (`a < 0 < b`) and `0 < ψ'' 0`. -/
theorem hasDerivAt_morseCoord_zero {ψ'' : ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hcont : ContinuousOn ψ'' (Icc a b)) (h0 : 0 < ψ'' 0) :
    HasDerivAt (morseCoord ψ'' (ψ'' 0)) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hq_cont : ContinuousAt (phaseQuadQuotient ψ'') 0 :=
    (continuousOn_phaseQuadQuotient ha.le hb.le hcont).continuousAt (Icc_mem_nhds ha hb)
  have hs_cont : ContinuousAt (fun u ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' u / ψ'' 0)) 0 :=
    ((continuousAt_const.mul hq_cont).div_const _).sqrt
  have hs0 : Real.sqrt (2 * phaseQuadQuotient ψ'' 0 / ψ'' 0) = 1 := by
    rw [phaseQuadQuotient_zero]
    have hne : ψ'' 0 ≠ 0 := h0.ne'
    rw [show 2 * (ψ'' 0 / 2) / ψ'' 0 = 1 by field_simp [hne], Real.sqrt_one]
  have hslope : Tendsto (fun u : ℝ ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' u / ψ'' 0))
      (𝓝[≠] 0) (𝓝 1) := by
    rw [← hs0]
    exact hs_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hslope.congr' (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  have hu_ne : u ≠ 0 := hu
  rw [slope_def_field, sub_zero, morseCoord_zero, sub_zero, morseCoord_def]
  field_simp [hu_ne]

/-- Exact `deriv` form at `0`: `deriv (morseCoord ψ'' (ψ'' 0)) 0 = 1`. -/
theorem morseCoord_deriv_zero {ψ'' : ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hcont : ContinuousOn ψ'' (Icc a b)) (h0 : 0 < ψ'' 0) :
    deriv (morseCoord ψ'' (ψ'' 0)) 0 = 1 :=
  (hasDerivAt_morseCoord_zero ha hb hcont h0).deriv

/-- Explicit first derivative formula for `Asymptotics.morseCoord ψ'' κ`. -/
noncomputable def morseCoordDeriv1 (ψ'' ψ''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  let s := Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)
  let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  s + u * (q₁ / (κ * s))

/-- Defining formula for `Asymptotics.morseCoordDeriv1`. -/
theorem morseCoordDeriv1_def (ψ'' ψ''' : ℝ → ℝ) (κ u : ℝ) :
    morseCoordDeriv1 ψ'' ψ''' κ u =
      Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) +
        u * ((∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) /
          (κ * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ))) := by rfl

/-- Value of `Asymptotics.morseCoordDeriv1` at `0` for `κ = ψ'' 0 > 0`: equals `1`. -/
@[simp, grind =]
theorem morseCoordDeriv1_zero {ψ'' ψ''' : ℝ → ℝ} {κ : ℝ} (hκ : κ = ψ'' 0) (h0 : 0 < ψ'' 0) :
    morseCoordDeriv1 ψ'' ψ''' κ 0 = 1 := by
  subst hκ
  rw [morseCoordDeriv1_def, phaseQuadQuotient_zero, zero_mul, add_zero]
  have hne : ψ'' 0 ≠ 0 := h0.ne'
  rw [show 2 * (ψ'' 0 / 2) / ψ'' 0 = 1 by field_simp [hne], Real.sqrt_one]

/-- Explicit second derivative formula for `Asymptotics.morseCoord ψ'' κ`. -/
noncomputable def morseCoordDeriv2 (ψ'' ψ''' ψ'''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  let s := Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)
  let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  let q₂ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  let s₁ := q₁ / (κ * s)
  let s₂ := q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3)
  2 * s₁ + u * s₂

/-- Defining formula for `Asymptotics.morseCoordDeriv2`. -/
theorem morseCoordDeriv2_def (ψ'' ψ''' ψ'''' : ℝ → ℝ) (κ u : ℝ) :
    morseCoordDeriv2 ψ'' ψ''' ψ'''' κ u =
      2 * ((∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) /
        (κ * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ))) +
        u * ((∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)) /
          (κ * Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)) -
          (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) ^ 2 /
            (κ ^ 2 * (Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)) ^ 3)) := by rfl

/-- Value of `Asymptotics.morseCoordDeriv2` at `0` for `κ = ψ'' 0 > 0`: `ψ''' 0 / (3 * ψ'' 0)`. -/
@[simp, grind =]
theorem morseCoordDeriv2_zero {ψ'' ψ''' ψ'''' : ℝ → ℝ} {κ : ℝ}
    (hκ : κ = ψ'' 0) (h0 : 0 < ψ'' 0) :
    morseCoordDeriv2 ψ'' ψ''' ψ'''' κ 0 = ψ''' 0 / (3 * ψ'' 0) := by
  subst hκ
  rw [morseCoordDeriv2_def, phaseQuadQuotient_zero, zero_mul, add_zero]
  have hne : ψ'' 0 ≠ 0 := h0.ne'
  rw [show 2 * (ψ'' 0 / 2) / ψ'' 0 = 1 by field_simp [hne], Real.sqrt_one, mul_one]
  simp_rw [mul_zero, intervalIntegral.integral_mul_const]
  have hint : ∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) (t * (1 - t)) t := fun t _ ↦ by
      refine (((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
      ring
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t)) volume 0 1 :=
      (continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc1]
    norm_num
  rw [hint]
  field_simp [hne]
  ring

/-- `HasDerivWithinAt` on `[a, b]` (`a ≤ 0 ≤ b`) for `Asymptotics.morseCoord` with explicit
derivative `Asymptotics.morseCoordDeriv1`. -/
theorem hasDerivWithinAt_morseCoord_Icc {ψ'' ψ''' : ℝ → ℝ} {κ κ₀ a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hκ : 0 < κ) (hκ₀ : 0 < κ₀)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt ψ'' (ψ''' x) x) (hcont : ContinuousOn ψ''' (Icc a b))
    (hge : ∀ x ∈ Icc a b, κ₀ ≤ ψ'' x) :
    ∀ u ∈ Icc a b,
      HasDerivWithinAt (morseCoord ψ'' κ) (morseCoordDeriv1 ψ'' ψ''' κ u) (Icc a b) u := by
  intro u hu
  have hψ''_cont : ContinuousOn ψ'' (Icc a b) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hq_deriv := hasDerivWithinAt_phaseQuadQuotient_Icc ha hb hderiv hcont u hu
  have huIcc : uIcc 0 u ⊆ Icc a b := uIcc_subset_Icc ⟨ha, hb⟩ hu
  have hq_ge : κ₀ / 2 ≤ phaseQuadQuotient ψ'' u :=
    phaseQuadQuotient_ge_of_continuousOn (hψ''_cont.mono huIcc) fun x hx ↦ hge x (huIcc hx)
  have hq_pos : 0 < phaseQuadQuotient ψ'' u := by linarith
  have harg_pos : 0 < 2 * phaseQuadQuotient ψ'' u / κ := by positivity
  set q₁ : ℝ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  set s : ℝ := Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hs_deriv : HasDerivWithinAt (fun x ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ))
      (q₁ / (κ * s)) (Icc a b) u := by
    have hinner : HasDerivWithinAt (fun x ↦ 2 * phaseQuadQuotient ψ'' x / κ)
        (2 * q₁ / κ) (Icc a b) u :=
      (hq_deriv.const_mul 2).div_const κ
    have hs := (Real.hasDerivAt_sqrt harg_pos.ne').comp_hasDerivWithinAt u hinner
    refine hs.congr_deriv ?_
    change 1 / (2 * s) * (2 * q₁ / κ) = q₁ / (κ * s)
    field_simp [hs_ne, hκ_ne]
  have hdef : morseCoord ψ'' κ = fun x ↦ x * Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ) :=
    funext (morseCoord_def ψ'' κ)
  rw [hdef, morseCoordDeriv1_def]
  refine ((hasDerivWithinAt_id u (Icc a b)).mul hs_deriv).congr_deriv ?_
  change 1 * s + u * (q₁ / (κ * s)) = s + u * (q₁ / (κ * s))
  ring

/-- `HasDerivWithinAt` on `[a, b]` (`a ≤ 0 ≤ b`) for `Asymptotics.morseCoordDeriv1` with
explicit derivative `Asymptotics.morseCoordDeriv2`. -/
theorem hasDerivWithinAt_morseCoordDeriv1_Icc {ψ'' ψ''' ψ'''' : ℝ → ℝ} {κ κ₀ a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hκ : 0 < κ) (hκ₀ : 0 < κ₀)
    (hderiv2 : ∀ x ∈ Icc a b, HasDerivAt ψ'' (ψ''' x) x)
    (hderiv3 : ∀ x ∈ Icc a b, HasDerivAt ψ''' (ψ'''' x) x)
    (hcont4 : ContinuousOn ψ'''' (Icc a b)) (hge : ∀ x ∈ Icc a b, κ₀ ≤ ψ'' x) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (morseCoordDeriv1 ψ'' ψ''' κ)
      (morseCoordDeriv2 ψ'' ψ''' ψ'''' κ u) (Icc a b) u := by
  intro u hu
  have hψ''_cont : ContinuousOn ψ'' (Icc a b) :=
    fun x hx ↦ (hderiv2 x hx).continuousAt.continuousWithinAt
  have hψ'''_cont : ContinuousOn ψ''' (Icc a b) :=
    fun x hx ↦ (hderiv3 x hx).continuousAt.continuousWithinAt
  have hq_deriv := hasDerivWithinAt_phaseQuadQuotient_Icc ha hb hderiv2 hψ'''_cont u hu
  have hq₁_deriv : HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * x))
      (∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)) (Icc a b) u := by
    have h := hasDerivWithinAt_integral_mul_comp_Icc ha hb
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ t * (1 - t)) (Icc 0 1)) hderiv3 hcont4 u hu
    refine h.congr_deriv ?_
    congr 1; ext t; ring
  have huIcc : uIcc 0 u ⊆ Icc a b := uIcc_subset_Icc ⟨ha, hb⟩ hu
  have hq_ge : κ₀ / 2 ≤ phaseQuadQuotient ψ'' u :=
    phaseQuadQuotient_ge_of_continuousOn (hψ''_cont.mono huIcc) fun x hx ↦ hge x (huIcc hx)
  have hq_pos : 0 < phaseQuadQuotient ψ'' u := by linarith
  have harg_pos : 0 < 2 * phaseQuadQuotient ψ'' u / κ := by positivity
  set q₁ : ℝ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  set q₂ : ℝ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  set s : ℝ := Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hs_deriv : HasDerivWithinAt (fun x ↦ Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ))
      (q₁ / (κ * s)) (Icc a b) u := by
    have hinner := (hq_deriv.const_mul 2).div_const κ
    refine ((Real.hasDerivAt_sqrt harg_pos.ne').comp_hasDerivWithinAt u hinner).congr_deriv ?_
    change 1 / (2 * s) * (2 * q₁ / κ) = q₁ / (κ * s)
    field_simp [hs_ne, hκ_ne]
  have hs₁_deriv : HasDerivWithinAt
      (fun x ↦ (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * x)) /
        (κ * Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ)))
      (q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3)) (Icc a b) u := by
    have hdiv := hq₁_deriv.div (hs_deriv.const_mul κ) (mul_ne_zero hκ_ne hs_ne)
    refine hdiv.congr_deriv ?_
    change (q₂ * (κ * s) - q₁ * (κ * (q₁ / (κ * s)))) / (κ * s) ^ 2 =
      q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3)
    field_simp [hκ_ne, hs_ne]
  have hdef : morseCoordDeriv1 ψ'' ψ''' κ = fun x ↦
      Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ) +
        x * ((∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * x)) /
          (κ * Real.sqrt (2 * phaseQuadQuotient ψ'' x / κ))) :=
    funext (morseCoordDeriv1_def ψ'' ψ''' κ)
  rw [hdef, morseCoordDeriv2_def]
  refine (hs_deriv.add ((hasDerivWithinAt_id u (Icc a b)).mul hs₁_deriv)).congr_deriv ?_
  change q₁ / (κ * s) + (1 * (q₁ / (κ * s)) + u * (q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3))) =
    2 * (q₁ / (κ * s)) + u * (q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3))
  ring

/-! ### 2. Fresnel Integral on `[a, b]` (`a < 0 < b`) with Boundary Terms -/

private lemma integral_cexp_sq_zero_right (X : ℝ) :
    ∫ u in (0 : ℝ)..X, Complex.exp (Complex.I * (u : ℂ) ^ 2) =
      ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) -
        ((Real.fresnelCosTail X : ℂ) + Complex.I * (Real.fresnelSinTail X : ℂ)) := by
  let F : ℝ → ℂ := fun t ↦ -((Real.fresnelCosTail t : ℂ) + Complex.I * (Real.fresnelSinTail t : ℂ))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) X, HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) ^ 2)) t := by
    intro t _
    have hc : HasDerivAt (fun x : ℝ ↦ (Real.fresnelCosTail x : ℂ)) (-Real.cos (t ^ 2) : ℝ) t :=
      (Real.hasDerivAt_fresnelCosTail t).ofReal_comp
    have hs : HasDerivAt (fun x : ℝ ↦ (Real.fresnelSinTail x : ℂ)) (-Real.sin (t ^ 2) : ℝ) t :=
      (Real.hasDerivAt_fresnelSinTail t).ofReal_comp
    have hF : HasDerivAt F
        (-(((-Real.cos (t ^ 2) : ℝ) : ℂ) + Complex.I * ((-Real.sin (t ^ 2) : ℝ) : ℂ))) t :=
      (hc.add (hs.const_mul Complex.I)).neg
    refine hF.congr_deriv ?_
    rw [show Complex.I * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2)) volume 0 X :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2)).intervalIntegrable
      0 X
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma fresnelTail_zero_eq_sqrt_pi_div_two :
    (Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ) =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
    show Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi * Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_mul Real.pi_pos.le,
      show Real.sqrt (Real.pi * 2) / 2 = Real.sqrt (Real.pi / 2 * 4) / 2 by ring_nf,
      Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
    ring
  rw [hsqrt]
  push_cast
  ring

/-- **Fresnel integral on `[a, b]` (`a < 0 < b`) with boundary IBP terms**:
for every `0 < α`, `a < 0`, and `0 < b`,
`‖∫ y in a..b, exp (I * α * y ^ 2) - (√(π / α) * exp (I * π / 4) +
  exp (I * α * b ^ 2) / (2 * I * α * b) - exp (I * α * a ^ 2) / (2 * I * α * a))‖ ≤
  1 / (2 * α ^ 2) * (1 / (-a) ^ 3 + 1 / b ^ 3)`. -/
theorem norm_integral_cexp_quad_sub_le {α a b : ℝ} (hα : 0 < α) (ha : a < 0) (hb : 0 < b) :
    ‖(∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) -
        ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) +
          Complex.exp (Complex.I * ((α * b ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (b : ℂ)) -
          Complex.exp (Complex.I * ((α * a ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (a : ℂ)))‖ ≤
      1 / (2 * α ^ 2) * (1 / (-a) ^ 3 + 1 / b ^ 3) := by
  let s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα.le
  let A : ℝ := -s * a
  let B : ℝ := s * b
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hB_pos : 0 < B := mul_pos hs_pos hb
  have hscale : ∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) =
      ((1 / s : ℝ) : ℂ) * ∫ u in (-A)..B, Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := a) (b := b)
      (f := fun y : ℝ ↦ s * y) (f' := fun _ : ℝ ↦ s)
      (g := fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2))
      (fun y _ ↦ by simpa using (hasDerivAt_id y).const_mul s)
      continuousOn_const (by fun_prop)
    have hcongr : ∫ y in a..b, s • Complex.exp (Complex.I * ((s * y : ℝ) : ℂ) ^ 2) =
        ((s : ℝ) : ℂ) * ∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [Complex.real_smul]
      congr 2
      have hs_sq_c : (s : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast hs_sq
      push_cast
      rw [mul_pow, ← mul_assoc, mul_comm Complex.I ((s : ℂ) ^ 2), hs_sq_c]
      ring
    have hlim_a : s * a = -A := by dsimp only [A]; ring
    have hlim_b : s * b = B := rfl
    rw [Function.comp_def] at hcomp
    rw [hcongr, hlim_a, hlim_b] at hcomp
    have hsc_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    calc ∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))
        = (s : ℂ)⁻¹ * ((s : ℂ) * ∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) := by
          field_simp [hsc_ne]
      _ = ((1 / s : ℝ) : ℂ) * ∫ u in (-A)..B, Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
          rw [hcomp]; push_cast; ring
  have hsplit : ∫ u in (-A)..B, Complex.exp (Complex.I * (u : ℂ) ^ 2) =
      (∫ u in (0 : ℝ)..A, Complex.exp (Complex.I * (u : ℂ) ^ 2)) +
        ∫ u in (0 : ℝ)..B, Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
    have hint : ∀ c d : ℝ,
        IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2)) volume c d :=
      fun c d ↦ (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * (u : ℂ) ^ 2)).intervalIntegrable c d
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-A) 0) (hint 0 B)]
    have hneg : ∫ u in (-A)..(0 : ℝ), Complex.exp (Complex.I * (u : ℂ) ^ 2) =
        ∫ u in (0 : ℝ)..A, Complex.exp (Complex.I * (u : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) ^ 2)) (a := -A) (b := 0)
      simpa using h
    rw [hneg]
  let errA : ℂ := ((Real.fresnelCosTail A : ℂ) + Complex.I * (Real.fresnelSinTail A : ℂ)) -
    (-Complex.exp (Complex.I * (A : ℂ) ^ 2) / (2 * Complex.I * (A : ℂ)))
  let errB : ℂ := ((Real.fresnelCosTail B : ℂ) + Complex.I * (Real.fresnelSinTail B : ℂ)) -
    (-Complex.exp (Complex.I * (B : ℂ) ^ 2) / (2 * Complex.I * (B : ℂ)))
  have hA_sq : ((A : ℂ) ^ 2) = ((α * a ^ 2 : ℝ) : ℂ) := by
    have hs_sq_c : (s : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast hs_sq
    dsimp only [A]; push_cast
    calc (-(s : ℂ) * (a : ℂ)) ^ 2 = (s : ℂ) ^ 2 * (a : ℂ) ^ 2 := by ring
      _ = (α : ℂ) * (a : ℂ) ^ 2 := by rw [hs_sq_c]
  have hB_sq : ((B : ℂ) ^ 2) = ((α * b ^ 2 : ℝ) : ℂ) := by
    have hs_sq_c : (s : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast hs_sq
    dsimp only [B]; push_cast
    calc ((s : ℂ) * (b : ℂ)) ^ 2 = (s : ℂ) ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = (α : ℂ) * (b : ℂ) ^ 2 := by rw [hs_sq_c]
  have hid : (∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) -
        ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) +
          Complex.exp (Complex.I * ((α * b ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (b : ℂ)) -
          Complex.exp (Complex.I * ((α * a ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (a : ℂ))) =
      -((1 / s : ℝ) : ℂ) * (errA + errB) := by
    rw [hscale, hsplit, integral_cexp_sq_zero_right A, integral_cexp_sq_zero_right B,
      fresnelTail_zero_eq_sqrt_pi_div_two]
    have hsqrt_div : Real.sqrt (Real.pi / α) = Real.sqrt Real.pi / s := by
      rw [Real.sqrt_div Real.pi_pos.le]
    have htailA : (Real.fresnelCosTail A : ℂ) + Complex.I * (Real.fresnelSinTail A : ℂ) =
        errA + (-Complex.exp (Complex.I * ((α * a ^ 2 : ℝ) : ℂ)) / (2 * Complex.I * (A : ℂ))) := by
      dsimp only [errA]; rw [hA_sq]; ring
    have htailB : (Real.fresnelCosTail B : ℂ) + Complex.I * (Real.fresnelSinTail B : ℂ) =
        errB + (-Complex.exp (Complex.I * ((α * b ^ 2 : ℝ) : ℂ)) / (2 * Complex.I * (B : ℂ))) := by
      dsimp only [errB]; rw [hB_sq]; ring
    rw [htailA, htailB, hsqrt_div]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hA_c : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hB_c : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    have hs_sq_c : (s : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast hs_sq
    set eA : ℂ := Complex.exp (Complex.I * ((α * a ^ 2 : ℝ) : ℂ))
    set eB : ℂ := Complex.exp (Complex.I * ((α * b ^ 2 : ℝ) : ℂ))
    set ePi : ℂ := Complex.exp (Complex.I * (Real.pi / 4 : ℂ))
    dsimp only [A, B]
    push_cast
    field_simp [ha_ne, hb_ne, hs_c, hα_c, hA_c, hB_c, Complex.I_ne_zero]
    ring_nf
    rw [hs_sq_c]
    ring
  rw [hid, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / s)]
  have hbdA := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hA_pos
  have hbdB := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hB_pos
  have htri : ‖errA + errB‖ ≤ 1 / (2 * A ^ 3) + 1 / (2 * B ^ 3) :=
    (norm_add_le errA errB).trans (add_le_add hbdA hbdB)
  have hcalc : (1 / s) * (1 / (2 * A ^ 3) + 1 / (2 * B ^ 3)) =
      1 / (2 * α ^ 2) * (1 / (-a) ^ 3 + 1 / b ^ 3) := by
    have ha_ne : a ≠ 0 := ha.ne
    have hb_ne : b ≠ 0 := hb.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    dsimp only [A, B]
    have hA3 : (-s * a) ^ 3 = s ^ 3 * (-a) ^ 3 := by ring
    have hB3 : (s * b) ^ 3 = s ^ 3 * b ^ 3 := by ring
    rw [hA3, hB3]
    have hs4 : s * s ^ 3 = α ^ 2 := by linear_combination (s ^ 2 + α) * hs_sq
    field_simp [hs_ne, ha_ne, hb_ne, hα_ne]
    rw [show s ^ 4 = s * s ^ 3 by ring, hs4]
    ring
  calc (1 / s) * ‖errA + errB‖ ≤ (1 / s) * (1 / (2 * A ^ 3) + 1 / (2 * B ^ 3)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 1 / (2 * α ^ 2) * (1 / (-a) ^ 3 + 1 / b ^ 3) := hcalc

/-- Corollary of `Asymptotics.norm_integral_cexp_quad_sub_le` when `1 ≤ α`, weakening `α ^ 2`
to `α ^ (3 / 2 : ℝ)`. -/
theorem norm_integral_cexp_quad_sub_le_of_one_le {α a b : ℝ} (hα : 1 ≤ α) (ha : a < 0)
    (hb : 0 < b) :
    ‖(∫ y in a..b, Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ))) -
        ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) +
          Complex.exp (Complex.I * ((α * b ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (b : ℂ)) -
          Complex.exp (Complex.I * ((α * a ^ 2 : ℝ) : ℂ)) /
            (2 * Complex.I * (α : ℂ) * (a : ℂ)))‖ ≤
      1 / (2 * α ^ (3 / 2 : ℝ)) * (1 / (-a) ^ 3 + 1 / b ^ 3) := by
  refine (norm_integral_cexp_quad_sub_le (by linarith) ha hb).trans ?_
  have hrpow : α ^ (3 / 2 : ℝ) ≤ α ^ 2 := by
    rw [← Real.rpow_natCast α 2]
    exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num)
  have h1 : 1 / (2 * α ^ 2) ≤ 1 / (2 * α ^ (3 / 2 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hneg_a : 0 < -a := neg_pos.mpr ha
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ### 3. Twice-Iterated Integration by Parts on Non-Stationary Intervals -/

/-- First-step non-stationary integration-by-parts amplitude `(g / ϕ')'`. -/
noncomputable def nonstationaryIBP1 (ϕ' ϕ'' : ℝ → ℝ) (g g' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g' x / (ϕ' x : ℂ) - g x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 2

/-- Defining formula for `Asymptotics.nonstationaryIBP1`. -/
theorem nonstationaryIBP1_def (ϕ' ϕ'' : ℝ → ℝ) (g g' : ℝ → ℂ) (x : ℝ) :
    nonstationaryIBP1 ϕ' ϕ'' g g' x =
      g' x / (ϕ' x : ℂ) - g x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 2 := by rfl

/-- Simplification of `Asymptotics.nonstationaryIBP1` when `g' x = 0` and `ϕ'' x = 0`. -/
@[simp, grind =]
theorem nonstationaryIBP1_zero_deriv (ϕ' : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    nonstationaryIBP1 ϕ' (fun _ ↦ 0) g (fun _ ↦ 0) x = 0 := by
  simp [nonstationaryIBP1_def]

/-- Second-step non-stationary integration-by-parts amplitude `((g / ϕ')' / ϕ')'`. -/
noncomputable def nonstationaryIBP2 (ϕ' ϕ'' ϕ''' : ℝ → ℝ) (g g' g'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g'' x / (ϕ' x : ℂ) ^ 2 - 3 * g' x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 3 -
    g x * (ϕ''' x : ℂ) / (ϕ' x : ℂ) ^ 3 + 3 * g x * (ϕ'' x : ℂ) ^ 2 / (ϕ' x : ℂ) ^ 4

/-- Defining formula for `Asymptotics.nonstationaryIBP2`. -/
theorem nonstationaryIBP2_def (ϕ' ϕ'' ϕ''' : ℝ → ℝ) (g g' g'' : ℝ → ℂ) (x : ℝ) :
    nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x =
      g'' x / (ϕ' x : ℂ) ^ 2 - 3 * g' x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 3 -
        g x * (ϕ''' x : ℂ) / (ϕ' x : ℂ) ^ 3 + 3 * g x * (ϕ'' x : ℂ) ^ 2 / (ϕ' x : ℂ) ^ 4 := by
  rfl

/-- Simplification of `Asymptotics.nonstationaryIBP2` for constant amplitude and linear phase. -/
@[simp, grind =]
theorem nonstationaryIBP2_zero_deriv (ϕ' : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    nonstationaryIBP2 ϕ' (fun _ ↦ 0) (fun _ ↦ 0) g (fun _ ↦ 0) (fun _ ↦ 0) x = 0 := by
  simp [nonstationaryIBP2_def]

private lemma hasDerivAt_div_phaseDeriv {ϕ' ϕ'' : ℝ → ℝ} {g g' : ℝ → ℂ} {x : ℝ}
    (hg : HasDerivAt g (g' x) x) (hϕ' : HasDerivAt ϕ' (ϕ'' x) x) (hne : ϕ' x ≠ 0) :
    HasDerivAt (fun t ↦ g t / (ϕ' t : ℂ)) (nonstationaryIBP1 ϕ' ϕ'' g g' x) x := by
  have hc : HasDerivAt (fun t ↦ (ϕ' t : ℂ)) (ϕ'' x : ℂ) x := hϕ'.ofReal_comp
  have hne_c : (ϕ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  refine (hg.div hc hne_c).congr_deriv ?_
  rw [nonstationaryIBP1_def]
  field_simp [hne_c]

private lemma hasDerivAt_nonstationaryIBP1_div {ϕ' ϕ'' ϕ''' : ℝ → ℝ} {g g' g'' : ℝ → ℂ} {x : ℝ}
    (hg : HasDerivAt g (g' x) x) (hg' : HasDerivAt g' (g'' x) x)
    (hϕ' : HasDerivAt ϕ' (ϕ'' x) x) (hϕ'' : HasDerivAt ϕ'' (ϕ''' x) x) (hne : ϕ' x ≠ 0) :
    HasDerivAt (fun t ↦ nonstationaryIBP1 ϕ' ϕ'' g g' t / (ϕ' t : ℂ))
      (nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x) x := by
  have hϕ'_c : HasDerivAt (fun t ↦ (ϕ' t : ℂ)) (ϕ'' x : ℂ) x := hϕ'.ofReal_comp
  have hϕ''_c : HasDerivAt (fun t ↦ (ϕ'' t : ℂ)) (ϕ''' x : ℂ) x := hϕ''.ofReal_comp
  have hne_c : (ϕ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hq1 : HasDerivAt (fun t ↦ g' t / (ϕ' t : ℂ) ^ 2)
      ((g'' x * (ϕ' x : ℂ) ^ 2 - g' x * (2 * (ϕ' x : ℂ) * (ϕ'' x : ℂ))) /
        ((ϕ' x : ℂ) ^ 2) ^ 2) x := by
    have hsq : HasDerivAt (fun t ↦ (ϕ' t : ℂ) ^ 2) (2 * (ϕ' x : ℂ) * (ϕ'' x : ℂ)) x := by
      refine (hϕ'_c.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact hg'.div hsq (pow_ne_zero 2 hne_c)
  have hq2 : HasDerivAt (fun t ↦ g t * (ϕ'' t : ℂ) / (ϕ' t : ℂ) ^ 3)
      (((g' x * (ϕ'' x : ℂ) + g x * (ϕ''' x : ℂ)) * (ϕ' x : ℂ) ^ 3 -
        (g x * (ϕ'' x : ℂ)) * (3 * (ϕ' x : ℂ) ^ 2 * (ϕ'' x : ℂ))) /
        ((ϕ' x : ℂ) ^ 3) ^ 2) x := by
    have hnum := hg.mul hϕ''_c
    have hcub : HasDerivAt (fun t ↦ (ϕ' t : ℂ) ^ 3) (3 * (ϕ' x : ℂ) ^ 2 * (ϕ'' x : ℂ)) x := by
      refine (hϕ'_c.pow 3).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    exact hnum.div hcub (pow_ne_zero 3 hne_c)
  have heq : (fun t ↦ nonstationaryIBP1 ϕ' ϕ'' g g' t / (ϕ' t : ℂ)) =
      fun t ↦ g' t / (ϕ' t : ℂ) ^ 2 - g t * (ϕ'' t : ℂ) / (ϕ' t : ℂ) ^ 3 := by
    ext t
    rw [nonstationaryIBP1_def]
    ring
  rw [heq, nonstationaryIBP2_def]
  refine (hq1.sub hq2).congr_deriv ?_
  field_simp [hne_c]
  ring

/-- Single-step integration by parts for `(ϕ' x : ℂ) * h x * exp (I * Λ * ϕ x)` on `[a, b]`
when `ϕ` and `h` are continuous on `[a, b]` and differentiable on `(a, b)` with continuous
derivatives on `[a, b]`. -/
theorem oscillatory_integral_deriv_phase_mul_ibp {ϕ ϕ' : ℝ → ℝ} {h h' : ℝ → ℂ} {a b Λ : ℝ}
    (hab : a ≤ b) (hΛ : Λ ≠ 0)
    (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hϕ : ∀ x ∈ Ioo a b, HasDerivAt ϕ (ϕ' x) x) (hϕ'_cont : ContinuousOn ϕ' (Icc a b))
    (hh_cont : ContinuousOn h (Icc a b))
    (hh : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x) (hh'_cont : ContinuousOn h' (Icc a b)) :
    ∫ x in a..b, (ϕ' x : ℂ) * h x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      (h b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ)) -
        h a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ))) -
        (1 / (Complex.I * (Λ : ℂ))) *
          ∫ x in a..b, h' x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) / (Complex.I * (Λ : ℂ))
  let E' : ℝ → ℂ := fun x ↦ (ϕ' x : ℂ) * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))
  have hΛ_c : Complex.I * (Λ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΛ)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hE_cont : ContinuousOn E (uIcc a b) := by
    rw [huIcc]
    exact (continuousOn_exp_I_mul (continuousOn_const.mul hϕ_cont)).div_const _
  have hE_deriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt E (E' x) x := by
    rw [min_eq_left hab, max_eq_right hab]
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((Λ * ϕ t : ℝ) : ℂ))
        (Complex.I * ((Λ * ϕ' x : ℝ) : ℂ)) x := by
      have hof : HasDerivAt (fun t : ℝ ↦ ((Λ * ϕ t : ℝ) : ℂ)) ((Λ * ϕ' x : ℝ) : ℂ) x :=
        ((hϕ x hx).const_mul Λ).ofReal_comp
      exact hof.const_mul Complex.I
    have h2 := (h1.cexp).div_const (Complex.I * (Λ : ℂ))
    refine h2.congr_deriv ?_
    dsimp only [E']
    have hΛ_re : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
    set e := Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))
    push_cast
    field_simp [hΛ_c, hΛ_re]
  have hE'_int : IntervalIntegrable E' volume a b := by
    have hcont : ContinuousOn E' (Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn hϕ'_cont).mul
        (continuousOn_exp_I_mul (continuousOn_const.mul hϕ_cont))
    exact hcont.intervalIntegrable_of_Icc hab
  have hh'_int : IntervalIntegrable h' volume a b := hh'_cont.intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := h) (v := E) (u' := h') (v' := E')
    (by rwa [huIcc]) hE_cont (by simpa [hab] using hh) hE_deriv hh'_int hE'_int
  have hLHS : ∫ x in a..b, (ϕ' x : ℂ) * h x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      ∫ x in a..b, h x * E' x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [E']; ring
  have hRHS : ∫ x in a..b, h' x * E x = (1 / (Complex.I * (Λ : ℂ))) *
      ∫ x in a..b, h' x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [E]; ring
  rw [hLHS, hibp, hRHS]
  dsimp only [E]
  ring

/-- Interior-`HasDerivAt` version of twice-iterated non-stationary integration by parts
on `[a, b]`. -/
theorem oscillatory_nonstationary_ibp2_eq_of_Ioo
    {ϕ ϕ' ϕ'' ϕ''' : ℝ → ℝ} {g g' g'' : ℝ → ℂ} {a b Λ : ℝ}
    (hab : a ≤ b) (hΛ : Λ ≠ 0)
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ : ∀ x ∈ Ioo a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ'_cont : ContinuousOn ϕ' (Icc a b)) (hϕ' : ∀ x ∈ Ioo a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_cont : ContinuousOn ϕ'' (Icc a b)) (hϕ'' : ∀ x ∈ Ioo a b, HasDerivAt ϕ'' (ϕ''' x) x)
    (hϕ'''_cont : ContinuousOn ϕ''' (Icc a b)) (hϕ'_ne : ∀ x ∈ Icc a b, ϕ' x ≠ 0)
    (hg_cont : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc a b)) (hg' : ∀ x ∈ Ioo a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b)) :
    ∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      (g b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' b : ℂ)) -
        g a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' a : ℂ))) +
        (1 / (Λ : ℂ) ^ 2) *
          (nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
              Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) -
            nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
              Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) -
            ∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
              Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) := by
  let h : ℝ → ℂ := fun x ↦ g x / (ϕ' x : ℂ)
  let H : ℝ → ℂ := nonstationaryIBP1 ϕ' ϕ'' g g'
  let k : ℝ → ℂ := fun x ↦ H x / (ϕ' x : ℂ)
  let H₁ : ℝ → ℂ := nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g''
  have hϕ'_c_cont : ContinuousOn (fun x ↦ (ϕ' x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hϕ'_cont
  have hϕ''_c_cont : ContinuousOn (fun x ↦ (ϕ'' x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hϕ''_cont
  have hϕ'''_c_cont : ContinuousOn (fun x ↦ (ϕ''' x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hϕ'''_cont
  have hne_c : ∀ x ∈ Icc a b, (ϕ' x : ℂ) ≠ 0 :=
    fun x hx ↦ Complex.ofReal_ne_zero.mpr (hϕ'_ne x hx)
  have hh_cont : ContinuousOn h (Icc a b) := hg_cont.div hϕ'_c_cont hne_c
  have hh : ∀ x ∈ Ioo a b, HasDerivAt h (H x) x := fun x hx ↦
    hasDerivAt_div_phaseDeriv (hg x hx) (hϕ' x hx) (hϕ'_ne x (Ioo_subset_Icc_self hx))
  have hH_cont : ContinuousOn H (Icc a b) := by
    have hdef : H = fun x ↦ g' x / (ϕ' x : ℂ) - g x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 2 :=
      funext (nonstationaryIBP1_def ϕ' ϕ'' g g')
    rw [hdef]
    exact (hg'_cont.div hϕ'_c_cont hne_c).sub
      ((hg_cont.mul hϕ''_c_cont).div (hϕ'_c_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hne_c x hx))
  have hk_cont : ContinuousOn k (Icc a b) := hH_cont.div hϕ'_c_cont hne_c
  have hk : ∀ x ∈ Ioo a b, HasDerivAt k (H₁ x) x := fun x hx ↦
    hasDerivAt_nonstationaryIBP1_div (hg x hx) (hg' x hx) (hϕ' x hx) (hϕ'' x hx)
      (hϕ'_ne x (Ioo_subset_Icc_self hx))
  have hH₁_cont : ContinuousOn H₁ (Icc a b) := by
    have hdef : H₁ = fun x ↦ g'' x / (ϕ' x : ℂ) ^ 2 -
        3 * g' x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 3 -
        g x * (ϕ''' x : ℂ) / (ϕ' x : ℂ) ^ 3 + 3 * g x * (ϕ'' x : ℂ) ^ 2 / (ϕ' x : ℂ) ^ 4 :=
      funext (nonstationaryIBP2_def ϕ' ϕ'' ϕ''' g g' g'')
    rw [hdef]
    exact (((hg''_cont.div (hϕ'_c_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hne_c x hx)).sub
      (((continuousOn_const.mul hg'_cont).mul hϕ''_c_cont).div (hϕ'_c_cont.pow 3)
        fun x hx ↦ pow_ne_zero 3 (hne_c x hx))).sub
      ((hg_cont.mul hϕ'''_c_cont).div (hϕ'_c_cont.pow 3)
        fun x hx ↦ pow_ne_zero 3 (hne_c x hx))).add
      (((continuousOn_const.mul hg_cont).mul (hϕ''_c_cont.pow 2)).div (hϕ'_c_cont.pow 4)
        fun x hx ↦ pow_ne_zero 4 (hne_c x hx))
  have hibp1 :=
    oscillatory_integral_deriv_phase_mul_ibp hab hΛ hϕ_cont hϕ hϕ'_cont hh_cont hh hH_cont
  have hibp2 :=
    oscillatory_integral_deriv_phase_mul_ibp hab hΛ hϕ_cont hϕ hϕ'_cont hk_cont hk hH₁_cont
  have hstep1 : ∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      ∫ x in a..b, (ϕ' x : ℂ) * h x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    have hne := hne_c x hx
    dsimp only [h]; field_simp [hne]
  have hstep2 : ∫ x in a..b, H x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      ∫ x in a..b, (ϕ' x : ℂ) * k x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    have hne := hne_c x hx
    dsimp only [k]; field_simp [hne]
  rw [hstep1, hibp1, hstep2, hibp2]
  have hΛ_ne : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
  have ha_ne : (ϕ' a : ℂ) ≠ 0 := hne_c a ⟨le_rfl, hab⟩
  have hb_ne : (ϕ' b : ℂ) ≠ 0 := hne_c b ⟨hab, le_rfl⟩
  dsimp only [h, k]
  set ea := Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ))
  set eb := Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ))
  field_simp [hΛ_ne, ha_ne, hb_ne, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Twice-iterated non-stationary integration by parts identity** on `[a, b]`:
exact two-step integration-by-parts expansion of `∫ x in a..b, g x * exp (I * Λ * ϕ x)` when
`ϕ' x ≠ 0` on `[a, b]`. -/
theorem oscillatory_nonstationary_ibp2_eq
    {ϕ ϕ' ϕ'' ϕ''' : ℝ → ℝ} {g g' g'' : ℝ → ℂ} {a b Λ : ℝ}
    (hab : a ≤ b) (hΛ : Λ ≠ 0)
    (hϕ : ∀ x ∈ Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ'' : ∀ x ∈ Icc a b, HasDerivAt ϕ'' (ϕ''' x) x)
    (hϕ'''_cont : ContinuousOn ϕ''' (Icc a b)) (hϕ'_ne : ∀ x ∈ Icc a b, ϕ' x ≠ 0)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b)) :
    ∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ)) =
      (g b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' b : ℂ)) -
        g a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' a : ℂ))) +
        (1 / (Λ : ℂ) ^ 2) *
          (nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
              Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) -
            nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
              Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) -
            ∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
              Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) :=
  oscillatory_nonstationary_ibp2_eq_of_Ioo hab hΛ
    (fun x hx ↦ (hϕ x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hϕ' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ' x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hϕ'' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ'' x (Ioo_subset_Icc_self hx))
    hϕ'''_cont hϕ'_ne
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg' x (Ioo_subset_Icc_self hx)) hg''_cont

/-- Interior-`HasDerivAt` version of the $O(\Lambda^{-2})$ non-stationary integration-by-parts
remainder bound on `[a, b]`. -/
theorem norm_oscillatory_nonstationary_ibp2_le_of_Ioo
    {ϕ ϕ' ϕ'' ϕ''' : ℝ → ℝ} {g g' g'' : ℝ → ℂ} {a b Λ : ℝ}
    (hab : a ≤ b) (hΛ : Λ ≠ 0)
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ : ∀ x ∈ Ioo a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ'_cont : ContinuousOn ϕ' (Icc a b)) (hϕ' : ∀ x ∈ Ioo a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ''_cont : ContinuousOn ϕ'' (Icc a b)) (hϕ'' : ∀ x ∈ Ioo a b, HasDerivAt ϕ'' (ϕ''' x) x)
    (hϕ'''_cont : ContinuousOn ϕ''' (Icc a b)) (hϕ'_ne : ∀ x ∈ Icc a b, ϕ' x ≠ 0)
    (hg_cont : ContinuousOn g (Icc a b)) (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc a b)) (hg' : ∀ x ∈ Ioo a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b)) :
    ‖(∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) -
        (g b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ϕ' b : ℂ)) -
          g a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ϕ' a : ℂ)))‖ ≤
      (1 / Λ ^ 2) *
        (‖nonstationaryIBP1 ϕ' ϕ'' g g' b‖ / |ϕ' b| +
          ‖nonstationaryIBP1 ϕ' ϕ'' g g' a‖ / |ϕ' a| +
          ∫ x in a..b, ‖nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x‖) := by
  have hid := oscillatory_nonstationary_ibp2_eq_of_Ioo hab hΛ hϕ_cont hϕ hϕ'_cont hϕ' hϕ''_cont hϕ''
    hϕ'''_cont hϕ'_ne hg_cont hg hg'_cont hg' hg''_cont
  have hsub : (∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) -
      (g b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' b : ℂ)) -
        g a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) /
          (Complex.I * (Λ : ℂ) * (ϕ' a : ℂ))) =
      (1 / (Λ : ℂ) ^ 2) *
        (nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
            Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) -
          nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
            Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) -
          ∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
            Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) := by
    linear_combination hid
  rw [hsub, norm_mul, show (1 / (Λ : ℂ) ^ 2) = ((1 / Λ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Λ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm_b : ‖nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
      Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ))‖ =
      ‖nonstationaryIBP1 ϕ' ϕ'' g g' b‖ / |ϕ' b| := by
    rw [norm_mul, norm_div, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_a : ‖nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
      Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ))‖ =
      ‖nonstationaryIBP1 ϕ' ϕ'' g g' a‖ / |ϕ' a| := by
    rw [norm_mul, norm_div, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hH₁_cont : ContinuousOn (nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'') (Icc a b) := by
    have hϕ'_c_cont : ContinuousOn (fun x ↦ (ϕ' x : ℂ)) (Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn hϕ'_cont
    have hϕ''_c_cont : ContinuousOn (fun x ↦ (ϕ'' x : ℂ)) (Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn hϕ''_cont
    have hϕ'''_c_cont : ContinuousOn (fun x ↦ (ϕ''' x : ℂ)) (Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn hϕ'''_cont
    have hne_c : ∀ x ∈ Icc a b, (ϕ' x : ℂ) ≠ 0 :=
      fun x hx ↦ Complex.ofReal_ne_zero.mpr (hϕ'_ne x hx)
    have hdef : nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' = fun x ↦ g'' x / (ϕ' x : ℂ) ^ 2 -
        3 * g' x * (ϕ'' x : ℂ) / (ϕ' x : ℂ) ^ 3 -
        g x * (ϕ''' x : ℂ) / (ϕ' x : ℂ) ^ 3 + 3 * g x * (ϕ'' x : ℂ) ^ 2 / (ϕ' x : ℂ) ^ 4 :=
      funext (nonstationaryIBP2_def ϕ' ϕ'' ϕ''' g g' g'')
    rw [hdef]
    exact (((hg''_cont.div (hϕ'_c_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hne_c x hx)).sub
      (((continuousOn_const.mul hg'_cont).mul hϕ''_c_cont).div (hϕ'_c_cont.pow 3)
        fun x hx ↦ pow_ne_zero 3 (hne_c x hx))).sub
      ((hg_cont.mul hϕ'''_c_cont).div (hϕ'_c_cont.pow 3)
        fun x hx ↦ pow_ne_zero 3 (hne_c x hx))).add
      (((continuousOn_const.mul hg_cont).mul (hϕ''_c_cont.pow 2)).div (hϕ'_c_cont.pow 4)
        fun x hx ↦ pow_ne_zero 4 (hne_c x hx))
  have hint_norm : IntervalIntegrable
      (fun x ↦ ‖nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x‖) volume a b :=
    hH₁_cont.norm.intervalIntegrable_of_Icc hab
  have hnorm_int : ‖∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
      Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))‖ ≤
      ∫ x in a..b, ‖nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun x _ ↦ ?_)
      hint_norm
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
  calc ‖_‖ ≤ ‖nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
          Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) -
          nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
          Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ))‖ +
          ‖∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
            Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ ≤ (‖nonstationaryIBP1 ϕ' ϕ'' g g' b / (ϕ' b : ℂ) *
          Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ))‖ +
          ‖nonstationaryIBP1 ϕ' ϕ'' g g' a / (ϕ' a : ℂ) *
          Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ))‖) +
          ‖∫ x in a..b, nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x *
            Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖nonstationaryIBP1 ϕ' ϕ'' g g' b‖ / |ϕ' b| +
          ‖nonstationaryIBP1 ϕ' ϕ'' g g' a‖ / |ϕ' a| +
          ∫ x in a..b, ‖nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x‖ := by
        rw [hnorm_b, hnorm_a]; gcongr

/-- **Twice-iterated non-stationary integration-by-parts bound** on `[a, b]`:
bounds the error after subtracting the $O(\Lambda^{-1})$ boundary terms by $O(\Lambda^{-2})$. -/
theorem norm_oscillatory_nonstationary_ibp2_le
    {ϕ ϕ' ϕ'' ϕ''' : ℝ → ℝ} {g g' g'' : ℝ → ℂ} {a b Λ : ℝ}
    (hab : a ≤ b) (hΛ : Λ ≠ 0)
    (hϕ : ∀ x ∈ Icc a b, HasDerivAt ϕ (ϕ' x) x)
    (hϕ' : ∀ x ∈ Icc a b, HasDerivAt ϕ' (ϕ'' x) x)
    (hϕ'' : ∀ x ∈ Icc a b, HasDerivAt ϕ'' (ϕ''' x) x)
    (hϕ'''_cont : ContinuousOn ϕ''' (Icc a b)) (hϕ'_ne : ∀ x ∈ Icc a b, ϕ' x ≠ 0)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b)) :
    ‖(∫ x in a..b, g x * Complex.exp (Complex.I * ((Λ * ϕ x : ℝ) : ℂ))) -
        (g b * Complex.exp (Complex.I * ((Λ * ϕ b : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ϕ' b : ℂ)) -
          g a * Complex.exp (Complex.I * ((Λ * ϕ a : ℝ) : ℂ)) /
            (Complex.I * (Λ : ℂ) * (ϕ' a : ℂ)))‖ ≤
      (1 / Λ ^ 2) *
        (‖nonstationaryIBP1 ϕ' ϕ'' g g' b‖ / |ϕ' b| +
          ‖nonstationaryIBP1 ϕ' ϕ'' g g' a‖ / |ϕ' a| +
          ∫ x in a..b, ‖nonstationaryIBP2 ϕ' ϕ'' ϕ''' g g' g'' x‖) :=
  norm_oscillatory_nonstationary_ibp2_le_of_Ioo hab hΛ
    (fun x hx ↦ (hϕ x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hϕ' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ' x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hϕ'' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hϕ'' x (Ioo_subset_Icc_self hx))
    hϕ'''_cont hϕ'_ne
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg' x (Ioo_subset_Icc_self hx)) hg''_cont

end Asymptotics

module

public import PaperLib.Analysis.Asymptotics.StationaryPhase1D
public import PaperLib.Analysis.Fourier.OscillatoryMonotone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher-Order Derivatives and Remainder Quotient for the 1D Morse Coordinate

This module establishes the $C^5$/$C^3$ higher-derivative bounds and smooth remainder quotient
representation supporting the quantitative one-dimensional Morse stationary phase theorem on
$[a, b]$ ($a < 0 < b$), building on `Asymptotics.phaseQuadQuotient` and `Asymptotics.morseCoord`
from `PaperLib.Analysis.Asymptotics.StationaryPhase1D`.

Specifically:
1. `Asymptotics.norm_integral_mul_exp_I_le_of_deriv2_ge_c1_within`: `HasDerivWithinAt` version of
   the complex $C^1$-amplitude second-derivative Van der Corput estimate on $[a, b]$.
2. `Asymptotics.morseScale`, `Asymptotics.morseScaleDeriv1`, `Asymptotics.morseScaleDeriv2`,
   `Asymptotics.morseScaleDeriv3`, `Asymptotics.morseCoordDeriv3`: smooth scaling factor
   $s(u) = \sqrt{2 q(u) / \kappa}$ in $w(u) = u s(u)$ and its derivatives up to order $3$
   (`morseScale_range_and_derivs`, `morseScale_deriv_bounds`).
3. `Asymptotics.morseRemainder_bounds_and_derivs`: explicit $C^2([a, b])$ remainder quotient $Q$
   satisfying $u s(u) Q(u) = g(u) / w'(u) - g(0) / w'(0)$ together with uniform bounds on $Q'$
   and $Q''$ obtained without sixth derivatives of $\psi$ via a parametric integration-by-parts
   identity in the Taylor variable $t \in [0, 1]$.

All results hold under standard Lean axioms.

## Main declarations

* `Asymptotics.norm_integral_mul_exp_I_le_of_deriv2_ge_c1_within`: $C^1$-amplitude
  second-derivative Van der Corput bound on $[a, b]$ under `HasDerivWithinAt`.
* `Asymptotics.morseScale`, `Asymptotics.morseScaleDeriv1`, `Asymptotics.morseScaleDeriv2`,
  `Asymptotics.morseScaleDeriv3`, `Asymptotics.morseCoordDeriv3` (and `_def` lemmas).
* `Asymptotics.morseScale_const`, `Asymptotics.morseScaleDeriv1_zero_deriv`,
  `Asymptotics.morseScale_range_and_derivs`, `Asymptotics.morseScale_deriv_bounds`,
  `Asymptotics.morseRemainder_bounds_and_derivs`.

## References

* Fedor Kuyanov, Alexey Slizkov, *Feynman checkers: number-theoretic properties*,
  arXiv:2210.07306 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### Morse Scaling Factor and Higher Derivatives -/

/-- Smooth scaling factor $s(u) = \sqrt{2 q(u) / \kappa}$ such that `morseCoord ψ'' κ u =
u * morseScale ψ'' κ u`. -/
noncomputable def morseScale (ψ'' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ)

/-- Defining formula for `Asymptotics.morseScale`. -/
theorem morseScale_def (ψ'' : ℝ → ℝ) (κ u : ℝ) :
    morseScale ψ'' κ u = Real.sqrt (2 * phaseQuadQuotient ψ'' u / κ) := by rfl

/-- First derivative $s'(u) = q'(u) / (\kappa s(u))$ of `Asymptotics.morseScale`. -/
noncomputable def morseScaleDeriv1 (ψ'' ψ''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) / (κ * morseScale ψ'' κ u)

/-- Defining formula for `Asymptotics.morseScaleDeriv1`. -/
theorem morseScaleDeriv1_def (ψ'' ψ''' : ℝ → ℝ) (κ u : ℝ) :
    morseScaleDeriv1 ψ'' ψ''' κ u =
      (∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)) / (κ * morseScale ψ'' κ u) := by rfl

/-- Second derivative $s''(u) = q''(u) / (\kappa s(u)) - q'(u)^2 / (\kappa^2 s(u)^3)$ of
`Asymptotics.morseScale`. -/
noncomputable def morseScaleDeriv2 (ψ'' ψ''' ψ'''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  let s := morseScale ψ'' κ u
  let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  let q₂ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3)

/-- Defining formula for `Asymptotics.morseScaleDeriv2`. -/
theorem morseScaleDeriv2_def (ψ'' ψ''' ψ'''' : ℝ → ℝ) (κ u : ℝ) :
    morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u =
      let s := morseScale ψ'' κ u
      let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
      let q₂ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
      q₂ / (κ * s) - q₁ ^ 2 / (κ ^ 2 * s ^ 3) := by rfl

/-- Third derivative $s'''(u)$ of `Asymptotics.morseScale`. -/
noncomputable def morseScaleDeriv3 (ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  let s := morseScale ψ'' κ u
  let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  let q₂ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  let q₃ := ∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t) * ψ''''' (t * u)
  q₃ / (κ * s) - 3 * q₁ * q₂ / (κ ^ 2 * s ^ 3) + 3 * q₁ ^ 3 / (κ ^ 3 * s ^ 5)

/-- Defining formula for `Asymptotics.morseScaleDeriv3`. -/
theorem morseScaleDeriv3_def (ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ) (κ u : ℝ) :
    morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u =
      let s := morseScale ψ'' κ u
      let q₁ := ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
      let q₂ := ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
      let q₃ := ∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t) * ψ''''' (t * u)
      q₃ / (κ * s) - 3 * q₁ * q₂ / (κ ^ 2 * s ^ 3) + 3 * q₁ ^ 3 / (κ ^ 3 * s ^ 5) := by rfl

/-- Third derivative $w'''(u) = 3 s''(u) + u s'''(u)$ of the Morse coordinate `morseCoord`. -/
noncomputable def morseCoordDeriv3 (ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ) (κ u : ℝ) : ℝ :=
  3 * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u + u * morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u

/-- Defining formula for `Asymptotics.morseCoordDeriv3`. -/
theorem morseCoordDeriv3_def (ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ) (κ u : ℝ) :
    morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u =
      3 * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u +
        u * morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u := by rfl

/-- For a constant positive curvature `ψ'' ≡ κ`, the Morse scaling factor is identically `1`. -/
@[simp, grind =]
theorem morseScale_const {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    morseScale (fun _ ↦ κ) κ u = 1 := by
  rw [morseScale_def, phaseQuadQuotient_def]
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) * κ = κ / 2 := by
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * κ)
        ((1 - t) * κ) t := fun t _ ↦ by
      have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact (hd.congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).mul_const κ
    have hi : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * κ) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * κ).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hi]; ring
  rw [hint, show 2 * (κ / 2) / κ = 1 by field_simp [hκ.ne'], Real.sqrt_one]

/-- When `ψ''' ≡ 0`, the first derivative `morseScaleDeriv1` vanishes identically. -/
@[simp, grind =]
theorem morseScaleDeriv1_zero_deriv (ψ'' : ℝ → ℝ) (κ u : ℝ) :
    morseScaleDeriv1 ψ'' (fun _ ↦ 0) κ u = 0 := by
  simp [morseScaleDeriv1_def]

/-! ### Private Parametric Integral Helpers -/

private lemma mul_mem_Icc_zero_one {a b u t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) : t * u ∈ Icc a b :=
  ⟨by nlinarith [hu.1, ht.1, ht.2], by nlinarith [hu.2, ht.1, ht.2]⟩

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuousOn_exp_I_ofReal {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Complex.exp (Complex.I * (f t : ℂ))) s :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))

private lemma continuousOn_integral_mul_comp_Icc_complex {w : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * f (t * x)) (Icc a b) := by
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
  have hcont_at : ∀ z ∈ Icc a b, ContinuousOn (fun t ↦ (w t : ℂ) * f (t * z)) (Icc 0 1) :=
    fun z hz ↦ (Complex.continuous_ofReal.comp_continuousOn hw).mul
      (hf.comp (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_mem_Icc_zero_one ha hb hz ht)
  have hint_x : IntervalIntegrable (fun t ↦ (w t : ℂ) * f (t * x)) volume 0 1 :=
    (hcont_at x hx).intervalIntegrable_of_Icc zero_le_one
  have hint_u : IntervalIntegrable (fun t ↦ (w t : ℂ) * f (t * u)) volume 0 1 :=
    (hcont_at u hu).intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_x hint_u]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := W * (ε / (2 * W)))
    (a := 0) (b := 1) (f := fun t ↦ (w t : ℂ) * f (t * x) - (w t : ℂ) * f (t * u)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htx : t * x ∈ Icc a b := mul_mem_Icc_zero_one ha hb hx ht_Icc
      have htu : t * u ∈ Icc a b := mul_mem_Icc_zero_one ha hb hu ht_Icc
      have hdist : dist (t * x) (t * u) < δ := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht_Icc.1]
        have hle : t * |x - u| ≤ 1 * |x - u| := mul_le_mul_of_nonneg_right ht_Icc.2 (abs_nonneg _)
        rw [one_mul] at hle
        exact hle.trans_lt (by simpa [Real.dist_eq] using hxu)
      have hf_diff : ‖f (t * x) - f (t * u)‖ < ε / (2 * W) := by
        simpa [dist_eq_norm] using hδ (t * x) htx (t * u) htu hdist
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hW_bd t ht_Icc) hf_diff.le (norm_nonneg _) hW_pos.le
  rw [sub_zero, abs_one, mul_one] at hbd
  refine hbd.trans_lt ?_
  have hW_ne : W ≠ 0 := hW_pos.ne'
  rw [show W * (ε / (2 * W)) = ε / 2 by field_simp [hW_ne]]
  linarith

private lemma continuousOn_integral_mul_comp_Icc_real {w f : ℝ → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, w t * f (t * x)) (Icc a b) := by
  have hc := continuousOn_integral_mul_comp_Icc_complex ha hb hw
    (Complex.continuous_ofReal.comp_continuousOn hf)
  refine (Complex.continuous_re.comp_continuousOn hc).congr fun x _ ↦ ?_
  simp only [Function.comp_apply]
  have hcast : (fun t : ℝ ↦ (w t : ℂ) * (f (t * x) : ℂ)) =
      fun t : ℝ ↦ ((w t * f (t * x) : ℝ) : ℂ) := by ext t; push_cast; rfl
  rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]

private lemma hasDerivWithinAt_integral_mul_comp_Icc_complex {w : ℝ → ℝ} {f f' : ℝ → ℂ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hw : ContinuousOn w (Icc 0 1))
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * f (t * x))
      (∫ t in (0 : ℝ)..1, ((t * w t : ℝ) : ℂ) * f' (t * u)) (Icc a b) u := by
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
  have hf_cont : ContinuousOn f (Icc a b) := fun z hz ↦ (hf z hz).continuousWithinAt
  have hcont_at : ∀ z ∈ Icc a b, ContinuousOn (fun t ↦ (w t : ℂ) * f (t * z)) (Icc 0 1) :=
    fun z hz ↦ (Complex.continuous_ofReal.comp_continuousOn hw).mul
      (hf_cont.comp (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_mem_Icc_zero_one ha hb hz ht)
  have hint_x : IntervalIntegrable (fun t ↦ (w t : ℂ) * f (t * x)) volume 0 1 :=
    (hcont_at x hx_Icc).intervalIntegrable_of_Icc zero_le_one
  have hint_u : IntervalIntegrable (fun t ↦ (w t : ℂ) * f (t * u)) volume 0 1 :=
    (hcont_at u hu).intervalIntegrable_of_Icc zero_le_one
  have hint_d : IntervalIntegrable (fun t ↦ ((t * w t : ℝ) : ℂ) * f' (t * u)) volume 0 1 := by
    have hcont_d : ContinuousOn (fun t ↦ ((t * w t : ℝ) : ℂ) * f' (t * u)) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hw)).mul
        (hf'.comp (continuous_id.mul continuous_const).continuousOn
          fun t ht ↦ mul_mem_Icc_zero_one ha hb hu ht)
    exact hcont_d.intervalIntegrable_of_Icc zero_le_one
  have hint_sc : IntervalIntegrable
      (fun t ↦ (x - u)⁻¹ • ((w t : ℂ) * f (t * x) - (w t : ℂ) * f (t * u))) volume 0 1 :=
    (hint_x.sub hint_u).smul (x - u)⁻¹
  rw [slope_def_module, dist_eq_norm, ← intervalIntegral.integral_sub hint_x hint_u,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub hint_sc hint_d]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := W * (ε / (2 * W)))
    (a := 0) (b := 1) (f := fun t ↦
      (x - u)⁻¹ • ((w t : ℂ) * f (t * x) - (w t : ℂ) * f (t * u)) -
        ((t * w t : ℝ) : ℂ) * f' (t * u)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have htx : t * x ∈ Icc a b := mul_mem_Icc_zero_one ha hb hx_Icc ht_Icc
      have htu : t * u ∈ Icc a b := mul_mem_Icc_zero_one ha hb hu ht_Icc
      let s : Set ℝ := uIcc (t * u) (t * x)
      have hs_sub : s ⊆ Icc a b := uIcc_subset_Icc htu htx
      have hs_conv : Convex ℝ s := convex_uIcc _ _
      let g₀ : ℝ → ℂ := fun y ↦ f y - (y : ℂ) * f' (t * u)
      have hg₀_deriv : ∀ y ∈ s, HasDerivWithinAt g₀ (f' y - f' (t * u)) s y := fun y hy ↦ by
        have hlin : HasDerivWithinAt (fun z : ℝ ↦ (z : ℂ) * f' (t * u)) (f' (t * u)) s y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.mul_const (f' (t * u))).hasDerivWithinAt
        exact ((hf y (hs_sub hy)).mono hs_sub).sub hlin
      have hg₀_bd : ∀ y ∈ s, ‖f' y - f' (t * u)‖ ≤ ε / (2 * W) := fun y hy ↦ by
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
        exact (by simpa [dist_eq_norm] using hlt : ‖f' y - f' (t * u)‖ < ε / (2 * W)).le
      have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hg₀_deriv hg₀_bd
        left_mem_uIcc right_mem_uIcc
      have hdiff_id : g₀ (t * x) - g₀ (t * u) =
          f (t * x) - f (t * u) - ((t * (x - u) : ℝ) : ℂ) * f' (t * u) := by
        dsimp only [g₀]; push_cast; ring
      rw [hdiff_id, Real.norm_eq_abs] at hmvt
      have hxu_c : ((x : ℂ) - (u : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hxu_ne
      have hpt : (x - u)⁻¹ • ((w t : ℂ) * f (t * x) - (w t : ℂ) * f (t * u)) -
          ((t * w t : ℝ) : ℂ) * f' (t * u) =
          (w t : ℂ) * (((x - u : ℝ) : ℂ)⁻¹ *
            (f (t * x) - f (t * u) - ((t * (x - u) : ℝ) : ℂ) * f' (t * u))) := by
        rw [Complex.real_smul]; push_cast; field_simp [hxu_c]
      have htx_tu : |t * x - t * u| ≤ |x - u| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ht_Icc.1]
        have hle := mul_le_mul_of_nonneg_right ht_Icc.2 (abs_nonneg (x - u))
        simpa using hle
      rw [hpt, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        Complex.norm_real, Real.norm_eq_abs]
      calc |w t| * (|x - u|⁻¹ * ‖f (t * x) - f (t * u) - ((t * (x - u) : ℝ) : ℂ) * f' (t * u)‖)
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
            congr 1; field_simp [abs_ne_zero.mpr hxu_ne]
  rw [sub_zero, abs_one, mul_one] at hbd
  refine hbd.trans_lt ?_
  have hW_ne : W ≠ 0 := hW_pos.ne'
  rw [show W * (ε / (2 * W)) = ε / 2 by field_simp [hW_ne]]
  linarith

private lemma hasDerivWithinAt_integral_mul_comp_Icc_real {w f f' : ℝ → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hw : ContinuousOn w (Icc 0 1))
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    ∀ u ∈ Icc a b, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..1, w t * f (t * x))
      (∫ t in (0 : ℝ)..1, t * w t * f' (t * u)) (Icc a b) u := by
  intro u hu
  have hc := hasDerivWithinAt_integral_mul_comp_Icc_complex ha hb hw
    (f := fun x ↦ (f x : ℂ)) (f' := fun x ↦ (f' x : ℂ))
    (fun x hx ↦ (hf x hx).ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn hf') u hu
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u hc
  have hfun : (Complex.reCLM ∘ fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * (f (t * x) : ℂ)) =
      fun x ↦ ∫ t in (0 : ℝ)..1, w t * f (t * x) := by
    ext x
    simp only [Function.comp_apply, Complex.reCLM_apply]
    have hcast : (fun t : ℝ ↦ (w t : ℂ) * (f (t * x) : ℂ)) =
        fun t : ℝ ↦ ((w t * f (t * x) : ℝ) : ℂ) := by ext t; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hval : Complex.reCLM (∫ t in (0 : ℝ)..1, ((t * w t : ℝ) : ℂ) * (f' (t * u) : ℂ)) =
      ∫ t in (0 : ℝ)..1, t * w t * f' (t * u) := by
    rw [Complex.reCLM_apply]
    have hcast : (fun t : ℝ ↦ ((t * w t : ℝ) : ℂ) * (f' (t * u) : ℂ)) =
        fun t : ℝ ↦ ((t * w t * f' (t * u) : ℝ) : ℂ) := by ext t; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rwa [hfun, hval] at hre

private lemma integral_sub_eq_mul_integral_deriv_complex {f f' : ℝ → ℂ} {a b u : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hu : u ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    f u - f 0 = (u : ℂ) * ∫ t in (0 : ℝ)..1, f' (t * u) := by
  have hf_cont : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hcomp_cont : ContinuousOn (fun t : ℝ ↦ f (t * u)) (Icc 0 1) :=
    hf_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ mul_mem_Icc_zero_one ha hb hu ht
  have hcomp_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (s * u)) ((u : ℂ) * f' (t * u)) t := by
    intro t ht
    have htu : t * u ∈ Icc a b := mul_mem_Icc_zero_one ha hb hu (Ioo_subset_Icc_self ht)
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ s * u) u (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).mul_const u).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ s * u) (Icc 0 1) (Icc a b) :=
      fun s hs ↦ mul_mem_Icc_zero_one ha hb hu hs
    have hwithin : HasDerivWithinAt (fun s : ℝ ↦ f (s * u)) ((u : ℂ) * f' (t * u)) (Icc 0 1) t := by
      have hc := (hf (t * u) htu).scomp t hlin hmaps
      refine hc.congr_deriv ?_
      rw [Complex.real_smul]
    exact hwithin.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (u : ℂ) * f' (t * u)) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (u : ℂ) * f' (t * u)) (Icc 0 1) :=
      continuousOn_const.mul (hf'.comp (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_mem_Icc_zero_one ha hb hu ht)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcomp_cont
    hcomp_deriv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa using hftc.symm

/-- Complex $C^1$-amplitude second-derivative Van der Corput bound on `[a, b]` using
`HasDerivWithinAt` on `[a, b]` with continuous derivative `φ'` on `[a, b]`. -/
theorem norm_integral_mul_exp_I_le_of_deriv2_ge_c1_within
    {F F' F'' : ℝ → ℝ} {φ φ' : ℝ → ℂ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : ∀ x ∈ Icc a b, μ ≤ F'' x)
    (hφ : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x)
    (hφ'_cont : ContinuousOn φ' (Icc a b)) :
    ‖∫ x in a..b, φ x * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ * (‖φ b‖ + ∫ x in a..b, ‖φ' x‖) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (F x : ℂ))
  let H : ℝ → ℂ := fun x ↦ ∫ t in a..x, e t
  let B : ℝ := 4 * Real.sqrt 2 / Real.sqrt μ
  have he_cont : ContinuousOn e (Icc a b) :=
    continuousOn_exp_I_ofReal fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hH_deriv : ∀ x ∈ uIcc a b, HasDerivWithinAt H (e x) (uIcc a b) x := by
    rw [huIcc]
    intro x hx
    have he_int_ax : IntervalIntegrable e volume a x :=
      (he_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have he_meas : StronglyMeasurableAtFilter e (𝓝[Icc a b] x) volume :=
      he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivWithinAt_right he_int_ax he_meas (he_cont x hx)
  have hφ_deriv : ∀ x ∈ uIcc a b, HasDerivWithinAt φ (φ' x) (uIcc a b) x := by
    rw [huIcc]; exact hφ
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable_of_Icc hab
  have hφ'_int : IntervalIntegrable φ' volume a b := hφ'_cont.intervalIntegrable_of_Icc hab
  have hH_bd : ∀ x ∈ Icc a b, ‖H x‖ ≤ B := fun x hx ↦ by
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    exact MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge hx.1 hμ
      (fun y hy ↦ hF y (hsub hy)) (fun y hy ↦ hF' y (hsub hy))
      (Or.inl fun y hy ↦ hcurv y (hsub hy))
  have h1 : IntervalIntegrable (fun x ↦ e x * φ x) volume a b :=
    he_int.mul_continuousOn (fun x hx ↦ (hφ_deriv x hx).continuousWithinAt)
  have h2 : IntervalIntegrable (fun x ↦ H x * φ' x) volume a b :=
    hφ'_int.continuousOn_mul (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
    (fun x hx ↦ (hφ_deriv x hx).continuousWithinAt)
    (fun x hx ↦ ((hH_deriv x (mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (fun x hx ↦ ((hφ_deriv x (mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    he_int hφ'_int
  rw [intervalIntegral.integral_add h1 h2] at htot
  have hHa : H a = 0 := intervalIntegral.integral_same
  have hident : ∫ x in a..b, φ x * e x = H b * φ b - ∫ x in a..b, H x * φ' x := by
    have hcomm : (∫ x in a..b, φ x * e x) = ∫ x in a..b, e x * φ x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm, eq_sub_of_add_eq htot, hHa, zero_mul, sub_zero]
  rw [hident]
  calc ‖H b * φ b - ∫ x in a..b, H x * φ' x‖
      ≤ ‖H b * φ b‖ + ‖∫ x in a..b, H x * φ' x‖ := norm_sub_le _ _
    _ ≤ B * ‖φ b‖ + ∫ x in a..b, B * ‖φ' x‖ := by
      gcongr
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hH_bd b ⟨hab, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hφ'_int.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hH_bd x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖φ b‖ + ∫ x in a..b, ‖φ' x‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-! ### Higher-Order Morse Scale Regularity and Bounds -/

private lemma integral_t_pow_mul_one_sub :
    (∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6) ∧
    (∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) = 1 / 12) ∧
    (∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t) = 1 / 20) ∧
    (∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3) ∧
    (∫ t in (0 : ℝ)..1, t ^ 3 = 1 / 4) := by
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3)
      (t * (1 - t)) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv
      (by ring)
  have hd2 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 4 / 4)
      (t ^ 2 * (1 - t)) t := fun t _ ↦
    (((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv
      (by ring)
  have hd3 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4 - s ^ 5 / 5)
      (t ^ 3 * (1 - t)) t := fun t _ ↦
    (((hasDerivAt_pow 4 t).div_const 4).sub ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv
      (by ring)
  have hi1 : IntervalIntegrable _ volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * (1 - t)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable _ volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * (1 - t)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable _ volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * (1 - t)).intervalIntegrable 0 1
  exact ⟨by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1]; norm_num,
    by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]; norm_num,
    by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3 hi3]; norm_num,
    by rw [integral_pow]; norm_num, by rw [integral_pow]; norm_num⟩

private lemma abs_weighted_integral_le {w f : ℝ → ℝ} {a b M W : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hu : ∀ x ∈ Icc a b, |f x| ≤ M)
    (hw_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (hw_cont : ContinuousOn w (Icc 0 1))
    (hW : ∫ t in (0 : ℝ)..1, w t = W) :
    ∀ u ∈ Icc a b, |∫ t in (0 : ℝ)..1, w t * f (t * u)| ≤ W * M := by
  intro u hu_mem
  have hint : IntervalIntegrable (fun t ↦ w t * M) volume 0 1 :=
    (hw_cont.intervalIntegrable_of_Icc zero_le_one).mul_const M
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun t ↦ w t * f (t * u)) (g := fun t ↦ w t * M)
    (Filter.Eventually.of_forall fun t ht ↦ by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t ht_Icc)]
      exact mul_le_mul_of_nonneg_left (hu (t * u) (mul_mem_Icc_zero_one ha hb hu_mem ht_Icc))
        (hw_nonneg t ht_Icc)) hint
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hW] at h1
  exact h1

private lemma norm_weighted_integral_complex_le {w : ℝ → ℝ} {f : ℝ → ℂ} {a b M W : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hu : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hw_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (hw_cont : ContinuousOn w (Icc 0 1))
    (hW : ∫ t in (0 : ℝ)..1, w t = W) :
    ∀ u ∈ Icc a b, ‖∫ t in (0 : ℝ)..1, (w t : ℂ) * f (t * u)‖ ≤ W * M := by
  intro u hu_mem
  have hint : IntervalIntegrable (fun t ↦ w t * M) volume 0 1 :=
    (hw_cont.intervalIntegrable_of_Icc zero_le_one).mul_const M
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun t ↦ (w t : ℂ) * f (t * u)) (g := fun t ↦ w t * M)
    (Filter.Eventually.of_forall fun t ht ↦ by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg t ht_Icc)]
      exact mul_le_mul_of_nonneg_left (hu (t * u) (mul_mem_Icc_zero_one ha hb hu_mem ht_Icc))
        (hw_nonneg t ht_Icc)) hint
  rw [intervalIntegral.integral_mul_const, hW] at h1
  exact h1

/-- Range, lower derivative bound `w₁ ≥ w₁Min`, identity `κ w w' = ψ'`, and derivatives up to
order 3 for `morseScale` and `morseCoord` on `[a, b]` (`a < 0 < b`) for a $C^5$ phase `ψ`. -/
theorem morseScale_range_and_derivs
    {ψ ψ' ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ} {κ κ₀ M₂ a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hM₂ : 0 < M₂)
    (h0 : ψ' 0 = 0) (hψ1 : ∀ x ∈ Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ2 : ∀ x ∈ Icc a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ3 : ∀ x ∈ Icc a b, HasDerivAt ψ'' (ψ''' x) x)
    (hψ4 : ∀ x ∈ Icc a b, HasDerivAt ψ''' (ψ'''' x) x)
    (hψ5 : ∀ x ∈ Icc a b, HasDerivAt ψ'''' (ψ''''' x) x)
    (hψ5_cont : ContinuousOn ψ''''' (Icc a b))
    (hcurv_lo : ∀ x ∈ Icc a b, κ₀ ≤ ψ'' x) (hcurv_hi : ∀ x ∈ Icc a b, ψ'' x ≤ M₂) :
    let sMin : ℝ := Real.sqrt (κ₀ / κ)
    let w₁Min : ℝ := κ₀ / Real.sqrt (κ * M₂)
    (∀ u ∈ Icc a b, sMin ≤ morseScale ψ'' κ u) ∧
    (∀ u ∈ Icc a b, HasDerivWithinAt (morseScale ψ'' κ) (morseScaleDeriv1 ψ'' ψ''' κ u)
      (Icc a b) u) ∧
    (∀ u ∈ Icc a b, HasDerivWithinAt (morseScaleDeriv1 ψ'' ψ''' κ)
      (morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u) (Icc a b) u) ∧
    (∀ u ∈ Icc a b, HasDerivWithinAt (morseScaleDeriv2 ψ'' ψ''' ψ'''' κ)
      (morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u) (Icc a b) u) ∧
    ContinuousOn (morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ) (Icc a b) ∧
    (∀ u ∈ Icc a b, HasDerivWithinAt (morseCoordDeriv2 ψ'' ψ''' ψ'''' κ)
      (morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u) (Icc a b) u) ∧
    ContinuousOn (morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ) (Icc a b) ∧
    (∀ u ∈ Icc a b, w₁Min ≤ morseCoordDeriv1 ψ'' ψ''' κ u) ∧
    (∀ u ∈ Icc a b, κ * morseCoord ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u = ψ' u) := by
  intro sMin w₁Min
  have ha_le : a ≤ 0 := ha.le
  have hb_le : 0 ≤ b := hb.le
  have hψ''_cont : ContinuousOn ψ'' (Icc a b) :=
    fun x hx ↦ (hψ3 x hx).continuousAt.continuousWithinAt
  have hψ'''_cont : ContinuousOn ψ''' (Icc a b) :=
    fun x hx ↦ (hψ4 x hx).continuousAt.continuousWithinAt
  have hψ''''_cont : ContinuousOn ψ'''' (Icc a b) :=
    fun x hx ↦ (hψ5 x hx).continuousAt.continuousWithinAt
  have hsMin_pos : 0 < sMin := Real.sqrt_pos.mpr (div_pos hκ₀ hκ)
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hs_ge : ∀ u ∈ Icc a b, sMin ≤ morseScale ψ'' κ u := fun u hu ↦ by
    have huIcc : uIcc 0 u ⊆ Icc a b := uIcc_subset_Icc ⟨ha_le, hb_le⟩ hu
    have hq_ge := phaseQuadQuotient_ge_of_continuousOn (hψ''_cont.mono huIcc)
      fun x hx ↦ hcurv_lo x (huIcc hx)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hκ.le)
  have hs_pos : ∀ u ∈ Icc a b, 0 < morseScale ψ'' κ u :=
    fun u hu ↦ lt_of_lt_of_le hsMin_pos (hs_ge u hu)
  have hs_hi : ∀ u ∈ Icc a b, morseScale ψ'' κ u ≤ Real.sqrt (M₂ / κ) := fun u hu ↦ by
    have huIcc : uIcc 0 u ⊆ Icc a b := uIcc_subset_Icc ⟨ha_le, hb_le⟩ hu
    have hq_le := abs_phaseQuadQuotient_le fun x hx ↦ abs_le.mpr
      ⟨by linarith [hcurv_lo x (huIcc hx)], hcurv_hi x (huIcc hx)⟩
    have hq_le' : phaseQuadQuotient ψ'' u ≤ M₂ / 2 := (le_abs_self _).trans hq_le
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hκ.le)
  set q₁ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  set q₂ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  set q₃ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t) * ψ''''' (t * u)
  have hq₁_d : ∀ u ∈ Icc a b, HasDerivWithinAt q₁ (q₂ u) (Icc a b) u := fun u hu ↦
    (hasDerivWithinAt_integral_mul_comp_Icc_real ha_le hb_le (by fun_prop)
      (fun x hx ↦ (hψ4 x hx).hasDerivWithinAt) hψ''''_cont u hu).congr_deriv
      (by congr 1; ext t; ring)
  have hq₂_d : ∀ u ∈ Icc a b, HasDerivWithinAt q₂ (q₃ u) (Icc a b) u := fun u hu ↦
    (hasDerivWithinAt_integral_mul_comp_Icc_real ha_le hb_le (by fun_prop)
      (fun x hx ↦ (hψ5 x hx).hasDerivWithinAt) hψ5_cont u hu).congr_deriv
      (by congr 1; ext t; ring)
  have hq₁_c : ContinuousOn q₁ (Icc a b) :=
    continuousOn_integral_mul_comp_Icc_real ha_le hb_le (by fun_prop) hψ'''_cont
  have hq₂_c : ContinuousOn q₂ (Icc a b) :=
    continuousOn_integral_mul_comp_Icc_real ha_le hb_le (by fun_prop) hψ''''_cont
  have hq₃_c : ContinuousOn q₃ (Icc a b) :=
    continuousOn_integral_mul_comp_Icc_real ha_le hb_le (by fun_prop) hψ5_cont
  have hs_d1 : ∀ u ∈ Icc a b,
      HasDerivWithinAt (morseScale ψ'' κ) (morseScaleDeriv1 ψ'' ψ''' κ u) (Icc a b) u := by
    intro u hu
    have hq_d := hasDerivWithinAt_phaseQuadQuotient_Icc ha_le hb_le hψ3 hψ'''_cont u hu
    have harg_pos : 0 < 2 * phaseQuadQuotient ψ'' u / κ := Real.sqrt_pos.mp (hs_pos u hu)
    have hs_ne : morseScale ψ'' κ u ≠ 0 := (hs_pos u hu).ne'
    refine ((Real.hasDerivAt_sqrt harg_pos.ne').comp_hasDerivWithinAt u
      ((hq_d.const_mul 2).div_const κ)).congr_deriv ?_
    change 1 / (2 * morseScale ψ'' κ u) * (2 * q₁ u / κ) = q₁ u / (κ * morseScale ψ'' κ u)
    field_simp [hs_ne, hκ_ne]
  have hs_c : ContinuousOn (morseScale ψ'' κ) (Icc a b) :=
    fun u hu ↦ (hs_d1 u hu).continuousWithinAt
  have hs_d2 : ∀ u ∈ Icc a b, HasDerivWithinAt (morseScaleDeriv1 ψ'' ψ''' κ)
      (morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u) (Icc a b) u := fun u hu ↦ by
    have hs_ne : morseScale ψ'' κ u ≠ 0 := (hs_pos u hu).ne'
    refine ((hq₁_d u hu).div ((hs_d1 u hu).const_mul κ) (mul_ne_zero hκ_ne hs_ne)).congr_deriv ?_
    change (q₂ u * (κ * morseScale ψ'' κ u) - q₁ u * (κ * (q₁ u / (κ * morseScale ψ'' κ u)))) /
        (κ * morseScale ψ'' κ u) ^ 2 =
      q₂ u / (κ * morseScale ψ'' κ u) - q₁ u ^ 2 / (κ ^ 2 * morseScale ψ'' κ u ^ 3)
    field_simp [hκ_ne, hs_ne]
  have hs_d3 : ∀ u ∈ Icc a b, HasDerivWithinAt (morseScaleDeriv2 ψ'' ψ''' ψ'''' κ)
      (morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u) (Icc a b) u := fun u hu ↦ by
    have hs_ne : morseScale ψ'' κ u ≠ 0 := (hs_pos u hu).ne'
    have ht1 := (hq₂_d u hu).div ((hs_d1 u hu).const_mul κ) (mul_ne_zero hκ_ne hs_ne)
    have hnum2 : HasDerivWithinAt (fun x ↦ q₁ x ^ 2) (2 * q₁ u * q₂ u) (Icc a b) u :=
      ((hq₁_d u hu).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    have hden2 : HasDerivWithinAt (fun x ↦ κ ^ 2 * morseScale ψ'' κ x ^ 3)
        (κ ^ 2 * (3 * morseScale ψ'' κ u ^ 2 * morseScaleDeriv1 ψ'' ψ''' κ u)) (Icc a b) u :=
      (((hs_d1 u hu).pow 3).const_mul (κ ^ 2)).congr_deriv (by simp)
    have ht2 := hnum2.div hden2 (mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 3 hs_ne))
    refine (ht1.sub ht2).congr_deriv ?_
    change (q₃ u * (κ * morseScale ψ'' κ u) - q₂ u * (κ * (q₁ u / (κ * morseScale ψ'' κ u)))) /
        (κ * morseScale ψ'' κ u) ^ 2 -
      (2 * q₁ u * q₂ u * (κ ^ 2 * morseScale ψ'' κ u ^ 3) -
        q₁ u ^ 2 * (κ ^ 2 * (3 * morseScale ψ'' κ u ^ 2 * (q₁ u / (κ * morseScale ψ'' κ u))))) /
        (κ ^ 2 * morseScale ψ'' κ u ^ 3) ^ 2 =
      q₃ u / (κ * morseScale ψ'' κ u) - 3 * q₁ u * q₂ u / (κ ^ 2 * morseScale ψ'' κ u ^ 3) +
        3 * q₁ u ^ 3 / (κ ^ 3 * morseScale ψ'' κ u ^ 5)
    field_simp [hκ_ne, hs_ne]; ring
  have hs3_c : ContinuousOn (morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ) (Icc a b) := by
    have h1 : ∀ u ∈ Icc a b, κ * morseScale ψ'' κ u ≠ 0 :=
      fun u hu ↦ mul_ne_zero hκ_ne (hs_pos u hu).ne'
    have h2 : ∀ u ∈ Icc a b, κ ^ 2 * morseScale ψ'' κ u ^ 3 ≠ 0 :=
      fun u hu ↦ mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 3 (hs_pos u hu).ne')
    have h3 : ∀ u ∈ Icc a b, κ ^ 3 * morseScale ψ'' κ u ^ 5 ≠ 0 :=
      fun u hu ↦ mul_ne_zero (pow_ne_zero 3 hκ_ne) (pow_ne_zero 5 (hs_pos u hu).ne')
    exact ((hq₃_c.div (continuousOn_const.mul hs_c) h1).sub (((continuousOn_const.mul hq₁_c).mul
      hq₂_c).div (continuousOn_const.mul (hs_c.pow 3)) h2)).add ((continuousOn_const.mul
      (hq₁_c.pow 3)).div (continuousOn_const.mul (hs_c.pow 5)) h3)
  have hw2_eq : morseCoordDeriv2 ψ'' ψ''' ψ'''' κ =
      fun x ↦ 2 * morseScaleDeriv1 ψ'' ψ''' κ x + x * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ x := by
    ext x; rw [morseCoordDeriv2_def]; rfl
  have hw_d3 : ∀ u ∈ Icc a b, HasDerivWithinAt (morseCoordDeriv2 ψ'' ψ''' ψ'''' κ)
      (morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u) (Icc a b) u := fun u hu ↦ by
    rw [hw2_eq]
    refine (((hs_d2 u hu).const_mul 2).add
      ((hasDerivWithinAt_id u (Icc a b)).mul (hs_d3 u hu))).congr_deriv ?_
    change 2 * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u +
        (1 * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u + u * morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u) =
      3 * morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u + u * morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u
    ring
  have hw3_c : ContinuousOn (morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ) (Icc a b) :=
    (continuousOn_const.mul fun u hu ↦ (hs_d3 u hu).continuousWithinAt).add
      (continuousOn_id.mul hs3_c)
  have hphase_id : ∀ u ∈ Icc a b,
      κ * morseCoord ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u = ψ' u := fun u hu ↦ by
    let G : ℝ → ℝ := fun x ↦ κ / 2 * morseCoord ψ'' κ x ^ 2 - (ψ x - ψ 0)
    have hG0 : ∀ x ∈ Icc a b, G x = 0 := fun x hx ↦ by
      have huIcc : uIcc 0 x ⊆ Icc a b := uIcc_subset_Icc ⟨ha_le, hb_le⟩ hx
      have hq_ge := phaseQuadQuotient_ge_of_continuousOn (hψ''_cont.mono huIcc)
        fun y hy ↦ hcurv_lo y (huIcc hy)
      have hid := half_mul_sq_morseCoord_eq_sub hκ h0 (fun y hy ↦ hψ1 y (huIcc hy))
        (fun y hy ↦ hψ2 y (huIcc hy)) (hψ''_cont.mono huIcc) (by linarith)
      dsimp only [G]; linarith
    have hw_d := hasDerivWithinAt_morseCoord_Icc ha_le hb_le hκ hκ₀ hψ3 hψ'''_cont hcurv_lo u hu
    have hGd1 : HasDerivWithinAt G (κ * morseCoord ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u - ψ' u)
        (Icc a b) u := by
      have hsq : HasDerivWithinAt (fun x ↦ κ / 2 * morseCoord ψ'' κ x ^ 2)
          (κ * morseCoord ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u) (Icc a b) u :=
        ((hw_d.pow 2).const_mul (κ / 2)).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact hsq.sub ((hψ1 u hu).sub_const (ψ 0)).hasDerivWithinAt
    have hGd0 : HasDerivWithinAt G 0 (Icc a b) u :=
      (hasDerivWithinAt_const u (Icc a b) (0 : ℝ)).congr hG0 (hG0 u hu)
    exact sub_eq_zero.mp ((uniqueDiffOn_Icc (ha.trans hb) u hu).eq_deriv (Icc a b) hGd1 hGd0)
  have hw1_ge : ∀ u ∈ Icc a b, w₁Min ≤ morseCoordDeriv1 ψ'' ψ''' κ u := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0
      have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha_le, hb_le⟩
      rw [morseCoordDeriv1_def, zero_mul, add_zero]
      change w₁Min ≤ morseScale ψ'' κ 0
      have hle : κ₀ ≤ M₂ := (hcurv_lo 0 h0m).trans (hcurv_hi 0 h0m)
      have h1 : κ₀ / Real.sqrt (κ * M₂) ≤ Real.sqrt (κ₀ / κ) := by
        rw [Real.sqrt_div hκ₀.le, Real.sqrt_mul hκ.le]
        have hsq : κ₀ = Real.sqrt κ₀ * Real.sqrt κ₀ := (Real.mul_self_sqrt hκ₀.le).symm
        calc κ₀ / (Real.sqrt κ * Real.sqrt M₂)
            = (Real.sqrt κ₀ / Real.sqrt κ) * (Real.sqrt κ₀ / Real.sqrt M₂) := by
                nth_rw 1 [hsq]; ring
          _ ≤ (Real.sqrt κ₀ / Real.sqrt κ) * 1 := by
                gcongr; exact (div_le_one (Real.sqrt_pos.mpr hM₂)).mpr (Real.sqrt_le_sqrt hle)
          _ = Real.sqrt κ₀ / Real.sqrt κ := mul_one _
      exact h1.trans (hs_ge 0 h0m)
    · have hid := hphase_id u hu
      rw [morseCoord_def] at hid
      change κ * (u * morseScale ψ'' κ u) * morseCoordDeriv1 ψ'' ψ''' κ u = ψ' u at hid
      have hs_u_pos : 0 < morseScale ψ'' κ u := hs_pos u hu
      have hmvt_c : ∃ c ∈ Icc a b, ψ' u = u * ψ'' c := by
        rcases lt_or_gt_of_ne hu0 with huneg | hupos
        · have hsub : Icc u 0 ⊆ Icc a b := Icc_subset_Icc hu.1 hb_le
          obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' huneg
            (fun x hx ↦ (hψ2 x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx ↦ hψ2 x (hsub (Ioo_subset_Icc_self hx)))
          rw [h0, zero_sub, zero_sub] at hc_eq
          refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_⟩
          have hne : -u ≠ 0 := neg_ne_zero.mpr hu0
          field_simp [hne] at hc_eq; linarith
        · have hsub : Icc 0 u ⊆ Icc a b := Icc_subset_Icc ha_le hu.2
          obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hupos
            (fun x hx ↦ (hψ2 x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx ↦ hψ2 x (hsub (Ioo_subset_Icc_self hx)))
          rw [h0, sub_zero, sub_zero] at hc_eq
          refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_⟩
          field_simp [hupos.ne'] at hc_eq; linarith
      obtain ⟨c, hc_mem, hψ'_eq⟩ := hmvt_c
      have hw1_eq : κ * morseScale ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u = ψ'' c := by
        have hprod : (κ * morseScale ψ'' κ u * morseCoordDeriv1 ψ'' ψ''' κ u - ψ'' c) * u = 0 := by
          linear_combination hid + hψ'_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hu0)
      have hhi_s : κ * morseScale ψ'' κ u ≤ Real.sqrt (κ * M₂) := by
        calc κ * morseScale ψ'' κ u
            ≤ κ * Real.sqrt (M₂ / κ) := mul_le_mul_of_nonneg_left (hs_hi u hu) hκ.le
          _ = Real.sqrt (κ ^ 2) * Real.sqrt (M₂ / κ) := by rw [Real.sqrt_sq hκ.le]
          _ = Real.sqrt (κ ^ 2 * (M₂ / κ)) := (Real.sqrt_mul (sq_nonneg κ) _).symm
          _ = Real.sqrt (κ * M₂) := by congr 1; field_simp [hκ_ne]
      have hc_pos : 0 < ψ'' c := lt_of_lt_of_le hκ₀ (hcurv_lo c hc_mem)
      have hw1_pos : 0 < morseCoordDeriv1 ψ'' ψ''' κ u := by
        have hfac : 0 < κ * morseScale ψ'' κ u := mul_pos hκ hs_u_pos
        nlinarith
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hκ hM₂))]
      calc κ₀ ≤ ψ'' c := hcurv_lo c hc_mem
        _ = (κ * morseScale ψ'' κ u) * morseCoordDeriv1 ψ'' ψ''' κ u := hw1_eq.symm
        _ ≤ Real.sqrt (κ * M₂) * morseCoordDeriv1 ψ'' ψ''' κ u := by gcongr
        _ = morseCoordDeriv1 ψ'' ψ''' κ u * Real.sqrt (κ * M₂) := mul_comm _ _
  exact ⟨hs_ge, hs_d1, hs_d2, hs_d3, hs3_c, hw_d3, hw3_c, hw1_ge, hphase_id⟩

/-- Uniform $L^\infty$ bounds on `[a, b]` for the derivatives of `morseScale` (orders 1–3) and
`morseCoord` (orders 2–3) in terms of derivative bounds `M₃, M₄, M₅` on `ψ`. -/
theorem morseScale_deriv_bounds
    {ψ'' ψ''' ψ'''' ψ''''' : ℝ → ℝ} {κ κ₀ M₃ M₄ M₅ a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hκ : 0 < κ) (hκ₀ : 0 < κ₀)
    (hs_ge : ∀ u ∈ Icc a b, Real.sqrt (κ₀ / κ) ≤ morseScale ψ'' κ u)
    (hbd3 : ∀ x ∈ Icc a b, |ψ''' x| ≤ M₃) (hbd4 : ∀ x ∈ Icc a b, |ψ'''' x| ≤ M₄)
    (hbd5 : ∀ x ∈ Icc a b, |ψ''''' x| ≤ M₅) :
    let R : ℝ := max (-a) b
    let sMin : ℝ := Real.sqrt (κ₀ / κ)
    let s₁Max : ℝ := M₃ / (6 * κ * sMin)
    let s₂Max : ℝ := M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
    let s₃Max : ℝ := M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) +
      M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
    (∀ u ∈ Icc a b, |morseScaleDeriv1 ψ'' ψ''' κ u| ≤ s₁Max) ∧
    (∀ u ∈ Icc a b, |morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u| ≤ s₂Max) ∧
    (∀ u ∈ Icc a b, |morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u| ≤ s₃Max) ∧
    (∀ u ∈ Icc a b, |morseCoordDeriv2 ψ'' ψ''' ψ'''' κ u| ≤ 2 * s₁Max + R * s₂Max) ∧
    (∀ u ∈ Icc a b, |morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u| ≤ 3 * s₂Max + R * s₃Max) := by
  intro R sMin s₁Max s₂Max s₃Max
  have ha_le : a ≤ 0 := ha.le
  have hb_le : 0 ≤ b := hb.le
  have hsMin_pos : 0 < sMin := Real.sqrt_pos.mpr (div_pos hκ₀ hκ)
  have hs_pos : ∀ u ∈ Icc a b, 0 < morseScale ψ'' κ u :=
    fun u hu ↦ lt_of_lt_of_le hsMin_pos (hs_ge u hu)
  set q₁ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t * (1 - t) * ψ''' (t * u)
  set q₂ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) * ψ'''' (t * u)
  set q₃ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t) * ψ''''' (t * u)
  obtain ⟨hi1, hi2, hi3, _, _⟩ := integral_t_pow_mul_one_sub
  have hq₁_bd : ∀ u ∈ Icc a b, |q₁ u| ≤ M₃ / 6 := fun u hu ↦ by
    have h := abs_weighted_integral_le ha_le hb_le hbd3
      (fun t ht ↦ mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by fun_prop) hi1 u hu
    linarith
  have hq₂_bd : ∀ u ∈ Icc a b, |q₂ u| ≤ M₄ / 12 := fun u hu ↦ by
    have h := abs_weighted_integral_le ha_le hb_le hbd4
      (fun t ht ↦ mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2)) (by fun_prop) hi2 u hu
    linarith
  have hq₃_bd : ∀ u ∈ Icc a b, |q₃ u| ≤ M₅ / 20 := fun u hu ↦ by
    have h := abs_weighted_integral_le ha_le hb_le hbd5
      (fun t ht ↦ mul_nonneg (pow_nonneg ht.1 3) (sub_nonneg.mpr ht.2)) (by fun_prop) hi3 u hu
    linarith
  have hM₃ : 0 ≤ M₃ := (abs_nonneg (ψ''' 0)).trans (hbd3 0 ⟨ha_le, hb_le⟩)
  have hM₄ : 0 ≤ M₄ := (abs_nonneg (ψ'''' 0)).trans (hbd4 0 ⟨ha_le, hb_le⟩)
  have hM₅ : 0 ≤ M₅ := (abs_nonneg (ψ''''' 0)).trans (hbd5 0 ⟨ha_le, hb_le⟩)
  have hR_nn : 0 ≤ R := hb_le.trans (le_max_right (-a) b)
  have hu_abs : ∀ u ∈ Icc a b, |u| ≤ R := fun u hu ↦
    abs_le.mpr ⟨by have := le_max_left (-a) b; linarith [hu.1], hu.2.trans (le_max_right (-a) b)⟩
  have hs1_bd : ∀ u ∈ Icc a b, |morseScaleDeriv1 ψ'' ψ''' κ u| ≤ s₁Max := fun u hu ↦ by
    change |q₁ u / (κ * morseScale ψ'' κ u)| ≤ M₃ / (6 * κ * sMin)
    rw [abs_div, abs_of_pos (mul_pos hκ (hs_pos u hu))]
    calc |q₁ u| / (κ * morseScale ψ'' κ u) ≤ (M₃ / 6) / (κ * sMin) := by
          gcongr; exacts [hq₁_bd u hu, hs_ge u hu]
      _ = M₃ / (6 * κ * sMin) := by ring
  have hs2_bd : ∀ u ∈ Icc a b, |morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u| ≤ s₂Max := fun u hu ↦ by
    change |q₂ u / (κ * morseScale ψ'' κ u) - q₁ u ^ 2 / (κ ^ 2 * morseScale ψ'' κ u ^ 3)| ≤
      M₄ / (12 * κ * sMin) + M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (mul_pos hκ (hs_pos u hu))]
      calc |q₂ u| / (κ * morseScale ψ'' κ u) ≤ (M₄ / 12) / (κ * sMin) := by
            gcongr; exacts [hq₂_bd u hu, hs_ge u hu]
        _ = M₄ / (12 * κ * sMin) := by ring
    · rw [abs_div, abs_pow, abs_of_pos (mul_pos (pow_pos hκ 2) (pow_pos (hs_pos u hu) 3))]
      calc |q₁ u| ^ 2 / (κ ^ 2 * morseScale ψ'' κ u ^ 3) ≤ (M₃ / 6) ^ 2 / (κ ^ 2 * sMin ^ 3) := by
            gcongr; exacts [hq₁_bd u hu, hs_ge u hu]
        _ = M₃ ^ 2 / (36 * κ ^ 2 * sMin ^ 3) := by ring
  have hs3_bd : ∀ u ∈ Icc a b, |morseScaleDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u| ≤ s₃Max :=
    fun u hu ↦ by
      change |(q₃ u / (κ * morseScale ψ'' κ u) -
          3 * q₁ u * q₂ u / (κ ^ 2 * morseScale ψ'' κ u ^ 3)) +
          3 * q₁ u ^ 3 / (κ ^ 3 * morseScale ψ'' κ u ^ 5)| ≤
        M₅ / (20 * κ * sMin) + M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) + M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5)
      refine ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
      refine add_le_add (add_le_add ?_ ?_) ?_
      · rw [abs_div, abs_of_pos (mul_pos hκ (hs_pos u hu))]
        calc |q₃ u| / (κ * morseScale ψ'' κ u) ≤ (M₅ / 20) / (κ * sMin) := by
              gcongr; exacts [hq₃_bd u hu, hs_ge u hu]
          _ = M₅ / (20 * κ * sMin) := by ring
      · rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (mul_pos (pow_pos hκ 2) (pow_pos (hs_pos u hu) 3))]
        calc 3 * |q₁ u| * |q₂ u| / (κ ^ 2 * morseScale ψ'' κ u ^ 3)
            ≤ 3 * (M₃ / 6) * (M₄ / 12) / (κ ^ 2 * sMin ^ 3) := by
              gcongr; exacts [hq₁_bd u hu, hq₂_bd u hu, hs_ge u hu]
          _ = M₃ * M₄ / (24 * κ ^ 2 * sMin ^ 3) := by ring
      · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
          abs_of_pos (mul_pos (pow_pos hκ 3) (pow_pos (hs_pos u hu) 5))]
        calc 3 * |q₁ u| ^ 3 / (κ ^ 3 * morseScale ψ'' κ u ^ 5)
            ≤ 3 * (M₃ / 6) ^ 3 / (κ ^ 3 * sMin ^ 5) := by
              gcongr; exacts [hq₁_bd u hu, hs_ge u hu]
          _ = M₃ ^ 3 / (72 * κ ^ 3 * sMin ^ 5) := by ring
  have hw2_bd : ∀ u ∈ Icc a b, |morseCoordDeriv2 ψ'' ψ''' ψ'''' κ u| ≤ 2 * s₁Max + R * s₂Max :=
    fun u hu ↦ by
      rw [morseCoordDeriv2_def]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      change 2 * |morseScaleDeriv1 ψ'' ψ''' κ u| +
          |u| * |morseScaleDeriv2 ψ'' ψ''' ψ'''' κ u| ≤ 2 * s₁Max + R * s₂Max
      linarith [hs1_bd u hu, mul_le_mul (hu_abs u hu) (hs2_bd u hu) (abs_nonneg _) hR_nn]
  have hw3_bd : ∀ u ∈ Icc a b,
      |morseCoordDeriv3 ψ'' ψ''' ψ'''' ψ''''' κ u| ≤ 3 * s₂Max + R * s₃Max := fun u hu ↦ by
    rw [morseCoordDeriv3_def]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
    linarith [hs2_bd u hu, mul_le_mul (hu_abs u hu) (hs3_bd u hu) (abs_nonneg _) hR_nn]
  exact ⟨hs1_bd, hs2_bd, hs3_bd, hw2_bd, hw3_bd⟩

/-! ### Private Auxiliary Remainder Expressions and Bounds -/

private noncomputable def remH (w₁ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := g x / (w₁ x : ℂ)

private noncomputable def remH₁ (w₁ w₂ : ℝ → ℝ) (g g' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g' x / (w₁ x : ℂ) - g x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 2

private noncomputable def remH₂ (w₁ w₂ w₃ : ℝ → ℝ) (g g' g'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g'' x / (w₁ x : ℂ) - 2 * g' x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 2 -
    g x * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 2 + 2 * g x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 3

private noncomputable def remF (w₁ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := g x / (w₁ x : ℂ) ^ 2

private noncomputable def remF₁ (w₁ w₂ : ℝ → ℝ) (g g' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g' x / (w₁ x : ℂ) ^ 2 - 2 * g x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 3

private noncomputable def remF₂ (w₁ w₂ w₃ : ℝ → ℝ) (g g' g'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g'' x / (w₁ x : ℂ) ^ 2 - 4 * g' x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 3 -
    2 * g x * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 3 + 6 * g x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 4

private noncomputable def remK (s₂ w₁ w₂ : ℝ → ℝ) (g g' g'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g'' x / (w₁ x : ℂ) - 2 * g' x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 2 +
    2 * g x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 3 - (s₂ x : ℂ) * remF w₁ g x

private noncomputable def remJ₀ (s₃ w₁ w₂ w₃ : ℝ → ℝ) (g g' g'' g''' : ℝ → ℂ) (x : ℝ) : ℂ :=
  g''' x / (w₁ x : ℂ) - 3 * g'' x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 2 -
    2 * g' x * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 2 + 6 * g' x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 3 -
    g x * (s₃ x : ℂ) / (w₁ x : ℂ) ^ 2 + 4 * g x * (w₂ x : ℂ) * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 3 -
    6 * g x * (w₂ x : ℂ) ^ 3 / (w₁ x : ℂ) ^ 4

private lemma rem_parts_derivs
    {s₂ s₃ w₁ w₂ w₃ : ℝ → ℝ} {g g' g'' g''' : ℝ → ℂ} {w₁Min a b : ℝ}
    (hw₁Min : 0 < w₁Min) (hw1_ge : ∀ x ∈ Icc a b, w₁Min ≤ w₁ x)
    (hs_d3 : ∀ x ∈ Icc a b, HasDerivWithinAt s₂ (s₃ x) (Icc a b) x)
    (hs3_cont : ContinuousOn s₃ (Icc a b))
    (hw_d1 : ∀ x ∈ Icc a b, HasDerivWithinAt w₁ (w₂ x) (Icc a b) x)
    (hw_d2 : ∀ x ∈ Icc a b, HasDerivWithinAt w₂ (w₃ x) (Icc a b) x)
    (hw3_cont : ContinuousOn w₃ (Icc a b))
    (hw3_eq : ∀ x ∈ Icc a b, w₃ x = 3 * s₂ x + x * s₃ x)
    (hg_d1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg_d2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg_d3 : ∀ x ∈ Icc a b, HasDerivAt g'' (g''' x) x) (hg3_cont : ContinuousOn g''' (Icc a b)) :
    (∀ x ∈ Icc a b, HasDerivWithinAt (remH w₁ g) (remH₁ w₁ w₂ g g' x) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt (remH₁ w₁ w₂ g g') (remH₂ w₁ w₂ w₃ g g' g'' x) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt (remF w₁ g) (remF₁ w₁ w₂ g g' x) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt (remF₁ w₁ w₂ g g') (remF₂ w₁ w₂ w₃ g g' g'' x) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, HasDerivWithinAt (remK s₂ w₁ w₂ g g' g'')
      (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x - (s₂ x : ℂ) * remF₁ w₁ w₂ g g' x) (Icc a b) x) ∧
    ContinuousOn (remH₁ w₁ w₂ g g') (Icc a b) ∧ ContinuousOn (remH₂ w₁ w₂ w₃ g g' g'') (Icc a b) ∧
    ContinuousOn (remF w₁ g) (Icc a b) ∧ ContinuousOn (remF₁ w₁ w₂ g g') (Icc a b) ∧
    ContinuousOn (remF₂ w₁ w₂ w₃ g g' g'') (Icc a b) ∧
    ContinuousOn (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''') (Icc a b) ∧
    (∀ x ∈ Icc a b, remH₂ w₁ w₂ w₃ g g' g'' x =
      remK s₂ w₁ w₂ g g' g'' x - (2 * (s₂ x : ℂ) + (x : ℂ) * (s₃ x : ℂ)) * remF w₁ g x) := by
  have hw1_pos : ∀ x ∈ Icc a b, 0 < w₁ x := fun x hx ↦ lt_of_lt_of_le hw₁Min (hw1_ge x hx)
  have hw1_c_ne : ∀ x ∈ Icc a b, (w₁ x : ℂ) ≠ 0 :=
    fun x hx ↦ Complex.ofReal_ne_zero.mpr (hw1_pos x hx).ne'
  have hg_c : ContinuousOn g (Icc a b) := fun x hx ↦ (hg_d1 x hx).continuousAt.continuousWithinAt
  have hg'_c : ContinuousOn g' (Icc a b) := fun x hx ↦ (hg_d2 x hx).continuousAt.continuousWithinAt
  have hg''_c : ContinuousOn g'' (Icc a b) :=
    fun x hx ↦ (hg_d3 x hx).continuousAt.continuousWithinAt
  have hw1_c : ContinuousOn w₁ (Icc a b) := fun x hx ↦ (hw_d1 x hx).continuousWithinAt
  have hw2_c : ContinuousOn w₂ (Icc a b) := fun x hx ↦ (hw_d2 x hx).continuousWithinAt
  have hH_d : ∀ x ∈ Icc a b, HasDerivWithinAt (remH w₁ g) (remH₁ w₁ w₂ g g' x) (Icc a b) x :=
    fun x hx ↦ by
      have hne := hw1_c_ne x hx
      refine ((hg_d1 x hx).hasDerivWithinAt.div (hw_d1 x hx).ofReal_comp hne).congr_deriv ?_
      dsimp only [remH₁]; field_simp [hne]
  have hF_d : ∀ x ∈ Icc a b, HasDerivWithinAt (remF w₁ g) (remF₁ w₁ w₂ g g' x) (Icc a b) x :=
    fun x hx ↦ by
      have hne := hw1_c_ne x hx
      have hsq : HasDerivWithinAt (fun y ↦ (w₁ y : ℂ) ^ 2) (2 * (w₁ x : ℂ) * (w₂ x : ℂ))
          (Icc a b) x := (((hw_d1 x hx).ofReal_comp).pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      refine ((hg_d1 x hx).hasDerivWithinAt.div hsq (pow_ne_zero 2 hne)).congr_deriv ?_
      dsimp only [remF₁]; field_simp [hne]
  have hF₁_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt (remF₁ w₁ w₂ g g') (remF₂ w₁ w₂ w₃ g g' g'' x) (Icc a b) x := fun x hx ↦ by
    have hne := hw1_c_ne x hx
    have hsq : HasDerivWithinAt (fun y ↦ (w₁ y : ℂ) ^ 2) (2 * (w₁ x : ℂ) * (w₂ x : ℂ))
        (Icc a b) x := (((hw_d1 x hx).ofReal_comp).pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    have hd1 := (hg_d2 x hx).hasDerivWithinAt.div hsq (pow_ne_zero 2 hne)
    have hdw21 : HasDerivWithinAt (fun y ↦ (w₂ y : ℂ) / (w₁ y : ℂ))
        (((w₃ x : ℂ) * (w₁ x : ℂ) - (w₂ x : ℂ) * (w₂ x : ℂ)) / (w₁ x : ℂ) ^ 2) (Icc a b) x :=
      (hw_d2 x hx).ofReal_comp.div (hw_d1 x hx).ofReal_comp hne
    have hd2 := ((hF_d x hx).const_mul 2).mul hdw21
    have heq : remF₁ w₁ w₂ g g' =
        fun y ↦ g' y / (w₁ y : ℂ) ^ 2 - 2 * remF w₁ g y * ((w₂ y : ℂ) / (w₁ y : ℂ)) := by
      ext y; dsimp only [remF₁, remF]; ring
    rw [heq]
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [remF₂, remF, remF₁]; field_simp [hne]; ring
  have hH₁_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt (remH₁ w₁ w₂ g g') (remH₂ w₁ w₂ w₃ g g' g'' x) (Icc a b) x := fun x hx ↦ by
    have hne := hw1_c_ne x hx
    have ht1 := (hg_d2 x hx).hasDerivWithinAt.div (hw_d1 x hx).ofReal_comp hne
    have hmul := (hF_d x hx).mul (hw_d2 x hx).ofReal_comp
    have heq : remH₁ w₁ w₂ g g' = fun y ↦ g' y / (w₁ y : ℂ) - remF w₁ g y * (w₂ y : ℂ) := by
      ext y; dsimp only [remH₁, remF]; ring
    rw [heq]
    refine (ht1.sub hmul).congr_deriv ?_
    dsimp only [remH₂, remF, remF₁]; field_simp [hne]; ring
  have hK_d : ∀ x ∈ Icc a b, HasDerivWithinAt (remK s₂ w₁ w₂ g g' g'')
      (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x - (s₂ x : ℂ) * remF₁ w₁ w₂ g g' x) (Icc a b) x :=
    fun x hx ↦ by
      have hne := hw1_c_ne x hx
      have hsq : HasDerivWithinAt (fun y ↦ (w₁ y : ℂ) ^ 2) (2 * (w₁ x : ℂ) * (w₂ x : ℂ))
          (Icc a b) x := (((hw_d1 x hx).ofReal_comp).pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      have hcub : HasDerivWithinAt (fun y ↦ (w₁ y : ℂ) ^ 3) (3 * (w₁ x : ℂ) ^ 2 * (w₂ x : ℂ))
          (Icc a b) x := (((hw_d1 x hx).ofReal_comp).pow 3).congr_deriv (by simp)
      have hd1 := (hg_d3 x hx).hasDerivWithinAt.div (hw_d1 x hx).ofReal_comp hne
      have hd2 := (((hg_d2 x hx).hasDerivWithinAt.const_mul 2).mul (hw_d2 x hx).ofReal_comp).div
        hsq (pow_ne_zero 2 hne)
      have hw2sq : HasDerivWithinAt (fun y ↦ (w₂ y : ℂ) ^ 2) (2 * (w₂ x : ℂ) * (w₃ x : ℂ))
          (Icc a b) x := (((hw_d2 x hx).ofReal_comp).pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      have hd3 := (((hg_d1 x hx).hasDerivWithinAt.const_mul 2).mul hw2sq).div hcub
        (pow_ne_zero 3 hne)
      have hd4 := (hs_d3 x hx).ofReal_comp.mul (hF_d x hx)
      have heq : remK s₂ w₁ w₂ g g' g'' = fun y ↦ g'' y / (w₁ y : ℂ) -
          (2 * g' y * (w₂ y : ℂ)) / (w₁ y : ℂ) ^ 2 +
          (2 * g y * (w₂ y : ℂ) ^ 2) / (w₁ y : ℂ) ^ 3 - (s₂ y : ℂ) * remF w₁ g y := rfl
      rw [heq]
      refine (((hd1.sub hd2).add hd3).sub hd4).congr_deriv ?_
      dsimp only [remJ₀, remF, remF₁]; simp only [Pi.mul_apply]; field_simp [hne]; ring
  have hw1c := Complex.continuous_ofReal.comp_continuousOn hw1_c
  have hw2c := Complex.continuous_ofReal.comp_continuousOn hw2_c
  have hw3c := Complex.continuous_ofReal.comp_continuousOn hw3_cont
  have hs3c := Complex.continuous_ofReal.comp_continuousOn hs3_cont
  have hH₂_c : ContinuousOn (remH₂ w₁ w₂ w₃ g g' g'') (Icc a b) :=
    (((hg''_c.div hw1c hw1_c_ne).sub (((continuousOn_const.mul hg'_c).mul hw2c).div
      (hw1c.pow 2) fun x hx ↦ pow_ne_zero 2 (hw1_c_ne x hx))).sub ((hg_c.mul hw3c).div
      (hw1c.pow 2) fun x hx ↦ pow_ne_zero 2 (hw1_c_ne x hx))).add (((continuousOn_const.mul
      hg_c).mul (hw2c.pow 2)).div (hw1c.pow 3) fun x hx ↦ pow_ne_zero 3 (hw1_c_ne x hx))
  have hF₂_c : ContinuousOn (remF₂ w₁ w₂ w₃ g g' g'') (Icc a b) :=
    (((hg''_c.div (hw1c.pow 2) fun x hx ↦ pow_ne_zero 2 (hw1_c_ne x hx)).sub
      (((continuousOn_const.mul hg'_c).mul hw2c).div (hw1c.pow 3) fun x hx ↦
        pow_ne_zero 3 (hw1_c_ne x hx))).sub (((continuousOn_const.mul hg_c).mul hw3c).div
      (hw1c.pow 3) fun x hx ↦ pow_ne_zero 3 (hw1_c_ne x hx))).add (((continuousOn_const.mul
      hg_c).mul (hw2c.pow 2)).div (hw1c.pow 4) fun x hx ↦ pow_ne_zero 4 (hw1_c_ne x hx))
  have hJ₀_c : ContinuousOn (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''') (Icc a b) :=
    (((((((hg3_cont.div hw1c hw1_c_ne).sub (((continuousOn_const.mul hg''_c).mul hw2c).div
      (hw1c.pow 2) fun x hx ↦ pow_ne_zero 2 (hw1_c_ne x hx))).sub
      (((continuousOn_const.mul hg'_c).mul hw3c).div (hw1c.pow 2) fun x hx ↦
        pow_ne_zero 2 (hw1_c_ne x hx))).add (((continuousOn_const.mul hg'_c).mul
      (hw2c.pow 2)).div (hw1c.pow 3) fun x hx ↦ pow_ne_zero 3 (hw1_c_ne x hx))).sub
      ((hg_c.mul hs3c).div (hw1c.pow 2) fun x hx ↦ pow_ne_zero 2 (hw1_c_ne x hx))).add
      ((((continuousOn_const.mul hg_c).mul hw2c).mul hw3c).div (hw1c.pow 3) fun x hx ↦
        pow_ne_zero 3 (hw1_c_ne x hx))).sub (((continuousOn_const.mul hg_c).mul
      (hw2c.pow 3)).div (hw1c.pow 4) fun x hx ↦ pow_ne_zero 4 (hw1_c_ne x hx)))
  have hH₂_eq : ∀ x ∈ Icc a b, remH₂ w₁ w₂ w₃ g g' g'' x =
      remK s₂ w₁ w₂ g g' g'' x - (2 * (s₂ x : ℂ) + (x : ℂ) * (s₃ x : ℂ)) * remF w₁ g x :=
    fun x hx ↦ by dsimp only [remH₂, remK, remF]; rw [hw3_eq x hx]; push_cast; ring
  exact ⟨hH_d, hH₁_d, hF_d, hF₁_d, hK_d, fun x hx ↦ (hH₁_d x hx).continuousWithinAt, hH₂_c,
    fun x hx ↦ (hF_d x hx).continuousWithinAt, fun x hx ↦ (hF₁_d x hx).continuousWithinAt,
    hF₂_c, hJ₀_c, hH₂_eq⟩

private lemma rem_parts_bounds
    {s₃ w₁ w₂ w₃ : ℝ → ℝ} {g g' g'' g''' : ℝ → ℂ}
    {w₁Min s₃Max w₂Max w₃Max B₀ B₁ B₂ B₃ a b : ℝ}
    (hw₁Min : 0 < w₁Min) (hw1_ge : ∀ x ∈ Icc a b, w₁Min ≤ w₁ x)
    (hs3_bd : ∀ x ∈ Icc a b, |s₃ x| ≤ s₃Max)
    (hw2_bd : ∀ x ∈ Icc a b, |w₂ x| ≤ w₂Max) (hw3_bd : ∀ x ∈ Icc a b, |w₃ x| ≤ w₃Max)
    (hB₀ : ∀ x ∈ Icc a b, ‖g x‖ ≤ B₀) (hB₁ : ∀ x ∈ Icc a b, ‖g' x‖ ≤ B₁)
    (hB₂ : ∀ x ∈ Icc a b, ‖g'' x‖ ≤ B₂) (hB₃ : ∀ x ∈ Icc a b, ‖g''' x‖ ≤ B₃) :
    let M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
    let M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
      2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
    let M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 + 2 * B₁ * w₃Max / w₁Min ^ 2 +
      6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 + B₀ * s₃Max / w₁Min ^ 2 +
      4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
    let M_F : ℝ := B₀ / w₁Min ^ 2
    let M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
    let M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 + 2 * B₀ * w₃Max / w₁Min ^ 3 +
      6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
    (∀ x ∈ Icc a b, ‖remH₁ w₁ w₂ g g' x‖ ≤ M_H1) ∧
    (∀ x ∈ Icc a b, ‖remH₂ w₁ w₂ w₃ g g' g'' x‖ ≤ M_H2) ∧
    (∀ x ∈ Icc a b, ‖remF w₁ g x‖ ≤ M_F) ∧
    (∀ x ∈ Icc a b, ‖remF₁ w₁ w₂ g g' x‖ ≤ M_F1) ∧
    (∀ x ∈ Icc a b, ‖remF₂ w₁ w₂ w₃ g g' g'' x‖ ≤ M_F2) ∧
    (∀ x ∈ Icc a b, ‖remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x‖ ≤ M_J0) := by
  intro M_H1 M_H2 M_J0 M_F M_F1 M_F2
  have hw1_pos : ∀ x ∈ Icc a b, 0 < w₁ x := fun x hx ↦ lt_of_lt_of_le hw₁Min (hw1_ge x hx)
  have hdiv_w : ∀ x ∈ Icc a b, ∀ (z : ℂ) (k : ℕ) (B : ℝ),
      ‖z‖ ≤ B → ‖z / (w₁ x : ℂ) ^ k‖ ≤ B / w₁Min ^ k := fun x hx z k B hz ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw1_pos x hx)]
    exact div_le_div₀ ((norm_nonneg z).trans hz) hz (pow_pos hw₁Min k)
      (pow_le_pow_left₀ hw₁Min.le (hw1_ge x hx) k)
  have hmul_r : ∀ (c : ℝ) (z : ℂ) (w B₁ B₂ : ℝ), 0 ≤ c → ‖z‖ ≤ B₁ → |w| ≤ B₂ →
      ‖(c : ℂ) * z * (w : ℂ)‖ ≤ c * B₁ * B₂ := fun c z w B₁ B₂ hc hz hw ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hc) hw (abs_nonneg w)
      (mul_nonneg hc ((norm_nonneg z).trans hz))
  have hmul_pow : ∀ (c : ℝ) (z : ℂ) (w B₁ B₂ : ℝ) (k : ℕ), 0 ≤ c → ‖z‖ ≤ B₁ → |w| ≤ B₂ →
      ‖(c : ℂ) * z * (w : ℂ) ^ k‖ ≤ c * B₁ * B₂ ^ k := fun c z w B₁ B₂ k hc hz hw ↦ by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hc)
      (pow_le_pow_left₀ (abs_nonneg w) hw k) (pow_nonneg (abs_nonneg w) k)
      (mul_nonneg hc ((norm_nonneg z).trans hz))
  have hbd_H1 : ∀ x ∈ Icc a b, ‖remH₁ w₁ w₂ g g' x‖ ≤ M_H1 := fun x hx ↦ by
    have t1 : ‖g' x / (w₁ x : ℂ)‖ ≤ B₁ / w₁Min := by simpa using hdiv_w x hx (g' x) 1 B₁ (hB₁ x hx)
    have t2 := hdiv_w x hx ((1 : ℝ) * g x * (w₂ x : ℂ)) 2 (1 * B₀ * w₂Max)
      (hmul_r 1 (g x) (w₂ x) B₀ w₂Max zero_le_one (hB₀ x hx) (hw2_bd x hx))
    simp only [Complex.ofReal_one, one_mul] at t2
    exact (norm_sub_le _ _).trans (add_le_add t1 t2)
  have hbd_H2 : ∀ x ∈ Icc a b, ‖remH₂ w₁ w₂ w₃ g g' g'' x‖ ≤ M_H2 := fun x hx ↦ by
    have t1 : ‖g'' x / (w₁ x : ℂ)‖ ≤ B₂ / w₁Min := by
      simpa using hdiv_w x hx (g'' x) 1 B₂ (hB₂ x hx)
    have t2 := hdiv_w x hx ((2 : ℝ) * g' x * (w₂ x : ℂ)) 2 (2 * B₁ * w₂Max)
      (hmul_r 2 (g' x) (w₂ x) B₁ w₂Max (by norm_num) (hB₁ x hx) (hw2_bd x hx))
    have t3 := hdiv_w x hx ((1 : ℝ) * g x * (w₃ x : ℂ)) 2 (1 * B₀ * w₃Max)
      (hmul_r 1 (g x) (w₃ x) B₀ w₃Max zero_le_one (hB₀ x hx) (hw3_bd x hx))
    have t4 := hdiv_w x hx ((2 : ℝ) * g x * (w₂ x : ℂ) ^ 2) 3 (2 * B₀ * w₂Max ^ 2)
      (hmul_pow 2 (g x) (w₂ x) B₀ w₂Max 2 (by norm_num) (hB₀ x hx) (hw2_bd x hx))
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, one_mul] at t2 t3 t4
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans (by dsimp only [M_H2]; linarith)
  have hbd_F : ∀ x ∈ Icc a b, ‖remF w₁ g x‖ ≤ M_F := fun x hx ↦ hdiv_w x hx _ 2 _ (hB₀ x hx)
  have hbd_F1 : ∀ x ∈ Icc a b, ‖remF₁ w₁ w₂ g g' x‖ ≤ M_F1 := fun x hx ↦ by
    have t1 := hdiv_w x hx (g' x) 2 B₁ (hB₁ x hx)
    have t2 := hdiv_w x hx ((2 : ℝ) * g x * (w₂ x : ℂ)) 3 (2 * B₀ * w₂Max)
      (hmul_r 2 (g x) (w₂ x) B₀ w₂Max (by norm_num) (hB₀ x hx) (hw2_bd x hx))
    simp only [Complex.ofReal_ofNat] at t2
    exact (norm_sub_le _ _).trans (add_le_add t1 t2)
  have hbd_F2 : ∀ x ∈ Icc a b, ‖remF₂ w₁ w₂ w₃ g g' g'' x‖ ≤ M_F2 := fun x hx ↦ by
    have t1 := hdiv_w x hx (g'' x) 2 B₂ (hB₂ x hx)
    have t2 := hdiv_w x hx ((4 : ℝ) * g' x * (w₂ x : ℂ)) 3 (4 * B₁ * w₂Max)
      (hmul_r 4 (g' x) (w₂ x) B₁ w₂Max (by norm_num) (hB₁ x hx) (hw2_bd x hx))
    have t3 := hdiv_w x hx ((2 : ℝ) * g x * (w₃ x : ℂ)) 3 (2 * B₀ * w₃Max)
      (hmul_r 2 (g x) (w₃ x) B₀ w₃Max (by norm_num) (hB₀ x hx) (hw3_bd x hx))
    have t4 := hdiv_w x hx ((6 : ℝ) * g x * (w₂ x : ℂ) ^ 2) 4 (6 * B₀ * w₂Max ^ 2)
      (hmul_pow 6 (g x) (w₂ x) B₀ w₂Max 2 (by norm_num) (hB₀ x hx) (hw2_bd x hx))
    simp only [Complex.ofReal_ofNat] at t2 t3 t4
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans (by dsimp only [M_F2]; linarith)
  have hbd_J0 : ∀ x ∈ Icc a b, ‖remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x‖ ≤ M_J0 := fun x hx ↦ by
    have t1 : ‖g''' x / (w₁ x : ℂ)‖ ≤ B₃ / w₁Min := by
      simpa using hdiv_w x hx (g''' x) 1 B₃ (hB₃ x hx)
    have t2 := hdiv_w x hx ((3 : ℝ) * g'' x * (w₂ x : ℂ)) 2 (3 * B₂ * w₂Max)
      (hmul_r 3 (g'' x) (w₂ x) B₂ w₂Max (by norm_num) (hB₂ x hx) (hw2_bd x hx))
    have t3 := hdiv_w x hx ((2 : ℝ) * g' x * (w₃ x : ℂ)) 2 (2 * B₁ * w₃Max)
      (hmul_r 2 (g' x) (w₃ x) B₁ w₃Max (by norm_num) (hB₁ x hx) (hw3_bd x hx))
    have t4 := hdiv_w x hx ((6 : ℝ) * g' x * (w₂ x : ℂ) ^ 2) 3 (6 * B₁ * w₂Max ^ 2)
      (hmul_pow 6 (g' x) (w₂ x) B₁ w₂Max 2 (by norm_num) (hB₁ x hx) (hw2_bd x hx))
    have t5 := hdiv_w x hx ((1 : ℝ) * g x * (s₃ x : ℂ)) 2 (1 * B₀ * s₃Max)
      (hmul_r 1 (g x) (s₃ x) B₀ s₃Max zero_le_one (hB₀ x hx) (hs3_bd x hx))
    have h02 : ‖((4 : ℝ) : ℂ) * g x * (w₂ x : ℂ)‖ ≤ 4 * B₀ * w₂Max :=
      hmul_r 4 (g x) (w₂ x) B₀ w₂Max (by norm_num) (hB₀ x hx) (hw2_bd x hx)
    have t6 := hdiv_w x hx (((4 : ℝ) : ℂ) * g x * (w₂ x : ℂ) * (w₃ x : ℂ)) 3
      (4 * B₀ * w₂Max * w₃Max) (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul h02 (hw3_bd x hx) (abs_nonneg _) ((norm_nonneg _).trans h02))
    have t7 := hdiv_w x hx ((6 : ℝ) * g x * (w₂ x : ℂ) ^ 3) 4 (6 * B₀ * w₂Max ^ 3)
      (hmul_pow 6 (g x) (w₂ x) B₀ w₂Max 3 (by norm_num) (hB₀ x hx) (hw2_bd x hx))
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, one_mul] at t2 t3 t4 t5 t6 t7
    have htri : ‖remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x‖ ≤
        ‖g''' x / (w₁ x : ℂ)‖ + ‖3 * g'' x * (w₂ x : ℂ) / (w₁ x : ℂ) ^ 2‖ +
        ‖2 * g' x * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 2‖ + ‖6 * g' x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 3‖ +
        ‖g x * (s₃ x : ℂ) / (w₁ x : ℂ) ^ 2‖ +
        ‖4 * g x * (w₂ x : ℂ) * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 3‖ +
        ‖6 * g x * (w₂ x : ℂ) ^ 3 / (w₁ x : ℂ) ^ 4‖ := by
      dsimp only [remJ₀]
      calc ‖_‖ ≤ ‖_‖ + ‖6 * g x * (w₂ x : ℂ) ^ 3 / (w₁ x : ℂ) ^ 4‖ := norm_sub_le _ _
        _ ≤ ‖_‖ + ‖4 * g x * (w₂ x : ℂ) * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 3‖ + _ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖_‖ + ‖g x * (s₃ x : ℂ) / (w₁ x : ℂ) ^ 2‖ + _ + _ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ ‖_‖ + ‖6 * g' x * (w₂ x : ℂ) ^ 2 / (w₁ x : ℂ) ^ 3‖ + _ + _ + _ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖_‖ + ‖2 * g' x * (w₃ x : ℂ) / (w₁ x : ℂ) ^ 2‖ + _ + _ + _ + _ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    exact htri.trans (by dsimp only [M_J0]; linarith)
  exact ⟨hbd_H1, hbd_H2, hbd_F, hbd_F1, hbd_F2, hbd_J0⟩

/-- Smooth $C^2([a, b])$ remainder quotient `Q` satisfying
`(u : ℂ) * (s u : ℂ) * Q u = g u / (w₁ u : ℂ) - g 0 / (w₁ 0 : ℂ)` together with its first two
derivatives `Q', Q''` and explicit $L^\infty$ bounds on `[a, b]` (`a < 0 < b`). -/
theorem morseRemainder_bounds_and_derivs
    {s s₁ s₂ s₃ w₁ w₂ w₃ : ℝ → ℝ} {g g' g'' g''' : ℝ → ℂ}
    {sMin w₁Min s₁Max s₂Max s₃Max w₂Max w₃Max B₀ B₁ B₂ B₃ a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hsMin : 0 < sMin) (hw₁Min : 0 < w₁Min)
    (hs_ge : ∀ x ∈ Icc a b, sMin ≤ s x) (hw1_ge : ∀ x ∈ Icc a b, w₁Min ≤ w₁ x)
    (hs_d1 : ∀ x ∈ Icc a b, HasDerivWithinAt s (s₁ x) (Icc a b) x)
    (hs_d2 : ∀ x ∈ Icc a b, HasDerivWithinAt s₁ (s₂ x) (Icc a b) x)
    (hs_d3 : ∀ x ∈ Icc a b, HasDerivWithinAt s₂ (s₃ x) (Icc a b) x)
    (hs3_cont : ContinuousOn s₃ (Icc a b))
    (hw_d1 : ∀ x ∈ Icc a b, HasDerivWithinAt w₁ (w₂ x) (Icc a b) x)
    (hw_d2 : ∀ x ∈ Icc a b, HasDerivWithinAt w₂ (w₃ x) (Icc a b) x)
    (hw3_cont : ContinuousOn w₃ (Icc a b))
    (hw3_eq : ∀ x ∈ Icc a b, w₃ x = 3 * s₂ x + x * s₃ x)
    (hg_d1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg_d2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg_d3 : ∀ x ∈ Icc a b, HasDerivAt g'' (g''' x) x) (hg3_cont : ContinuousOn g''' (Icc a b))
    (hs1_bd : ∀ x ∈ Icc a b, |s₁ x| ≤ s₁Max) (hs2_bd : ∀ x ∈ Icc a b, |s₂ x| ≤ s₂Max)
    (hs3_bd : ∀ x ∈ Icc a b, |s₃ x| ≤ s₃Max) (hw2_bd : ∀ x ∈ Icc a b, |w₂ x| ≤ w₂Max)
    (hw3_bd : ∀ x ∈ Icc a b, |w₃ x| ≤ w₃Max) (hB₀ : ∀ x ∈ Icc a b, ‖g x‖ ≤ B₀)
    (hB₁ : ∀ x ∈ Icc a b, ‖g' x‖ ≤ B₁) (hB₂ : ∀ x ∈ Icc a b, ‖g'' x‖ ≤ B₂)
    (hB₃ : ∀ x ∈ Icc a b, ‖g''' x‖ ≤ B₃) :
    let R : ℝ := max (-a) b
    let M_H1 : ℝ := B₁ / w₁Min + B₀ * w₂Max / w₁Min ^ 2
    let M_H2 : ℝ := B₂ / w₁Min + 2 * B₁ * w₂Max / w₁Min ^ 2 + B₀ * w₃Max / w₁Min ^ 2 +
      2 * B₀ * w₂Max ^ 2 / w₁Min ^ 3
    let M_J0 : ℝ := B₃ / w₁Min + 3 * B₂ * w₂Max / w₁Min ^ 2 + 2 * B₁ * w₃Max / w₁Min ^ 2 +
      6 * B₁ * w₂Max ^ 2 / w₁Min ^ 3 + B₀ * s₃Max / w₁Min ^ 2 +
      4 * B₀ * w₂Max * w₃Max / w₁Min ^ 3 + 6 * B₀ * w₂Max ^ 3 / w₁Min ^ 4
    let M_F : ℝ := B₀ / w₁Min ^ 2
    let M_F1 : ℝ := B₁ / w₁Min ^ 2 + 2 * B₀ * w₂Max / w₁Min ^ 3
    let M_F2 : ℝ := B₂ / w₁Min ^ 2 + 4 * B₁ * w₂Max / w₁Min ^ 3 + 2 * B₀ * w₃Max / w₁Min ^ 3 +
      6 * B₀ * w₂Max ^ 2 / w₁Min ^ 4
    let M_I2 : ℝ := M_J0 / 3 + M_F * s₃Max + s₂Max * M_F1 +
      R * (s₃Max * M_F1 + s₂Max * M_F2) / 4
    let M_Q' : ℝ := M_H2 / (2 * sMin) + M_H1 * s₁Max / sMin ^ 2
    let M_Q'' : ℝ := M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 +
      M_H1 * (s₂Max / sMin ^ 2 + 2 * s₁Max ^ 2 / sMin ^ 3)
    ∃ Q Q' Q'' : ℝ → ℂ,
      (∀ u ∈ Icc a b, (u : ℂ) * (s u : ℂ) * Q u = g u / (w₁ u : ℂ) - g 0 / (w₁ 0 : ℂ)) ∧
      (∀ u ∈ Icc a b, HasDerivWithinAt Q (Q' u) (Icc a b) u) ∧
      (∀ u ∈ Icc a b, HasDerivWithinAt Q' (Q'' u) (Icc a b) u) ∧
      ContinuousOn Q'' (Icc a b) ∧ (∀ u ∈ Icc a b, ‖Q' u‖ ≤ M_Q') ∧
      (∀ u ∈ Icc a b, ‖Q'' u‖ ≤ M_Q'') := by
  intro R M_H1 M_H2 M_J0 M_F M_F1 M_F2 M_I2 M_Q' M_Q''
  have ha_le : a ≤ 0 := ha.le
  have hb_le : 0 ≤ b := hb.le
  have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha_le, hb_le⟩
  have hR_nn : 0 ≤ R := hb_le.trans (le_max_right (-a) b)
  have hu_abs : ∀ u ∈ Icc a b, |u| ≤ R := fun u hu ↦
    abs_le.mpr ⟨by have := le_max_left (-a) b; linarith [hu.1], hu.2.trans (le_max_right (-a) b)⟩
  have hs₁Max_nn : 0 ≤ s₁Max := (abs_nonneg _).trans (hs1_bd 0 h0m)
  have hs₂Max_nn : 0 ≤ s₂Max := (abs_nonneg _).trans (hs2_bd 0 h0m)
  have hs₃Max_nn : 0 ≤ s₃Max := (abs_nonneg _).trans (hs3_bd 0 h0m)
  have hs_pos : ∀ x ∈ Icc a b, 0 < s x := fun x hx ↦ lt_of_lt_of_le hsMin (hs_ge x hx)
  have hs_c_ne : ∀ x ∈ Icc a b, (s x : ℂ) ≠ 0 :=
    fun x hx ↦ Complex.ofReal_ne_zero.mpr (hs_pos x hx).ne'
  have hs_c : ContinuousOn s (Icc a b) := fun x hx ↦ (hs_d1 x hx).continuousWithinAt
  have hs1_c : ContinuousOn s₁ (Icc a b) := fun x hx ↦ (hs_d2 x hx).continuousWithinAt
  have hs2_c : ContinuousOn s₂ (Icc a b) := fun x hx ↦ (hs_d3 x hx).continuousWithinAt
  obtain ⟨hH_d, hH₁_d, hF_d, hF₁_d, hK_d, hH₁_c, hH₂_c, hF_c, hF₁_c, hF₂_c, hJ₀_c, hH₂_eq⟩ :=
    rem_parts_derivs hw₁Min hw1_ge hs_d3 hs3_cont hw_d1 hw_d2 hw3_cont hw3_eq hg_d1 hg_d2 hg_d3
      hg3_cont
  obtain ⟨hbd_H1, hbd_H2, hbd_F, hbd_F1, hbd_F2, hbd_J0⟩ :=
    rem_parts_bounds hw₁Min hw1_ge hs3_bd hw2_bd hw3_bd hB₀ hB₁ hB₂ hB₃
  have hM_H1_nn : 0 ≤ M_H1 := (norm_nonneg _).trans (hbd_H1 0 h0m)
  have hM_H2_nn : 0 ≤ M_H2 := (norm_nonneg _).trans (hbd_H2 0 h0m)
  let I₀ : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..1, ((1 : ℝ) : ℂ) * remH₁ w₁ w₂ g g' (t * u)
  let I₁ : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * remH₂ w₁ w₂ w₃ g g' g'' (t * u)
  let A : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * remK s₂ w₁ w₂ g g' g'' (t * u)
  let B : ℝ → ℂ :=
    fun u ↦ ∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * ((s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))
  let C : ℝ → ℂ := fun u ↦ (s₂ u : ℂ) * remF w₁ g u
  let I₁_alt : ℝ → ℂ := fun u ↦ A u - C u + (u : ℂ) * B u
  let I₂ : ℝ → ℂ := fun u ↦
    (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u)) -
      ((s₃ u : ℂ) * remF w₁ g u + (s₂ u : ℂ) * remF₁ w₁ w₂ g g' u) + (u : ℂ) *
      ∫ t in (0 : ℝ)..1, ((t ^ 3 : ℝ) : ℂ) * ((s₃ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u) +
        (s₂ (t * u) : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' (t * u))
  have hI₀_id : ∀ u ∈ Icc a b, (u : ℂ) * I₀ u = remH w₁ g u - remH w₁ g 0 := fun u hu ↦ by
    simpa [I₀] using (integral_sub_eq_mul_integral_deriv_complex ha_le hb_le hu hH_d hH₁_c).symm
  have hI₀_d : ∀ u ∈ Icc a b, HasDerivWithinAt I₀ (I₁ u) (Icc a b) u := fun u hu ↦
    (hasDerivWithinAt_integral_mul_comp_Icc_complex ha_le hb_le
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1)) hH₁_d hH₂_c u hu
      ).congr_deriv (by congr 1; ext t; push_cast; ring)
  have hI₁_eq_alt : ∀ u ∈ Icc a b, I₁ u = I₁_alt u := fun u hu ↦ by
    let Φ : ℝ → ℂ := fun t ↦ ((t ^ 2 : ℝ) : ℂ) * ((s₂ (t * u) : ℂ) * remF w₁ g (t * u))
    let Φ' : ℝ → ℂ := fun t ↦ ((2 * t : ℝ) : ℂ) * ((s₂ (t * u) : ℂ) * remF w₁ g (t * u)) +
      ((t ^ 2 * u : ℝ) : ℂ) *
        ((s₃ (t * u) : ℂ) * remF w₁ g (t * u) + (s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))
    have hm : MapsTo (fun y : ℝ ↦ y * u) (Icc 0 1) (Icc a b) :=
      fun y hy ↦ mul_mem_Icc_zero_one ha_le hb_le hu hy
    have hΦ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (Φ' t) (Icc 0 1) t := fun t ht ↦ by
      have htu : t * u ∈ Icc a b := hm ht
      have htu_d : HasDerivWithinAt (fun y : ℝ ↦ y * u) u (Icc 0 1) t := by
        simpa using ((hasDerivAt_id t).mul_const u).hasDerivWithinAt
      have hs2t := ((hs_d3 (t * u) htu).scomp t htu_d hm).ofReal_comp
      have hFt := (hF_d (t * u) htu).scomp t htu_d hm
      have ht2 : HasDerivWithinAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ((2 * t : ℝ) : ℂ)
          (Icc 0 1) t :=
        (((hasDerivAt_pow 2 t).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])).hasDerivWithinAt
          (s := Icc 0 1)).ofReal_comp
      have htot := ht2.mul (hs2t.mul hFt)
      have hΦ_eq_fn : (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) *
          ((fun y : ℝ ↦ ((s₂ ∘ fun z ↦ z * u) y : ℂ)) * (remF w₁ g ∘ fun z ↦ z * u)) = Φ := rfl
      rw [hΦ_eq_fn] at htot
      refine htot.congr_deriv ?_
      dsimp only [Φ']
      simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    have hs2u : ContinuousOn (fun t ↦ (s₂ (t * u) : ℂ)) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hs2_c).comp
        (continuousOn_id.mul continuousOn_const) hm
    have hs3u : ContinuousOn (fun t ↦ (s₃ (t * u) : ℂ)) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hs3_cont).comp
        (continuousOn_id.mul continuousOn_const) hm
    have hFu : ContinuousOn (fun t ↦ remF w₁ g (t * u)) (Icc 0 1) :=
      hF_c.comp (continuousOn_id.mul continuousOn_const) hm
    have hF₁u : ContinuousOn (fun t ↦ remF₁ w₁ w₂ g g' (t * u)) (Icc 0 1) :=
      hF₁_c.comp (continuousOn_id.mul continuousOn_const) hm
    have hΦ'_c : ContinuousOn Φ' (Icc 0 1) :=
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
        (hs2u.mul hFu)).add
        ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).mul
          continuousOn_const)).mul ((hs3u.mul hFu).add (hs2u.mul hF₁u)))
    have hΦ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hΦ_d t ht).continuousWithinAt)
      (fun t ht ↦ (hΦ_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hΦ'_c.intervalIntegrable_of_Icc zero_le_one)
    have hΦ10 : Φ 1 - Φ 0 = C u := by dsimp only [Φ, C]; simp
    have hDA_c : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * ((2 * (s₂ (t * u) : ℂ) +
        ((t * u : ℝ) : ℂ) * (s₃ (t * u) : ℂ)) * remF w₁ g (t * u))) (Icc 0 1) :=
      Complex.continuous_ofReal.continuousOn.mul
        (((continuousOn_const.mul hs2u).add
          ((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_id.mul continuousOn_const)).mul hs3u)).mul hFu)
    have hDB_c : ContinuousOn (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) *
        ((s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.pow 2)).mul (hs2u.mul hF₁u)
    have hΦ'_split : ∫ t in (0 : ℝ)..1, Φ' t =
        (∫ t in (0 : ℝ)..1, (t : ℂ) * ((2 * (s₂ (t * u) : ℂ) +
          ((t * u : ℝ) : ℂ) * (s₃ (t * u) : ℂ)) * remF w₁ g (t * u))) + (u : ℂ) * B u := by
      have hcongr : ∫ t in (0 : ℝ)..1, Φ' t = ∫ t in (0 : ℝ)..1,
          ((t : ℂ) * ((2 * (s₂ (t * u) : ℂ) +
            ((t * u : ℝ) : ℂ) * (s₃ (t * u) : ℂ)) * remF w₁ g (t * u)) +
            (u : ℂ) * (((t ^ 2 : ℝ) : ℂ) *
              ((s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u)))) :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Φ']; push_cast; ring
      rw [hcongr, intervalIntegral.integral_add (hDA_c.intervalIntegrable_of_Icc zero_le_one)
        ((hDB_c.intervalIntegrable_of_Icc zero_le_one).const_mul _),
        intervalIntegral.integral_const_mul]
    have hK_c : ContinuousOn (remK s₂ w₁ w₂ g g' g'') (Icc a b) :=
      fun x hx ↦ (hK_d x hx).continuousWithinAt
    have hK_int : IntervalIntegrable (fun t ↦ (t : ℂ) * remK s₂ w₁ w₂ g g' g'' (t * u))
        volume 0 1 := (Complex.continuous_ofReal.continuousOn.mul
      (hK_c.comp (continuousOn_id.mul continuousOn_const) hm)).intervalIntegrable_of_Icc zero_le_one
    have hI1_sub : I₁ u = A u - ∫ t in (0 : ℝ)..1, (t : ℂ) * ((2 * (s₂ (t * u) : ℂ) +
        ((t * u : ℝ) : ℂ) * (s₃ (t * u) : ℂ)) * remF w₁ g (t * u)) := by
      change (∫ t in (0 : ℝ)..1, (t : ℂ) * remH₂ w₁ w₂ w₃ g g' g'' (t * u)) = _
      rw [← intervalIntegral.integral_sub hK_int (hDA_c.intervalIntegrable_of_Icc zero_le_one)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have heq := hH₂_eq (t * u) (hm ht)
      linear_combination (t : ℂ) * heq
    have hΦ_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) * ((2 * (s₂ (t * u) : ℂ) +
        ((t * u : ℝ) : ℂ) * (s₃ (t * u) : ℂ)) * remF w₁ g (t * u))) = C u - (u : ℂ) * B u := by
      linear_combination hΦ_ftc + hΦ10 - hΦ'_split
    rw [hI1_sub, hΦ_eq]; dsimp only [I₁_alt]; ring
  have hs3c := Complex.continuous_ofReal.comp_continuousOn hs3_cont
  have hs2c := Complex.continuous_ofReal.comp_continuousOn hs2_c
  have hK'_c : ContinuousOn
      (fun x ↦ remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' x - (s₂ x : ℂ) * remF₁ w₁ w₂ g g' x) (Icc a b) :=
    hJ₀_c.sub (hs2c.mul hF₁_c)
  have hs2F1_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y ↦ (s₂ y : ℂ) * remF₁ w₁ w₂ g g' y)
        ((s₃ x : ℂ) * remF₁ w₁ w₂ g g' x + (s₂ x : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' x) (Icc a b) x :=
    fun x hx ↦ (hs_d3 x hx).ofReal_comp.mul (hF₁_d x hx)
  have hs2F1'_c : ContinuousOn
      (fun x ↦ (s₃ x : ℂ) * remF₁ w₁ w₂ g g' x + (s₂ x : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' x)
      (Icc a b) := (hs3c.mul hF₁_c).add (hs2c.mul hF₂_c)
  have hI₁_d : ∀ u ∈ Icc a b, HasDerivWithinAt I₁ (I₂ u) (Icc a b) u := fun u hu ↦ by
    have hA_d : HasDerivWithinAt A
        (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) *
          (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u) -
            (s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))) (Icc a b) u :=
      (hasDerivWithinAt_integral_mul_comp_Icc_complex ha_le hb_le
        (continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Icc 0 1)) hK_d hK'_c u hu).congr_deriv
        (by congr 1; ext t; simp only [id_eq]; push_cast; ring)
    have hA_split : (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) *
          (remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u) -
            (s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))) =
        (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u)) -
          B u := by
      have hm : MapsTo (fun y : ℝ ↦ y * u) (Icc 0 1) (Icc a b) :=
        fun y hy ↦ mul_mem_Icc_zero_one ha_le hb_le hu hy
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) *
          remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u)) volume 0 1 :=
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.pow 2)).mul
          (hJ₀_c.comp (continuousOn_id.mul continuousOn_const) hm)).intervalIntegrable_of_Icc
          zero_le_one
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) *
          ((s₂ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u))) volume 0 1 :=
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.pow 2)).mul
          ((hs2c.comp (continuousOn_id.mul continuousOn_const) hm).mul
            (hF₁_c.comp (continuousOn_id.mul continuousOn_const) hm))).intervalIntegrable_of_Icc
          zero_le_one
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hC_d : HasDerivWithinAt C ((s₃ u : ℂ) * remF w₁ g u + (s₂ u : ℂ) * remF₁ w₁ w₂ g g' u)
        (Icc a b) u := (hs_d3 u hu).ofReal_comp.mul (hF_d u hu)
    have hB_d : HasDerivWithinAt B
        (∫ t in (0 : ℝ)..1, ((t ^ 3 : ℝ) : ℂ) *
          ((s₃ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u) +
            (s₂ (t * u) : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' (t * u))) (Icc a b) u :=
      (hasDerivWithinAt_integral_mul_comp_Icc_complex ha_le hb_le
        (continuousOn_id.pow 2 : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1))
        hs2F1_d hs2F1'_c u hu).congr_deriv
        (by congr 1; ext t; simp only [Pi.pow_apply, id_eq]; push_cast; ring)
    have huB_d := (hasDerivWithinAt_id u (Icc a b)).ofReal_comp.mul hB_d
    have hAlt_d : HasDerivWithinAt I₁_alt (I₂ u) (Icc a b) u :=
      (((hA_d.sub hC_d).add huB_d).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by
        rw [hA_split]; dsimp only [I₂]; simp only [id_eq]; push_cast; ring)
    exact hAlt_d.congr (fun x hx ↦ hI₁_eq_alt x hx) (hI₁_eq_alt u hu)
  have hI₂_c : ContinuousOn I₂ (Icc a b) :=
    ((continuousOn_integral_mul_comp_Icc_complex ha_le hb_le (continuousOn_id.pow 2) hJ₀_c).sub
      ((hs3c.mul hF_c).add (hs2c.mul hF₁_c))).add
      (Complex.continuous_ofReal.continuousOn.mul
        (continuousOn_integral_mul_comp_Icc_complex ha_le hb_le (continuousOn_id.pow 3) hs2F1'_c))
  obtain ⟨_, _, _, hi_sq, hi_cub⟩ := integral_t_pow_mul_one_sub
  have hi_one : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hi_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by simp
  have hI₀_bd : ∀ u ∈ Icc a b, ‖I₀ u‖ ≤ M_H1 := fun u hu ↦ by
    have h := norm_weighted_integral_complex_le ha_le hb_le hbd_H1
      (fun _ _ ↦ zero_le_one) continuousOn_const hi_one u hu
    simpa [I₀] using h
  have hI₁_bd : ∀ u ∈ Icc a b, ‖I₁ u‖ ≤ M_H2 / 2 := fun u hu ↦ by
    have h := norm_weighted_integral_complex_le ha_le hb_le hbd_H2
      (fun t ht ↦ ht.1) continuousOn_id hi_id u hu
    linarith
  have hI₂_bd : ∀ u ∈ Icc a b, ‖I₂ u‖ ≤ M_I2 := fun u hu ↦ by
    have hb1 := norm_weighted_integral_complex_le ha_le hb_le hbd_J0
      (fun t _ ↦ sq_nonneg t) (continuousOn_id.pow 2) hi_sq u hu
    have hb2 : ‖(s₃ u : ℂ) * remF w₁ g u + (s₂ u : ℂ) * remF₁ w₁ w₂ g g' u‖ ≤
        M_F * s₃Max + s₂Max * M_F1 := by
      have ht1 : ‖(s₃ u : ℂ) * remF w₁ g u‖ ≤ M_F * s₃Max := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (hbd_F u hu) (hs3_bd u hu) (abs_nonneg _)
          ((norm_nonneg _).trans (hbd_F u hu))
      have ht2 : ‖(s₂ u : ℂ) * remF₁ w₁ w₂ g g' u‖ ≤ s₂Max * M_F1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hs2_bd u hu) (hbd_F1 u hu) (norm_nonneg _) hs₂Max_nn
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hF_bd : ∀ x ∈ Icc a b, ‖(s₃ x : ℂ) * remF₁ w₁ w₂ g g' x +
        (s₂ x : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' x‖ ≤ s₃Max * M_F1 + s₂Max * M_F2 := fun x hx ↦ by
      have ht1 : ‖(s₃ x : ℂ) * remF₁ w₁ w₂ g g' x‖ ≤ s₃Max * M_F1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hs3_bd x hx) (hbd_F1 x hx) (norm_nonneg _) hs₃Max_nn
      have ht2 : ‖(s₂ x : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' x‖ ≤ s₂Max * M_F2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hs2_bd x hx) (hbd_F2 x hx) (norm_nonneg _) hs₂Max_nn
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hb3 := norm_weighted_integral_complex_le ha_le hb_le hF_bd
      (fun t ht ↦ pow_nonneg ht.1 3) (continuousOn_id.pow 3) hi_cub u hu
    have htri : ‖I₂ u‖ ≤ ‖∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) *
          remJ₀ s₃ w₁ w₂ w₃ g g' g'' g''' (t * u)‖ +
        ‖(s₃ u : ℂ) * remF w₁ g u + (s₂ u : ℂ) * remF₁ w₁ w₂ g g' u‖ +
        |u| * ‖∫ t in (0 : ℝ)..1, ((t ^ 3 : ℝ) : ℂ) *
          ((s₃ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u) +
            (s₂ (t * u) : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' (t * u))‖ := by
      dsimp only [I₂]
      refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : |u| * ‖∫ t in (0 : ℝ)..1, ((t ^ 3 : ℝ) : ℂ) *
          ((s₃ (t * u) : ℂ) * remF₁ w₁ w₂ g g' (t * u) +
            (s₂ (t * u) : ℂ) * remF₂ w₁ w₂ w₃ g g' g'' (t * u))‖ ≤
        R * (s₃Max * M_F1 + s₂Max * M_F2) / 4 := by
      calc |u| * ‖_‖ ≤ R * (1 / 4 * (s₃Max * M_F1 + s₂Max * M_F2)) :=
            mul_le_mul (hu_abs u hu) hb3 (norm_nonneg _) hR_nn
        _ = R * (s₃Max * M_F1 + s₂Max * M_F2) / 4 := by ring
    exact htri.trans (by dsimp only [M_I2]; linarith)
  have hdiv_s : ∀ u ∈ Icc a b, ∀ (z : ℂ) (k : ℕ) (B : ℝ),
      ‖z‖ ≤ B → ‖z / (s u : ℂ) ^ k‖ ≤ B / sMin ^ k := fun u hu z k B hz ↦ by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs_pos u hu)]
    exact div_le_div₀ ((norm_nonneg z).trans hz) hz (pow_pos hsMin k)
      (pow_le_pow_left₀ hsMin.le (hs_ge u hu) k)
  let Q : ℝ → ℂ := fun u ↦ I₀ u / (s u : ℂ)
  let Q' : ℝ → ℂ := fun u ↦ I₁ u / (s u : ℂ) - I₀ u * (s₁ u : ℂ) / (s u : ℂ) ^ 2
  let Q'' : ℝ → ℂ := fun u ↦ I₂ u / (s u : ℂ) - 2 * I₁ u * (s₁ u : ℂ) / (s u : ℂ) ^ 2 -
    I₀ u * (s₂ u : ℂ) / (s u : ℂ) ^ 2 + 2 * I₀ u * (s₁ u : ℂ) ^ 2 / (s u : ℂ) ^ 3
  refine ⟨Q, Q', Q'', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; have hne := hs_c_ne u hu; dsimp only [Q]
    calc (u : ℂ) * (s u : ℂ) * (I₀ u / (s u : ℂ)) = (u : ℂ) * I₀ u := by field_simp [hne]
      _ = g u / (w₁ u : ℂ) - g 0 / (w₁ 0 : ℂ) := hI₀_id u hu
  · intro u hu; have hne := hs_c_ne u hu
    refine ((hI₀_d u hu).div (hs_d1 u hu).ofReal_comp hne).congr_deriv ?_
    dsimp only [Q']; field_simp [hne]
  · intro u hu; have hne := hs_c_ne u hu
    have hsq : HasDerivWithinAt (fun y ↦ (s y : ℂ) ^ 2) (2 * (s u : ℂ) * (s₁ u : ℂ))
        (Icc a b) u := (((hs_d1 u hu).ofReal_comp).pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    refine ((((hI₁_d u hu).div (hs_d1 u hu).ofReal_comp hne).sub
      (((hI₀_d u hu).mul (hs_d2 u hu).ofReal_comp).div hsq (pow_ne_zero 2 hne))).congr
      (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    dsimp only [Q'']; simp only [Pi.mul_apply]; field_simp [hne]; ring
  · have hsc := Complex.continuous_ofReal.comp_continuousOn hs_c
    have hs1c := Complex.continuous_ofReal.comp_continuousOn hs1_c
    have hI₀_c : ContinuousOn I₀ (Icc a b) := fun u hu ↦ (hI₀_d u hu).continuousWithinAt
    have hI₁_c : ContinuousOn I₁ (Icc a b) := fun u hu ↦ (hI₁_d u hu).continuousWithinAt
    exact (((hI₂_c.div hsc hs_c_ne).sub (((continuousOn_const.mul hI₁_c).mul hs1c).div
      (hsc.pow 2) fun x hx ↦ pow_ne_zero 2 (hs_c_ne x hx))).sub ((hI₀_c.mul hs2c).div
      (hsc.pow 2) fun x hx ↦ pow_ne_zero 2 (hs_c_ne x hx))).add
      (((continuousOn_const.mul hI₀_c).mul (hs1c.pow 2)).div (hsc.pow 3)
        fun x hx ↦ pow_ne_zero 3 (hs_c_ne x hx))
  · intro u hu
    have t1 : ‖I₁ u / (s u : ℂ)‖ ≤ M_H2 / (2 * sMin) := by
      have h := hdiv_s u hu (I₁ u) 1 (M_H2 / 2) (hI₁_bd u hu); rwa [pow_one, pow_one, div_div] at h
    have t2 := hdiv_s u hu (I₀ u * (s₁ u : ℂ)) 2 (M_H1 * s₁Max) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hI₀_bd u hu) (hs1_bd u hu) (abs_nonneg _) hM_H1_nn)
    exact (norm_sub_le _ _).trans (add_le_add t1 t2)
  · intro u hu
    have t1 : ‖I₂ u / (s u : ℂ)‖ ≤ M_I2 / sMin := by
      simpa using hdiv_s u hu (I₂ u) 1 M_I2 (hI₂_bd u hu)
    have h2I1 : ‖((2 : ℝ) : ℂ) * I₁ u‖ ≤ M_H2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hI₁_bd u hu]
    have t2 : ‖2 * I₁ u * (s₁ u : ℂ) / (s u : ℂ) ^ 2‖ ≤ M_H2 * s₁Max / sMin ^ 2 := by
      have h := hdiv_s u hu (((2 : ℝ) : ℂ) * I₁ u * (s₁ u : ℂ)) 2 (M_H2 * s₁Max) (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul h2I1 (hs1_bd u hu) (abs_nonneg _) hM_H2_nn)
      rwa [Complex.ofReal_ofNat] at h
    have t3 : ‖I₀ u * (s₂ u : ℂ) / (s u : ℂ) ^ 2‖ ≤ M_H1 * s₂Max / sMin ^ 2 :=
      hdiv_s u hu (I₀ u * (s₂ u : ℂ)) 2 (M_H1 * s₂Max) (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hI₀_bd u hu) (hs2_bd u hu) (abs_nonneg _) hM_H1_nn)
    have h2I0 : ‖((2 : ℝ) : ℂ) * I₀ u‖ ≤ 2 * M_H1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hI₀_bd u hu]
    have t4 : ‖2 * I₀ u * (s₁ u : ℂ) ^ 2 / (s u : ℂ) ^ 3‖ ≤ 2 * M_H1 * s₁Max ^ 2 / sMin ^ 3 := by
      have h := hdiv_s u hu (((2 : ℝ) : ℂ) * I₀ u * (s₁ u : ℂ) ^ 2) 3 (2 * M_H1 * s₁Max ^ 2) (by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul h2I0 (pow_le_pow_left₀ (abs_nonneg _) (hs1_bd u hu) 2)
          (pow_nonneg (abs_nonneg _) 2) (by linarith))
      rwa [Complex.ofReal_ofNat] at h
    have htri : ‖Q'' u‖ ≤ ‖I₂ u / (s u : ℂ)‖ + ‖2 * I₁ u * (s₁ u : ℂ) / (s u : ℂ) ^ 2‖ +
        ‖I₀ u * (s₂ u : ℂ) / (s u : ℂ) ^ 2‖ + ‖2 * I₀ u * (s₁ u : ℂ) ^ 2 / (s u : ℂ) ^ 3‖ := by
      dsimp only [Q'']
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    have hsum : M_I2 / sMin + M_H2 * s₁Max / sMin ^ 2 + M_H1 * s₂Max / sMin ^ 2 +
        2 * M_H1 * s₁Max ^ 2 / sMin ^ 3 = M_Q'' := by dsimp only [M_Q'']; ring
    linarith [htri, t1, t2, t3, t4, hsum]

end Asymptotics

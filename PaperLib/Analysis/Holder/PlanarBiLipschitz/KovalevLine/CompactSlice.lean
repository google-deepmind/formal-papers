/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Classical compact-slice identities

Differentiation under the integral, weighted integration by parts and Cauchy–Schwarz on a
finite interval.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory Filter
open scoped Interval Topology

namespace PaperLib.EuclideanSpace.KovalevLine

lemma hasDerivAt_compact_intervalIntegral
    {a b x : ℝ} {u : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hu : IsOpen u) (hx : x ∈ u)
    (hf : ContinuousOn (Function.uncurry f) (u ×ˢ uIcc a b))
    (hg : ContinuousOn (Function.uncurry g) (u ×ˢ uIcc a b))
    (hd : ∀ s ∈ u, ∀ t ∈ uIcc a b, HasDerivAt (fun q ↦ f q t) (g s t) s) :
    HasDerivAt (fun q ↦ ∫ t in a..b, f q t) (∫ t in a..b, g x t) x := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have hpoint (p : ℝ × ℝ) (hp : p ∈ u ×ˢ uIcc a b) :
      fderiv ℝ (fun q ↦ f q p.2) p.1 = L (g p.1 p.2) := by
    simpa only [L, ContinuousLinearMap.toSpanSingletonLIE_apply] using
      (hd p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hderivC : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q ↦ f q p.2) p.1) (u ×ˢ uIcc a b) := by
    have hh : ContinuousOn (fun p : ℝ × ℝ ↦ L (g p.1 p.2)) (u ×ˢ uIcc a b) :=
      L.continuous.comp_continuousOn hg
    exact hh.congr fun p hp ↦ hpoint p hp
  have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) (a := a) (b := b) (hu.mem_nhds hx) hf
    (fun t ht s hs ↦ (hd s hs t ht).differentiableAt.differentiableWithinAt) hderivC
  have heq :
      (∫ t in a..b, fderiv ℝ (fun q ↦ f q t) x) = L (∫ t in a..b, g x t) := by
    rw [intervalIntegral.integral_congr (show EqOn
      (fun t ↦ fderiv ℝ (fun q ↦ f q t) x) (fun t ↦ L (g x t)) (uIcc a b) from
      fun t ht ↦ hpoint (x, t) ⟨hx, ht⟩)]
    simp only [intervalIntegral.integral_of_le hab]
    exact L.toContinuousLinearEquiv.integral_comp_comm (fun t ↦ g x t)
  rw [heq] at hF
  simpa only [L, ContinuousLinearMap.toSpanSingletonLIE_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one] using hF.hasDerivAt

lemma integral_sq_le_mul_integral_sq {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, f t ^ 2) * ∫ t in a..b, g t ^ 2 := by
  let A := ∫ t in a..b, f t ^ 2
  let B := ∫ t in a..b, g t ^ 2
  let C := ∫ t in a..b, f t * g t
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun t ↦ sq_nonneg _)
  have hq (r : ℝ) : 0 ≤ A - 2 * r * C + r ^ 2 * B := by
    have hn := intervalIntegral.integral_nonneg_of_forall
      (μ := volume) (f := fun t ↦ (f t - r * g t) ^ 2)
      hab (fun t ↦ sq_nonneg _)
    have hp : (fun t ↦ (f t - r * g t) ^ 2) =
        fun t ↦ (f t ^ 2 - (2 * r) * (f t * g t)) + r ^ 2 * g t ^ 2 := by
      funext t
      ring
    rw [hp, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    · exact hn
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  change C ^ 2 ≤ A * B
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hC : C = 0 := by
      by_contra hn
      have h := hq ((A + 1) / (2 * C))
      have heq : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
        field_simp [hn]
      rw [← hB0, mul_zero, add_zero, heq] at h
      linarith
    simp [← hB0, hC]
  · have h := hq (C / B)
    have heq : B * (A - 2 * (C / B) * C + (C / B) ^ 2 * B) = A * B - C ^ 2 := by
      field_simp [hBpos.ne']
      ring
    have h' := mul_nonneg hBpos.le h
    rw [heq] at h'
    exact sub_nonneg.mp h'

/-- The weighted vertical integration-by-parts identity with literal endpoints
whose cutoff values vanish. It keeps the exact error term ∫χ'²h². -/
private lemma weighted_vertical_identity
    {a b : ℝ} {h h₁ h₂ χ χ₁ : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h₁ t) t)
    (hh₁ : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hχ : ∀ t, HasDerivAt χ (χ₁ t) t)
    (hχ₁C : Continuous χ₁) (hh₂C : Continuous h₂)
    (hχa : χ a = 0) (hχb : χ b = 0) :
    -(∫ t in a..b, χ t ^ 2 * h t * h₂ t) =
      (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        ∫ t in a..b, (χ₁ t * h t) ^ 2 := by
  have hhC : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hh₁C : Continuous h₁ := continuous_iff_continuousAt.mpr fun t ↦ (hh₁ t).continuousAt
  have hχC : Continuous χ := continuous_iff_continuousAt.mpr fun t ↦ (hχ t).continuousAt
  let u : ℝ → ℝ := fun t ↦ χ t ^ 2 * h t
  let u' : ℝ → ℝ := fun t ↦ 2 * χ t * χ₁ t * h t + χ t ^ 2 * h₁ t
  have hu' (t : ℝ) : HasDerivAt u (u' t) t := by
    convert ((hχ t).pow 2).mul (hh t) using 1
    simp [u']
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ ↦ hu' t) (fun t _ ↦ hh₁ t)
    ((show Continuous u' by unfold u'; fun_prop).intervalIntegrable a b)
    (hh₂C.intervalIntegrable a b)
  have hend : u b * h₁ b - u a * h₁ a = 0 := by simp [u, hχa, hχb]
  rw [hend] at hparts
  have hparts' :
      (∫ t in a..b, u' t * h₁ t) + ∫ t in a..b, u t * h₂ t = 0 := by
    rw [← intervalIntegral.integral_add]
    · exact hparts
    all_goals
      apply Continuous.intervalIntegrable
      dsimp only [u, u']
      fun_prop
  have hexpand : (∫ t in a..b, u' t * h₁ t) =
      (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        ∫ t in a..b, (χ₁ t * h t) ^ 2 := by
    rw [← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp [u']
      ring
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hexpand] at hparts'
  change (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
      (∫ t in a..b, (χ₁ t * h t) ^ 2) +
        (∫ t in a..b, χ t ^ 2 * h t * h₂ t) = 0 at hparts'
  linarith

/-- With h_xx + h_yy ≥ 0 and h ≥ 0, the exact vertical estimate yields the
classical lower bound for the second derivative of the weighted slice norm. -/
lemma weighted_laplacian_slice
    {a b : ℝ} {h h₁ h₂ hxx χ χ₁ : ℝ → ℝ}
    (hab : a ≤ b) (hh : ∀ t, HasDerivAt h (h₁ t) t)
    (hh₁ : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hχ : ∀ t, HasDerivAt χ (χ₁ t) t)
    (hχ₁C : Continuous χ₁) (hh₂C : Continuous h₂) (hxxC : Continuous hxx)
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hlap : ∀ t ∈ Icc a b, 0 ≤ hxx t + h₂ t) :
    (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        (∫ t in a..b, (χ₁ t * h t) ^ 2) ≤
      ∫ t in a..b, χ t ^ 2 * h t * hxx t := by
  have hhC : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hχC : Continuous χ := continuous_iff_continuousAt.mpr fun t ↦ (hχ t).continuousAt
  have hmono :
      (∫ t in a..b, -(χ t ^ 2 * h t * h₂ t)) ≤
        ∫ t in a..b, χ t ^ 2 * h t * hxx t := by
    apply intervalIntegral.integral_mono_on hab
      ((show Continuous (fun t ↦ -(χ t ^ 2 * h t * h₂ t)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t ↦ χ t ^ 2 * h t * hxx t) by fun_prop).intervalIntegrable _ _)
    intro t ht
    have h := mul_nonneg (mul_nonneg (sq_nonneg (χ t)) (hnonneg t ht)) (hlap t ht)
    nlinarith only [h]
  rw [intervalIntegral.integral_neg,
    weighted_vertical_identity hh hh₁ hχ hχ₁C hh₂C hχa hχb] at hmono
  exact hmono

end PaperLib.EuclideanSpace.KovalevLine

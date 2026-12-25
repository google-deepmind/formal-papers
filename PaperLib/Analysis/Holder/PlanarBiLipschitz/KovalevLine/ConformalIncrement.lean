/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.JordanInterval
public import PaperLib.Analysis.PlanarBiLipschitz.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conformal estimates for the averaging increments

The quarter theorem, outer-ray bound and harmonic-measure estimate give the scalar
increments needed in the quantitative Beurling–Ahlfors extension.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma short_arc_mass_gt : (17 / 100 : ℝ) <
    (Real.pi / 4 - Real.arctan (1 / 4)) / Real.pi := by
  apply (lt_div_iff₀ Real.pi_pos).2
  have ha := Real.arctan_lt_self (show (0 : ℝ) < 1 / 4 by norm_num)
  linarith [Real.pi_gt_d2]

private lemma increment_lower_of_interval_bound {m y D L d : ℝ}
    (hy : 0 < y) (hD : 0 < D) (hL : 0 < L) (hd : 0 < d)
    (hm : y * D / 2 ≤ m)
    (h : (17 / 100 : ℝ) ≤ 2 * Real.sqrt (L * d / m)) :
    y * D * (17 / 100) ^ 2 / (8 * L) ≤ d := by
  have hm' : 0 < m := (by positivity : 0 < y * D / 2).trans_le hm
  have hs : (17 / 100 : ℝ) ^ 2 ≤ 4 * (L * d / m) := by
    have hsqrt := Real.sq_sqrt (show 0 ≤ L * d / m by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2 * Real.sqrt (L * d / m) + (17 / 100 : ℝ) by positivity)]
  have hh := (le_div_iff₀ hm').mp (show (17 / 100 : ℝ) ^ 2 ≤ 4 * L * d / m by
    convert hs using 1; ring)
  have h' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (17 / 100 : ℝ) ^ 2 by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 8 * L)).2
  linarith

/-- Poisson mass of the right-hand short interval at height y. -/
private lemma short_arc_poisson_mass_right {x y : ℝ} (hy : 0 < y) :
    upperHalfPlanePoissonIntegral (volume.restrict (Icc (x + y / 4) (x + y)))
      ((x : ℂ) + (y : ℂ) * I) = (Real.pi / 4 - Real.arctan (1 / 4)) / Real.pi := by
  rw [upperHalfPlanePoissonIntegral_volume_restrict_Icc (by linarith)]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  rw [show (x + y - x) / y = 1 by field_simp [hy.ne']; ring,
    show (x + y / 4 - x) / y = 1 / 4 by field_simp [hy.ne']; ring, Real.arctan_one]

/-- Poisson mass of the reflected left-hand short interval. -/
private lemma short_arc_poisson_mass_left {x y : ℝ} (hy : 0 < y) :
    upperHalfPlanePoissonIntegral (volume.restrict (Icc (x - y) (x - y / 4)))
      ((x : ℂ) + (y : ℂ) * I) = (Real.pi / 4 - Real.arctan (1 / 4)) / Real.pi := by
  rw [upperHalfPlanePoissonIntegral_volume_restrict_Icc (by linarith)]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  rw [show (x - y / 4 - x) / y = -(1 / 4) by field_simp [hy.ne']; ring,
    show (x - y - x) / y = -1 by field_simp [hy.ne']; ring,
    Real.arctan_neg, Real.arctan_neg, Real.arctan_one]
  ring

/-- The three actual scalar bounds controlling the Beurling–Ahlfors
averaging derivative: the full increment and the two outer short increments.
They depend only on the original L-bi-Lipschitz line, not on ψ's derivatives. -/
theorem conformal_increment_bounds_of_ray_quarter
    {Ω : Set ℂ} {f g : ℂ → ℂ} {ξ : ℝ → ℂ} {ψ : ℝ → ℝ} {x y L : ℝ}
    (hy : 0 < y) (hξ : Metric.SymmBiLipschitzWith L ξ) (hψ : StrictMono ψ)
    (hparam : ∀ t : ℝ, f (t : ℂ) = ξ (ψ t))
    (hΩ : IsOpen Ω) (hfC : ContinuousOn f Complex.closedUpperHalfPlane)
    (hgC : ContinuousOn g (closure Ω)) (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hfr : BijOn f realAxis (frontier Ω))
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgR : MapsTo g (frontier Ω) realAxis)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hgr : RightInvOn g f (closure Ω))
    (hRay : let z : ℂ := (x : ℂ) + (y : ℂ) * I
      let D := ‖deriv f z‖
      0 < D ∧ (∀ a ∈ frontier Ω, y * D / 2 ≤ ‖a - f z‖) ∧
      (∃ s < x - y, ‖f (s : ℂ) - f z‖ ≤ 200 * y * D) ∧
      (∃ t > x + y, ‖f (t : ℂ) - f z‖ ≤ 200 * y * D)) :
    let D := ‖deriv f ((x : ℂ) + (y : ℂ) * I)‖
    0 < D ∧ ψ (x + y) - ψ (x - y) ≤ 400 * L * y * D ∧
      y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x + y) - ψ (x + y / 4) ∧
      y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ (x - y / 4) - ψ (x - y) := by
  dsimp only
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let D := ‖deriv f z‖
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < z.im; simpa [z] using hy
  have hL := hξ.pos
  obtain ⟨hD, hQuarter, ⟨s, hs, hsN⟩, t, ht, htN⟩ :=
    hRay
  have hLong : ψ (x + y) - ψ (x - y) ≤ 400 * L * y * D := by
    have h1 : ψ (x + y) ≤ ψ t := hψ.monotone ht.le
    have h2 : ψ s ≤ ψ (x - y) := hψ.monotone hs.le
    have h := hξ.dist_le_mul_dist_image (ψ t) (ψ s)
    rw [← hparam t, ← hparam s, Real.dist_eq, abs_of_pos (sub_pos.mpr
      (hψ (by linarith : s < t))), dist_eq_norm] at h
    have htri : ‖f (t : ℂ) - f (s : ℂ)‖ ≤ 400 * y * D := by
      have hh : f (t : ℂ) - f (s : ℂ) = (f (t : ℂ) - f z) - (f (s : ℂ) - f z) := by ring
      rw [hh]
      exact (norm_sub_le _ _).trans (by linarith)
    have hh := h.trans (mul_le_mul_of_nonneg_left htri hL.le)
    nlinarith
  have hArc (l r : ℝ) (hlr : l < r) :
      ∀ u ∈ Icc l r, ‖f (u : ℂ) - f (l : ℂ)‖ ≤ L * (ψ r - ψ l) := by
    intro u hu
    rw [hparam u, hparam l, ← dist_eq_norm]
    have hh := hξ.dist_le_mul (ψ u) (ψ l)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hψ.monotone hu.1))] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hψ.monotone hu.2) _) hL.le)
  have hShort (l r : ℝ) (hlr : l < r)
      (hmass : (17 / 100 : ℝ) ≤ upperHalfPlanePoissonIntegral (volume.restrict (Icc l r)) z) :
      y * D * (17 / 100) ^ 2 / (8 * L) ≤ ψ r - ψ l := by
    have hd : 0 < ψ r - ψ l := sub_pos.mpr (hψ hlr)
    have ha := hfr.mapsTo (show (l : ℂ) ∈ realAxis by simp)
    have hR : 0 < L * (ψ r - ψ l) := mul_pos hL hd
    have hweak := beurling_interval_bound (z := z) (a := f (l : ℂ))
      hΩ hz ha hlr.le hR hfC hgC hgD hfB hgU hgR hgl hgr (hArc l r hlr)
    have hq := hQuarter _ ha
    rw [norm_sub_rev] at hq
    exact increment_lower_of_interval_bound hy hD hL hd hq (hmass.trans hweak)
  have hMassR : upperHalfPlanePoissonIntegral
      (volume.restrict (Icc (x + y / 4) (x + y))) z =
      (Real.pi / 4 - Real.arctan (1 / 4)) / Real.pi :=
    short_arc_poisson_mass_right (x := x) hy
  have hMassL : upperHalfPlanePoissonIntegral
      (volume.restrict (Icc (x - y) (x - y / 4))) z =
      (Real.pi / 4 - Real.arctan (1 / 4)) / Real.pi :=
    short_arc_poisson_mass_left (x := x) hy
  exact ⟨hD, hLong, hShort _ _ (by linarith) (by rw [hMassR]; exact short_arc_mass_gt.le),
    hShort _ _ (by linarith) (by rw [hMassL]; exact short_arc_mass_gt.le)⟩

end PaperLib.EuclideanSpace.KovalevLine

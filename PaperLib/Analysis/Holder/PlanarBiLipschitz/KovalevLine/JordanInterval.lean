/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.WeakBeurling
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.HalfPlaneGeometry
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# Harmonic measure of a boundary interval

A logarithmic lift and the weak Beurling estimate bound the harmonic measure of the image
interval.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Complex MeasureTheory Metric
open scoped ContDiff
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma upperHalfPlane_convex :
    Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have h1 : 0 ≤ a * x.im := mul_nonneg ha hx.le
  have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.le
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    simpa [hb'] using (show 0 < y.im from hy)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) h2

private lemma upperHalfPlane_simplyConnected :
    IsSimplyConnected UpperHalfPlane.upperHalfPlaneSet := by
  have : ContractibleSpace UpperHalfPlane.upperHalfPlaneSet :=
    upperHalfPlane_convex.contractibleSpace ⟨I, by simp⟩
  exact inferInstanceAs (SimplyConnectedSpace UpperHalfPlane.upperHalfPlaneSet)

private lemma interval_poisson_bounds {s t : ℝ} (z : ℂ)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ upperHalfPlanePoissonIntegral (volume.restrict (Icc s t)) z ∧
      upperHalfPlanePoissonIntegral (volume.restrict (Icc s t)) z ≤ 1 := by
  have hz' : 0 < z.im := hz
  have hK := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  refine ⟨upperHalfPlanePoissonIntegral_nonneg _ hz'.le, ?_⟩
  rw [← upperHalfPlanePoissonIntegral_volume hz', upperHalfPlanePoissonIntegral_def,
    upperHalfPlanePoissonIntegral_def]
  exact setIntegral_le_integral hK (Eventually.of_forall
    (upperHalfPlanePoissonKernel_nonneg hz'.le))

private lemma interval_poisson_tendsto_zero {s t x : ℝ}
    (hst : s ≤ t) (hx : x ∉ Icc s t) :
    Tendsto (upperHalfPlanePoissonIntegral (volume.restrict (Icc s t)))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (𝓝 0) := by
  have hx' : x < s ∨ t < x := by
    by_contra! h
    exact hx ⟨h.1, h.2⟩
  have hxa : x ≠ s := by intro h; subst x; exact hx ⟨le_rfl, hst⟩
  have hxb : x ≠ t := by intro h; subst x; exact hx ⟨hst, le_rfl⟩
  have hlim := tendsto_upperHalfPlanePoissonIntegral_volume_restrict_Icc hst hxa hxb
  rcases hx' with hx'|hx'
  · rw [Real.sign_of_pos (sub_pos.mpr (hx'.trans_le hst)),
      Real.sign_of_pos (sub_pos.mpr hx'), sub_self, zero_div] at hlim
    exact hlim
  · rw [Real.sign_of_neg (sub_neg.mpr hx'),
      Real.sign_of_neg (sub_neg.mpr (hst.trans_lt hx')), sub_self, zero_div] at hlim
    exact hlim

private noncomputable def normalizeAffine (a c : ℂ) (hc : c ≠ 0) : ℂ ≃ₜ ℂ where
  toFun w := (w - a) / c
  invFun w := a + c * w
  left_inv w := by
    field_simp [hc]
    ring
  right_inv w := by
    field_simp [hc]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma normalized_interval_inverse {Ω : Set ℂ} {f g : ℂ → ℂ}
    {z a c : ℂ} (hc : c ≠ 0) (hΩ : IsOpen Ω)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hgC : ContinuousOn g (closure Ω)) (hgD : DifferentiableOn ℂ g Ω)
    (hfB : MapsTo f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (e_one : normalizeAffine a c hc (f z) = 1) :
    let e := normalizeAffine a c hc
    let Ω' := e '' Ω
    let G := g ∘ e.symm
    IsOpen Ω' ∧ (1 : ℂ) ∈ Ω' ∧
      MapsTo e.symm Ω' Ω ∧ MapsTo e.symm (frontier Ω') (frontier Ω) ∧
      MapsTo G Ω' UpperHalfPlane.upperHalfPlaneSet ∧
      ContinuousOn G (closure Ω') ∧ DifferentiableOn ℂ G Ω' ∧ G 1 = z := by
  dsimp only
  let e := normalizeAffine a c hc
  let Ω' := e '' Ω
  let G := g ∘ e.symm
  have es_one : e.symm 1 = f z := e.symm_apply_eq.mpr e_one.symm
  have hΩ' : IsOpen Ω' := e.isOpenMap _ hΩ
  have h1 : (1 : ℂ) ∈ Ω' := ⟨f z, hfB hz, e_one⟩
  have hesU : MapsTo e.symm Ω' Ω := by
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  have hesC : MapsTo e.symm (closure Ω') (closure Ω) := by
    rw [← e.image_closure]
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  have hesR : MapsTo e.symm (frontier Ω') (frontier Ω) := by
    rw [← e.image_frontier]
    rintro _ ⟨w, hw, rfl⟩
    simpa using hw
  have hG : MapsTo G Ω' UpperHalfPlane.upperHalfPlaneSet :=
    hgU.comp hesU
  have hGc : ContinuousOn G (closure Ω') :=
    hgC.comp e.symm.continuous.continuousOn hesC
  have hGd : DifferentiableOn ℂ G Ω' := by
    have h : Differentiable ℂ e.symm := by
      change Differentiable ℂ (fun w : ℂ ↦ a + c * w)
      fun_prop
    exact hgD.comp h.differentiableOn hesU
  have hG1 : G 1 = z := by
    change g (e.symm 1) = z
    rw [es_one, hgl (Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane hz)]
  exact ⟨hΩ', h1, hesU, hesR, hG, hGc, hGd, hG1⟩

private lemma normalized_interval_log_section {Ω : Set ℂ} {f g : ℂ → ℂ}
    {z a c : ℂ} (hc : c ≠ 0)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (ha : a ∉ Ω) (hfC : ContinuousOn f Complex.closedUpperHalfPlane)
    (hfB : MapsTo f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hgr : RightInvOn g f (closure Ω))
    (e_one : normalizeAffine a c hc (f z) = 1)
    (hG1 : (g ∘ (normalizeAffine a c hc).symm) 1 = z)
    (hG : MapsTo (g ∘ (normalizeAffine a c hc).symm)
      (normalizeAffine a c hc '' Ω) UpperHalfPlane.upperHalfPlaneSet)
    (hGc : ContinuousOn (g ∘ (normalizeAffine a c hc).symm)
      (closure (normalizeAffine a c hc '' Ω)))
    (hesU : MapsTo (normalizeAffine a c hc).symm (normalizeAffine a c hc '' Ω) Ω) :
    ∃ log' : ℂ → ℂ, ContinuousOn log' (normalizeAffine a c hc '' Ω) ∧
      (∀ w ∈ normalizeAffine a c hc '' Ω, Complex.exp (log' w) = w) ∧ log' 1 = 0 := by
  let e := normalizeAffine a c hc
  let Ω' := e '' Ω
  let G := g ∘ e.symm
  have hnormC : ContinuousOn (e ∘ f) UpperHalfPlane.upperHalfPlaneSet :=
    e.continuous.comp_continuousOn (hfC.mono Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane)
  have hnormNe : (0 : ℂ) ∉ (e ∘ f) '' UpperHalfPlane.upperHalfPlaneSet := by
    rintro ⟨w, hw, hew⟩
    have hew' : (f w - a) / c = 0 := hew
    have hfa : f w = a := sub_eq_zero.mp ((div_eq_zero_iff.mp hew').resolve_right hc)
    exact ha (hfa ▸ hfB hw)
  obtain ⟨l, hlC, hle⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    upperHalfPlane_simplyConnected UpperHalfPlane.isOpen_upperHalfPlaneSet hnormC hnormNe
  let log' : ℂ → ℂ := fun w ↦ l (G w) - l z
  have hlogC : ContinuousOn log' Ω' :=
    (hlC.comp (hGc.mono subset_closure) hG).sub continuousOn_const
  have hlog1 : log' 1 = 0 := by
    change l (G 1) - l z = 0
    rw [show G 1 = z from hG1, sub_self]
  have hle1 : Complex.exp (l z) = 1 := (hle hz).trans e_one
  have hlogE (w : ℂ) (hw : w ∈ Ω') : Complex.exp (log' w) = w := by
    have hGmap := hG hw
    have hEq : Complex.exp (l (G w)) = w := by
      rw [show Complex.exp (l (G w)) = e (f (g (e.symm w))) from hle hGmap,
        hgr (subset_closure (hesU hw)), e.apply_symm_apply]
    change Complex.exp (l (G w) - l z) = w
    rw [Complex.exp_sub, hEq, hle1, div_one]
  exact ⟨log', hlogC, hlogE, hlog1⟩

private lemma normalized_interval_frontier {Ω : Set ℂ} {f g : ℂ → ℂ}
    {a c : ℂ} (hc : c ≠ 0) {s t R d : ℝ}
    (hst : s ≤ t) (hrad : Real.exp (-d) = R / ‖c‖)
    (hgR : MapsTo g (frontier Ω) realAxis) (hgr : RightInvOn g f (closure Ω))
    (hArc : ∀ x ∈ Icc s t, ‖f (x : ℂ) - a‖ ≤ R)
    (hesR : MapsTo (normalizeAffine a c hc).symm
      (frontier (normalizeAffine a c hc '' Ω)) (frontier Ω))
    (hGc : ContinuousOn (g ∘ (normalizeAffine a c hc).symm)
      (closure (normalizeAffine a c hc '' Ω)))
    (hG : MapsTo (g ∘ (normalizeAffine a c hc).symm)
      (normalizeAffine a c hc '' Ω) UpperHalfPlane.upperHalfPlaneSet)
    (w : ℂ) (hw : w ∈ frontier (normalizeAffine a c hc '' Ω))
    (hwR : Real.exp (-d) < ‖w‖) :
    Tendsto (fun v ↦
      (upperHalfPlaneSchwarzIntegral (volume.restrict (Icc s t))
        (g ((normalizeAffine a c hc).symm v))).re)
      (𝓝[normalizeAffine a c hc '' Ω] w) (𝓝 0) := by
  let e := normalizeAffine a c hc
  let Ω' := e '' Ω
  let G := g ∘ e.symm
  let F : ℂ → ℂ := upperHalfPlaneSchwarzIntegral (volume.restrict (Icc s t)) ∘ G
  have hcNorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let x : ℝ := (G w).re
  have hreal : (G w).im = 0 := hgR (hesR hw)
  have hx : (x : ℂ) = G w := by
    apply Complex.ext
    · exact Complex.ofReal_re x
    · rw [Complex.ofReal_im, hreal]
  have hxout : x ∉ Icc s t := by
    intro hxIn
    have hfG : f (G w) = e.symm w := hgr (frontier_subset_closure (hesR hw))
    have h := hArc x hxIn
    rw [hx, hfG] at h
    have hnorm : ‖w‖ = ‖e.symm w - a‖ / ‖c‖ := by
      have hh := e.apply_symm_apply w
      change (e.symm w - a) / c = w at hh
      calc
        ‖w‖ = ‖(e.symm w - a) / c‖ := congrArg norm hh.symm
        _ = ‖e.symm w - a‖ / ‖c‖ := norm_div _ _
    rw [hrad, hnorm] at hwR
    exact (not_lt_of_ge (div_le_div_of_nonneg_right h hcNorm.le)) hwR
  have hGlim : Tendsto G (𝓝[Ω'] w) (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) := by
    rw [hx]
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hGc w (frontier_subset_closure hw)).mono_left
        (nhdsWithin_mono _ subset_closure)
    · exact eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun v hv ↦ hG hv)
  have h := (interval_poisson_tendsto_zero hst hxout).comp hGlim
  change Tendsto (fun v ↦ (F v).re) (𝓝[Ω'] w) (𝓝 0)
  simpa only [Function.comp_def, F, re_upperHalfPlaneSchwarzIntegral] using h

/-- Harmonic measure of a finite boundary interval of a conformal image.
The radius may be any bound on the arc about the chosen boundary point. -/
theorem beurling_interval_bound
    {Ω : Set ℂ} {f g : ℂ → ℂ} {z a : ℂ} {s t R : ℝ}
    (hΩ : IsOpen Ω) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (ha : a ∈ frontier Ω) (hst : s ≤ t) (hR : 0 < R)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane)
    (hgC : ContinuousOn g (closure Ω))
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgR : MapsTo g (frontier Ω) realAxis)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hgr : RightInvOn g f (closure Ω))
    (hArc : ∀ x ∈ Icc s t, ‖f (x : ℂ) - a‖ ≤ R) :
    upperHalfPlanePoissonIntegral (volume.restrict (Icc s t)) z ≤
      2 * Real.sqrt (R / ‖f z - a‖) := by
  have ha' : a ∉ Ω := fun h ↦ ha.2 (hΩ.interior_eq.symm ▸ h)
  have hden : f z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha' (h ▸ hfB.mapsTo hz)
  let c := f z - a
  let e := normalizeAffine a c hden
  let Ω' := e '' Ω
  have e_one : e (f z) = 1 := by change (f z - a) / c = 1; exact div_self hden
  let G := g ∘ e.symm
  let F : ℂ → ℂ := upperHalfPlaneSchwarzIntegral (volume.restrict (Icc s t)) ∘ G
  obtain ⟨hΩ', h1, hesU, hesR, hG, hGc, hGd, hG1⟩ :=
    normalized_interval_inverse hden hΩ hz hgC hgD hfB.mapsTo hgU hgl e_one
  obtain ⟨log', hlogC, hlogE, hlog1⟩ :=
    normalized_interval_log_section hden hz ha' hfC hfB.mapsTo hgr e_one hG1 hG hGc hesU
  have hF : ∀ w ∈ Ω', ContDiffAt ℂ 2 F w := by
    have hFD := (differentiableOn_upperHalfPlaneSchwarzIntegral
      (volume.restrict (Icc s t))).comp hGd hG
    intro w hw
    exact (hFD.analyticAt (hΩ'.mem_nhds hw)).contDiffAt
  have hFB (w : ℂ) (hw : w ∈ Ω') : 0 ≤ (F w).re ∧ (F w).re ≤ 1 := by
    change 0 ≤ (upperHalfPlaneSchwarzIntegral _ (G w)).re ∧
      (upperHalfPlaneSchwarzIntegral _ (G w)).re ≤ 1
    rw [re_upperHalfPlaneSchwarzIntegral]
    exact interval_poisson_bounds _ (hG hw)
  let d : ℝ := Real.log (‖c‖ / R)
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr hden
  have hrad : Real.exp (-d) = R / ‖c‖ := by
    rw [show -d = -Real.log (‖c‖ / R) from rfl, Real.exp_neg,
      Real.exp_log (div_pos hc hR), inv_div]
  have hfront := normalized_interval_frontier hden hst hrad hgR hgr hArc hesR hGc hG
  have hweak := normalized_weak_beurling hΩ' h1 hlogC hlogE hlog1 hF hFB hfront
  have hre : (F 1).re = upperHalfPlanePoissonIntegral (volume.restrict (Icc s t)) z := by
    change (upperHalfPlaneSchwarzIntegral _ (G 1)).re = _
    rw [show G 1 = z from hG1, re_upperHalfPlaneSchwarzIntegral]
  have hsqrt : Real.exp (-d / 2) = Real.sqrt (R / ‖c‖) := by
    have hp : 0 ≤ Real.exp (-d / 2) := (Real.exp_pos _).le
    have hsq : (Real.exp (-d / 2)) ^ 2 = R / ‖c‖ := by
      rw [pow_two, ← Real.exp_add, show -d / 2 + -d / 2 = -d by ring, hrad]
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
  rw [hre, hsqrt] at hweak
  exact hweak

end PaperLib.EuclideanSpace.KovalevLine

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Interval

/-!
# Jordan Topology and Local Boundary Charts for Regular Analytic Curves

This module establishes the topological structure of compact regular analytic curves in `ℂ` and
the Jordan-domain and local analytic-chart characterization of bounded simply connected domains
with regular analytic boundary.

## Main declarations

* `Complex.IsRegularAnalyticCurve.isJordanCurve_connectedComponentIn`,
  `Complex.IsRegularAnalyticCurve.isJordanCurve_of_isConnected`: every connected component of a
  compact regular analytic curve in `ℂ` is a Jordan curve (`TauCeti.IsJordanCurve`).
* `Complex.isJordanDomain_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier`: a bounded
  simply connected domain in `ℂ` whose frontier is a regular analytic curve is a Jordan domain.
* `Complex.exists_analyticChart_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier`: local
  biholomorphic boundary chart straightening `frontier U` to `ℝ` and `U` to the upper half-plane.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate

section JordanTopology

/-- Local unit-speed `C¹` chart of a curve `Γ ⊆ ℂ` on `(-δ, δ)` centered at `(p, v)`. -/
private structure LocalChartData (Γ : Set ℂ) where
  δ : ℝ
  δ_pos : 0 < δ
  p : ℂ
  v : ℂ
  α : ℝ → ℂ
  W : Set ℂ
  θ : ℂ → ℝ
  α_zero : α 0 = p
  deriv_zero : deriv α 0 = v
  hasDerivAt_α : ∀ t ∈ Ioo (-δ) δ, HasDerivAt α (deriv α t) t
  cont_deriv_α : ContinuousOn (deriv α) (Ioo (-δ) δ)
  norm_deriv_α : ∀ t ∈ Ioo (-δ) δ, ‖deriv α t‖ = 1
  injOn_α : InjOn α (Ioo (-δ) δ)
  isOpen_W : IsOpen W
  mem_W : p ∈ W
  inter_eq : W ∩ Γ = α '' Ioo (-δ) δ
  diff_θ : ∀ z ∈ W, DifferentiableAt ℝ θ z
  θ_α : ∀ t ∈ Ioo (-δ) δ, θ (α t) = t
  α_θ : ∀ z ∈ W ∩ Γ, α (θ z) = z

private lemma LocalChartData.continuousOn_α {Γ : Set ℂ} (c : LocalChartData Γ) :
    ContinuousOn c.α (Ioo (-c.δ) c.δ) :=
  fun t ht ↦ (c.hasDerivAt_α t ht).continuousAt.continuousWithinAt

private lemma LocalChartData.mapsTo_Γ {Γ : Set ℂ} (c : LocalChartData Γ) :
    MapsTo c.α (Ioo (-c.δ) c.δ) Γ := fun _ ht ↦ (c.inter_eq.symm.subset ⟨_, ht, rfl⟩).2

private lemma LocalChartData.θ_mem_Ioo {Γ : Set ℂ} (c : LocalChartData Γ) {z : ℂ}
    (hz : z ∈ c.W ∩ Γ) : c.θ z ∈ Ioo (-c.δ) c.δ := by
  rw [c.inter_eq] at hz; obtain ⟨t, ht, rfl⟩ := hz; rwa [c.θ_α t ht]

private noncomputable def LocalChartData.shiftFlip {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) : LocalChartData Γ := by
  let α' : ℝ → ℂ := fun u ↦ c.α (u₀ + ε * u)
  let W' : Set ℂ := c.W ∩ c.θ ⁻¹' Ioo (u₀ - δ₁) (u₀ + δ₁)
  let θ' : ℂ → ℝ := fun z ↦ ε * (c.θ z - u₀)
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hα'_deriv : ∀ u ∈ Ioo (-δ₁) δ₁, HasDerivAt α' (ε • deriv c.α (u₀ + ε * u)) u :=
    fun u hu ↦ (c.hasDerivAt_α _ (hsub u hu)).scomp u
      (by simpa using ((hasDerivAt_id u).const_mul ε).const_add u₀)
  have hderiv_eq : ∀ u ∈ Ioo (-δ₁) δ₁, deriv α' u = ε • deriv c.α (u₀ + ε * u) :=
    fun u hu ↦ (hα'_deriv u hu).deriv
  have hu₀_mem : u₀ ∈ Ioo (-c.δ) c.δ := by simpa using hsub 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
  have hW'_inter : W' ∩ Γ = α' '' Ioo (-δ₁) δ₁ := by
    ext z; constructor
    · rintro ⟨⟨hzW, hzθ⟩, hzΓ⟩
      have hu : ε * (c.θ z - u₀) ∈ Ioo (-δ₁) δ₁ := by
        rw [mem_preimage, mem_Ioo] at hzθ
        rcases hε with rfl | rfl <;> simp only [mem_Ioo, one_mul, neg_one_mul] <;>
          constructor <;> linarith
      refine ⟨ε * (c.θ z - u₀), hu, ?_⟩; dsimp only [α']
      rw [show u₀ + ε * (ε * (c.θ z - u₀)) = u₀ + (ε * ε) * (c.θ z - u₀) by ring,
        hε_sq, one_mul, add_sub_cancel, c.α_θ z ⟨hzW, hzΓ⟩]
    · rintro ⟨u, hu, rfl⟩
      have hm : c.α (u₀ + ε * u) ∈ c.W ∩ Γ := c.inter_eq.symm.subset ⟨_, hsub u hu, rfl⟩
      refine ⟨⟨hm.1, ?_⟩, hm.2⟩; rw [mem_preimage, c.θ_α _ (hsub u hu), mem_Ioo]
      rcases hε with rfl | rfl <;> simp only [mem_Ioo] at hu <;> constructor <;> linarith
  have hco : ContinuousOn (fun u ↦ ε • deriv c.α (u₀ + ε * u)) (Ioo (-δ₁) δ₁) :=
    (c.cont_deriv_α.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hsub).const_smul ε
  exact
    { δ := δ₁, δ_pos := hδ₁, p := c.α u₀, v := ε • deriv c.α u₀, α := α', W := W', θ := θ'
      α_zero := by simp [α']
      deriv_zero := by simpa [α'] using hderiv_eq 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
      hasDerivAt_α := fun u hu ↦ hderiv_eq u hu ▸ hα'_deriv u hu
      cont_deriv_α := hco.congr fun u hu ↦ hderiv_eq u hu
      norm_deriv_α := fun u hu ↦ by
        rw [hderiv_eq u hu, norm_smul, Real.norm_eq_abs, c.norm_deriv_α _ (hsub u hu), mul_one]
        rcases hε with rfl | rfl <;> simp
      injOn_α := fun u₁ hu₁ u₂ hu₂ h ↦ mul_left_cancel₀ (by rcases hε with rfl | rfl <;> norm_num)
        (add_left_cancel (c.injOn_α (hsub u₁ hu₁) (hsub u₂ hu₂) h))
      isOpen_W := ContinuousOn.isOpen_inter_preimage
        (fun z hz ↦ (c.diff_θ z hz).continuousAt.continuousWithinAt) c.isOpen_W isOpen_Ioo
      mem_W := ⟨(c.inter_eq.symm.subset ⟨u₀, hu₀_mem, rfl⟩).1, by
        rw [mem_preimage, c.θ_α _ hu₀_mem, mem_Ioo]
        exact ⟨sub_lt_self _ hδ₁, lt_add_of_pos_right _ hδ₁⟩⟩
      inter_eq := hW'_inter, diff_θ := fun z hz ↦ ((c.diff_θ z hz.1).sub_const u₀).const_mul ε
      θ_α := fun u hu ↦ by
        dsimp only [θ', α']
        rw [c.θ_α _ (hsub u hu), add_sub_cancel_left, ← mul_assoc, hε_sq, one_mul]
      α_θ := fun z hz ↦ by
        dsimp only [α', θ']
        rw [show u₀ + ε * (ε * (c.θ z - u₀)) = u₀ + (ε * ε) * (c.θ z - u₀) by ring,
          hε_sq, one_mul, add_sub_cancel]
        exact c.α_θ z ⟨hz.1.1, hz.2⟩ }

private lemma LocalChartData.shiftFlip_δ {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) :
    (c.shiftFlip hδ₁ hε hsub).δ = δ₁ := rfl

private lemma LocalChartData.shiftFlip_p {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) :
    (c.shiftFlip hδ₁ hε hsub).p = c.α u₀ := rfl

private lemma LocalChartData.shiftFlip_v {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) :
    (c.shiftFlip hδ₁ hε hsub).v = ε • deriv c.α u₀ := rfl

private lemma LocalChartData.shiftFlip_α {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) (u : ℝ) :
    (c.shiftFlip hδ₁ hε hsub).α u = c.α (u₀ + ε * u) := rfl

private lemma LocalChartData.shiftFlip_θ {Γ : Set ℂ} (c : LocalChartData Γ)
    {u₀ ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hε : ε = 1 ∨ ε = -1)
    (hsub : ∀ u ∈ Ioo (-δ₁) δ₁, u₀ + ε * u ∈ Ioo (-c.δ) c.δ) (z : ℂ) :
    (c.shiftFlip hδ₁ hε hsub).θ z = ε * (c.θ z - u₀) := rfl

private lemma exists_base_localChart {Γ : Set ℂ} (hΓ : IsRegularAnalyticCurve Γ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Γ) : ∃ c : LocalChartData Γ, c.p = z₀ := by
  obtain ⟨r, V, φ, hr, hVopen, _, hφ_diff, hφ0, _, hφ_bij, hVΓ⟩ := hΓ z₀ hz₀
  let e := DifferentiableOn.toOpenPartialHomeomorph hφ_diff isOpen_ball hφ_bij.injOn
  have he_src : e.source = ball (0 : ℂ) r := DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
  have he_symm_diff : DifferentiableOn ℂ e.symm V := by
    rw [← (by rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφ_bij.image_eq] : e.target = V)]
    refine TauCeti.OpenPartialHomeomorph.differentiableOn_symm ?_
    rw [he_src, DifferentiableOn.toOpenPartialHomeomorph_coe]; exact hφ_diff
  let r' : ℝ := r / 2; have hr' : 0 < r' := half_pos hr; have hr'_lt : r' < r := half_lt_self hr
  let clamp : ℝ → ℝ := fun t ↦ max (-r') (min t r')
  have hclamp_Icc : ∀ t : ℝ, clamp t ∈ Icc (-r') r' :=
    fun t ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclamp_mem : ∀ t : ℝ, (clamp t : ℂ) ∈ ball (0 : ℂ) r := fun t ↦ by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr (hclamp_Icc t)).trans_lt hr'_lt
  let v_ext : ℝ → ℝ := fun t ↦ ‖deriv φ (clamp t : ℂ)‖
  have hderiv_φ_an := (hφ_diff.analyticOnNhd isOpen_ball).deriv
  have hv_cont : Continuous v_ext := (hderiv_φ_an.continuousOn.comp_continuous
    (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.min continuous_const)))
    hclamp_mem).norm
  have hv_pos : ∀ t : ℝ, 0 < v_ext t := fun t ↦ norm_pos_iff.mpr
    (TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_bij.injOn (hclamp_mem t))
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -r' ≤ r')) hv_cont.continuousOn
  let m : ℝ := v_ext t_min; have hm : 0 < m := hv_pos t_min
  have hv_ge : ∀ t : ℝ, m ≤ v_ext t := fun t ↦ by
    have hmem := hclamp_Icc t
    have hidem : clamp (clamp t) = clamp t := by simp [clamp, min_eq_left hmem.2]
    exact le_trans (ht_min hmem) (by simp only [v_ext, hidem]; rfl)
  let s : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, v_ext u
  have hs0 : s 0 = 0 := by simp [s]
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (v_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      hv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hv_cont.continuousAt
  have hs_strict : StrictMono s :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hs_deriv t).deriv]; exact hv_pos t
  have hs_surj : Function.Surjective s := fun y ↦ by
    let R : ℝ := |y| / m + 1; have hR0 : 0 ≤ R := by positivity
    have hmR : m * R = |y| + m := by dsimp only [R]; field_simp [hm.ne']
    have h1 : s (-R) ≤ y := by
      have hi := intervalIntegral.integral_mono_on (by linarith : -R ≤ 0)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hv_cont.intervalIntegrable (-R) 0) fun u _ ↦ hv_ge u
      have hsub : ∫ u in (-R)..(0 : ℝ), v_ext u = -s (-R) := intervalIntegral.integral_symm _ _
      rw [intervalIntegral.integral_const, smul_eq_mul, hsub] at hi; linarith [neg_abs_le y]
    have h2 : y ≤ s R := by
      have hi := intervalIntegral.integral_mono_on hR0
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hv_cont.intervalIntegrable 0 R) fun u _ ↦ hv_ge u
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi; linarith [le_abs_self y]
    exact (intermediate_value_Icc (by linarith : -R ≤ R)
      (continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).continuousAt).continuousOn
      ⟨h1, h2⟩).imp fun t ht ↦ ht.2
  let es := StrictMono.orderIsoOfSurjective s hs_strict hs_surj
  have hes : ∀ x : ℝ, es x = s x := fun _ ↦ rfl
  let τ : ℝ → ℝ := fun u ↦ es.symm u
  have hτs : ∀ x : ℝ, τ (s x) = x := es.symm_apply_apply
  have hsτ : ∀ u : ℝ, s (τ u) = u := es.apply_symm_apply
  have hτ_deriv : ∀ u : ℝ, HasDerivAt τ (v_ext (τ u))⁻¹ u := fun u ↦
    (hs_deriv (τ u)).of_local_left_inverse es.toHomeomorph.symm.continuous.continuousAt
      (hv_pos _).ne' (Eventually.of_forall hsτ)
  let δ : ℝ := min (-s (-r')) (s r')
  have hδ : 0 < δ := lt_min (neg_pos.mpr (by rw [← hs0]; exact hs_strict (by linarith)))
    (by rw [← hs0]; exact hs_strict hr')
  have hτ_Ioo : ∀ u ∈ Ioo (-δ) δ, τ u ∈ Ioo (-r') r' := fun u hu ↦
    ⟨es.symm_apply_apply (-r') ▸ es.symm.strictMono
        (by rw [hes]; exact lt_of_le_of_lt (by linarith [min_le_left (-s (-r')) (s r')]) hu.1),
      es.symm_apply_apply r' ▸ es.symm.strictMono
        (by rw [hes]; exact lt_of_lt_of_le hu.2 (min_le_right (-s (-r')) (s r')))⟩
  have hτ_ball : ∀ u ∈ Ioo (-δ) δ, (τ u : ℂ) ∈ ball (0 : ℂ) r := fun u hu ↦ by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr (hτ_Ioo u hu)).trans hr'_lt
  let α : ℝ → ℂ := fun u ↦ φ (τ u : ℂ)
  have hα_deriv : ∀ u ∈ Ioo (-δ) δ,
      HasDerivAt α ((‖deriv φ (τ u : ℂ)‖⁻¹ : ℝ) • deriv φ (τ u : ℂ)) u := fun u hu ↦ by
    have hφ_at := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (hτ_ball u hu))).hasDerivAt
    have hv_eq : v_ext (τ u) = ‖deriv φ (τ u : ℂ)‖ := by
      simp only [v_ext, clamp, min_eq_left (hτ_Ioo u hu).2.le, max_eq_right (hτ_Ioo u hu).1.le]
    exact (hφ_at.comp_ofReal).scomp u (hv_eq ▸ hτ_deriv u)
  let S_W : Set ℂ := ball (0 : ℂ) r ∩ {w : ℂ | τ (-δ) < w.re ∧ w.re < τ δ}
  let W : Set ℂ := φ '' S_W
  have hW_inter : W ∩ Γ = α '' Ioo (-δ) δ := by
    ext y; constructor
    · rintro ⟨⟨w, ⟨hwB, hwre1, hwre2⟩, rfl⟩, hyΓ⟩
      obtain ⟨w', ⟨hw'B, hw'im⟩, hw'_eq⟩ := hVΓ.subset ⟨hφ_bij.mapsTo hwB, hyΓ⟩
      rw [← (hφ_bij.injOn hw'B hwB hw'_eq).symm] at hw'im
      have h1 : s (τ (-δ)) < s w.re := hs_strict hwre1
      have h2 : s w.re < s (τ δ) := hs_strict hwre2
      rw [hsτ] at h1 h2; refine ⟨s w.re, ⟨h1, h2⟩, ?_⟩
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by rw [hw'im, Complex.ofReal_im])
      dsimp only [α]; rw [hτs, ← hw_real]
    · rintro ⟨u, hu, rfl⟩; have hτu := hτ_ball u hu
      exact ⟨⟨(τ u : ℂ), ⟨hτu, by simpa using ⟨es.symm.strictMono hu.1, es.symm.strictMono hu.2⟩⟩,
        rfl⟩, (hVΓ.symm.subset ⟨(τ u : ℂ), ⟨hτu, Complex.ofReal_im _⟩, rfl⟩).2⟩
  let θ : ℂ → ℝ := fun z ↦ s (e.symm z).re
  have hτ0 : τ 0 = 0 := (congrArg τ hs0).symm.trans (hτs 0)
  have he_apply := DifferentiableOn.toOpenPartialHomeomorph_apply hφ_diff isOpen_ball hφ_bij.injOn
  exact ⟨
    { δ := δ, δ_pos := hδ, p := z₀, v := (‖deriv φ 0‖⁻¹ : ℝ) • deriv φ 0, α := α, W := W, θ := θ
      α_zero := by simp [α, hτ0, hφ0]
      deriv_zero := by simpa [hτ0] using (hα_deriv 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).deriv
      hasDerivAt_α := fun u hu ↦ (hα_deriv u hu).deriv ▸ hα_deriv u hu
      cont_deriv_α := by
        have h1 : ContinuousOn (fun u : ℝ ↦ deriv φ (τ u : ℂ)) (Ioo (-δ) δ) :=
          hderiv_φ_an.continuousOn.comp
            (Complex.continuous_ofReal.comp es.toHomeomorph.symm.continuous).continuousOn hτ_ball
        have h2 : ContinuousOn (fun u : ℝ ↦ ‖deriv φ (τ u : ℂ)‖⁻¹) (Ioo (-δ) δ) :=
          h1.norm.inv₀ fun u hu ↦ norm_ne_zero_iff.mpr
            (TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_bij.injOn (hτ_ball u hu))
        exact (h2.smul h1).congr fun u hu ↦ (hα_deriv u hu).deriv
      norm_deriv_α := fun u hu ↦ by
        rw [(hα_deriv u hu).deriv, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀]
        exact norm_ne_zero_iff.mpr
          (TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_bij.injOn (hτ_ball u hu))
      injOn_α := fun u₁ hu₁ u₂ hu₂ h ↦ es.symm.injective (Complex.ofReal_injective
        (hφ_bij.injOn (hτ_ball u₁ hu₁) (hτ_ball u₂ hu₂) h))
      isOpen_W := TauCeti.isOpen_image_of_differentiableOn_of_injOn
        (isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)))
        (hφ_diff.mono inter_subset_left) (hφ_bij.injOn.mono inter_subset_left)
      mem_W := ⟨0, ⟨mem_ball_self hr,
        show τ (-δ) < 0 ∧ 0 < τ δ by
          rw [← hτ0]; exact ⟨es.symm.strictMono (neg_lt_zero.mpr hδ), es.symm.strictMono hδ⟩⟩,
        hφ0⟩
      inter_eq := hW_inter
      diff_θ := fun z hz ↦ by
        have hs1 : DifferentiableAt ℝ s (e.symm z).re := (hs_deriv _).differentiableAt
        have hre1 : DifferentiableAt ℝ (fun w : ℂ ↦ (e.symm w).re) z :=
          Complex.reCLM.differentiableAt.comp z ((he_symm_diff.differentiableAt (hVopen.mem_nhds
            (((image_mono inter_subset_left).trans hφ_bij.image_eq.le) hz))).restrictScalars ℝ)
        exact hs1.comp z hre1
      θ_α := fun u hu ↦ by
        dsimp only [θ, α]; rw [← he_apply (τ u : ℂ), e.left_inv (he_src ▸ hτ_ball u hu),
          Complex.ofReal_re, hsτ u]
      α_θ := fun z hz ↦ by
        rw [hW_inter] at hz; obtain ⟨u, hu, rfl⟩ := hz; dsimp only [θ, α]
        conv_lhs => rw [← he_apply (τ u : ℂ), e.left_inv (he_src ▸ hτ_ball u hu),
          Complex.ofReal_re, hsτ u] }, rfl⟩

private lemma localChart_overlap_loc {Γ : Set ℂ} (c₁ c₂ : LocalChartData Γ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-c₁.δ) c₁.δ) (ht₂ : t₂ ∈ Ioo (-c₂.δ) c₂.δ) (hp : c₁.α t₁ = c₂.α t₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ ρ > 0, Ioo (t₁ - ρ) (t₁ + ρ) ⊆ Ioo (-c₁.δ) c₁.δ ∧
      ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ),
        t₂ + ε * (t - t₁) ∈ Ioo (-c₂.δ) c₂.δ ∧
        c₁.α t = c₂.α (t₂ + ε * (t - t₁)) ∧ deriv c₁.α t = ε • deriv c₂.α (t₂ + ε * (t - t₁)) := by
  have hpW₂ : c₁.α t₁ ∈ c₂.W := by rw [hp]; exact (c₂.inter_eq.symm.subset ⟨t₂, ht₂, rfl⟩).1
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₁ ht₁
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.mem_nhds_iff.mp
    ((c₁.hasDerivAt_α t₁ ht₁).continuousAt.preimage_mem_nhds (c₂.isOpen_W.mem_nhds hpW₂))
  let ρ := min ρ₁ ρ₂; have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hsub₁ : Ioo (t₁ - ρ) (t₁ + ρ) ⊆ Ioo (-c₁.δ) c₁.δ := fun t ht ↦ hρ₁sub
    (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_left ρ₁ ρ₂],
      by linarith [ht.2, min_le_left ρ₁ ρ₂]⟩)
  have hsubW₂ : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), c₁.α t ∈ c₂.W := fun t ht ↦ hρ₂sub
    (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right ρ₁ ρ₂], by linarith [ht.2, min_le_right ρ₁ ρ₂]⟩)
  let h : ℝ → ℝ := fun t ↦ c₂.θ (c₁.α t)
  have hh_mem : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), h t ∈ Ioo (-c₂.δ) c₂.δ := fun t ht ↦
    c₂.θ_mem_Ioo ⟨hsubW₂ t ht, c₁.mapsTo_Γ (hsub₁ ht)⟩
  have hh_eq : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), c₂.α (h t) = c₁.α t := fun t ht ↦
    c₂.α_θ (c₁.α t) ⟨hsubW₂ t ht, c₁.mapsTo_Γ (hsub₁ ht)⟩
  have hh_diff : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), HasDerivAt h (deriv h t) t := fun t ht ↦
    ((c₂.diff_θ (c₁.α t) (hsubW₂ t ht)).hasFDerivAt.comp_hasDerivAt t
      (c₁.hasDerivAt_α t (hsub₁ ht))).differentiableAt.hasDerivAt
  have hchain : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), deriv c₁.α t = (deriv h t) • deriv c₂.α (h t) :=
    fun t ht ↦ by
    have hev : (fun u ↦ c₂.α (h u)) =ᶠ[𝓝 t] c₁.α :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hh_eq u hu
    exact ((c₂.hasDerivAt_α (h t) (hh_mem t ht)).scomp t (hh_diff t ht)
      |>.congr_of_eventuallyEq hev.symm).deriv
  have hh_pm : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), deriv h t = 1 ∨ deriv h t = -1 := fun t ht ↦ by
    have hnorm := congrArg norm (hchain t ht)
    rw [c₁.norm_deriv_α t (hsub₁ ht), norm_smul, Real.norm_eq_abs,
      c₂.norm_deriv_α (h t) (hh_mem t ht), mul_one] at hnorm
    exact abs_eq zero_le_one |>.mp hnorm.symm
  have hderiv_cont : ContinuousOn (deriv h) (Ioo (t₁ - ρ) (t₁ + ρ)) := by
    have h2 : ContinuousOn (fun t ↦ deriv c₂.α (h t)) (Ioo (t₁ - ρ) (t₁ + ρ)) :=
      c₂.cont_deriv_α.comp (fun t ht ↦ (hh_diff t ht).continuousAt.continuousWithinAt) hh_mem
    have hne : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), deriv c₂.α (h t) ≠ 0 := fun t ht ↦
      norm_pos_iff.mp (by rw [c₂.norm_deriv_α _ (hh_mem t ht)]; exact zero_lt_one)
    refine (Complex.continuous_re.continuousOn.comp ((c₁.cont_deriv_α.mono hsub₁).div h2 hne)
      (mapsTo_univ _ _)).congr fun t ht ↦ ?_
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [hchain t ht, Complex.real_smul, mul_div_cancel_right₀ _ (hne t ht), Complex.ofReal_re]
  have ht₁_mem : t₁ ∈ Ioo (t₁ - ρ) (t₁ + ρ) := ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩
  have hh_const : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), deriv h t = deriv h t₁ := fun t ht ↦ by
    by_contra hne
    have hconn := isPreconnected_Ioo.image (deriv h) hderiv_cont
    have h0_mem : (0 : ℝ) ∈ deriv h '' Ioo (t₁ - ρ) (t₁ + ρ) := by
      rcases hh_pm t₁ ht₁_mem with h1 | h1 <;> rcases hh_pm t ht with h2 | h2
      · exact False.elim (hne (h2.trans h1.symm))
      · exact hconn.Icc_subset ⟨t, ht, rfl⟩ ⟨t₁, ht₁_mem, rfl⟩ ⟨by linarith, by linarith⟩
      · exact hconn.Icc_subset ⟨t₁, ht₁_mem, rfl⟩ ⟨t, ht, rfl⟩ ⟨by linarith, by linarith⟩
      · exact False.elim (hne (h2.trans h1.symm))
    obtain ⟨w, hw_mem, _⟩ := h0_mem; rcases hh_pm w hw_mem with hw1 | hw1 <;> linarith
  have hh_affine : ∀ t ∈ Ioo (t₁ - ρ) (t₁ + ρ), h t = t₂ + deriv h t₁ * (t - t₁) := fun t ht ↦ by
    have hdd : DifferentiableOn ℝ (fun u ↦ h u - deriv h t₁ * u) (Ioo (t₁ - ρ) (t₁ + ρ)) :=
      fun u hu ↦ ((hh_diff u hu).fun_sub
        ((hasDerivAt_id' u).const_mul (deriv h t₁))).differentiableAt.differentiableWithinAt
    have hdz : ∀ u ∈ Ioo (t₁ - ρ) (t₁ + ρ), deriv (fun u ↦ h u - deriv h t₁ * u) u = 0 :=
      fun u hu ↦ by
      have hfd := (hh_diff u hu).fun_sub ((hasDerivAt_id' u).const_mul (deriv h t₁))
      rw [hfd.deriv, hh_const u hu, mul_one, sub_self]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdd hdz ht ht₁_mem
    have hht₁ : h t₁ = t₂ := by simp only [h, hp, c₂.θ_α t₂ ht₂]
    linarith [hconst, hht₁]
  refine ⟨deriv h t₁, hh_pm t₁ ht₁_mem, ρ, hρ, hsub₁, fun t ht ↦ ?_⟩
  have hht := hh_affine t ht
  refine ⟨hht ▸ hh_mem t ht, hht ▸ (hh_eq t ht).symm, ?_⟩
  have hc := hchain t ht; rwa [hh_const t ht, hht] at hc

private lemma localChart_overlap_eq_eps {Γ : Set ℂ} (c₁ c₂ : LocalChartData Γ) {t₁ t₂ ε₀ : ℝ}
    (ht₂ : t₂ ∈ Ioo (-c₂.δ) c₂.δ) {ε : ℝ}
    (h1 : deriv c₁.α t₁ = ε • deriv c₂.α t₂) (h2 : deriv c₁.α t₁ = ε₀ • deriv c₂.α t₂) :
    ε = ε₀ := by
  have hne : deriv c₂.α t₂ ≠ 0 :=
    norm_pos_iff.mp (by rw [c₂.norm_deriv_α t₂ ht₂]; exact zero_lt_one)
  exact Complex.ofReal_injective (mul_right_cancel₀ hne
    (by rw [← Complex.real_smul, ← Complex.real_smul, ← h1, h2]))

private lemma localChart_overlap_global {Γ : Set ℂ} (c₁ c₂ : LocalChartData Γ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-c₁.δ) c₁.δ) (ht₂ : t₂ ∈ Ioo (-c₂.δ) c₂.δ)
    (hp : c₁.α t₁ = c₂.α t₂) (hv : deriv c₁.α t₁ = deriv c₂.α t₂) :
    ∀ t ∈ Ioo (-c₁.δ) c₁.δ, t₂ + (t - t₁) ∈ Ioo (-c₂.δ) c₂.δ →
      c₁.α t = c₂.α (t₂ + (t - t₁)) ∧ deriv c₁.α t = deriv c₂.α (t₂ + (t - t₁)) := by
  let I : Set ℝ := Ioo (-c₁.δ) c₁.δ ∩ (fun t : ℝ ↦ t₂ + (t - t₁)) ⁻¹' Ioo (-c₂.δ) c₂.δ
  have hI_conv : Convex ℝ I := (convex_Ioo _ _).inter (by
    rw [show (fun t : ℝ ↦ t₂ + (t - t₁)) ⁻¹' Ioo (-c₂.δ) c₂.δ =
      Ioo (t₁ - t₂ - c₂.δ) (t₁ - t₂ + c₂.δ) by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith]
    exact convex_Ioo _ _)
  let A : Set ℝ :=
    {t ∈ I | c₁.α t = c₂.α (t₂ + (t - t₁)) ∧ deriv c₁.α t = deriv c₂.α (t₂ + (t - t₁))}
  have hpre : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI_conv.isPreconnected
  have hclosed : IsClosed ((Subtype.val : I → ℝ) ⁻¹' A) := by
    have hcont : Continuous (fun t : I ↦ (c₁.α t - c₂.α (t₂ + (t.val - t₁)),
        deriv c₁.α t - deriv c₂.α (t₂ + (t.val - t₁)))) :=
      ((continuousOn_iff_continuous_domRestrict.mp (c₁.continuousOn_α.mono inter_subset_left)).sub
        (c₂.continuousOn_α.comp_continuous (continuous_const.add
          (continuous_subtypeVal.sub continuous_const)) fun t ↦ t.property.2)).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp (c₁.cont_deriv_α.mono inter_subset_left)).sub
        (c₂.cont_deriv_α.comp_continuous (continuous_const.add
          (continuous_subtypeVal.sub continuous_const)) fun t ↦ t.property.2))
    rw [show (Subtype.val : I → ℝ) ⁻¹' A = (fun t : I ↦ (c₁.α t - c₂.α (t₂ + (t.val - t₁)),
        deriv c₁.α t - deriv c₂.α (t₂ + (t.val - t₁)))) ⁻¹' {((0 : ℂ), (0 : ℂ))} by
      ext ⟨t, ht⟩; simp [A, sub_eq_zero]]
    exact isClosed_singleton.preimage hcont
  have hopen : IsOpen ((Subtype.val : I → ℝ) ⁻¹' A) := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨t, htI⟩ htA
    obtain ⟨ε, _, ρ, hρ, _, hρ_spec⟩ := localChart_overlap_loc c₁ c₂ htI.1 htI.2 htA.2.1
    have hε1 : ε = 1 := localChart_overlap_eq_eps c₁ c₂ htI.2
      (by simpa using (hρ_spec t ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩).2.2)
      (by simpa using htA.2.2)
    rw [hε1] at hρ_spec
    refine ⟨(Subtype.val : I → ℝ) ⁻¹' (I ∩ Ioo (t - ρ) (t + ρ)), fun ⟨u, huI⟩ ⟨_, hu_ball⟩ ↦
      ⟨huI, by simpa [show t₂ + (t - t₁) + (u - t) = t₂ + (u - t₁) by ring] using
        (hρ_spec u hu_ball).2⟩,
      ((isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_const.add
        (continuous_id.sub continuous_const)))).inter isOpen_Ioo).preimage continuous_subtypeVal,
      ⟨htI, ⟨by linarith, by linarith⟩⟩⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨t₁, ht₁, by simpa using ht₂⟩, ⟨ht₁, by simpa using ht₂⟩, by simpa using hp, by simpa using hv⟩
  intro t ht1 ht2
  exact (show (⟨t, ⟨ht1, ht2⟩⟩ : I) ∈ (Subtype.val : I → ℝ) ⁻¹' A from huniv ▸ mem_univ _).2

private structure StepChart (Γ C : Set ℂ) (δ : ℝ) where
  c : LocalChartData Γ
  hδ : c.δ = δ
  hp : c.p ∈ C

private lemma LocalChartData.image_subset_connectedComponentIn {Γ : Set ℂ}
    (c : LocalChartData Γ) {z₀ : ℂ} (hp : c.p ∈ connectedComponentIn Γ z₀) :
    c.α '' Ioo (-c.δ) c.δ ⊆ connectedComponentIn Γ z₀ := by
  rw [connectedComponentIn_eq hp]
  exact (isPreconnected_Ioo.image c.α c.continuousOn_α).subset_connectedComponentIn
    ⟨0, ⟨neg_lt_zero.mpr c.δ_pos, c.δ_pos⟩, c.α_zero⟩ fun _ ⟨_, ht, htx⟩ ↦ htx ▸ c.mapsTo_Γ ht

private lemma deriv_chart_eq_gamma {Γ : Set ℂ} {γ : ℝ → ℂ} {h : ℝ}
    (c : LocalChartData Γ) {τ : ℝ} (hcδ : c.δ = h)
    (hca : ∀ u ∈ Ioo (-h) h, c.α u = γ (τ + u)) :
    ∀ u ∈ Ioo (-h) h, deriv c.α u = deriv γ (τ + u) := fun u hu ↦ by
  have hev : γ =ᶠ[𝓝 (τ + u)] fun x : ℝ ↦ c.α (x - τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [hu.1] : τ - h < τ + u)
      (by linarith [hu.2] : τ + u < τ + h)) fun x hx ↦ by
      dsimp only; rw [hca (x - τ) ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
  have h1 : HasDerivAt (fun x : ℝ ↦ c.α (x - τ)) ((1 : ℝ) • deriv c.α u) (τ + u) :=
    HasDerivAt.scomp (τ + u)
      (by rw [add_sub_cancel_left]; exact c.hasDerivAt_α u (hcδ ▸ hu))
      ((hasDerivAt_id' (τ + u)).sub_const τ)
  rw [one_smul] at h1; exact (h1.congr_of_eventuallyEq hev).deriv.symm

private lemma chart_eqOn_gamma_of_deriv {Γ : Set ℂ} {γ : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t) (hγ_cont : Continuous (deriv γ))
    (hγ_chart : ∀ t : ℝ, ∃ c : LocalChartData Γ,
      c.δ = h ∧ c.p = γ t ∧ ∀ u ∈ Ioo (-h) h, c.α u = γ (t + u))
    (c : LocalChartData Γ) {t s₀ ε : ℝ} (hs₀ : s₀ ∈ Ioo (-c.δ) c.δ)
    (hp : c.α s₀ = γ t) (hv : deriv c.α s₀ = ε • deriv γ t) :
    ∀ s ∈ Ioo (-c.δ) c.δ,
      c.α s = γ (t + ε * (s - s₀)) ∧ deriv c.α s = ε • deriv γ (t + ε * (s - s₀)) := by
  have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun x ↦ (hγ_deriv x).continuousAt
  let J : Set ℝ := Ioo (-c.δ) c.δ
  let P : Set ℝ := {s ∈ J | c.α s = γ (t + ε * (s - s₀)) ∧
    deriv c.α s = ε • deriv γ (t + ε * (s - s₀))}
  have hpreJ : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (-c.δ) c.δ).isPreconnected
  have hclosed : IsClosed ((Subtype.val : J → ℝ) ⁻¹' P) := by
    have hsub_c : Continuous (fun s : J ↦ t + ε * (s.val - s₀)) :=
      continuous_const.add (continuous_const.mul (continuous_subtypeVal.sub continuous_const))
    have hcont : Continuous (fun s : J ↦ (c.α s - γ (t + ε * (s.val - s₀)),
        deriv c.α s - ε • deriv γ (t + ε * (s.val - s₀)))) :=
      ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn_α).sub (hγ_c.comp hsub_c)).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp c.cont_deriv_α).sub
        ((hγ_cont.comp hsub_c).const_smul ε))
    rw [show (Subtype.val : J → ℝ) ⁻¹' P = (fun s : J ↦ (c.α s - γ (t + ε * (s.val - s₀)),
        deriv c.α s - ε • deriv γ (t + ε * (s.val - s₀)))) ⁻¹' {((0 : ℂ), (0 : ℂ))} by
      ext ⟨s, hs⟩; simp [P, sub_eq_zero]]
    exact isClosed_singleton.preimage hcont
  have hopen : IsOpen ((Subtype.val : J → ℝ) ⁻¹' P) := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨s, hsJ⟩ hsP
    let τs := t + ε * (s - s₀)
    obtain ⟨cs, hcsδ, _, hcsa⟩ := hγ_chart τs
    have h0s : (0 : ℝ) ∈ Ioo (-cs.δ) cs.δ := by rw [hcsδ]; exact ⟨by linarith, by linarith⟩
    have hds := deriv_chart_eq_gamma cs hcsδ hcsa
    have hαs : c.α s = cs.α 0 := by rw [hcsa 0 ⟨by linarith, by linarith⟩, add_zero]; exact hsP.2.1
    have hds0 : deriv cs.α 0 = deriv γ τs := by simpa using hds 0 ⟨by linarith, by linarith⟩
    obtain ⟨ε', _, ρ, hρ, _, hloc⟩ := localChart_overlap_loc c cs hsJ h0s hαs
    have hε'_eq : ε' = ε := localChart_overlap_eq_eps c cs h0s
      (by simpa using (hloc s ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩).2.2)
      (by rw [hds0]; exact hsP.2.2)
    rw [hε'_eq] at hloc
    refine ⟨(Subtype.val : J → ℝ) ⁻¹' (J ∩ Ioo (s - ρ) (s + ρ)), fun ⟨u, huJ⟩ ⟨_, hu_ball⟩ ↦ ?_,
      (isOpen_Ioo.inter isOpen_Ioo).preimage continuous_subtypeVal,
      ⟨hsJ, ⟨by linarith, by linarith⟩⟩⟩
    have hl := hloc u hu_ball; have hmem : ε * (u - s) ∈ Ioo (-h) h := hcsδ ▸ (by simpa using hl.1)
    have hca := hcsa (ε * (u - s)) hmem; have hda := hds (ε * (u - s)) hmem
    have hτ : τs + ε * (u - s) = t + ε * (u - s₀) := by dsimp only [τs]; ring
    rw [hτ] at hca hda
    exact ⟨huJ, by rw [← hca]; simpa using hl.2.1, by rw [← hda]; simpa using hl.2.2⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨s₀, hs₀⟩, hs₀, by simpa using hp, by simpa using hv⟩
  intro s hs; exact (show (⟨s, hs⟩ : J) ∈ (Subtype.val : J → ℝ) ⁻¹' P from huniv ▸ mem_univ _).2

private lemma gamma_shift_global {Γ : Set ℂ} {γ : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t) (hγ_cont : Continuous (deriv γ))
    (hγ_chart : ∀ t : ℝ, ∃ c : LocalChartData Γ,
      c.δ = h ∧ c.p = γ t ∧ ∀ u ∈ Ioo (-h) h, c.α u = γ (t + u))
    {t₁ t₂ ε : ℝ} (hp : γ t₁ = γ t₂) (hv : deriv γ t₁ = ε • deriv γ t₂) :
    ∀ s : ℝ, γ (t₁ + s) = γ (t₂ + ε * s) ∧ deriv γ (t₁ + s) = ε • deriv γ (t₂ + ε * s) := by
  have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun x ↦ (hγ_deriv x).continuousAt
  let A : Set ℝ :=
    {s : ℝ | γ (t₁ + s) = γ (t₂ + ε * s) ∧ deriv γ (t₁ + s) = ε • deriv γ (t₂ + ε * s)}
  have hclosed : IsClosed A := by
    have hcont : Continuous (fun s : ℝ ↦ (γ (t₁ + s) - γ (t₂ + ε * s),
        deriv γ (t₁ + s) - ε • deriv γ (t₂ + ε * s))) :=
      ((hγ_c.comp (continuous_const.add continuous_id)).sub
        (hγ_c.comp (continuous_const.add (continuous_const.mul continuous_id)))).prodMk
      ((hγ_cont.comp (continuous_const.add continuous_id)).sub
        ((hγ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).const_smul ε))
    rw [show A = (fun s : ℝ ↦ (γ (t₁ + s) - γ (t₂ + ε * s),
        deriv γ (t₁ + s) - ε • deriv γ (t₂ + ε * s))) ⁻¹' {((0 : ℂ), (0 : ℂ))} by
      ext s; simp [A, sub_eq_zero]]
    exact isClosed_singleton.preimage hcont
  have hopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]; intro s hs
    obtain ⟨ca, hcaδ, _, hcaa⟩ := hγ_chart (t₁ + s)
    have h0a : (0 : ℝ) ∈ Ioo (-ca.δ) ca.δ := by rw [hcaδ]; exact ⟨by linarith, by linarith⟩
    have hda := deriv_chart_eq_gamma ca hcaδ hcaa
    have hprop := chart_eqOn_gamma_of_deriv hh hγ_deriv hγ_cont hγ_chart ca h0a
      (t := t₂ + ε * s) (ε := ε)
      (by rw [hcaa 0 ⟨by linarith, by linarith⟩, add_zero]; exact hs.1)
      (by rw [hda 0 ⟨by linarith, by linarith⟩, add_zero]; exact hs.2)
    refine ⟨Ioo (s - h) (s + h), fun u hu ↦ ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    have hum : u - s ∈ Ioo (-h) h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hp' := hprop (u - s) (hcaδ ▸ hum); rw [sub_zero] at hp'
    have h1 := hcaa (u - s) hum; have h2 := hda (u - s) hum
    rw [show t₁ + s + (u - s) = t₁ + u by ring] at h1 h2
    rw [show t₂ + ε * s + ε * (u - s) = t₂ + ε * u by ring] at hp'
    exact ⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by simpa [A] using ⟨hp, hv⟩⟩
  intro s; exact show s ∈ A from huniv ▸ mem_univ s

/-- Every connected component of a compact regular analytic curve in `ℂ` is a Jordan curve. -/
theorem IsRegularAnalyticCurve.isJordanCurve_connectedComponentIn {Γ : Set ℂ}
    (hΓcpt : IsCompact Γ) (hΓ : IsRegularAnalyticCurve Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ Γ) :
    TauCeti.IsJordanCurve (connectedComponentIn Γ z₀) := by
  classical
  let C := connectedComponentIn Γ z₀
  have hC_cpt : IsCompact C := hΓcpt.of_isClosed_subset
    (IsClosed.connectedComponentIn hΓcpt.isClosed) (connectedComponentIn_subset Γ z₀)
  let halfOf : LocalChartData Γ → LocalChartData Γ := fun c₀ ↦
    c₀.shiftFlip (u₀ := 0) (ε := 1) (δ₁ := c₀.δ / 2) (half_pos c₀.δ_pos) (Or.inl rfl)
      (fun u hu ↦ ⟨by linarith [(mem_Ioo.mp hu).1, c₀.δ_pos],
        by linarith [(mem_Ioo.mp hu).2, c₀.δ_pos]⟩)
  have hhalf : ∀ z ∈ C, ∃ c₀ : LocalChartData Γ, z ∈ (halfOf c₀).W := fun z hz ↦ by
    obtain ⟨c₀, hc₀p⟩ := exists_base_localChart hΓ (connectedComponentIn_subset Γ z₀ hz)
    have hp : (halfOf c₀).p = z := by change c₀.α 0 = z; exact c₀.α_zero.trans hc₀p
    exact ⟨c₀, hp ▸ (halfOf c₀).mem_W⟩
  choose cz hczW using hhalf
  obtain ⟨S, hS_cov⟩ := hC_cpt.elim_finite_subcover
    (fun z : C ↦ (halfOf (cz z.val z.property)).W)
    (fun z ↦ (halfOf (cz z.val z.property)).isOpen_W) fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hczW z hz⟩
  have hz₀C : z₀ ∈ C := mem_connectedComponentIn hz₀
  have hS_ne : S.Nonempty := by
    obtain ⟨w, hwS, _⟩ := mem_iUnion₂.mp (hS_cov hz₀C); exact ⟨w, hwS⟩
  let δ₀ : ℝ := S.inf' hS_ne (fun w : C ↦ (cz w.val w.property).δ / 2)
  have hδ₀_pos : 0 < δ₀ :=
    (Finset.lt_inf'_iff _).mpr fun w _ ↦ half_pos (cz w.val w.property).δ_pos
  let h : ℝ := δ₀ / 2; have hh_pos : 0 < h := half_pos hδ₀_pos; have hh2 : 2 * h = δ₀ := by ring
  have hhalf_δ : ∀ c₀ : LocalChartData Γ, (halfOf c₀).δ = c₀.δ / 2 := fun _ ↦ rfl
  have hhalf_α : ∀ c₀ : LocalChartData Γ, ∀ u : ℝ, (halfOf c₀).α u = c₀.α (0 + 1 * u) :=
    fun _ _ ↦ rfl
  have recenter : ∀ (c_ref : LocalChartData Γ), c_ref.p ∈ C →
      ∃ sc : StepChart Γ C (2 * h), sc.c.p = c_ref.p ∧ sc.c.v = c_ref.v := fun c_ref hpC ↦ by
    obtain ⟨z, hzS, hpW⟩ := mem_iUnion₂.mp (hS_cov hpC)
    let c_b := cz z.val z.property; let c_h := halfOf c_b
    have hp_mem : c_ref.p ∈ c_h.W ∩ Γ := ⟨hpW, connectedComponentIn_subset Γ z₀ hpC⟩
    let u₀ : ℝ := c_h.θ c_ref.p
    have hu₀_mem : u₀ ∈ Ioo (-c_b.δ / 2) (c_b.δ / 2) := by
      have hmem := c_h.θ_mem_Ioo hp_mem
      change u₀ ∈ Ioo (-(halfOf c_b).δ) (halfOf c_b).δ at hmem
      rw [hhalf_δ] at hmem
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hαu₀ : c_b.α u₀ = c_ref.p := by
      have hα := c_h.α_θ c_ref.p hp_mem
      change (halfOf c_b).α u₀ = c_ref.p at hα
      rw [hhalf_α, zero_add, one_mul] at hα
      exact hα
    obtain ⟨ε, hε, ρ, hρ, _, hloc⟩ := localChart_overlap_loc c_ref c_b
      ⟨neg_lt_zero.mpr c_ref.δ_pos, c_ref.δ_pos⟩
      ⟨by linarith [hu₀_mem.1, c_b.δ_pos], by linarith [hu₀_mem.2, c_b.δ_pos]⟩
      (c_ref.α_zero.trans hαu₀.symm)
    have hderiv_eq : c_ref.v = ε • deriv c_b.α u₀ := by
      rw [← c_ref.deriv_zero]; simpa using (hloc 0 ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩).2.2
    have hle_b : δ₀ ≤ c_b.δ / 2 := Finset.inf'_le (fun w : C ↦ (cz w.val w.property).δ / 2) hzS
    let c_new := c_b.shiftFlip (u₀ := u₀) (ε := ε) (δ₁ := 2 * h) (by linarith) hε fun u hu ↦ by
      rcases hε with rfl | rfl <;> constructor <;>
        linarith [hu.1, hu.2, hu₀_mem.1, hu₀_mem.2, hh2, hle_b]
    have h_new_p : c_new.p = c_ref.p := (c_b.shiftFlip_p _ hε _).trans hαu₀
    have h_new_v : c_new.v = c_ref.v := (c_b.shiftFlip_v _ hε _).trans hderiv_eq.symm
    exact ⟨⟨c_new, rfl, h_new_p ▸ hpC⟩, h_new_p, h_new_v⟩
  obtain ⟨c₀, hc₀p⟩ := exists_base_localChart hΓ hz₀
  obtain ⟨sc₀, hsc₀_p', _⟩ := recenter c₀ (hc₀p ▸ hz₀C)
  have hsc₀_p : sc₀.c.p = z₀ := hsc₀_p'.trans hc₀p
  have hstep_ex : ∀ (u_step : ℝ) (_hu : |u_step| ≤ h) (sc : StepChart Γ C (2 * h)),
      ∃ sc' : StepChart Γ C (2 * h),
        sc'.c.p = sc.c.α u_step ∧ sc'.c.v = deriv sc.c.α u_step := by
    intro u_step hu sc
    have hab := abs_le.mp hu
    let c_sh := sc.c.shiftFlip (u₀ := u_step) (ε := 1) (δ₁ := h) hh_pos (Or.inl rfl)
      fun u hu' ↦ by rw [sc.hδ]; exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    obtain ⟨sc', hsp, hsv⟩ := recenter c_sh (sc.c.image_subset_connectedComponentIn sc.hp
      ⟨u_step, by rw [sc.hδ]; exact ⟨by linarith, by linarith⟩, rfl⟩)
    exact ⟨sc', hsp, hsv.trans (one_smul _ _)⟩
  let stepAt : (u_step : ℝ) → |u_step| ≤ h → StepChart Γ C (2 * h) →
      StepChart Γ C (2 * h) := fun u_step hu sc ↦ (hstep_ex u_step hu sc).choose
  have hstepAt : ∀ (u_step : ℝ) (hu : |u_step| ≤ h) (sc : StepChart Γ C (2 * h)),
      (stepAt u_step hu sc).c.p = sc.c.α u_step ∧
      (stepAt u_step hu sc).c.v = deriv sc.c.α u_step :=
    fun u_step hu sc ↦ (hstep_ex u_step hu sc).choose_spec
  have hhh : |h| ≤ h := by rw [abs_of_pos hh_pos]
  have hnhh : |-h| ≤ h := by rw [abs_neg, abs_of_pos hh_pos]
  let fwd : ℕ → StepChart Γ C (2 * h) := Nat.rec sc₀ (fun _ prev ↦ stepAt h hhh prev)
  let bwd : ℕ → StepChart Γ C (2 * h) := Nat.rec sc₀ (fun _ prev ↦ stepAt (-h) hnhh prev)
  let seq : ℤ → StepChart Γ C (2 * h) := fun n ↦
    match n with | Int.ofNat k => fwd k | Int.negSucc k => bwd (k + 1)
  have hstep : ∀ n : ℤ,
      (seq (n + 1)).c.p = (seq n).c.α h ∧ (seq (n + 1)).c.v = deriv (seq n).c.α h := by
    have link : ∀ (sc_n sc_np1 : StepChart Γ C (2 * h)),
        sc_n.c.p = sc_np1.c.α (-h) → sc_n.c.v = deriv sc_np1.c.α (-h) →
        sc_np1.c.p = sc_n.c.α h ∧ sc_np1.c.v = deriv sc_n.c.α h := fun sc_n sc_np1 hp_eq hv_eq ↦ by
      have hgl := localChart_overlap_global sc_n.c sc_np1.c
        (by rw [sc_n.hδ]; exact ⟨by linarith, by linarith⟩)
        (by rw [sc_np1.hδ]; exact ⟨by linarith, by linarith⟩)
        (sc_n.c.α_zero.trans hp_eq) (sc_n.c.deriv_zero.trans hv_eq) h
        (by rw [sc_n.hδ]; exact ⟨by linarith, by linarith⟩)
        (by rw [sc_np1.hδ]; exact ⟨by linarith, by linarith⟩)
      simp only [sub_zero, neg_add_cancel, sc_np1.c.α_zero, sc_np1.c.deriv_zero] at hgl
      exact ⟨hgl.1.symm, hgl.2.symm⟩
    exact fun n ↦ match n with
      | Int.ofNat k => hstepAt h hhh (fwd k)
      | Int.negSucc 0 => link (bwd 1) sc₀ (hstepAt (-h) hnhh sc₀).1 (hstepAt (-h) hnhh sc₀).2
      | Int.negSucc (k + 1) => link (bwd (k + 2)) (bwd (k + 1))
          (hstepAt (-h) hnhh (bwd (k + 1))).1 (hstepAt (-h) hnhh (bwd (k + 1))).2
  have hoverlap : ∀ n : ℤ, ∀ u ∈ Ioo (-h) (2 * h),
      (seq (n + 1)).c.α (u - h) = (seq n).c.α u := fun n u hu ↦ by
    have hgl := localChart_overlap_global (seq n).c (seq (n + 1)).c
      (by rw [(seq n).hδ]; exact ⟨by linarith, by linarith⟩)
      (by rw [(seq (n + 1)).hδ]; exact ⟨by linarith, by linarith⟩)
      ((seq (n + 1)).c.α_zero.trans (hstep n).1).symm
      ((seq (n + 1)).c.deriv_zero.trans (hstep n).2).symm u
      (by rw [(seq n).hδ]; exact ⟨by linarith [hu.1], hu.2⟩)
      (by rw [(seq (n + 1)).hδ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have h_add : (seq (n + 1)).c.α (0 + (u - h)) = (seq n).c.α u := hgl.1.symm
    rwa [zero_add] at h_add
  let γ : ℝ → ℂ := fun t ↦ (seq ⌊t / h⌋).c.α (t - ⌊t / h⌋ * h)
  have hγ_local : ∀ t : ℝ, ∀ u ∈ Ioo (-h) h,
      γ (t + u) = (seq ⌊t / h⌋).c.α (t - ⌊t / h⌋ * h + u) := fun t u hu ↦ by
    let n : ℤ := ⌊t / h⌋; let m : ℤ := ⌊(t + u) / h⌋
    have hm1 : 0 ≤ (t + u) - m * h := by
      linarith [(le_div_iff₀ hh_pos).mp (Int.floor_le ((t + u) / h))]
    have hm2 : (t + u) - m * h < h := by
      linarith [(div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one ((t + u) / h))]
    have hfl1 := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hfl2 := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    have hm_bound : n - 1 ≤ m ∧ m ≤ n + 1 := by
      have hdiv1 : ((n - 1 : ℤ) : ℝ) < (t + u) / h := by
        push_cast; rw [lt_div_iff₀ hh_pos]; linarith [hu.1]
      have hdiv2 : (t + u) / h < ((n + 2 : ℤ) : ℝ) := by
        push_cast; rw [div_lt_iff₀ hh_pos]; linarith [hu.2]
      refine ⟨Int.le_floor.mpr (by exact_mod_cast hdiv1.le),
        Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast at hdiv2 ⊢; linarith))⟩
    have hm_cases : m = n - 1 ∨ m = n ∨ m = n + 1 := by omega
    rcases hm_cases with hmn | hmn | hmn
    · dsimp only [γ]; rw [show ⌊(t + u) / h⌋ = n - 1 from hmn]
      have hm1' : 0 ≤ t + u - ((n - 1 : ℤ) : ℝ) * h := by simpa [hmn] using hm1
      have hm2' : t + u - ((n - 1 : ℤ) : ℝ) * h < h := by simpa [hmn] using hm2
      have h_ov := hoverlap (n - 1) (t + u - ((n - 1 : ℤ) : ℝ) * h)
        ⟨by linarith, by linarith⟩
      rw [show (n - 1 + 1 : ℤ) = n by ring] at h_ov
      rw [← h_ov]; congr 1; push_cast; ring
    · dsimp only [γ]; rw [show ⌊(t + u) / h⌋ = n from hmn]; congr 1; ring
    · dsimp only [γ]; rw [show ⌊(t + u) / h⌋ = n + 1 from hmn]
      have h_ov := hoverlap n (t - (n : ℝ) * h + u)
        ⟨by linarith [hu.1, hfl1], by linarith [hu.2, hfl2]⟩
      rw [← h_ov]; congr 1; push_cast; ring
  have hγ_chart : ∀ t : ℝ, ∃ c : LocalChartData Γ,
      c.δ = h ∧ c.p = γ t ∧ ∀ u ∈ Ioo (-h) h, c.α u = γ (t + u) := fun t ↦ by
    let n : ℤ := ⌊t / h⌋; let u₀ : ℝ := t - n * h
    have hu₀1 : 0 ≤ u₀ := by linarith [(le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))]
    have hu₀2 : u₀ < h := by linarith [(div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))]
    let c := (seq n).c.shiftFlip (u₀ := u₀) (ε := 1) (δ₁ := h) hh_pos (Or.inl rfl) fun u hu ↦ by
      rw [(seq n).hδ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨c, rfl, rfl, fun u hu ↦ by
      rw [LocalChartData.shiftFlip_α, one_mul, hγ_local t u hu]⟩
  have hγ_mem : ∀ t : ℝ, γ t ∈ C := fun t ↦ by
    let n : ℤ := ⌊t / h⌋
    have hu₀1 : 0 ≤ t - n * h := by linarith [(le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))]
    have hu₀2 : t - n * h < h := by
      linarith [(div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))]
    exact (seq n).c.image_subset_connectedComponentIn (seq n).hp
      ⟨_, by rw [(seq n).hδ]; exact ⟨by linarith, by linarith⟩, rfl⟩
  have hchart_deriv : ∀ (t : ℝ) (c : LocalChartData Γ), c.δ = h →
      (∀ u ∈ Ioo (-h) h, c.α u = γ (t + u)) →
      HasDerivAt γ (deriv c.α 0) t ∧ ContinuousAt (deriv γ) t ∧ ‖deriv c.α 0‖ = 1 := by
    intro t c hcδ hca
    have h0 : (0 : ℝ) ∈ Ioo (-c.δ) c.δ := by rw [hcδ]; exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[𝓝 t] fun x : ℝ ↦ c.α (x - t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : t - h < t) (by linarith : t < t + h))
        fun x hx ↦ by
          dsimp only; rw [hca (x - t) ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
    have h1 : HasDerivAt (fun x : ℝ ↦ c.α (x - t)) ((1 : ℝ) • deriv c.α 0) t :=
      HasDerivAt.scomp t
        (by rw [sub_self]; exact c.hasDerivAt_α 0 h0) ((hasDerivAt_id' t).sub_const t)
    rw [one_smul] at h1
    have hev_d : (fun x : ℝ ↦ deriv c.α (x - t)) =ᶠ[𝓝 t] deriv γ :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : t - h < t) (by linarith : t < t + h))
        fun x hx ↦ by
        have hev_x : γ =ᶠ[𝓝 x] fun y : ℝ ↦ c.α (y - t) :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
            dsimp only; rw [hca (y - t) ⟨by linarith [hy.1], by linarith [hy.2]⟩, add_sub_cancel]
        have hx' : x - t ∈ Ioo (-c.δ) c.δ := hcδ ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 : HasDerivAt (fun y : ℝ ↦ c.α (y - t)) ((1 : ℝ) • deriv c.α (x - t)) x :=
          HasDerivAt.scomp x (c.hasDerivAt_α (x - t) hx') ((hasDerivAt_id' x).sub_const t)
        rw [one_smul] at h2; exact (h2.congr_of_eventuallyEq hev_x).deriv.symm
    exact ⟨h1.congr_of_eventuallyEq hev,
      (((c.cont_deriv_α.continuousWithinAt h0).continuousAt (isOpen_Ioo.mem_nhds h0)).comp_of_eq
        (continuous_id.sub continuous_const).continuousAt (sub_self t)).congr hev_d,
      c.norm_deriv_α 0 h0⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t := fun t ↦ by
    obtain ⟨c, hcδ, _, hca⟩ := hγ_chart t; have hd := (hchart_deriv t c hcδ hca).1
    exact hd.deriv ▸ hd
  have hγ_deriv_cont : Continuous (deriv γ) := continuous_iff_continuousAt.mpr fun t ↦ by
    obtain ⟨c, hcδ, _, hca⟩ := hγ_chart t; exact (hchart_deriv t c hcδ hca).2.1
  have hγ_norm : ∀ t : ℝ, ‖deriv γ t‖ = 1 := fun t ↦ by
    obtain ⟨c, hcδ, _, hca⟩ := hγ_chart t; have h1 := hchart_deriv t c hcδ hca
    rw [h1.1.deriv]; exact h1.2.2
  have hγ_inj_loc : ∀ t : ℝ, InjOn γ (Ioo (t - h) (t + h)) := fun t x₁ hx₁ x₂ hx₂ heq ↦ by
    obtain ⟨c, hcδ, _, hca⟩ := hγ_chart t
    have hx₁' : x₁ - t ∈ Ioo (-c.δ) c.δ := hcδ ▸ ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    have hx₂' : x₂ - t ∈ Ioo (-c.δ) c.δ := hcδ ▸ ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    have h1 := hca (x₁ - t) (hcδ ▸ hx₁'); have h2 := hca (x₂ - t) (hcδ ▸ hx₂')
    rw [add_sub_cancel] at h1 h2; linarith [c.injOn_α hx₁' hx₂' (h1.trans (heq.trans h2.symm))]
  have hγ_open_img : ∀ t : ℝ, ∃ W : Set ℂ, IsOpen W ∧ γ t ∈ W ∧
      W ∩ Γ = γ '' Ioo (t - h) (t + h) := fun t ↦ by
    obtain ⟨c, hcδ, hcp, hca⟩ := hγ_chart t
    refine ⟨c.W, c.isOpen_W, hcp ▸ c.mem_W, ?_⟩; rw [c.inter_eq, hcδ]; ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨t + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, (hca u hu).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x - t, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by simpa [add_sub_cancel] using hca (x - t) ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hγ_shift : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → ∀ s : ℝ, γ (t₁ + s) = γ (t₂ + s) := by
    intro t₁ t₂ hp
    obtain ⟨c₁, hc₁δ, _, hc₁a⟩ := hγ_chart t₁; obtain ⟨c₂, hc₂δ, _, hc₂a⟩ := hγ_chart t₂
    have h0₁ : (0 : ℝ) ∈ Ioo (-c₁.δ) c₁.δ := by rw [hc₁δ]; exact ⟨by linarith, by linarith⟩
    have h0₂ : (0 : ℝ) ∈ Ioo (-c₂.δ) c₂.δ := by rw [hc₂δ]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ε, hε, ρ, hρ, _, hloc⟩ := localChart_overlap_loc c₁ c₂ h0₁ h0₂
      (by rw [hc₁a 0 (hc₁δ ▸ h0₁), hc₂a 0 (hc₂δ ▸ h0₂), add_zero, add_zero, hp])
    have hdv := (hloc 0 ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩).2.2
    rw [sub_self, mul_zero, add_zero, ← (hchart_deriv t₁ c₁ hc₁δ hc₁a).1.deriv,
      ← (hchart_deriv t₂ c₂ hc₂δ hc₂a).1.deriv] at hdv
    rcases hε with rfl | rfl
    · exact fun s ↦ by
        simpa only [one_mul] using
          (gamma_shift_global hh_pos hγ_deriv hγ_deriv_cont hγ_chart (ε := 1) hp hdv s).1
    · exfalso
      have hmid := (gamma_shift_global hh_pos hγ_deriv hγ_deriv_cont hγ_chart (ε := -1) hp hdv
        ((t₂ - t₁) / 2)).2
      rw [neg_one_smul, show t₁ + (t₂ - t₁) / 2 = (t₁ + t₂) / 2 by ring,
        show t₂ + -1 * ((t₂ - t₁) / 2) = (t₁ + t₂) / 2 by ring] at hmid
      have h0 : deriv γ ((t₁ + t₂) / 2) = 0 := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) <| by
        calc (2 : ℂ) * deriv γ ((t₁ + t₂) / 2) =
              deriv γ ((t₁ + t₂) / 2) + deriv γ ((t₁ + t₂) / 2) := two_mul _
          _ = deriv γ ((t₁ + t₂) / 2) + (-deriv γ ((t₁ + t₂) / 2)) := by conv_lhs => rhs; rw [hmid]
          _ = (2 : ℂ) * 0 := by rw [add_neg_cancel, mul_zero]
      have hnorm := hγ_norm ((t₁ + t₂) / 2); rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hγ_surj : γ '' univ = C := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact hγ_mem t) ?_
    let A : Set ℂ := C ∩ γ '' univ; let B : Set ℂ := C \ γ '' univ
    have hA_open : IsOpen ((Subtype.val : C → ℂ) ⁻¹' A) := by
      rw [isOpen_iff_forall_mem_open]; rintro ⟨y, hyC⟩ ⟨_, t, -, hyt⟩
      obtain ⟨W, hWo, hyW, hWΓ⟩ := hγ_open_img t
      refine ⟨(Subtype.val : C → ℂ) ⁻¹' W, fun ⟨w, hwC⟩ hwW ↦ ?_,
        hWo.preimage continuous_subtypeVal, show (⟨y, hyC⟩ : C).val ∈ W from hyt ▸ hyW⟩
      have hw' : w ∈ W ∩ Γ := ⟨hwW, connectedComponentIn_subset Γ z₀ hwC⟩
      rw [hWΓ] at hw'
      obtain ⟨s, -, rfl⟩ := hw'
      exact ⟨hwC, s, mem_univ s, rfl⟩
    have hB_open : IsOpen ((Subtype.val : C → ℂ) ⁻¹' B) := by
      rw [isOpen_iff_forall_mem_open]; rintro ⟨y, hyC⟩ hyB
      obtain ⟨c, hcp⟩ := exists_base_localChart hΓ (connectedComponentIn_subset Γ z₀ hyC)
      refine ⟨(Subtype.val : C → ℂ) ⁻¹' c.W, fun ⟨w, hwC⟩ hwW ↦ ⟨hwC, ?_⟩,
        c.isOpen_W.preimage continuous_subtypeVal,
        show (⟨y, hyC⟩ : C).val ∈ c.W from hcp ▸ c.mem_W⟩
      rintro ⟨t, -, rfl⟩
      have hw' : γ t ∈ c.W ∩ Γ := ⟨hwW, connectedComponentIn_subset Γ z₀ hwC⟩
      rw [c.inter_eq] at hw'
      obtain ⟨s₀, hs₀, hαs₀⟩ := hw'
      obtain ⟨c_t, hc_tδ, _, hc_ta⟩ := hγ_chart t
      have h0_t : (0 : ℝ) ∈ Ioo (-c_t.δ) c_t.δ := by rw [hc_tδ]; exact ⟨by linarith, by linarith⟩
      obtain ⟨ε, _, ρ, hρ, _, hloc⟩ := localChart_overlap_loc c c_t hs₀ h0_t
        (by rw [hc_ta 0 (hc_tδ ▸ h0_t), add_zero, hαs₀])
      have hdv := (hloc s₀ ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩).2.2
      rw [sub_self, mul_zero, add_zero, ← (hchart_deriv t c_t hc_tδ hc_ta).1.deriv] at hdv
      have h0 := (chart_eqOn_gamma_of_deriv hh_pos hγ_deriv hγ_deriv_cont hγ_chart c hs₀
        hαs₀ hdv 0 ⟨neg_lt_zero.mpr c.δ_pos, c.δ_pos⟩).1
      exact hyB.2 ⟨t + ε * (0 - s₀), mem_univ _, by rw [← h0, c.α_zero, hcp]⟩
    have hC_conn : PreconnectedSpace C :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hA_closed : IsClosed ((Subtype.val : C → ℂ) ⁻¹' A) := by
      rw [show (Subtype.val : C → ℂ) ⁻¹' A = ((Subtype.val : C → ℂ) ⁻¹' B)ᶜ by
        ext ⟨y, hy⟩; simp [A, B]]
      exact hB_open.isClosed_compl
    have hγ0 : γ 0 = z₀ := by
      have hfl : (⌊(0 : ℝ) / h⌋ : ℤ) = 0 := by simp
      change (seq ⌊(0 : ℝ) / h⌋).c.α (0 - ↑⌊(0 : ℝ) / h⌋ * h) = z₀
      rw [hfl]
      change sc₀.c.α (0 - ↑(0 : ℤ) * h) = z₀
      simp only [Int.cast_zero, zero_mul, sub_zero, sc₀.c.α_zero, hsc₀_p]
    have hA_univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩
      ⟨⟨z₀, hz₀C⟩, hz₀C, 0, mem_univ 0, hγ0⟩
    intro y hyC
    exact (show (⟨y, hyC⟩ : C) ∈ (Subtype.val : C → ℂ) ⁻¹' A from hA_univ ▸ mem_univ _).2
  have hex_pos_period : ∃ t > 0, γ t = γ 0 := by
    obtain ⟨y, hyC, φ, hφ_mono, hφ_lim⟩ :=
      hC_cpt.tendsto_subseq (x := fun n : ℕ ↦ γ (n : ℝ)) fun n ↦ hγ_mem (n : ℝ)
    obtain ⟨t_star, -, rfl⟩ := hγ_surj.symm ▸ hyC
    obtain ⟨W, hWo, hyW, hWΓ⟩ := hγ_open_img t_star
    obtain ⟨k, hkW, hk_gt⟩ := ((hφ_lim.eventually (hWo.mem_nhds hyW)).and
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).eventually
        (eventually_gt_atTop (t_star + h)))).exists
    have hk' : γ (φ k : ℝ) ∈ W ∩ Γ := ⟨hkW, connectedComponentIn_subset Γ z₀ (hγ_mem _)⟩
    rw [hWΓ] at hk'
    obtain ⟨s, hs_Ioo, hs_eq⟩ := hk'
    have h_sh := hγ_shift s (φ k : ℝ) hs_eq (-s); rw [add_neg_cancel] at h_sh
    exact ⟨(φ k : ℝ) - s, sub_pos.mpr (hs_Ioo.2.trans hk_gt),
      by simpa [sub_eq_add_neg] using h_sh.symm⟩
  let S_per : Set ℝ := {t : ℝ | 0 < t ∧ γ t = γ 0}
  have hS_ge_h : ∀ t ∈ S_per, h ≤ t := fun t ⟨ht0, ht_eq⟩ ↦ by
    by_contra hlt; push Not at hlt
    linarith [hγ_inj_loc 0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_eq]
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  have hS_closed : IsClosed S_per := by
    rw [show S_per = {t : ℝ | h ≤ t ∧ γ t = γ 0} by
      ext t; exact ⟨fun ht ↦ ⟨hS_ge_h t ht, ht.2⟩, fun ht ↦ ⟨hh_pos.trans_le ht.1, ht.2⟩⟩]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hγ_cont)
  let L : ℝ := sInf S_per
  have hL_mem : L ∈ S_per := hS_closed.csInf_mem hex_pos_period ⟨h, hS_ge_h⟩
  have hγ_per : Function.Periodic γ L := fun t ↦ by
    have h1 := hγ_shift 0 L hL_mem.2.symm t; simpa [add_comm] using h1.symm
  have hγ_injOn : InjOn γ (Ico 0 L) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have h1 := hγ_shift t₁ t₂ heq (-t₁); rw [add_neg_cancel] at h1
      have hle := csInf_le ⟨h, hS_ge_h⟩ ⟨sub_pos.mpr hlt, by simpa [sub_eq_add_neg] using h1.symm⟩
      linarith [ht₁.1, ht₂.2]
    · rfl
    · have h1 := hγ_shift t₂ t₁ heq.symm (-t₂); rw [add_neg_cancel] at h1
      have hle := csInf_le ⟨h, hS_ge_h⟩ ⟨sub_pos.mpr hgt, by simpa [sub_eq_add_neg] using h1.symm⟩
      linarith [ht₂.1, ht₁.2]
  have hγ_img : γ '' Icc 0 L = C := by
    rw [← hγ_surj]; refine Subset.antisymm (image_mono (subset_univ _)) ?_
    rintro _ ⟨t, -, rfl⟩; let k : ℤ := ⌊t / L⌋
    refine ⟨t - k * L, ⟨by linarith [(le_div_iff₀ hL_mem.1).mp (Int.floor_le (t / L))],
      by linarith [(div_lt_iff₀ hL_mem.1).mp (Int.lt_floor_add_one (t / L))]⟩, ?_⟩
    have hper_eq := (hγ_per.int_mul (-k) t).symm
    have h_eq_t : t + (-k : ℤ) * L = t - k * L := by push_cast; ring
    rw [h_eq_t] at hper_eq; exact hper_eq.symm
  change TauCeti.IsJordanCurve C; rw [← hγ_img]
  exact TauCeti.isJordanCurve_image_Icc hL_mem.1 hγ_cont.continuousOn hL_mem.2.symm hγ_injOn

/-- A compact connected regular analytic curve in `ℂ` is a Jordan curve. -/
theorem IsRegularAnalyticCurve.isJordanCurve_of_isConnected {Γ : Set ℂ}
    (hΓcpt : IsCompact Γ) (hΓc : IsConnected Γ) (hΓ : IsRegularAnalyticCurve Γ) :
    TauCeti.IsJordanCurve Γ := by
  obtain ⟨z₀, hz₀⟩ := hΓc.nonempty
  have hcomp : connectedComponentIn Γ z₀ = Γ :=
    (connectedComponentIn_subset Γ z₀).antisymm
      (hΓc.isPreconnected.subset_connectedComponentIn hz₀ subset_rfl)
  exact hcomp ▸ hΓ.isJordanCurve_connectedComponentIn hΓcpt hz₀

end JordanTopology

section DomainAndCharts

private lemma chart_ball_decomp {r : ℝ} {V Γ : Set ℂ} {φ : ℂ → ℂ}
    (hφ_bij : BijOn φ (ball (0 : ℂ) r) V)
    (hVΓ : V ∩ Γ = φ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0})) :
    V = φ '' (ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) ∪ (V ∩ Γ) ∪
        φ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}) := by
  conv_lhs => rw [← hφ_bij.image_eq]
  rw [hVΓ]; ext y; constructor
  · rintro ⟨w, hwB, rfl⟩
    rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · exact Or.inr ⟨w, ⟨hwB, hlt⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨w, ⟨hwB, heq⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨w, ⟨hwB, hgt⟩, rfl⟩)
  · rintro ((⟨w, ⟨hwB, _⟩, rfl⟩ | ⟨w, ⟨hwB, _⟩, rfl⟩) | ⟨w, ⟨hwB, _⟩, rfl⟩) <;> exact ⟨w, hwB, rfl⟩

private lemma analyticChart_halfSides {U C : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    (hC_sub : C ⊆ frontier U) {z : ℂ} (hzC : z ∈ C) {r : ℝ} {V : Set ℂ} {φ : ℂ → ℂ}
    (hr : 0 < r) (hVopen : IsOpen V) (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) r))
    (hφ0 : φ 0 = z) (hφ_bij : BijOn φ (ball (0 : ℂ) r) V)
    (hVΓ : V ∩ frontier U = φ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}))
    (hVsub : V ∩ frontier U ⊆ C) :
    (φ '' (ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) ⊆ TauCeti.filledHull C \ C ∧
      φ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}) ⊆ (TauCeti.filledHull C)ᶜ) ∨
    (φ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}) ⊆ TauCeti.filledHull C \ C ∧
      φ '' (ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) ⊆ (TauCeti.filledHull C)ᶜ) := by
  have hdisj : ∀ {S_half : Set ℂ}, S_half ⊆ ball (0 : ℂ) r → (∀ w ∈ S_half, w.im ≠ 0) →
      φ '' S_half ⊆ Cᶜ := by
    rintro S_half hSB hSim _ ⟨w, hwS, rfl⟩ hwC
    obtain ⟨w', ⟨hw'B, hw'im⟩, hw'eq⟩ := hVΓ.subset ⟨hφ_bij.mapsTo (hSB hwS), hC_sub hwC⟩
    exact hSim w hwS ((hφ_bij.injOn hw'B (hSB hwS) hw'eq) ▸ mem_ofPred_eq.mp hw'im)
  have hsplit : Cᶜ ⊆ (TauCeti.filledHull C \ C) ∪ (TauCeti.filledHull C)ᶜ := fun x hx ↦ by
    by_cases hxH : x ∈ TauCeti.filledHull C <;> [exact Or.inl ⟨hxH, hx⟩; exact Or.inr hxH]
  have hOdisj : Disjoint (TauCeti.filledHull C \ C) (TauCeti.filledHull C)ᶜ :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
  have hVpos_side := (((convex_ball (0 : ℂ) r).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected.image φ
      (hφ_diff.continuousOn.mono inter_subset_left)).subset_or_subset
    hC.isClosed.isOpen_filledHull_sdiff hC.isClosed.isClosed_filledHull.isOpen_compl hOdisj
    ((hdisj inter_subset_left fun _ h ↦ (mem_ofPred_eq.mp h.2).ne').trans hsplit)
  have hVneg_side := (((convex_ball (0 : ℂ) r).inter
      (convex_halfSpace_lt Complex.imLm.isLinear 0)).isPreconnected.image φ
      (hφ_diff.continuousOn.mono inter_subset_left)).subset_or_subset
    hC.isClosed.isOpen_filledHull_sdiff hC.isClosed.isClosed_filledHull.isOpen_compl hOdisj
    ((hdisj inter_subset_left fun _ h ↦ (mem_ofPred_eq.mp h.2).ne).trans hsplit)
  have hV_union := chart_ball_decomp hφ_bij hVΓ
  rcases hVpos_side with hp_in | hp_out <;> rcases hVneg_side with hn_in | hn_out
  · exfalso; refine disjoint_left.mp (hC.disjoint_of_isOpen_of_subset_filledHull hVopen ?_)
      (hφ0 ▸ hφ_bij.mapsTo (mem_ball_self hr)) hzC
    rw [hV_union]; exact union_subset (union_subset (hp_in.trans sdiff_subset)
      (hVsub.trans TauCeti.subset_filledHull)) (hn_in.trans sdiff_subset)
  · exact Or.inl ⟨hp_in, hn_out⟩
  · exact Or.inr ⟨hn_in, hp_out⟩
  · exfalso
    have hfr : z ∈ frontier (TauCeti.filledHull C \ C) := hC.frontier_filledHull_sdiff.symm ▸ hzC
    obtain ⟨w, hwV, hw_in⟩ := _root_.mem_closure_iff.mp hfr.1 V hVopen
      (hφ0 ▸ hφ_bij.mapsTo (mem_ball_self hr))
    rw [hV_union] at hwV
    rcases hwV with (hw_pos | hw_bd) | hw_neg
    · exact (hp_out hw_pos) hw_in.1
    · exact hw_in.2 (hVsub hw_bd)
    · exact (hn_out hw_neg) hw_in.1

/-- A bounded simply connected domain in `ℂ` whose frontier is a regular analytic curve is a
Jordan domain (`TauCeti.IsJordanDomain`). -/
theorem isJordanDomain_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUsc : IsSimplyConnected U) (hUΓ : IsRegularAnalyticCurve (frontier U)) :
    TauCeti.IsJordanDomain U := by
  have hΓ_cpt : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hΓ_ne : (frontier U).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
    rcases hemp with rfl | rfl
    · exact hUc.nonempty.ne_empty rfl
    · exact NormedSpace.unbounded_univ ℝ ℂ hUb
  have hU_inside_comp : ∀ z ∈ frontier U,
      U ⊆ TauCeti.filledHull (connectedComponentIn (frontier U) z) \
        connectedComponentIn (frontier U) z := by
    intro z₀ hz₀; let C := connectedComponentIn (frontier U) z₀
    have hC := hUΓ.isJordanCurve_connectedComponentIn hΓ_cpt hz₀
    have hC_sub : C ⊆ frontier U := connectedComponentIn_subset _ _
    have hU_disj : U ⊆ Cᶜ := fun x hxU hxC ↦ (hUo.inter_frontier_eq.subset ⟨hxU, hC_sub hxC⟩).elim
    have hsplit : Cᶜ ⊆ (TauCeti.filledHull C \ C) ∪ (TauCeti.filledHull C)ᶜ := fun x hx ↦ by
      by_cases hxH : x ∈ TauCeti.filledHull C <;> [exact Or.inl ⟨hxH, hx⟩; exact Or.inr hxH]
    have hO1 : IsOpen (TauCeti.filledHull C \ C) := hC.isClosed.isOpen_filledHull_sdiff
    rcases hUc.isPreconnected.subset_or_subset hO1 hC.isClosed.isClosed_filledHull.isOpen_compl
        (disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) (hU_disj.trans hsplit) with h_in | h_out
    · exact h_in
    · exfalso
      have hnbhd : ∀ z ∈ C, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧ N ∩ Uᶜ ⊆ TauCeti.filledHull C := by
        intro z hz
        obtain ⟨r, V, φ, hr, hVopen, hzV, hφ_diff, hφ0, _, hφ_bij, hVΓ⟩ := hUΓ z (hC_sub hz)
        have hVsub : V ∩ frontier U ⊆ C := by
          have hconn : IsPreconnected (V ∩ frontier U) := by
            rw [hVΓ]; exact (((convex_ball (0 : ℂ) r).inter
              ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected).image φ
              (hφ_diff.continuousOn.mono inter_subset_left)
          dsimp only [C]; rw [connectedComponentIn_eq hz]
          exact hconn.subset_connectedComponentIn ⟨hzV, hC_sub hz⟩ fun _ hw ↦ hw.2
        have hV_union := chart_ball_decomp hφ_bij hVΓ
        have hside_U : ∀ {S_half : Set ℂ}, S_half ⊆ ball (0 : ℂ) r →
            (∀ w ∈ S_half, w.im ≠ 0) → IsPreconnected S_half →
            (∃ y ∈ φ '' S_half, y ∈ U) → φ '' S_half ⊆ U := by
          rintro S_half hSB hSim hSconn ⟨y, hyS, hyU⟩
          have hcov : φ '' S_half ⊆ U ∪ (closure U)ᶜ := fun w hw ↦ by
            by_cases hwU : w ∈ U
            · exact Or.inl hwU
            · refine Or.inr fun hwcl ↦ ?_; obtain ⟨x, hxS, rfl⟩ := hw
              obtain ⟨x', ⟨hx'B, hx'im⟩, hx'eq⟩ :=
                hVΓ.subset ⟨hφ_bij.mapsTo (hSB hxS), hwcl, by rwa [hUo.interior_eq]⟩
              exact hSim x hxS ((hφ_bij.injOn hx'B (hSB hxS) hx'eq) ▸ mem_ofPred_eq.mp hx'im)
          rcases (hSconn.image φ (hφ_diff.continuousOn.mono hSB)).subset_or_subset hUo
              isClosed_closure.isOpen_compl
              (disjoint_left.mpr fun _ hxU hxcl ↦ hxcl (subset_closure hxU)) hcov with hsub | hsub
          · exact hsub
          · exact False.elim ((hsub hyS) (subset_closure hyU))
        obtain ⟨y, hyV, hyU⟩ := _root_.mem_closure_iff.mp (hC_sub hz).1 V hVopen hzV
        have hside_block : ∀ {S_in S_out : Set ℂ},
            S_out ⊆ ball (0 : ℂ) r → (∀ w ∈ S_out, w.im ≠ 0) → IsPreconnected S_out →
            φ '' S_in ⊆ TauCeti.filledHull C \ C →
            (V ⊆ φ '' S_in ∪ (V ∩ frontier U) ∪ φ '' S_out) →
            y ∈ φ '' S_in ∪ (V ∩ frontier U) ∪ φ '' S_out →
            V ∩ Uᶜ ⊆ TauCeti.filledHull C := by
          intro S_in S_out hSout_B hSout_im hSout_conn hSin_in hV_dec hy_dec
          have hy_out : y ∈ φ '' S_out := by
            rcases hy_dec with (hy_in | hy_bd) | hy_o
            · exact False.elim ((h_out hyU) (hSin_in hy_in).1)
            · exact False.elim (hUo.inter_frontier_eq.subset ⟨hyU, hy_bd.2⟩)
            · exact hy_o
          have hSout_U := hside_U hSout_B hSout_im hSout_conn ⟨y, hy_out, hyU⟩
          rintro w ⟨hwV, hwUc⟩
          rcases hV_dec hwV with (hw_i | hw_bd) | hw_o
          · exact (hSin_in hw_i).1
          · exact TauCeti.subset_filledHull (hVsub hw_bd)
          · exact False.elim (hwUc (hSout_U hw_o))
        refine ⟨V, hVopen, hzV, ?_⟩
        rcases analyticChart_halfSides hC hC_sub hz hr hVopen hφ_diff hφ0 hφ_bij hVΓ hVsub with
          ⟨hp_in, _⟩ | ⟨hn_in, _⟩
        · exact hside_block inter_subset_left (fun _ h ↦ (mem_ofPred_eq.mp h.2).ne)
            ((convex_ball (0 : ℂ) r).inter
              (convex_halfSpace_lt Complex.imLm.isLinear 0)).isPreconnected
            hp_in hV_union.subset (hV_union.subset hyV)
        · exact hside_block inter_subset_left (fun _ h ↦ (mem_ofPred_eq.mp h.2).ne')
            ((convex_ball (0 : ℂ) r).inter
              (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
            hn_in (fun w hw ↦ by
              rcases hV_union.subset hw with (h | h) | h
              · exact Or.inr h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl h))
            (by rcases hV_union.subset hyV with (h | h) | h
                · exact Or.inr h
                · exact Or.inl (Or.inr h)
                · exact Or.inl (Or.inl h))
      classical
      choose N hN_open hzN hNU using hnbhd
      let N' : ℂ → Set ℂ := fun z ↦ if hz : z ∈ C then N z hz else ∅
      have hN'_open : ∀ z ∈ C, IsOpen (N' z) := fun z hz ↦ by simp [N', hz, hN_open z hz]
      let O : Set ℂ := (TauCeti.filledHull C \ C) ∪ ⋃ z ∈ C, N' z
      have hS_clopen : IsClopen ((Subtype.val : ↥(Uᶜ) → ℂ) ⁻¹' TauCeti.filledHull C) := by
        refine ⟨hC.isClosed.isClosed_filledHull.preimage continuous_subtypeVal, ?_⟩
        rw [show (Subtype.val : ↥(Uᶜ) → ℂ) ⁻¹' TauCeti.filledHull C =
            (Subtype.val : ↥(Uᶜ) → ℂ) ⁻¹' O by
          ext ⟨w, hwUc⟩; constructor
          · intro hwH; by_cases hwC : w ∈ C
            · exact Or.inr (mem_iUnion₂.mpr ⟨w, hwC, by simp [N', hwC, hzN w hwC]⟩)
            · exact Or.inl ⟨hwH, hwC⟩
          · rintro (hw_in | hwN)
            · exact hw_in.1
            · obtain ⟨z, hz, hwNz⟩ := mem_iUnion₂.mp hwN
              dsimp only [N'] at hwNz; split_ifs at hwNz; exact hNU z hz ⟨hwNz, hwUc⟩]
        exact (hO1.union (isOpen_biUnion hN'_open)).preimage continuous_subtypeVal
      obtain ⟨x, hxH, _⟩ := hC.nonempty_filledHull_sdiff
      have hxUc : x ∈ Uᶜ := fun hxU ↦ by
        by_cases hxC' : x ∈ C <;> [exact hU_disj hxU hxC'; exact (h_out hxU) hxH]
      have hconn_sub : connectedComponentIn Uᶜ x ⊆ TauCeti.filledHull C := by
        rw [connectedComponentIn_eq_image hxUc]
        rintro _ ⟨⟨y, hyUc⟩, hy_comp, rfl⟩; exact hS_clopen.connectedComponent_subset hxH hy_comp
      exact hxUc (hUsc.filledHull_subset hUo (TauCeti.mem_filledHull_iff.mpr
        ((TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded).subset hconn_sub)))
  obtain ⟨z₀, hz₀⟩ := hΓ_ne
  have hsingle_comp : ∀ z ∈ frontier U,
      connectedComponentIn (frontier U) z = connectedComponentIn (frontier U) z₀ := by
    intro z hz; by_contra hne
    let C₁ := connectedComponentIn (frontier U) z; let C₂ := connectedComponentIn (frontier U) z₀
    have hC₁ := hUΓ.isJordanCurve_connectedComponentIn hΓ_cpt hz
    have hC₂ := hUΓ.isJordanCurve_connectedComponentIn hΓ_cpt hz₀
    have hC₂_in : C₂ ⊆ TauCeti.filledHull C₁ := (connectedComponentIn_subset _ _).trans
      (frontier_subset_closure.trans (closure_minimal ((hU_inside_comp z hz).trans sdiff_subset)
        hC₁.isClosed.isClosed_filledHull))
    have hC₁_in : C₁ ⊆ TauCeti.filledHull C₂ := (connectedComponentIn_subset _ _).trans
      (frontier_subset_closure.trans (closure_minimal ((hU_inside_comp z₀ hz₀).trans sdiff_subset)
        hC₂.isClosed.isClosed_filledHull))
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have hcompl₁ := TauCeti.isConnected_compl_filledHull hrank hC₁.isCompact.isBounded
    have hcompl₂ := TauCeti.isConnected_compl_filledHull hrank hC₂.isCompact.isBounded
    have hcompl_unbdd : ∀ K : Set ℂ, Bornology.IsBounded K →
        ¬ Bornology.IsBounded (TauCeti.filledHull K)ᶜ := fun K hKb hcb ↦
      NormedSpace.unbounded_univ ℝ ℂ <| (union_compl_self (TauCeti.filledHull K)) ▸
        ((TauCeti.isBounded_filledHull.mpr hKb).union hcb)
    have hsub₁₂ : (TauCeti.filledHull C₁)ᶜ ⊆ (TauCeti.filledHull C₂)ᶜ := fun x hx hx₂ ↦
      hcompl_unbdd C₁ hC₁.isCompact.isBounded ((TauCeti.mem_filledHull_iff.mp hx₂).subset
        (hcompl₁.isPreconnected.subset_connectedComponentIn hx fun _ hy hy₂ ↦ hy (hC₂_in hy₂)))
    have hsub₂₁ : (TauCeti.filledHull C₂)ᶜ ⊆ (TauCeti.filledHull C₁)ᶜ := fun x hx hx₁ ↦
      hcompl_unbdd C₂ hC₂.isCompact.isBounded ((TauCeti.mem_filledHull_iff.mp hx₁).subset
        (hcompl₂.isPreconnected.subset_connectedComponentIn hx fun _ hy hy₁ ↦ hy (hC₁_in hy₁)))
    have hFH_eq := compl_injective (Subset.antisymm hsub₁₂ hsub₂₁)
    exact hne (by rw [← hC₁.frontier_filledHull, ← hC₂.frontier_filledHull, hFH_eq])
  have hfr_eq : frontier U = connectedComponentIn (frontier U) z₀ :=
    Subset.antisymm (fun z hz ↦ hsingle_comp z hz ▸ mem_connectedComponentIn hz)
      (connectedComponentIn_subset _ _)
  exact ⟨hUo, hUc, hUb, hfr_eq ▸ hUΓ.isJordanCurve_connectedComponentIn hΓ_cpt hz₀⟩

/-- Every boundary point of a bounded simply connected domain `U ⊆ ℂ` with regular analytic
frontier admits a biholomorphic chart `d : OpenPartialHomeomorph ℂ ℂ` straightening `frontier U`
to the real axis and sending `U` to the upper half-plane side. -/
theorem exists_analyticChart_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUsc : IsSimplyConnected U) (hUΓ : IsRegularAnalyticCurve (frontier U))
    {z₀ : ℂ} (hz₀ : z₀ ∈ frontier U) :
    ∃ d : OpenPartialHomeomorph ℂ ℂ,
      z₀ ∈ d.source ∧ DifferentiableOn ℂ d d.source ∧
      MapsTo (starRingEnd ℂ) d.target d.target ∧
      d.source ∩ U = d.source ∩ d ⁻¹' {w : ℂ | 0 < w.im} := by
  have hJ := isJordanDomain_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier
    hUo hUc hUb hUsc hUΓ
  have hC : TauCeti.IsJordanCurve (frontier U) := hJ.isJordanCurve_frontier
  have hU_eq : U = TauCeti.filledHull (frontier U) \ frontier U :=
    hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb
  obtain ⟨r, V, φ, hr, hVopen, hz₀V, hφ_diff, hφ0, _, hφ_bij, hVΓ⟩ := hUΓ z₀ hz₀
  have hU_match : ∀ (ψ : ℂ → ℂ),
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → BijOn ψ (ball (0 : ℂ) r) V →
      V ∩ frontier U = ψ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}) →
      ψ '' (ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) ⊆ U →
      ψ '' (ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}) ⊆ (TauCeti.filledHull (frontier U))ᶜ →
      ∃ d : OpenPartialHomeomorph ℂ ℂ,
        z₀ ∈ d.source ∧ DifferentiableOn ℂ d d.source ∧
        MapsTo (starRingEnd ℂ) d.target d.target ∧
        d.source ∩ U = d.source ∩ d ⁻¹' {w : ℂ | 0 < w.im} := by
    intro ψ hψ_diff hψ_bij hψΓ hψ_pos hψ_neg
    let e := DifferentiableOn.toOpenPartialHomeomorph hψ_diff isOpen_ball hψ_bij.injOn
    have he_src : e.source = ball (0 : ℂ) r := DifferentiableOn.toOpenPartialHomeomorph_source _ _ _
    have he_tgt : e.target = V := by
      rw [DifferentiableOn.toOpenPartialHomeomorph_target, hψ_bij.image_eq]
    have he_apply : ∀ w : ℂ, e w = ψ w :=
      DifferentiableOn.toOpenPartialHomeomorph_apply hψ_diff isOpen_ball hψ_bij.injOn
    refine ⟨e.symm, by rw [OpenPartialHomeomorph.symm_source, he_tgt]; exact hz₀V, ?_, fun w hw ↦ by
        simp only [OpenPartialHomeomorph.symm_target, he_src, mem_ball, dist_zero_right] at hw ⊢
        simpa using hw, ?_⟩
    · simp only [OpenPartialHomeomorph.symm_source]
      refine TauCeti.OpenPartialHomeomorph.differentiableOn_symm ?_
      rw [he_src, DifferentiableOn.toOpenPartialHomeomorph_coe]; exact hψ_diff
    · ext z; constructor
      · rintro ⟨hz_src, hzU⟩; refine ⟨hz_src, ?_⟩
        have hz_tgt : z ∈ e.target := by simpa using hz_src
        have hwB : e.symm z ∈ ball (0 : ℂ) r := he_src ▸ e.map_target hz_tgt
        have heq : ψ (e.symm z) = z := by rw [← he_apply (e.symm z)]; exact e.right_inv hz_tgt
        rw [mem_preimage, mem_ofPred_eq]
        rcases lt_trichotomy (e.symm z).im 0 with hlt | heq0 | hgt
        · exfalso; exact (hψ_neg ⟨e.symm z, ⟨hwB, hlt⟩, heq⟩) (hU_eq ▸ hzU).1
        · exfalso; exact hUo.inter_frontier_eq.subset
            ⟨hzU, (hψΓ.symm.subset ⟨e.symm z, ⟨hwB, heq0⟩, heq⟩).2⟩
        · exact hgt
      · rintro ⟨hz_src, hzim⟩; refine ⟨hz_src, ?_⟩
        have hz_tgt : z ∈ e.target := by simpa using hz_src
        have heq : ψ (e.symm z) = z := by rw [← he_apply (e.symm z)]; exact e.right_inv hz_tgt
        exact hψ_pos ⟨e.symm z, ⟨he_src ▸ e.map_target hz_tgt, hzim⟩, heq⟩
  rcases analyticChart_halfSides hC Subset.rfl hz₀ hr hVopen hφ_diff hφ0 hφ_bij hVΓ
      inter_subset_right with ⟨hp_in, hn_out⟩ | ⟨hn_in, hp_out⟩
  · exact hU_match φ hφ_diff hφ_bij hVΓ (hU_eq ▸ hp_in) hn_out
  · let ψ : ℂ → ℂ := fun w ↦ φ (-w)
    refine hU_match ψ (hφ_diff.comp (differentiableOn_neg (ball (0 : ℂ) r))
        fun w hw ↦ by simpa using hw)
      ⟨fun w hw ↦ hφ_bij.mapsTo (by simpa using hw),
        fun w₁ hw₁ w₂ hw₂ h ↦ neg_injective (hφ_bij.injOn (by simpa using hw₁)
          (by simpa using hw₂) h), fun y hy ↦ by
          obtain ⟨w, hwB, rfl⟩ := hφ_bij.surjOn hy; exact ⟨-w, by simpa using hwB, by simp [ψ]⟩⟩
      (by rw [hVΓ]; ext y; constructor
          · rintro ⟨w, ⟨hwB, hwim⟩, rfl⟩
            exact ⟨-w, ⟨by simpa using hwB, by simp [mem_ofPred_eq.mp hwim]⟩, by simp [ψ]⟩
          · rintro ⟨w, ⟨hwB, hwim⟩, rfl⟩
            exact ⟨-w, ⟨by simpa using hwB, by simp [mem_ofPred_eq.mp hwim]⟩, rfl⟩)
      (by rintro _ ⟨w, ⟨hwB, hwim⟩, rfl⟩
          exact hU_eq ▸ hn_in ⟨-w, ⟨by simpa using hwB, by simpa [mem_ofPred_eq] using hwim⟩, rfl⟩)
      (by rintro _ ⟨w, ⟨hwB, hwim⟩, rfl⟩
          exact hp_out ⟨-w, ⟨by simpa using hwB, by simpa [mem_ofPred_eq] using hwim⟩, rfl⟩)

end DomainAndCharts

end Complex

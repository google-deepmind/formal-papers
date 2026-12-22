/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.PlanarHarmonic
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.PDE.Harnack.Convergence
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.PartialSups
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Topology.ConnectedComponents

@[expose] public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped ContDiff Manifold

/-- Centered holomorphic chart with `closedBall 0 2 ⊆ chart.target`. -/
structure CoordDisc (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] (p : S) where
  /-- Chart. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- Maximal atlas membership. -/
  mem_atlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S
  /-- Center in source. -/
  mem_source : p ∈ chart.source
  /-- Center maps to `0`. -/
  map_center : chart p = 0
  /-- `closedBall 0 2 ⊆ chart.target`. -/
  closedBall_two_subset : closedBall (0 : ℂ) 2 ⊆ chart.target

namespace CoordDisc

section Basic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
variable {p : S} (d : CoordDisc S p)

/-- Open disc of radius `r`. -/
def disc (r : ℝ) : Set S := d.chart.symm '' ball (0 : ℂ) r

/-- Closed disc of radius `r`. -/
def closedDisc (r : ℝ) : Set S := d.chart.symm '' closedBall (0 : ℂ) r

/-- Circle of radius `r`. -/
def circle (r : ℝ) : Set S := d.chart.symm '' sphere (0 : ℂ) r

@[simp]
lemma symm_zero : d.chart.symm 0 = p := by
  rw [← d.map_center, d.chart.left_inv d.mem_source]

lemma closedBall_subset_target {r : ℝ} (hr : r ≤ 2) : closedBall (0 : ℂ) r ⊆ d.chart.target :=
  (closedBall_subset_closedBall hr).trans d.closedBall_two_subset

lemma ball_subset_target {r : ℝ} (hr : r ≤ 2) : ball (0 : ℂ) r ⊆ d.chart.target :=
  ball_subset_closedBall.trans (d.closedBall_subset_target hr)

lemma closedDisc_subset_source {r : ℝ} (hr : r ≤ 2) : d.closedDisc r ⊆ d.chart.source :=
  fun _ ⟨_, hz, h⟩ ↦ h ▸ d.chart.map_target (d.closedBall_subset_target hr hz)

lemma disc_subset_closedDisc (r : ℝ) : d.disc r ⊆ d.closedDisc r :=
  image_mono ball_subset_closedBall

lemma circle_subset_closedDisc (r : ℝ) : d.circle r ⊆ d.closedDisc r :=
  image_mono sphere_subset_closedBall

private lemma closedDisc_mono {r s : ℝ} (h : r ≤ s) : d.closedDisc r ⊆ d.closedDisc s :=
  image_mono (closedBall_subset_closedBall h)

lemma disc_subset_source {r : ℝ} (hr : r ≤ 2) : d.disc r ⊆ d.chart.source :=
  (d.disc_subset_closedDisc r).trans (d.closedDisc_subset_source hr)

lemma isOpen_disc {r : ℝ} (hr : r ≤ 2) : IsOpen (d.disc r) :=
  d.chart.symm.isOpen_image_of_subset_source isOpen_ball (d.ball_subset_target hr)

lemma isCompact_closedDisc {r : ℝ} (hr : r ≤ 2) : IsCompact (d.closedDisc r) :=
  (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target hr))

lemma isCompact_circle {r : ℝ} (hr : r ≤ 2) : IsCompact (d.circle r) :=
  (isCompact_sphere (0 : ℂ) r).image_of_continuousOn
    (d.chart.continuousOn_symm.mono
      (sphere_subset_closedBall.trans (d.closedBall_subset_target hr)))

lemma center_mem_disc {r : ℝ} (hr : 0 < r) : p ∈ d.disc r :=
  ⟨0, mem_ball_self hr, d.symm_zero⟩

private lemma mem_symm_image_iff {s : Set ℂ} (hs : s ⊆ d.chart.target) {x : S} :
    x ∈ d.chart.symm '' s ↔ x ∈ d.chart.source ∧ d.chart x ∈ s :=
  ⟨fun ⟨_, hz, h⟩ ↦ h ▸ ⟨d.chart.map_target (hs hz), by rwa [d.chart.right_inv (hs hz)]⟩,
    fun ⟨hx, h⟩ ↦ ⟨d.chart x, h, d.chart.left_inv hx⟩⟩

lemma mem_disc_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.disc r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ < r := by
  rw [disc, d.mem_symm_image_iff (d.ball_subset_target hr), mem_ball_zero_iff]

lemma mem_closedDisc_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.closedDisc r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ ≤ r := by
  rw [closedDisc, d.mem_symm_image_iff (d.closedBall_subset_target hr), mem_closedBall_zero_iff]

lemma mem_circle_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.circle r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ = r := by
  rw [circle, d.mem_symm_image_iff (sphere_subset_closedBall.trans (d.closedBall_subset_target hr)),
    mem_sphere_zero_iff_norm]

lemma chart_eq_zero_iff {x : S} (hx : x ∈ d.chart.source) : d.chart x = 0 ↔ x = p :=
  ⟨fun h ↦ by rw [← d.chart.left_inv hx, h, d.symm_zero], fun h ↦ h ▸ d.map_center⟩

lemma closure_disc [T2Space S] {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    closure (d.disc r) = d.closedDisc r :=
  closure_image_ball_eq_image_closedBall hr0
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target hr2))

lemma frontier_disc [T2Space S] {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    frontier (d.disc r) = d.circle r := by
  rw [(d.isOpen_disc hr2).frontier_eq, d.closure_disc hr0 hr2]
  ext x
  simp only [Set.mem_sdiff, d.mem_closedDisc_iff hr2, d.mem_disc_iff hr2, d.mem_circle_iff hr2]
  grind

end Basic

end CoordDisc

theorem exists_coordDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (p : S) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ d : CoordDisc S p, d.closedDisc 2 ⊆ W := by
  let c := chartAt ℂ p
  have hp := mem_chart_source ℂ p
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.mp <|
    inter_mem ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds
      ((c.left_inv hp).symm ▸ hW)) (c.open_target.mem_nhds (c.map_source hp))
  let s : ℂ := ((r / 2 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  let a := ((Homeomorph.mulLeft₀ s hs0).trans (Homeomorph.addRight (c p))).symm
  let e := c.trans a.toOpenPartialHomeomorph
  have he_atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S :=
    e.mem_maximalAtlas_of_contMDiffOn_symm <|
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).comp
        ((by fun_prop : ContDiff ℂ 1 fun z ↦ s * z + c p).contMDiff.contMDiffOn.mono
          inter_subset_left) inter_subset_right
  have hmap {z} (hz : z ∈ closedBall (0 : ℂ) 2) : a.symm z ∈ closedBall (c p) r := by
    rw [mem_closedBall_iff_norm]
    simpa [a, s, abs_of_pos hr] using
      (by nlinarith [mem_closedBall_zero_iff.mp hz] : r / 2 * ‖z‖ ≤ r)
  exact ⟨⟨e, he_atlas, ⟨hp, trivial⟩, by simp [e, a, Homeomorph.addRight],
    fun _ hz ↦ ⟨trivial, (hrsub (hmap hz)).2⟩⟩, fun _ ⟨_, hz, h⟩ ↦ h ▸ (hrsub (hmap hz)).1⟩

theorem isPreconnected_compl_closedDiscrete {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] [ConnectedSpace S] {Z : Set S}
    (hZc : IsClosed Z) (hZd : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, V ∩ Z = {z}) :
    IsPreconnected (Zᶜ : Set S) :=
  TauCeti.isPreconnected_compl_of_isDiscrete hZc
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun z hz ↦
      let ⟨V, hV, hVZ⟩ := hZd z hz
      let ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.mp hV
      ⟨W, hWo, Set.ext fun _ ↦
        ⟨fun ⟨hW, hZ⟩ ↦ hVZ ▸ ⟨hWV hW, hZ⟩, fun h ↦ h ▸ ⟨hzW, hz⟩⟩⟩)
    fun x _ _ hU ↦ by
      obtain ⟨d, hdU⟩ := exists_coordDisc x hU
      have hsub : ball (0 : ℂ) 1 \ {0} ⊆ d.chart.target :=
        sdiff_subset.trans (d.ball_subset_target one_le_two)
      have himg : d.chart.symm '' (ball (0 : ℂ) 1 \ {0}) = d.disc 1 \ {x} := Set.ext fun y ↦ by
        simp only [d.mem_symm_image_iff hsub, Set.mem_sdiff, d.mem_disc_iff one_le_two,
          mem_ball_zero_iff, mem_singleton_iff, and_assoc]
        exact and_congr_right fun hy ↦ and_congr_right fun _ ↦ by rw [d.chart_eq_zero_iff hy]
      have hball : cexp '' {z : ℂ | z.re < 0} = ball (0 : ℂ) 1 \ {0} := Set.ext fun z ↦
        ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨by simpa [Complex.norm_exp] using hw, Complex.exp_ne_zero w⟩,
          fun ⟨h1, h0⟩ ↦ ⟨Complex.log z, by
            simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.mpr h0)
              (mem_ball_zero_iff.mp h1), Complex.exp_log h0⟩⟩
      exact ⟨d.disc 1, (d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos),
        (d.disc_subset_closedDisc 1).trans ((d.closedDisc_mono one_le_two).trans hdU),
        himg ▸ (hball ▸ IsConnected.image ⟨⟨-1, by simp⟩,
          (convex_halfSpace_re_lt 0).isPreconnected⟩
          _ Complex.continuous_exp.continuousOn).image _
          (d.chart.continuousOn_symm.mono hsub)⟩

theorem isPreconnected_compl_closedDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] [T2Space S] [ConnectedSpace S] {p : S} (d : CoordDisc S p)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    IsPreconnected ((d.closedDisc r)ᶜ : Set S) := by
  have hunion : ⋃ s : Ioo r 2, (d.disc s.val)ᶜ = (d.closedDisc r)ᶜ := Set.ext fun x ↦ by
    simp only [mem_iUnion, mem_compl_iff, Subtype.exists, exists_prop]
    refine ⟨fun ⟨s, hs, hxs⟩ hx ↦ hxs (image_mono (closedBall_subset_ball hs.1) hx), fun hx ↦ ?_⟩
    by_cases hxs : x ∈ d.chart.source
    · simp only [d.mem_closedDisc_iff hr2.le, hxs, true_and, not_le] at hx
      exact ⟨min ‖d.chart x‖ ((r + 2) / 2), ⟨by grind, by grind⟩,
        fun h ↦ by grind [(d.mem_disc_iff (by grind)).mp h]⟩
    · exact ⟨(r + 2) / 2, ⟨by grind, by grind⟩, fun h ↦ hxs (d.disc_subset_source (by grind) h)⟩
  exact hunion ▸ isPreconnected_iUnion
    ⟨d.chart.symm 2, mem_iInter.mpr fun ⟨s, _, hs2⟩ h ↦ by
      linarith [show (2 : ℝ) < s by
        simpa [d.chart.right_inv (d.closedBall_two_subset (show (2 : ℂ) ∈ closedBall 0 2 by simp))]
          using ((d.mem_disc_iff hs2.le).mp h).2]⟩
    fun ⟨s, hs1, hs2⟩ ↦ TauCeti.isPreconnected_compl_of_isPreconnected_frontier
      (d.isOpen_disc hs2.le) <| d.frontier_disc (hr0.trans hs1) hs2.le ▸
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 s).image _
          (d.chart.continuousOn_symm.mono
            (sphere_subset_closedBall.trans (d.closedBall_subset_target hs2.le)))

private lemma isOpen_symm_preimage {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S ℂ) {U : Set S} (hU : IsOpen U) :
    IsOpen (e.symm ⁻¹' U ∩ e.target) := by
  rw [inter_comm]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hU

private def poissonExt (g : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ < r then TauCeti.planarPoissonIntegral g 0 r w else g w

private lemma poisson_ball {g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContinuousOn g (closedBall 0 r)) :
    HarmonicOnNhd (poissonExt g r) (ball 0 r) ∧ ContinuousOn (poissonExt g r) (closedBall 0 r) := by
  have habs := abs_of_pos hr
  have hgs : ContinuousOn g (sphere (0 : ℂ) |r|) := habs.symm ▸ hg.mono sphere_subset_closedBall
  have hH : HarmonicOnNhd (poissonExt g r) (ball 0 r) := fun z hz ↦
    (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      ite_eq_left (mem_ball_zero_iff.mp hw)).2 <|
      TauCeti.harmonicOnNhd_planarPoissonIntegral hgs.circleIntegrable' z
        (habs.symm ▸ Set.disjoint_right.mp sphere_disjoint_ball hz)
  refine ⟨hH, fun z hz ↦ ?_⟩
  by_cases hlt : ‖z‖ < r
  · exact (hH.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).continuousWithinAt
  · rw [← inter_union_sdiff (closedBall 0 r) (ball 0 r), continuousWithinAt_union]
    refine ⟨?_, ((hg z hz).mono sdiff_subset).congr
      (fun _ hw ↦ ite_eq_right (mt mem_ball_zero_iff.mpr hw.2)) (ite_eq_right hlt)⟩
    rw [ContinuousWithinAt, poissonExt, ite_eq_right hlt]
    exact ((TauCeti.tendsto_planarPoissonIntegral hgs <| by
      rw [habs, mem_sphere_zero_iff_norm]
      exact (mem_closedBall_zero_iff.mp hz).antisymm (not_lt.mp hlt)).mono_left <|
      nhdsWithin_mono _ (habs.symm ▸ inter_subset_right)).congr' <|
      eventually_of_mem self_mem_nhdsWithin fun _ hw ↦
        (ite_eq_left (mem_ball_zero_iff.mp hw.2)).symm

section SurfaceHarmonic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Harmonic in every chart on `U`. -/
def SurfaceHarmonicOn (u : S → ℝ) (U : Set S) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S, HarmonicOnNhd (u ∘ e.symm) (e.symm ⁻¹' U ∩ e.target)

/-- Continuous and subharmonic in every chart on `U`. -/
def SurfaceSubharmonicOn (u : S → ℝ) (U : Set S) : Prop :=
  ContinuousOn u U ∧
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
      TauCeti.SubharmonicOn (u ∘ e.symm) (e.symm ⁻¹' U ∩ e.target)

lemma SurfaceHarmonicOn.mono {u : S → ℝ} {U V : Set S} (hu : SurfaceHarmonicOn u U) (hVU : V ⊆ U) :
    SurfaceHarmonicOn u V :=
  fun e he ↦ (hu e he).mono (inter_subset_inter_left _ (preimage_mono hVU))

lemma SurfaceSubharmonicOn.mono {u : S → ℝ} {U V : Set S} (hu : SurfaceSubharmonicOn u U)
    (hVU : V ⊆ U) : SurfaceSubharmonicOn u V :=
  ⟨hu.1.mono hVU, fun e he ↦ (hu.2 e he).mono (inter_subset_inter_left _ (preimage_mono hVU))⟩

lemma surfaceHarmonicOn_const (c : ℝ) (U : Set S) : SurfaceHarmonicOn (fun _ : S ↦ c) U :=
  fun _ _ ↦ harmonicOnNhd_const c

lemma SurfaceHarmonicOn.add {u v : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) (hv : SurfaceHarmonicOn v U) : SurfaceHarmonicOn (u + v) U :=
  fun e he ↦ (hu e he).add (hv e he)

lemma SurfaceHarmonicOn.sub {u v : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) (hv : SurfaceHarmonicOn v U) : SurfaceHarmonicOn (u - v) U :=
  fun e he ↦ (hu e he).sub (hv e he)

lemma SurfaceHarmonicOn.neg {u : S → ℝ} {U : Set S} (hu : SurfaceHarmonicOn u U) :
    SurfaceHarmonicOn (-u) U :=
  fun e he ↦ (hu e he).neg

lemma SurfaceHarmonicOn.const_smul {u : S → ℝ} {U : Set S} (hu : SurfaceHarmonicOn u U) (c : ℝ) :
    SurfaceHarmonicOn (c • u) U :=
  fun e he ↦ (hu e he).const_smul (c := c)

lemma SurfaceSubharmonicOn.const_smul {u : S → ℝ} {U : Set S}
    (hu : SurfaceSubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    SurfaceSubharmonicOn (c • u) U :=
  ⟨hu.1.const_smul c, fun e he ↦ (hu.2 e he).const_smul hc⟩

lemma SurfaceHarmonicOn.congr {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceHarmonicOn u U) (huv : EqOn v u U) : SurfaceHarmonicOn v U :=
  fun e he z hz ↦ (harmonicAt_congr_nhds <|
    eventually_of_mem ((isOpen_symm_preimage e hU).mem_nhds hz) fun _ hw ↦ huv hw.1).2
    (hu e he z hz)

lemma SurfaceSubharmonicOn.congr {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (huv : EqOn v u U) : SurfaceSubharmonicOn v U :=
  ⟨hu.1.congr huv, fun e he ↦ (hu.2 e he).congr (isOpen_symm_preimage e hU) fun _ hw ↦ huv hw.1⟩

lemma SurfaceSubharmonicOn.sup {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hv : SurfaceSubharmonicOn v U) :
    SurfaceSubharmonicOn (u ⊔ v) U :=
  ⟨hu.1.sup hv.1, fun e he ↦ (hu.2 e he).sup (hv.2 e he) (isOpen_symm_preimage e hU)⟩

theorem surfaceHarmonicOn_of_locally {u : S → ℝ} {U : Set S}
    (hloc : ∀ x ∈ U, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
      x ∈ e.source ∧ HarmonicAt (u ∘ e.symm) (e x)) :
    SurfaceHarmonicOn u U := fun e he z hz ↦
  let ⟨e', he', hx', hh'⟩ := hloc (e.symm z) hz.1
  (harmonicAt_congr_nhds (f₂ := (u ∘ e'.symm) ∘ (e' ∘ e.symm)) <|
    eventually_of_mem ((e.symm.trans e').open_source.mem_nhds ⟨hz.2, hx'⟩) fun w hw ↦ by
      simp only [comp_apply, e'.left_inv (show e.symm w ∈ e'.source from hw.2)]).2 <|
    harmonicAt_comp_analyticAt hh' <| by
      simpa [e.right_inv hz.2] using TauCeti.analyticAt_symm_trans he he' (e.map_target hz.2) hx'

theorem surfaceSubharmonicOn_of_locally {u : S → ℝ} {U : Set S}
    (hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
        V ⊆ e.source ∧ TauCeti.SubharmonicOn (u ∘ e.symm) (e '' V)) :
    SurfaceSubharmonicOn u U :=
  ⟨continuousOn_of_locally_continuousOn fun x hx ↦
    let ⟨V, hVo, hxV, _, e, _, hVe, hsub⟩ := hloc x hx
    ⟨V, hVo, hxV, (hsub.continuousOn.comp (e.continuousOn.mono (inter_subset_right.trans hVe))
      fun y hy ↦ ⟨y, hy.2, rfl⟩).congr fun _ hy ↦ by simp [e.left_inv (hVe hy.2)]⟩,
  fun e he ↦ TauCeti.subharmonicOn_of_locally_subharmonicOn fun z hz ↦ by
    obtain ⟨V, hVo, hxV, _, e', he', hVe', hsub'⟩ := hloc (e.symm z) hz.1
    let W := e.symm ⁻¹' V ∩ e.target
    have hWo := isOpen_symm_preimage e hVo
    exact ⟨W, hWo, ⟨hxV, hz.2⟩, ((subharmonicOn_comp_biholomorph
      (TauCeti.differentiableOn_symm_trans he he') hWo (fun _ hw ↦ ⟨hw.2, hVe' hw.1⟩)
      (show MapsTo (e.symm.trans e') W (e' '' V) from fun w hw ↦ ⟨e.symm w, hw.1, rfl⟩)
      hsub').congr hWo fun _ hw ↦ by
        simp only [comp_apply, OpenPartialHomeomorph.trans_apply,
          e'.left_inv (hVe' hw.1)]).mono inter_subset_right⟩⟩

variable [IsManifold 𝓘(ℂ) 1 S]

lemma SurfaceHarmonicOn.continuousOn {u : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) : ContinuousOn u U :=
  continuousOn_of_locally_continuousOn fun x _ ↦
    let c := chartAt ℂ x
    ⟨c.source, c.open_source, mem_chart_source ℂ x,
      ((hu c (IsManifold.chart_mem_maximalAtlas x)).continuousOn.comp
        (c.continuousOn.mono inter_subset_right) fun _ hy ↦
          ⟨by simpa [c.left_inv hy.2] using hy.1, c.map_source hy.2⟩).congr
        fun _ hy ↦ by simp [c.left_inv hy.2]⟩

lemma SurfaceHarmonicOn.subharmonicOn {u : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) : SurfaceSubharmonicOn u U :=
  ⟨hu.continuousOn, fun e he ↦ (hu e he).subharmonicOn⟩

lemma SurfaceSubharmonicOn.sub_harmonicOn {u h : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hh : SurfaceHarmonicOn h U) :
    SurfaceSubharmonicOn (u - h) U :=
  ⟨hu.1.sub hh.continuousOn, fun e he ↦
    (hu.2 e he).sub_harmonicOnNhd (hh e he) (isOpen_symm_preimage e hU)⟩

theorem surfaceSubharmonicOn_of_open_cover {u : S → ℝ} {U : Set S}
    (hcov : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SurfaceSubharmonicOn u V) :
    SurfaceSubharmonicOn u U := surfaceSubharmonicOn_of_locally fun x hx ↦
  let ⟨V, hVo, hxV, hVU, hsub⟩ := hcov x hx
  let c := chartAt ℂ x
  ⟨V ∩ c.source, hVo.inter c.open_source, ⟨hxV, mem_chart_source ℂ x⟩,
    inter_subset_left.trans hVU, c, IsManifold.chart_mem_maximalAtlas x, inter_subset_right,
    (hsub.2 c (IsManifold.chart_mem_maximalAtlas x)).mono fun _ ⟨_, ⟨h1, h2⟩, h3⟩ ↦
      h3 ▸ ⟨by simpa [c.left_inv h2] using h1, c.map_source h2⟩⟩

theorem surfaceHarmonicOn_of_open_cover {u : S → ℝ} {U : Set S}
    (hcov : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SurfaceHarmonicOn u V) :
    SurfaceHarmonicOn u U := surfaceHarmonicOn_of_locally fun x hx ↦
  let ⟨_, _, hxV, _, hh⟩ := hcov x hx
  let c := chartAt ℂ x
  ⟨c, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x,
    hh c (IsManifold.chart_mem_maximalAtlas x) (c x)
      ⟨by simpa [c.left_inv (mem_chart_source ℂ x)] using hxV,
        c.map_source (mem_chart_source ℂ x)⟩⟩

theorem surfaceSubharmonicOn_norm_of_mdifferentiableOn {f : S → ℂ} {U : Set S} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    SurfaceSubharmonicOn (fun x ↦ ‖f x‖) U := surfaceSubharmonicOn_of_locally fun x hx ↦
  let c := chartAt ℂ x
  have hopen := c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right
  ⟨U ∩ c.source, hU.inter c.open_source, ⟨hx, mem_chart_source ℂ x⟩, inter_subset_left, c,
    IsManifold.chart_mem_maximalAtlas x, inter_subset_right,
    subharmonicOn_norm_of_analyticOnNhd hopen <| DifferentiableOn.analyticOnNhd
      (fun _ ⟨y, ⟨hyU, hyc⟩, h⟩ ↦ h ▸ (mdifferentiableAt_iff_differentiableAt.mp
        (((by rw [c.left_inv hyc]; exact (hf y hyU).mdifferentiableAt (hU.mem_nhds hyU) :
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (c.symm (c y)))).comp (c y)
          (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x)
            (c.map_source hyc)))).differentiableWithinAt) hopen⟩

theorem SurfaceSubharmonicOn.eqOn_const_of_isMaxOn {u : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : SurfaceSubharmonicOn u U)
    {x₀ : S} (hx₀ : x₀ ∈ U) (hmax : ∀ x ∈ U, u x ≤ u x₀) :
    ∀ x ∈ U, u x = u x₀ := by
  have hEo : IsOpen {x ∈ U | u x = u x₀} := isOpen_iff_mem_nhds.mpr fun y ⟨hyU, hyM⟩ ↦ by
    obtain ⟨d, hdU⟩ := exists_coordDisc y (hU.mem_nhds hyU)
    refine mem_of_superset ((d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos))
      fun x hx ↦ ⟨(d.disc_subset_closedDisc 1).trans ((d.closedDisc_mono one_le_two).trans hdU) hx,
        ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ hyM
    · have ⟨hxs, hρ1⟩ := (d.mem_disc_iff one_le_two).mp hx
      let z := d.chart x
      have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ hxy ((d.chart_eq_zero_iff hxs).mp h)
      have hcb : closedBall (0 : ℂ) ‖z‖ ⊆ d.chart.symm ⁻¹' U ∩ d.chart.target := fun w hw ↦
        let hw2 := closedBall_subset_closedBall (by linarith) hw
        ⟨hdU ⟨w, hw2, rfl⟩, d.closedBall_two_subset hw2⟩
      have hvc := (hu.2 d.chart d.mem_atlas).continuousOn.mono hcb
      have ⟨hH, hHc⟩ := poisson_ball hρ0 hvc
      set H := poissonExt (u ∘ d.chart.symm) ‖z‖
      have hHv : ∀ w ∈ sphere (0 : ℂ) ‖z‖, H w = (u ∘ d.chart.symm) w :=
        fun _ hw ↦ ite_eq_right (mem_sphere_zero_iff_norm.mp hw).not_lt
      have hHle : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, H w ≤ u x₀ :=
        hH.subharmonicOn.le_of_le_sphere hHc (harmonicOnNhd_const _) continuousOn_const
          fun w hw ↦ hHv w hw ▸ hmax _ (hcb (sphere_subset_closedBall hw)).1
      have hH0 : H 0 = u x₀ := (hHle 0 (mem_closedBall_self hρ0.le)).antisymm <| by
        simpa [hyM] using ((hu.2 d.chart d.mem_atlas).mono
          (ball_subset_closedBall.trans hcb)).le_of_le_sphere hvc hH hHc
          (fun _ hw ↦ (hHv _ hw).ge) 0 (mem_closedBall_self hρ0.le)
      have hHconst := (TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball
        (mem_ball_self hρ0) isPreconnected_ball hH fun w hw ↦
          (hHle w (ball_subset_closedBall hw)).trans_eq hH0.symm).of_subset_closure hHc
        continuousOn_const ball_subset_closedBall (closure_ball (0 : ℂ) hρ0.ne').ge
      simpa [H, poissonExt, z, d.chart.left_inv hxs, hH0] using
        hHconst (mem_closedBall_zero_iff.mpr le_rfl)
  exact (isPreconnected_iff_subset_of_disjoint.mp hUc {x ∈ U | u x = u x₀} {x ∈ U | u x < u x₀}
    hEo (hu.1.isOpen_inter_preimage hU isOpen_Iio)
    (fun x hx ↦ (hmax x hx).eq_or_lt.imp (And.intro hx) (And.intro hx))
    (eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨_, h1⟩, _, h2⟩ ↦ h2.ne h1)).elim
    (fun h x hx ↦ (h hx).2) fun h ↦ absurd (h hx₀).2 (lt_irrefl _)

theorem SurfaceHarmonicOn.eqOn_const_of_isMinOn {u : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : SurfaceHarmonicOn u U)
    {x₀ : S} (hx₀ : x₀ ∈ U) (hmin : ∀ x ∈ U, u x₀ ≤ u x) :
    ∀ x ∈ U, u x = u x₀ :=
  fun x hx ↦ neg_inj.mp <| hu.neg.subharmonicOn.eqOn_const_of_isMaxOn hU hUc hx₀
    (fun y hy ↦ neg_le_neg (hmin y hy)) x hx

/-- Harmonic lift of `v` on `d.disc 1`. -/
def discLift {p : S} (d : CoordDisc S p) (v : S → ℝ) (x : S) : ℝ :=
  @dite _ (x ∈ d.disc 1) (Classical.propDecidable _)
    (fun _ ↦ TauCeti.planarPoissonIntegral (v ∘ d.chart.symm) 0 1 (d.chart x))
    (fun _ ↦ v x)

lemma discLift_eq_of_mem {p : S} (d : CoordDisc S p) (v : S → ℝ) {x : S} (hx : x ∈ d.disc 1) :
    discLift d v x = TauCeti.planarPoissonIntegral (v ∘ d.chart.symm) 0 1 (d.chart x) :=
  dite_eq_left hx

lemma discLift_eq_of_notMem {p : S} (d : CoordDisc S p) (v : S → ℝ) {x : S} (hx : x ∉ d.disc 1) :
    discLift d v x = v x :=
  dite_eq_right hx

private lemma continuousOn_sphere_comp {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    ContinuousOn (v ∘ d.chart.symm) (sphere (0 : ℂ) |(1 : ℝ)|) := by
  rw [abs_one]
  exact hv.comp (d.chart.continuousOn_symm.mono
    (sphere_subset_closedBall.trans (d.closedBall_subset_target one_le_two)))
    fun z hz ↦ ⟨z, hz, rfl⟩

private lemma discLift_harmonicOn_ball {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    HarmonicOnNhd (discLift d v ∘ d.chart.symm) (ball (0 : ℂ) 1) := fun z hz ↦
  (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
    simp only [comp_apply, discLift_eq_of_mem d v ⟨w, hw, rfl⟩,
      d.chart.right_inv (d.ball_subset_target one_le_two hw)]).2 <|
    TauCeti.harmonicOnNhd_planarPoissonIntegral (continuousOn_sphere_comp d hv).circleIntegrable'
      z (by rw [abs_one]; exact Set.disjoint_right.mp sphere_disjoint_ball hz)

lemma discLift_harmonicOn {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    SurfaceHarmonicOn (discLift d v) (d.disc 1) :=
  surfaceHarmonicOn_of_locally fun _ hx ↦
    ⟨d.chart, d.mem_atlas, d.disc_subset_source one_le_two hx,
      discLift_harmonicOn_ball d hv _
        (mem_ball_zero_iff.mpr ((d.mem_disc_iff one_le_two).mp hx).2)⟩

lemma continuousOn_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ} {U : Set S}
    (hv : ContinuousOn v U) (hsub : d.closedDisc 1 ⊆ U) :
    ContinuousOn (discLift d v) U := by
  have hP := (poisson_ball one_pos <| hv.comp
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target one_le_two))
    fun z hz ↦ hsub ⟨z, hz, rfl⟩).2
  refine (@ContinuousOn.if _ _ _ _ _ _ _ (fun x ↦ x ∈ d.disc 1) (fun _ ↦ Classical.propDecidable _)
    (fun x hx ↦ ?_)
    ((hP.comp (d.chart.continuousOn.mono (d.closedDisc_subset_source one_le_two)) fun _ hx ↦
      mem_closedBall_zero_iff.mpr ((d.mem_closedDisc_iff one_le_two).mp hx).2).mono <| by
      simpa only [ofPred_mem_eq, d.closure_disc one_pos one_le_two] using inter_subset_right)
    (hv.mono inter_subset_left)).congr fun x _ ↦ by
      by_cases h : x ∈ d.disc 1
      · simp [discLift_eq_of_mem d v h, h, poissonExt, ((d.mem_disc_iff one_le_two).mp h).2]
      · simp [discLift_eq_of_notMem d v h, h]
  have ⟨hxs, hxn⟩ := (d.mem_circle_iff one_le_two).mp (d.frontier_disc one_pos one_le_two ▸ hx.2)
  simp [poissonExt, hxn, d.chart.left_inv hxs]

lemma le_discLift {p : S} (d : CoordDisc S p) {v : S → ℝ} {U : Set S}
    (hv : SurfaceSubharmonicOn v U) (hsub : d.closedDisc 1 ⊆ U) (x : S) :
    v x ≤ discLift d v x := by
  by_cases hx : x ∈ d.disc 1
  · have hcb : closedBall (0 : ℂ) 1 ⊆ d.chart.symm ⁻¹' U ∩ d.chart.target := fun z hz ↦
      ⟨hsub ⟨z, hz, rfl⟩, d.closedBall_subset_target one_le_two hz⟩
    have ⟨hxs, hxn⟩ := (d.mem_disc_iff one_le_two).mp hx
    have hvc := (hv.2 d.chart d.mem_atlas).continuousOn.mono hcb
    have ⟨hH, hHc⟩ := poisson_ball one_pos hvc
    simpa [discLift_eq_of_mem d v hx, poissonExt, hxn, d.chart.left_inv hxs] using
      ((hv.2 d.chart d.mem_atlas).mono (ball_subset_closedBall.trans hcb)).le_of_le_sphere
        hvc hH hHc (fun _ hz ↦ by simp [poissonExt, (mem_sphere_zero_iff_norm.mp hz).not_lt])
        (d.chart x) (ball_subset_closedBall (mem_ball_zero_iff.mpr hxn))
  · rw [discLift_eq_of_notMem d v hx]

lemma discLift_mono {p : S} (d : CoordDisc S p) {u v : S → ℝ}
    (hu : ContinuousOn u (d.circle 1)) (hv : ContinuousOn v (d.circle 1))
    (huv : ∀ x, u x ≤ v x) (x : S) : discLift d u x ≤ discLift d v x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d u hx, discLift_eq_of_mem d v hx]
    exact TauCeti.planarPoissonIntegral_mono (continuousOn_sphere_comp d hu).circleIntegrable'
      (continuousOn_sphere_comp d hv).circleIntegrable'
      (by rw [abs_one, mem_ball_zero_iff]; exact ((d.mem_disc_iff one_le_two).mp hx).2)
      fun _ _ ↦ huv _
  · rw [discLift_eq_of_notMem d u hx, discLift_eq_of_notMem d v hx]; exact huv x

lemma surfaceSubharmonicOn_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ}
    {U : Set S} (hU : IsOpen U) (hv : SurfaceSubharmonicOn v U) (hsub : d.closedDisc 1 ⊆ U) :
    SurfaceSubharmonicOn (discLift d v) U :=
  have hcont := continuousOn_discLift d hv.1 hsub
  ⟨hcont, fun e he ↦
    have hce : ContinuousOn (discLift d v ∘ e.symm) (e.symm ⁻¹' U ∩ e.target) :=
      hcont.comp (e.continuousOn_symm.mono inter_subset_right) fun _ hz ↦ hz.1
    ⟨hce, fun z hz ↦ by
      by_cases hzD : e.symm z ∈ d.disc 1
      · exact ((discLift_harmonicOn d (hv.1.mono ((d.circle_subset_closedDisc 1).trans hsub))
          e he).subharmonicOn).frequently_le_setAverage z ⟨hzD, hz.2⟩
      · exact (hv.2 e he).frequently_le_setAverage_of_le (isOpen_symm_preimage e hU) hce
          (fun w _ ↦ le_discLift d hv hsub (e.symm w)) hz (discLift_eq_of_notMem d v hzD)⟩⟩

/-- Supremum of a Perron family. -/
def perronSup (ℱ : Set (S → ℝ)) (x : S) : ℝ :=
  sSup ((fun v ↦ v x) '' ℱ)

theorem perron_dichotomy {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U)
    {ℱ : Set (S → ℝ)} (hne : ℱ.Nonempty)
    (hsub : ∀ v ∈ ℱ, SurfaceSubharmonicOn v U)
    (hsup : ∀ v ∈ ℱ, ∀ w ∈ ℱ, v ⊔ w ∈ ℱ)
    (hlift : ∀ v ∈ ℱ, ∀ (p : S) (d : CoordDisc S p), d.closedDisc 1 ⊆ U → discLift d v ∈ ℱ) :
    ((∀ x ∈ U, BddAbove ((fun v ↦ v x) '' ℱ)) ∧ SurfaceHarmonicOn (perronSup ℱ) U) ∨
      (∀ x ∈ U, ¬ BddAbove ((fun v ↦ v x) '' ℱ)) := by
  let P (x : S) := BddAbove ((fun v ↦ v x) '' ℱ)
  have hps {v : ℕ → S → ℝ} (hv : ∀ n, v n ∈ ℱ) (n : ℕ) : partialSups v n ∈ ℱ :=
    (partialSups_apply v n) ▸ Finset.sup'_induction _ _ hsup fun i _ ↦ hv i
  have hc {p : S} {d : CoordDisc S p} (hdU : d.closedDisc 1 ⊆ U) {f} (hf : f ∈ ℱ) :=
    (hsub f hf).1.mono ((d.circle_subset_closedDisc 1).trans hdU)
  have hlift_seq {p : S} {d : CoordDisc S p} (hdU : d.closedDisc 1 ⊆ U) {w : ℕ → S → ℝ}
      (hw : ∀ n, w n ∈ ℱ) (hm : Monotone w) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
      (hb : P (d.chart.symm z₀)) :
      (∀ z ∈ ball (0 : ℂ) 1, BddAbove (range fun n ↦ discLift d (w n) (d.chart.symm z))) ∧
      HarmonicOnNhd (fun z ↦ ⨆ n, discLift d (w n) (d.chart.symm z)) (ball (0 : ℂ) 1) :=
    let hF n := discLift_harmonicOn_ball d (hc hdU (hw n))
    let hM _ _ _ _ h := discLift_mono d (hc hdU (hw _)) (hc hdU (hw _)) (fun y ↦ hm h y) _
    let ⟨M, hM'⟩ := hb
    let hB : BddAbove (range fun n ↦ discLift d (w n) (d.chart.symm z₀)) :=
      ⟨M, forall_mem_range.mpr fun n ↦ hM' ⟨_, hlift _ (hw n) p d hdU, rfl⟩⟩
    ⟨fun _ hz ↦ ((TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone isOpen_ball
        isPreconnected_ball hF hM hz₀ hB).tendsto_at hz).bddAbove_range,
      TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball isPreconnected_ball hF hM hz₀ hB⟩
  have hdisc_bdd {p : S} (d : CoordDisc S p) (hdU : d.closedDisc 1 ⊆ U) {z₁ z₂ : ℂ}
      (h₁ : z₁ ∈ ball (0 : ℂ) 1) (h₂ : z₂ ∈ ball (0 : ℂ) 1)
      (hb : P (d.chart.symm z₁)) : P (d.chart.symm z₂) := by
    by_contra hnot
    choose v hv hvn using show ∀ n : ℕ, ∃ v ∈ ℱ, (n : ℝ) ≤ v (d.chart.symm z₂) from fun n ↦
      let ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hnot n; ⟨v, hv, hlt.le⟩
    obtain ⟨M, hM⟩ := (hlift_seq hdU (hps hv) (partialSups v).monotone h₁ hb).1 _ h₂
    obtain ⟨n, hn⟩ := exists_nat_gt M
    exact hn.not_ge <| (hvn n).trans ((le_partialSups v n _).trans
      ((le_discLift d (hsub _ (hps hv n)) hdU _).trans (hM ⟨n, rfl⟩)))
  have hopen {Q : S → Prop} (hQ : ∀ (p : S) (d : CoordDisc S p), d.closedDisc 1 ⊆ U → Q p →
      ∀ z ∈ ball (0 : ℂ) 1, Q (d.chart.symm z)) : IsOpen {x ∈ U | Q x} :=
    isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hxQ⟩ ↦ by
      obtain ⟨d, hdU⟩ := exists_coordDisc x (hU.mem_nhds hxU)
      have hd1 := (d.closedDisc_mono one_le_two).trans hdU
      exact mem_of_superset ((d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos))
        fun _ ⟨z, hz, h⟩ ↦ h ▸ ⟨(d.disc_subset_closedDisc 1).trans hd1 ⟨z, hz, rfl⟩,
          hQ x d hd1 hxQ z hz⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases isPreconnected_iff_subset_of_disjoint.mp hUc {x ∈ U | P x} {x ∈ U | ¬ P x}
      (hopen fun _ d hd1 hp _ hz ↦ hdisc_bdd d hd1 h0 hz (by simpa using hp))
      (hopen fun _ d hd1 hp _ hz hbz ↦ hp (by simpa using hdisc_bdd d hd1 hz h0 hbz))
      (fun x hx ↦ (em (P x)).imp (And.intro hx) (And.intro hx))
      (eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨_, h1⟩, _, h2⟩ ↦ h2 h1) with h1 | h2
  · refine .inl ⟨fun x hx ↦ (h1 hx).2, surfaceHarmonicOn_of_locally fun p hp ↦ ?_⟩
    obtain ⟨d, hdU⟩ := exists_coordDisc p (hU.mem_nhds hp)
    have hd1 := (d.closedDisc_mono one_le_two).trans hdU
    obtain ⟨s, -, hs_tend, hs_mem⟩ := exists_seq_tendsto_sSup (hne.image fun v ↦ v p) (h1 hp).2
    choose v hv hvp using hs_mem
    let w := partialSups v
    have hw := hps hv
    let W (z : ℂ) : ℝ := ⨆ n, discLift d (w n) (d.chart.symm z)
    have ⟨hW_t, hW_h⟩ := hlift_seq hd1 hw w.monotone h0 (by simpa using (h1 hp).2)
    have hle_p {u : ℕ → S → ℝ} (hu : ∀ n, u n ∈ ℱ) {z} (hz : z ∈ ball (0 : ℂ) 1) :
        (⨆ n, discLift d (u n) (d.chart.symm z)) ≤ perronSup ℱ (d.chart.symm z) :=
      ciSup_le fun n ↦ le_csSup (h1 ((d.disc_subset_closedDisc 1).trans hd1 ⟨z, hz, rfl⟩)).2
        ⟨_, hlift _ (hu n) p d hd1, rfl⟩
    have hW0 : W 0 = perronSup ℱ p :=
      le_antisymm (by simpa [W] using hle_p hw h0) <|
        le_of_tendsto' hs_tend fun n ↦ (hvp n).symm ▸ (le_partialSups v n p).trans
          ((le_discLift d (hsub _ (hw n)) hd1 p).trans <| by simpa [W] using le_ciSup (hW_t _ h0) n)
    have hW_eq : ∀ z ∈ ball (0 : ℂ) 1, perronSup ℱ (d.chart.symm z) = W z := fun z hz ↦ by
      refine le_antisymm (csSup_le (hne.image _) ?_) (hle_p hw hz)
      rintro _ ⟨v', hv', rfl⟩
      let w' n := w n ⊔ v'
      have hw' n : w' n ∈ ℱ := hsup _ (hw n) _ hv'
      let W' (y : ℂ) : ℝ := ⨆ n, discLift d (w' n) (d.chart.symm y)
      have ⟨hW'_t, hW'_h⟩ := hlift_seq hd1 hw'
        (fun _ _ h q ↦ sup_le_sup_right (w.monotone h q) _) h0 (by simpa using (h1 hp).2)
      have hWW' {y} (hy : y ∈ ball (0 : ℂ) 1) : W y ≤ W' y :=
        ciSup_mono (hW'_t _ hy) fun n ↦
          discLift_mono d (hc hd1 (hw n)) (hc hd1 (hw' n)) (fun _ ↦ le_sup_left) _
      have hW0eq : W 0 = W' 0 := (hWW' h0).antisymm (hW0.symm ▸ by simpa [W'] using hle_p hw' h0)
      have heq0 : W z = W' z := by
        have h := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball h0
          isPreconnected_ball (hW_h.sub hW'_h) (fun y hy ↦ by
            change W y - W' y ≤ W 0 - W' 0; linarith [hWW' hy, hW0eq]) hz
        change W z - W' z = W 0 - W' 0 at h; linarith
      exact ((le_sup_right.trans (le_discLift d (hsub _ (hw' 0)) hd1 _)).trans
        (le_ciSup (hW'_t _ hz) 0)).trans_eq heq0.symm
    refine ⟨d.chart, d.mem_atlas, d.mem_source, ?_⟩
    rw [d.map_center]
    exact (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds h0) hW_eq).2 (hW_h 0 h0)
  · exact .inr fun x hx ↦ (h2 hx).2

end SurfaceHarmonic

end Complex.Uniformization

end

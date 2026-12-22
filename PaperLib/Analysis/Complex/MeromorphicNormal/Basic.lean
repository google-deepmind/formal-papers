/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeromorphicNormal.ChordalMetric
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Chordal Hurwitz Theorems and Normal Families of Meromorphic Functions

This module re-exports `PaperLib.Analysis.Complex.MeromorphicNormal.ChordalMetric` and proves
that chordally locally uniform limits of holomorphic maps `ℂ → OnePoint ℂ` are holomorphic,
establishes chordal Hurwitz theorems (for finite values, poles, omitted-value dichotomies, and
zero multiplicities), and develops the theory of normal meromorphic families and sequences on open
planar sets together with concrete convergence and non-normality witnesses.

## Main declarations

* `Complex.differentiableOn_affineChart_comp`, `Complex.differentiableOn_inv_affineChart_comp`,
  `Complex.TendstoChordallyOn.mdifferentiableOn`,
  `Complex.eqOn_const_of_mdifferentiableOn_of_eventuallyEq`: chart holomorphy, holomorphy of
  chordal limits, and the identity theorem for maps `ℂ → OnePoint ℂ` on preconnected open sets.
* `Complex.TendstoChordallyOn.eventually_exists_eq_coe`,
  `Complex.TendstoChordallyOn.eventually_exists_eq_infty`,
  `Complex.TendstoChordallyOn.eventually_exists_eq`,
  `Complex.TendstoChordallyOn.forall_ne_or_forall_eq`,
  `Complex.TendstoChordallyOn.forall_ne_infty_or_forall_eq_infty`: chordal Hurwitz theorems for
  finite values, poles, and omitted values.
* `Complex.hurwitz_analyticOrderNatAt_ge`, `Complex.hurwitz_analyticOrderAt_ge`,
  `Complex.TendstoChordallyOn.analyticOrderAt_affineChart_ge`,
  `Complex.TendstoChordallyOn.analyticOrderNatAt_affineChart_ge`: Hurwitz zero-multiplicity
  theorems for Euclidean and chordal limits.
* `Complex.IsNormalMeromorphicOn`, `Complex.IsNormalMeromorphicSeqOn`,
  `Complex.IsNormalMeromorphicAt`, `Complex.IsNormalMeromorphicSeqAt`,
  `Complex.isNormalMeromorphicSeqOn_iff_setOn`,
  `Complex.isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt`,
  `Complex.tendstoChordallyOn_natCast_infty`,
  `Complex.not_isNormalMeromorphicAt_range_natCast_mul`: normal meromorphic families and sequences,
  locality on open planar sets, and concrete witnesses.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979.
* J. L. Schiff, *Normal Families*, Universitext, Springer, 1993.
* L. Zalcman, *Normal families: new perspectives*, Bull. Amer. Math. Soc. (N.S.) **35** (1998),
  215–230.
* Shahar Nevo, Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*,
  arXiv:1111.0841 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold

namespace Complex

/-! ### Section 1: Holomorphy of chordal limits and chordal Hurwitz theorems -/

section ChordalHolomorphyAndHurwitz

private lemma mdifferentiableOn_recipSphere_comp {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ recipSphere (f z)) D := fun z hz ↦
  ((mdifferentiable_recipSphere (f z)).comp z
    ((hf z hz).mdifferentiableAt (hD.mem_nhds hz))).mdifferentiableWithinAt

/-- A holomorphic map `f : ℂ → OnePoint ℂ` on an open set `U` that avoids `∞` on `U` is complex
differentiable on `U` when read in `OnePoint.affineChart`. -/
theorem differentiableOn_affineChart_comp {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hfin : ∀ z ∈ U, f z ≠ ∞) :
    DifferentiableOn ℂ (fun z ↦ OnePoint.affineChart (f z)) U := by
  intro z hz
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := (hf z hz).mdifferentiableAt (hU.mem_nhds hz)
  have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ f) z :=
    ((OnePoint.mdifferentiableAt_iff_of_ne_infty (hfin z hz)).mp hmd).2
  exact (mdifferentiableAt_iff_differentiableAt.mp haff).differentiableWithinAt

/-- A holomorphic map `f : ℂ → OnePoint ℂ` on an open set `U` that avoids `0` on `U` has complex
differentiable reciprocal `z ↦ (OnePoint.affineChart (f z))⁻¹` on `U`. -/
theorem differentiableOn_inv_affineChart_comp {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hne : ∀ z ∈ U, f z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    DifferentiableOn ℂ (fun z ↦ (OnePoint.affineChart (f z))⁻¹) U := by
  have hrec := mdifferentiableOn_recipSphere_comp hU hf
  have hfin : ∀ z ∈ U, recipSphere (f z) ≠ ∞ := fun z hz ↦ by simp [hne z hz]
  simpa only [affineChart_recipSphere_eq_inv] using
    differentiableOn_affineChart_comp hU hrec hfin

private lemma exists_closedBall_affineChart_limit {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D U : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) (hG_cont : ContinuousOn G D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hGz₀ : G z₀ ≠ ∞) (hU : U ∈ 𝓝 z₀) :
    ∃ δ > 0, closedBall z₀ δ ⊆ D ∩ U ∧
      (∀ z ∈ closedBall z₀ δ, G z ≠ ∞) ∧
      (∀ᶠ i in l, ∀ z ∈ closedBall z₀ δ, F i z ≠ ∞) ∧
      (∀ᶠ i in l, DifferentiableOn ℂ (fun z ↦ OnePoint.affineChart (F i z)) (ball z₀ δ)) ∧
      TendstoLocallyUniformlyOn (fun i z ↦ OnePoint.affineChart (F i z))
        (fun z ↦ OnePoint.affineChart (G z)) l (ball z₀ δ) := by
  have hG_at : ContinuousAt G z₀ := hG_cont.continuousAt (hD.mem_nhds hz₀)
  obtain ⟨δ, hδ, hcb⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((hD.eventually_mem hz₀).and hU).and (hG_at.eventually (isOpen_ne.mem_nhds hGz₀)))
  have hcb_DU : closedBall z₀ δ ⊆ D ∩ U := fun z hz ↦ ⟨(hcb hz).1.1, (hcb hz).1.2⟩
  have hcb_D : closedBall z₀ δ ⊆ D := hcb_DU.trans inter_subset_left
  have hcb_fin : ∀ z ∈ closedBall z₀ δ, G z ≠ ∞ := fun z hz ↦ (hcb hz).2
  have hball_D : ball z₀ δ ⊆ D := ball_subset_closedBall.trans hcb_D
  have hev_fin : ∀ᶠ i in l, ∀ z ∈ closedBall z₀ δ, F i z ≠ ∞ :=
    (hconv.mono hcb_D).eventually_ne_infty_of_isCompact (hG_cont.mono hcb_D) hcb_fin
      Subset.rfl (isCompact_closedBall z₀ δ)
  have hdiff_F : ∀ᶠ i in l, DifferentiableOn ℂ (fun z ↦ OnePoint.affineChart (F i z))
      (ball z₀ δ) := by
    filter_upwards [hF, hev_fin] with i hFi hfin
    exact differentiableOn_affineChart_comp isOpen_ball (hFi.mono hball_D)
      fun z hz ↦ hfin z (ball_subset_closedBall hz)
  have hconv_aff : TendstoLocallyUniformlyOn (fun i z ↦ OnePoint.affineChart (F i z))
      (fun z ↦ OnePoint.affineChart (G z)) l (ball z₀ δ) :=
    (hconv.mono hball_D).tendstoLocallyUniformlyOn_affineChart (hG_cont.mono hball_D)
      fun z hz ↦ hcb_fin z (ball_subset_closedBall hz)
  exact ⟨δ, hδ, hcb_DU, hcb_fin, hev_fin, hdiff_F, hconv_aff⟩

private lemma mdifferentiableWithinAt_of_tendstoChordallyOn_ne_infty {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hGz₀ : G z₀ ≠ ∞) :
    MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) G D z₀ := by
  have hG_cont : ContinuousOn G D :=
    hconv.continuousOn (hF.frequently.mono fun _ hi ↦ hi.continuousOn)
  obtain ⟨δ, hδ, -, -, -, hdiff_F, hconv_aff⟩ :=
    exists_closedBall_affineChart_limit hD hF hconv hG_cont hz₀ hGz₀ univ_mem
  have hdiff_G : DifferentiableOn ℂ (fun z ↦ OnePoint.affineChart (G z)) (ball z₀ δ) :=
    hconv_aff.differentiableOn hdiff_F isOpen_ball
  have hmd_aff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ G) z₀ :=
    mdifferentiableAt_iff_differentiableAt.mpr
      (hdiff_G.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  exact ((OnePoint.mdifferentiableAt_iff_of_ne_infty hGz₀).mpr
    ⟨hG_cont.continuousAt (hD.mem_nhds hz₀), hmd_aff⟩).mdifferentiableWithinAt

/-- **Chordal limits of holomorphic maps into `OnePoint ℂ` are holomorphic**: if `D ⊆ ℂ` is open,
`F i` is eventually holomorphic on `D` along a nontrivial filter `l`, and `F i` converges chordally
to `G` on `D`, then `G` is holomorphic on `D`. -/
theorem TendstoChordallyOn.mdifferentiableOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := by
  intro z₀ hz₀
  by_cases hGz₀ : G z₀ = ∞
  · have hF' : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ recipSphere (F i z)) D :=
      hF.mono fun _ hi ↦ mdifferentiableOn_recipSphere_comp hD hi
    have hconv' : TendstoChordallyOn (fun i z ↦ recipSphere (F i z))
        (fun z ↦ recipSphere (G z)) l D :=
      tendstoChordallyOn_recipSphere_iff.mpr hconv
    have hGz₀' : recipSphere (G z₀) ≠ ∞ := by simp [hGz₀]
    have hmd' := mdifferentiableWithinAt_of_tendstoChordallyOn_ne_infty hD hF' hconv' hz₀ hGz₀'
    have hcomp := (mdifferentiable_recipSphere (recipSphere (G z₀))).comp z₀
      (hmd'.mdifferentiableAt (hD.mem_nhds hz₀))
    simpa [Function.comp_def] using hcomp.mdifferentiableWithinAt
  · exact mdifferentiableWithinAt_of_tendstoChordallyOn_ne_infty hD hF hconv hz₀ hGz₀

private lemma eqOn_const_coe_of_mdifferentiableOn_of_eventuallyEq {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) {G : ℂ → OnePoint ℂ} (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) {c : ℂ} (hev : ∀ᶠ z in 𝓝 z₀, G z = (c : OnePoint ℂ)) :
    ∀ z ∈ D, G z = (c : OnePoint ℂ) := by
  classical
  let A : Set ℂ := {w | w ∈ D ∧ ∀ᶠ z in 𝓝 w, G z = (c : OnePoint ℂ)}
  let B : Set ℂ := {w | w ∈ D ∧ ¬ ∀ᶠ z in 𝓝 w, G z = (c : OnePoint ℂ)}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwD, hw⟩
    filter_upwards [hD.mem_nhds hwD, hw.eventually_nhds] with y hyD hy
    exact ⟨hyD, hy⟩
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwD, hnw⟩
    have hGw_cont : ContinuousAt G w :=
      (hG w hwD).mdifferentiableAt (hD.mem_nhds hwD) |>.continuousAt
    by_cases hGw : G w = (c : OnePoint ℂ)
    · have hGw_fin : G w ≠ ∞ := hGw ▸ OnePoint.coe_ne_infty c
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (hD.mem_nhds hwD) (hGw_cont.eventually (isOpen_ne.mem_nhds hGw_fin)))
      have hballD : ball w r ⊆ D := fun z hz ↦ (hball hz).1
      have hball_fin : ∀ z ∈ ball w r, G z ≠ ∞ := fun z hz ↦ (hball hz).2
      have hGA : AnalyticOnNhd ℂ (fun z ↦ OnePoint.affineChart (G z)) (ball w r) :=
        (differentiableOn_affineChart_comp isOpen_ball (hG.mono hballD) hball_fin).analyticOnNhd
          isOpen_ball
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
      refine ⟨hballD hy, fun hy_ev ↦ hnw ?_⟩
      have haff_ev : (fun z ↦ OnePoint.affineChart (G z)) =ᶠ[𝓝 y] fun _ ↦ c :=
        hy_ev.mono fun z hz ↦ by simp [hz]
      have heq_ball := hGA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball w r).isPreconnected hy haff_ev
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
      have hzc : OnePoint.affineChart (G z) = c := heq_ball hz
      induction hGz : G z using OnePoint.rec with
      | infty => exact absurd hGz (hball_fin z hz)
      | coe u =>
        rw [hGz, OnePoint.affineChart_coe] at hzc
        rw [hzc]
    · filter_upwards [hD.mem_nhds hwD, hGw_cont.eventually (isOpen_ne.mem_nhds hGw)] with y hyD hy
      exact ⟨hyD, fun hy_ev ↦ hy hy_ev.self_of_nhds⟩
  have hsub : D ⊆ A ∪ B := fun z hz ↦
    if h : ∀ᶠ y in 𝓝 z, G y = (c : OnePoint ℂ) then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩
  have hA_ne : (D ∩ A).Nonempty := ⟨z₀, hz₀, hz₀, hev⟩
  have hB_empty : ¬ (D ∩ B).Nonempty := fun hB_ne ↦ by
    obtain ⟨w, -, hwA, hwB⟩ := hconn A B hA_open hB_open hsub hA_ne hB_ne
    exact hwB.2 hwA.2
  intro z hz
  by_contra hne
  have hzA : z ∈ A := by_contra fun hzA ↦ hB_empty ⟨z, hz, hz, fun h ↦ hzA ⟨hz, h⟩⟩
  exact hne hzA.2.self_of_nhds

/-- **Identity theorem on planar domains for maps into `OnePoint ℂ`**: a holomorphic map
`G : ℂ → OnePoint ℂ` on an open preconnected set `D` that is eventually equal to `v` near one
point of `D` is constantly `v` on all of `D`. -/
theorem eqOn_const_of_mdifferentiableOn_of_eventuallyEq {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) {G : ℂ → OnePoint ℂ} (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) {v : OnePoint ℂ} (hev : ∀ᶠ z in 𝓝 z₀, G z = v) :
    ∀ z ∈ D, G z = v := by
  induction v using OnePoint.rec with
  | coe c => exact eqOn_const_coe_of_mdifferentiableOn_of_eventuallyEq hD hconn hG hz₀ hev
  | infty =>
    have hG' := mdifferentiableOn_recipSphere_comp hD hG
    have hev' : ∀ᶠ z in 𝓝 z₀, recipSphere (G z) = ((0 : ℂ) : OnePoint ℂ) :=
      hev.mono fun z hz ↦ by simp [hz]
    intro z hz
    exact recipSphere_eq_zero_iff.mp
      (eqOn_const_coe_of_mdifferentiableOn_of_eventuallyEq hD hconn hG' hz₀ hev' z hz)

/-- **Chordal Hurwitz theorem for a finite value `c : ℂ`**: if `F i` is eventually holomorphic into
`OnePoint ℂ` on an open preconnected set `D`, `F i` converges chordally to `G` on `D`,
`G z₀ = c` for `z₀ ∈ D`, and `G` is not constantly `c` on `D`, then every ball around `z₀`
eventually contains a point of `D` where `F i z = c`. -/
theorem TendstoChordallyOn.eventually_exists_eq_coe {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {c : ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hGz₀ : G z₀ = (c : OnePoint ℂ)) (hnc : ¬ ∀ z ∈ D, G z = (c : OnePoint ℂ))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∃ z ∈ ball z₀ r ∩ D, F i z = (c : OnePoint ℂ) := by
  rcases eq_or_neBot l with rfl | _
  · exact Filter.eventually_bot
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := hconv.mdifferentiableOn hD hF
  obtain ⟨δ, hδ, hcb_sub, hcb_fin, hev_fin, hdiff_F, hconv_aff⟩ :=
    exists_closedBall_affineChart_limit hD hF hconv hG.continuousOn hz₀
      (hGz₀ ▸ OnePoint.coe_ne_infty c) (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hnc_ball : ¬ ∀ z ∈ ball z₀ δ, OnePoint.affineChart (G z) = c := by
    intro hall
    refine hnc (eqOn_const_of_mdifferentiableOn_of_eventuallyEq hD hconn hG hz₀ ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
    have hzc := hall z hz
    induction hGz : G z using OnePoint.rec with
    | infty => exact absurd hGz (hcb_fin z (ball_subset_closedBall hz))
    | coe u =>
      rw [hGz, OnePoint.affineChart_coe] at hzc
      rw [hzc]
  have hhur := TauCeti.hurwitz_eventually_exists_eq isOpen_ball (convex_ball z₀ δ).isPreconnected
    hdiff_F hconv_aff (mem_ball_self hδ) (by simp [hGz₀]) hnc_ball hδ
  filter_upwards [hhur, hev_fin] with i ⟨z, hz, hzc⟩ hfin
  have hzDU := hcb_sub (ball_subset_closedBall hz.1)
  refine ⟨z, ⟨hzDU.2, hzDU.1⟩, ?_⟩
  induction hFiz : F i z using OnePoint.rec with
  | infty => exact absurd hFiz (hfin z (ball_subset_closedBall hz.1))
  | coe u =>
    rw [hFiz, OnePoint.affineChart_coe] at hzc
    rw [hzc]

/-- **Chordal Hurwitz theorem for poles (`∞`)**: if `F i` is eventually holomorphic into
`OnePoint ℂ` on an open preconnected set `D`, `F i` converges chordally to `G` on `D`,
`G z₀ = ∞` for `z₀ ∈ D`, and `G` is not constantly `∞` on `D`, then every ball around `z₀`
eventually contains a pole of `F i` in `D`. -/
theorem TendstoChordallyOn.eventually_exists_eq_infty {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hGz₀ : G z₀ = ∞) (hnc : ¬ ∀ z ∈ D, G z = ∞) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∃ z ∈ ball z₀ r ∩ D, F i z = ∞ := by
  have hF' : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ recipSphere (F i z)) D :=
    hF.mono fun _ hi ↦ mdifferentiableOn_recipSphere_comp hD hi
  have hconv' : TendstoChordallyOn (fun i z ↦ recipSphere (F i z))
      (fun z ↦ recipSphere (G z)) l D :=
    tendstoChordallyOn_recipSphere_iff.mpr hconv
  have hhur := hconv'.eventually_exists_eq_coe hD hconn hF' hz₀ (by simp [hGz₀])
    (fun h ↦ hnc fun z hz ↦ recipSphere_eq_zero_iff.mp (h z hz)) hr
  exact hhur.mono fun i ⟨z, hz, h0⟩ ↦ ⟨z, hz, recipSphere_eq_zero_iff.mp h0⟩

/-- **Chordal Hurwitz theorem for any value `v : OnePoint ℂ`**: every value taken by a nonconstant
chordal limit `G` on an open preconnected set `D` is eventually taken nearby by `F i`. -/
theorem TendstoChordallyOn.eventually_exists_eq {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {v : OnePoint ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hGz₀ : G z₀ = v) (hnc : ¬ ∀ z ∈ D, G z = v) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∃ z ∈ ball z₀ r ∩ D, F i z = v := by
  induction v using OnePoint.rec with
  | infty => exact hconv.eventually_exists_eq_infty hD hconn hF hz₀ hGz₀ hnc hr
  | coe c => exact hconv.eventually_exists_eq_coe hD hconn hF hz₀ hGz₀ hnc hr

/-- **Chordal Hurwitz dichotomy for an omitted value `v : OnePoint ℂ`**: if `F i` omits `v` on `D`
frequently along `l`, then its chordal limit `G` on open preconnected `D` either omits `v`
everywhere on `D` or equals `v` everywhere on `D`. -/
theorem TendstoChordallyOn.forall_ne_or_forall_eq {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {v : OnePoint ℂ}
    (hne : ∃ᶠ i in l, ∀ z ∈ D, F i z ≠ v) :
    (∀ z ∈ D, G z ≠ v) ∨ (∀ z ∈ D, G z = v) := by
  refine or_iff_not_imp_right.mpr fun hnc z₀ hz₀ hGz₀ ↦ ?_
  obtain ⟨i, ⟨z, hz, hFz⟩, hnei⟩ :=
    ((hconv.eventually_exists_eq hD hconn hF hz₀ hGz₀ hnc one_pos).and_frequently hne).exists
  exact hnei z hz.2 hFz

/-- **Chordal Hurwitz dichotomy for finite-valued maps**: if `F i` avoids `∞` on `D` frequently
along `l`, then its chordal limit `G` on open preconnected `D` either avoids `∞` everywhere on `D`
or is identically `∞`. -/
theorem TendstoChordallyOn.forall_ne_infty_or_forall_eq_infty {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) (hne : ∃ᶠ i in l, ∀ z ∈ D, F i z ≠ ∞) :
    (∀ z ∈ D, G z ≠ ∞) ∨ (∀ z ∈ D, G z = ∞) :=
  hconv.forall_ne_or_forall_eq hD hconn hF hne

/-- **Hurwitz zero-multiplicity theorem (`ℕ` order form)**: if `F i → g` locally uniformly on an
open preconnected set `D` along `[l.NeBot]`, `g` is not identically zero on `D`, and eventually
every zero of `F i` in `D` has order at least `m : ℕ` (`(m : ℕ∞) ≤ analyticOrderAt (F i) z`), then
every zero `z₀ ∈ D` of `g` satisfies `m ≤ analyticOrderNatAt g z₀`. -/
theorem hurwitz_analyticOrderNatAt_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) D)
    (hconv : TendstoLocallyUniformlyOn F g l D) {m : ℕ}
    (hmult : ∀ᶠ i in l, ∀ z ∈ D, F i z = 0 → (m : ℕ∞) ≤ analyticOrderAt (F i) z)
    (hnc : ¬ ∀ z ∈ D, g z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hgz₀ : g z₀ = 0) :
    m ≤ analyticOrderNatAt g z₀ := by
  have hgA : AnalyticOnNhd ℂ g D := (hconv.differentiableOn hF hD).analyticOnNhd hD
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := not_frequently.mp fun h ↦ hnc fun z hz ↦
    hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn hz₀ h hz
  obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hD.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
  have hball : closedBall z₀ r ⊆ D := fun z hz ↦ (hzf hz).1
  have hsphne : ∀ z ∈ sphere z₀ r, g z ≠ 0 := fun z hz ↦
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')
  have hFA : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (closedBall z₀ r) :=
    hF.mono fun i hi ↦ (hi.analyticOnNhd hD).mono hball
  have hconvS : TendstoUniformlyOn F g l (sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere z₀ r)).mp
      (hconv.mono (sphere_subset_closedBall.trans hball))
  obtain ⟨δ, hδ, hδle⟩ := TauCeti.exists_pos_le_norm_of_mem_sphere
    ((hgA.mono hball).continuousOn.mono sphere_subset_closedBall) hsphne
  have hev_Fsph : ∀ᶠ i in l, ∀ z ∈ sphere z₀ r, F i z ≠ 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvS δ hδ] with i hi z hz h0
    have hd : ‖g z - F i z‖ < δ := by simpa [dist_eq_norm] using hi z hz
    rw [h0, sub_zero] at hd
    exact lt_irrefl _ (lt_of_lt_of_le hd (hδle z hz))
  have hpt_sph : z₀ + (r : ℂ) ∈ sphere z₀ r := by simp [abs_of_pos hr]
  have hpt_cb : z₀ + (r : ℂ) ∈ closedBall z₀ r := sphere_subset_closedBall hpt_sph
  obtain ⟨S, hS_mem, hS_sum⟩ := (hgA.mono hball).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    hpt_cb (hsphne _ hpt_sph)
  have hS_eq : S = {z₀} := by
    ext z
    rw [hS_mem, Finset.mem_singleton]
    refine ⟨fun ⟨hzb, hgz⟩ ↦ ?_, ?_⟩
    · by_contra hne
      exact (hzf (ball_subset_closedBall hzb)).2 hne hgz
    · rintro rfl
      exact ⟨mem_ball_self hr, hgz₀⟩
  have hsum_g : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) = analyticOrderNatAt g z₀ := by
    rw [hS_sum, hS_eq, Finset.sum_singleton]
  have hg_ord_pos : analyticOrderNatAt g z₀ ≠ 0 := by
    intro h0
    have hsum0 : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) = 0 := hsum_g.trans h0
    exact ((hgA.mono hball).finsum_analyticOrderNatAt_ball_eq_zero_iff
      ⟨z₀ + r, hpt_cb, hsphne _ hpt_sph⟩).mp hsum0 z₀ (mem_ball_self hr) hgz₀
  obtain ⟨i, ⟨⟨⟨hFi_sum, hFiA⟩, hFi_sph⟩, hFi_mult⟩⟩ :=
    ((((TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq (hgA.mono hball) hFA hconvS
      hsphne).and hFA).and hev_Fsph).and hmult).exists
  have hFi_sum_ne : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (F i) z) ≠ 0 := by
    rwa [hFi_sum, hsum_g]
  have hw_ex : ∃ w ∈ ball z₀ r, F i w = 0 := by
    by_contra! hno
    exact hFi_sum_ne (TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno)
  obtain ⟨w, hw, hFiw⟩ := hw_ex
  have hw_ntop : analyticOrderAt (F i) w ≠ ⊤ :=
    hFiA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r).isPreconnected
      hpt_cb (ball_subset_closedBall hw)
      (by simp [(hFiA _ hpt_cb).analyticOrderAt_eq_zero.mpr (hFi_sph _ hpt_sph)])
  have hm_le_w : m ≤ analyticOrderNatAt (F i) w := by
    have hcast : (analyticOrderNatAt (F i) w : ℕ∞) = analyticOrderAt (F i) w :=
      Nat.cast_analyticOrderNatAt hw_ntop
    have hle := hFi_mult w (hball (ball_subset_closedBall hw)) hFiw
    rw [← hcast] at hle
    exact WithTop.coe_le_coe.mp hle
  calc
    m ≤ analyticOrderNatAt (F i) w := hm_le_w
    _ ≤ ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (F i) z :=
      hFiA.meromorphicOn.analyticOrderNatAt_le_finsum_ball hw
    _ = analyticOrderNatAt g z₀ := hFi_sum.trans hsum_g

/-- **Hurwitz zero-multiplicity theorem (`ℕ∞` order form)**: if `F i → g` locally uniformly on an
open preconnected set `D` along `[l.NeBot]` and eventually every zero of `F i` in `D` has order at
least `m`, then every zero of `g` in `D` has order at least `m` (including when `g ≡ 0`, where the
order is `⊤`). -/
theorem hurwitz_analyticOrderAt_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) D)
    (hconv : TendstoLocallyUniformlyOn F g l D) {m : ℕ}
    (hmult : ∀ᶠ i in l, ∀ z ∈ D, F i z = 0 → (m : ℕ∞) ≤ analyticOrderAt (F i) z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hgz₀ : g z₀ = 0) :
    (m : ℕ∞) ≤ analyticOrderAt g z₀ := by
  by_cases hall : ∀ z ∈ D, g z = 0
  · have hev0 : g =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hD.mem_nhds hz₀] with z hz
      exact hall z hz
    rw [analyticOrderAt_eq_top.mpr hev0]
    exact le_top
  · have hnat := hurwitz_analyticOrderNatAt_ge hD hconn hF hconv hmult hall hz₀ hgz₀
    by_cases htop : analyticOrderAt g z₀ = ⊤
    · rw [htop]
      exact le_top
    · rw [← Nat.cast_analyticOrderNatAt htop]
      exact WithTop.coe_le_coe.mpr hnat

/-- **Chordal Hurwitz zero-multiplicity theorem (`ℕ∞` order form)**: if meromorphic maps
`F i : ℂ → OnePoint ℂ` converge chordally to `G` on an open set `D` along `[l.NeBot]` and
eventually every zero of `F i` in `D` has multiplicity at least `m`, then every zero `z₀ ∈ D` of
`G` (`G z₀ = 0`) has multiplicity at least `m` in `OnePoint.affineChart`. -/
theorem TendstoChordallyOn.analyticOrderAt_affineChart_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {m : ℕ}
    (hmult : ∀ᶠ i in l, ∀ z ∈ D, F i z = ((0 : ℂ) : OnePoint ℂ) →
      (m : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (F i w)) z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hGz₀ : G z₀ = ((0 : ℂ) : OnePoint ℂ)) :
    (m : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (G w)) z₀ := by
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := hconv.mdifferentiableOn hD hF
  obtain ⟨δ, hδ, hcb_DU, -, hev_fin, hdiff_F, hconv_aff⟩ :=
    exists_closedBall_affineChart_limit hD hF hconv hG.continuousOn hz₀
      (hGz₀ ▸ OnePoint.coe_ne_infty 0) univ_mem
  have hball_D : ball z₀ δ ⊆ D := ball_subset_closedBall.trans (hcb_DU.trans inter_subset_left)
  have hmult_ball : ∀ᶠ i in l, ∀ z ∈ ball z₀ δ, OnePoint.affineChart (F i z) = 0 →
      (m : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (F i w)) z := by
    filter_upwards [hmult, hev_fin] with i hmi hfin z hz hz0
    refine hmi z (hball_D hz) ?_
    induction hFiz : F i z using OnePoint.rec with
    | infty => exact absurd hFiz (hfin z (ball_subset_closedBall hz))
    | coe u =>
      rw [hFiz, OnePoint.affineChart_coe] at hz0
      rw [hz0]
  exact hurwitz_analyticOrderAt_ge isOpen_ball (convex_ball z₀ δ).isPreconnected hdiff_F
    hconv_aff hmult_ball (mem_ball_self hδ) (by simp [hGz₀])

/-- **Chordal Hurwitz zero-multiplicity theorem (`ℕ` order form)**: if `G` is not identically `0`
on an open preconnected set `D`, every zero `z₀ ∈ D` of `G` satisfies
`m ≤ analyticOrderNatAt (fun w ↦ OnePoint.affineChart (G w)) z₀`. -/
theorem TendstoChordallyOn.analyticOrderNatAt_affineChart_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hconn : IsPreconnected D) (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {m : ℕ}
    (hmult : ∀ᶠ i in l, ∀ z ∈ D, F i z = ((0 : ℂ) : OnePoint ℂ) →
      (m : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (F i w)) z)
    (hnc : ¬ ∀ z ∈ D, G z = ((0 : ℂ) : OnePoint ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hGz₀ : G z₀ = ((0 : ℂ) : OnePoint ℂ)) :
    m ≤ analyticOrderNatAt (fun w ↦ OnePoint.affineChart (G w)) z₀ := by
  have hle := hconv.analyticOrderAt_affineChart_ge hD hF hmult hz₀ hGz₀
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := hconv.mdifferentiableOn hD hF
  have hntop : analyticOrderAt (fun w ↦ OnePoint.affineChart (G w)) z₀ ≠ ⊤ := by
    intro htop
    have hev0 := analyticOrderAt_eq_top.mp htop
    have hG_at : ContinuousAt G z₀ :=
      (hG z₀ hz₀).mdifferentiableAt (hD.mem_nhds hz₀) |>.continuousAt
    have hGz₀_fin : G z₀ ≠ ∞ := hGz₀ ▸ OnePoint.coe_ne_infty 0
    refine hnc (eqOn_const_of_mdifferentiableOn_of_eventuallyEq hD hconn hG hz₀ ?_)
    filter_upwards [hev0, hG_at.eventually (isOpen_ne.mem_nhds hGz₀_fin)] with z hz0 hzfin
    induction hGz : G z using OnePoint.rec with
    | infty => exact absurd hGz hzfin
    | coe u =>
      have hu : u = 0 := by simpa [hGz] using hz0
      rw [hu]
  rw [← Nat.cast_analyticOrderNatAt hntop] at hle
  exact WithTop.coe_le_coe.mp hle

end ChordalHolomorphyAndHurwitz

/-! ### Section 2: Normal meromorphic families, sequences, locality, and witnesses -/

section NormalFamilies

/-- A family `ℱ` of maps `ℂ → OnePoint ℂ` is a **normal meromorphic family** on `D` if every
sequence in `ℱ` admits a strictly monotone subsequence converging chordally on `D` to a map `g`
holomorphic into `OnePoint ℂ` on `D`. -/
def IsNormalMeromorphicOn (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) : Prop :=
  ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
    ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
      StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop D

theorem isNormalMeromorphicOn_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) :
    IsNormalMeromorphicOn ℱ D ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ, StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop D := Iff.rfl

@[simp, grind =]
theorem isNormalMeromorphicOn_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} :
    IsNormalMeromorphicOn ℱ D ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ, StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop D := Iff.rfl

/-- For a family of maps already holomorphic on an open set `D`, normality requires only extracting
a chordally convergent subsequence (holomorphy of the limit is automatic). -/
theorem isNormalMeromorphicOn_of_tendstoChordallyOn {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hsub : ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) → ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
      StrictMono φ ∧ TendstoChordallyOn (fun k ↦ f (φ k)) g atTop D) :
    IsNormalMeromorphicOn ℱ D := fun f hf ↦ by
  obtain ⟨φ, g, hφ, hconv⟩ := hsub f hf
  exact ⟨φ, g, hφ, hconv.mdifferentiableOn hD (Eventually.of_forall fun k ↦ hℱ _ (hf (φ k))), hconv⟩

/-- Monotonicity of `Complex.IsNormalMeromorphicOn` under shrinking the domain. -/
theorem IsNormalMeromorphicOn.mono {ℱ : Set (ℂ → OnePoint ℂ)} {D D' : Set ℂ}
    (h : IsNormalMeromorphicOn ℱ D) (hsub : D' ⊆ D) : IsNormalMeromorphicOn ℱ D' := fun f hf ↦ by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := h f hf
  exact ⟨φ, g, hφ, hg.mono hsub, hconv.mono hsub⟩

/-- Monotonicity of `Complex.IsNormalMeromorphicOn` under shrinking the family. -/
theorem IsNormalMeromorphicOn.mono_family {ℱ ℱ' : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (h : IsNormalMeromorphicOn ℱ D) (hsub : ℱ' ⊆ ℱ) : IsNormalMeromorphicOn ℱ' D :=
  fun f hf ↦ h f fun n ↦ hsub (hf n)

/-- A sequence `F : ℕ → ℂ → OnePoint ℂ` is **normal** on `D` if every subsequence `F ∘ ψ` admits a
further subsequence converging chordally on `D` to a map holomorphic into `OnePoint ℂ` on `D`. -/
def IsNormalMeromorphicSeqOn (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
    StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
      TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop D

theorem isNormalMeromorphicSeqOn_def (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) :
    IsNormalMeromorphicSeqOn F D ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ, StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop D := Iff.rfl

@[simp, grind =]
theorem isNormalMeromorphicSeqOn_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} :
    IsNormalMeromorphicSeqOn F D ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ, StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop D := Iff.rfl

/-- Monotonicity of `Complex.IsNormalMeromorphicSeqOn` under shrinking the domain. -/
theorem IsNormalMeromorphicSeqOn.mono {F : ℕ → ℂ → OnePoint ℂ} {D D' : Set ℂ}
    (h : IsNormalMeromorphicSeqOn F D) (hsub : D' ⊆ D) :
    IsNormalMeromorphicSeqOn F D' := fun ψ hψ ↦ by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := h ψ hψ
  exact ⟨φ, g, hφ, hg.mono hsub, hconv.mono hsub⟩

/-- Every subsequence of a normal meromorphic sequence on `D` is normal on `D`. -/
theorem IsNormalMeromorphicSeqOn.comp_strictMono {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (h : IsNormalMeromorphicSeqOn F D) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsNormalMeromorphicSeqOn (fun n ↦ F (σ n)) D := fun ψ hψ ↦ h (σ ∘ ψ) (hσ.comp hψ)

/-- Extracting a convergent subsequence directly from `Complex.IsNormalMeromorphicSeqOn`. -/
theorem IsNormalMeromorphicSeqOn.exists_subseq {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (h : IsNormalMeromorphicSeqOn F D) : ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
      StrictMono φ ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D ∧
        TendstoChordallyOn (fun k ↦ F (φ k)) g atTop D := h id strictMono_id

/-- Convenience constructor for `Complex.IsNormalMeromorphicSeqOn` on an open set `D` when `F n` is
eventually holomorphic on `D`. -/
theorem isNormalMeromorphicSeqOn_of_tendstoChordallyOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
      StrictMono φ ∧ TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop D) :
    IsNormalMeromorphicSeqOn F D := fun ψ hψ ↦ by
  obtain ⟨φ, g, hφ, hconv⟩ := hsub ψ hψ
  exact ⟨φ, g, hφ, hconv.mdifferentiableOn hD ((hψ.comp hφ).tendsto_atTop.eventually hF), hconv⟩

/-- Normality of `Set.range F` implies sequential normality of `F`. -/
theorem IsNormalMeromorphicOn.isNormalMeromorphicSeqOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (h : IsNormalMeromorphicOn (Set.range F) D) : IsNormalMeromorphicSeqOn F D :=
  fun ψ _ ↦ h (fun n ↦ F (ψ n)) fun n ↦ ⟨ψ n, rfl⟩

/-- **Equivalence of sequential normality and set normality**: for a sequence `F` of maps
holomorphic into `OnePoint ℂ` on `D`, `F` is sequentially normal on `D` if and only if
`Set.range F` is a normal family on `D`. -/
theorem isNormalMeromorphicSeqOn_iff_setOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsNormalMeromorphicSeqOn F D ↔ IsNormalMeromorphicOn (Set.range F) D := by
  refine ⟨fun h f hf ↦ ?_, IsNormalMeromorphicOn.isNormalMeromorphicSeqOn⟩
  let idx : ℕ → ℕ := fun n ↦ (hf n).choose
  have hidx : ∀ n, F (idx n) = f n := fun n ↦ (hf n).choose_spec
  by_cases hfreq : ∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, idx k = m
  · obtain ⟨m, hm⟩ := hfreq
    let φ : ℕ → ℕ := Nat.rec (hm 0).choose fun _ prev ↦ (hm (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hm (φ k + 1)).choose_spec.1
    have hφ_eq : ∀ k, idx (φ k) = m := fun k ↦ by
      cases k with
      | zero => exact (hm 0).choose_spec.2
      | succ k => exact (hm (φ k + 1)).choose_spec.2
    refine ⟨φ, F m, hφ_mono, hF m, ?_⟩
    exact (tendstoChordallyOn_const (F m) atTop D).congr
      (Eventually.of_forall fun k z _ ↦ by rw [← hidx (φ k), hφ_eq k])
  · push Not at hfreq
    have hgt : ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M < idx k := by
      intro M
      induction M with
      | zero =>
        obtain ⟨N₀, hN₀⟩ := hfreq 0
        exact ⟨N₀, fun k hk ↦ Nat.pos_of_ne_zero (hN₀ k hk)⟩
      | succ M ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨N₂, hN₂⟩ := hfreq (M + 1)
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have h1 := hN₁ k ((le_max_left _ _).trans hk)
        have h2 := hN₂ k ((le_max_right _ _).trans hk)
        omega
    let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (hgt (idx prev)).choose
    have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (α k)) (le_max_left _ _)
    have hidx_mono : StrictMono (idx ∘ α) := strictMono_nat_of_lt_succ fun k ↦
      (hgt (idx (α k))).choose_spec (α (k + 1)) (le_max_right _ _)
    obtain ⟨β, g, hβ, hg, hconv⟩ := h (idx ∘ α) hidx_mono
    refine ⟨α ∘ β, g, hα_mono.comp hβ, hg, ?_⟩
    exact hconv.congr (Eventually.of_forall fun k z _ ↦ congrFun (hidx (α (β k))) z)

/-- A family `ℱ` is **normal at `z₀` in `D`** if there is an open disc `ball z₀ r ⊆ D` (`r > 0`) on
which `ℱ` is normal. -/
def IsNormalMeromorphicAt (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (z₀ : ℂ) : Prop :=
  ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicOn ℱ (ball z₀ r)

theorem isNormalMeromorphicAt_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (z₀ : ℂ) :
    IsNormalMeromorphicAt ℱ D z₀ ↔ ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicOn ℱ (ball z₀ r) :=
  Iff.rfl

@[simp, grind =]
theorem isNormalMeromorphicAt_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ} :
    IsNormalMeromorphicAt ℱ D z₀ ↔ ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicOn ℱ (ball z₀ r) :=
  Iff.rfl

/-- Open-neighborhood characterization of `Complex.IsNormalMeromorphicAt`. -/
theorem isNormalMeromorphicAt_iff_exists_open {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ} :
    IsNormalMeromorphicAt ℱ D z₀ ↔ ∃ U ⊆ D, IsOpen U ∧ z₀ ∈ U ∧ IsNormalMeromorphicOn ℱ U :=
  ⟨fun ⟨r, hr, hsub, hnorm⟩ ↦ ⟨ball z₀ r, hsub, isOpen_ball, mem_ball_self hr, hnorm⟩,
    fun ⟨_, hUD, hU, hz₀, hnorm⟩ ↦
      let ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      ⟨r, hr, hball.trans hUD, hnorm.mono hball⟩⟩

/-- Monotonicity of `Complex.IsNormalMeromorphicAt` under shrinking the family. -/
theorem IsNormalMeromorphicAt.mono_family {ℱ ℱ' : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ}
    (h : IsNormalMeromorphicAt ℱ D z₀) (hsub : ℱ' ⊆ ℱ) : IsNormalMeromorphicAt ℱ' D z₀ :=
  let ⟨r, hr, hball, hnorm⟩ := h; ⟨r, hr, hball, hnorm.mono_family hsub⟩

/-- Monotonicity of `Complex.IsNormalMeromorphicAt` under enlarging the ambient set `D`. -/
theorem IsNormalMeromorphicAt.mono_domain {ℱ : Set (ℂ → OnePoint ℂ)} {D D' : Set ℂ} {z₀ : ℂ}
    (h : IsNormalMeromorphicAt ℱ D z₀) (hsub : D ⊆ D') : IsNormalMeromorphicAt ℱ D' z₀ :=
  let ⟨r, hr, hball, hnorm⟩ := h; ⟨r, hr, hball.trans hsub, hnorm⟩

/-- A sequence `F` is **normal at `z₀` in `D`** if there is an open disc `ball z₀ r ⊆ D` (`r > 0`)
on which `F` is sequentially normal. -/
def IsNormalMeromorphicSeqAt (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (z₀ : ℂ) : Prop :=
  ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicSeqOn F (ball z₀ r)

theorem isNormalMeromorphicSeqAt_def (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (z₀ : ℂ) :
    IsNormalMeromorphicSeqAt F D z₀ ↔
      ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicSeqOn F (ball z₀ r) := Iff.rfl

@[simp, grind =]
theorem isNormalMeromorphicSeqAt_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ} :
    IsNormalMeromorphicSeqAt F D z₀ ↔
      ∃ r > 0, ball z₀ r ⊆ D ∧ IsNormalMeromorphicSeqOn F (ball z₀ r) := Iff.rfl

/-- Open-neighborhood characterization of `Complex.IsNormalMeromorphicSeqAt`. -/
theorem isNormalMeromorphicSeqAt_iff_exists_open {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ} :
    IsNormalMeromorphicSeqAt F D z₀ ↔ ∃ U ⊆ D, IsOpen U ∧ z₀ ∈ U ∧ IsNormalMeromorphicSeqOn F U :=
  ⟨fun ⟨r, hr, hsub, hnorm⟩ ↦ ⟨ball z₀ r, hsub, isOpen_ball, mem_ball_self hr, hnorm⟩,
    fun ⟨_, hUD, hU, hz₀, hnorm⟩ ↦
      let ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      ⟨r, hr, hball.trans hUD, hnorm.mono hball⟩⟩

/-- Passing to a subsequence preserves `Complex.IsNormalMeromorphicSeqAt`. -/
theorem IsNormalMeromorphicSeqAt.comp_strictMono {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (h : IsNormalMeromorphicSeqAt F D z₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsNormalMeromorphicSeqAt (fun n ↦ F (σ n)) D z₀ :=
  let ⟨r, hr, hball, hnorm⟩ := h; ⟨r, hr, hball, hnorm.comp_strictMono hσ⟩

/-- Monotonicity of `Complex.IsNormalMeromorphicSeqAt` under enlarging the ambient set `D`. -/
theorem IsNormalMeromorphicSeqAt.mono_domain {F : ℕ → ℂ → OnePoint ℂ} {D D' : Set ℂ} {z₀ : ℂ}
    (h : IsNormalMeromorphicSeqAt F D z₀) (hsub : D ⊆ D') : IsNormalMeromorphicSeqAt F D' z₀ :=
  let ⟨r, hr, hball, hnorm⟩ := h; ⟨r, hr, hball.trans hsub, hnorm⟩

/-- Equivalence of `Complex.IsNormalMeromorphicSeqAt` and `Complex.IsNormalMeromorphicAt` of
`Set.range F` for sequences holomorphic on `D`. -/
theorem isNormalMeromorphicSeqAt_iff_setAt {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsNormalMeromorphicSeqAt F D z₀ ↔ IsNormalMeromorphicAt (Set.range F) D z₀ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hball ↦
    isNormalMeromorphicSeqOn_iff_setOn fun n ↦ (hF n).mono hball

private lemma isNormalMeromorphicOn_union {ℱ : Set (ℂ → OnePoint ℂ)} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hnormU : IsNormalMeromorphicOn ℱ U) (hnormV : IsNormalMeromorphicOn ℱ V) :
    IsNormalMeromorphicOn ℱ (U ∪ V) := by
  classical
  intro f hf
  obtain ⟨φ₁, g₁, hφ₁, hg₁, hconv₁⟩ := hnormU f hf
  obtain ⟨φ₂, g₂, hφ₂, hg₂, hconv₂⟩ := hnormV (fun k ↦ f (φ₁ k)) (fun k ↦ hf (φ₁ k))
  let g : ℂ → OnePoint ℂ := fun z ↦ if z ∈ U then g₁ z else g₂ z
  have hconv₁' : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₁ atTop U :=
    hconv₁.comp_tendsto_index hφ₂.tendsto_atTop
  have hg_eq₁ : EqOn g g₁ U := fun z hz ↦ by simp [g, hz]
  have hg_eq₂ : EqOn g g₂ V := fun z hz ↦ by
    dsimp [g]
    split_ifs with hzU
    · exact tendsto_nhds_unique (hconv₁'.tendsto_at hzU) (hconv₂.tendsto_at hz)
    · rfl
  refine ⟨φ₁ ∘ φ₂, g, hφ₁.comp hφ₂, ?_,
    (hconv₁'.congr_right hg_eq₁.symm).union hU hV (hconv₂.congr_right hg_eq₂.symm)⟩
  intro z hz
  rcases hz with hzU | hzV
  · exact (((hg₁ z hzU).mdifferentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds hzU) hg_eq₁)).mdifferentiableWithinAt
  · exact (((hg₂ z hzV).mdifferentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
      (Eventually.mono (hV.mem_nhds hzV) hg_eq₂)).mdifferentiableWithinAt

private lemma isNormalMeromorphicOn_iUnion {ℱ : Set (ℂ → OnePoint ℂ)} {U : ℕ → Set ℂ}
    (hU : ∀ m, IsOpen (U m)) (hnorm : ∀ m, IsNormalMeromorphicOn ℱ (U m)) :
    IsNormalMeromorphicOn ℱ (⋃ m, U m) := by
  classical
  intro f hf
  let P (m : ℕ) (s : ℕ → ℕ) (g : ℂ → OnePoint ℂ) : Prop :=
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (U m) ∧
      TendstoChordallyOn (fun k ↦ f (s k)) g atTop (U m)
  have hstep : ∀ m : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ g : ℂ → OnePoint ℂ, P m (σ ∘ τ) g := by
    intro m σ _
    obtain ⟨τ, g, hτ, hg, hconv⟩ := hnorm m (fun k ↦ f (σ k)) (fun k ↦ hf (σ k))
    exact ⟨τ, hτ, g, hg, hconv⟩
  let stepTau (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ℕ → ℕ := (hstep m σ hσ).choose
  let stepTau_mono (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      StrictMono (stepTau m σ hσ) := (hstep m σ hσ).choose_spec.1
  let stepLim (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ℂ → OnePoint ℂ := (hstep m σ hσ).choose_spec.2.choose
  let stepSpec (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      P m (σ ∘ stepTau m σ hσ) (stepLim m σ hσ) := (hstep m σ hσ).choose_spec.2.choose_spec
  let S : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦
      ⟨cur.val ∘ stepTau m cur.val cur.property, cur.property.comp
          (stepTau_mono m cur.val cur.property)⟩
  let g_fn : ℕ → ℂ → OnePoint ℂ := fun m ↦ stepLim m (S m).val (S m).property
  have hS_sub : ∀ d m : ℕ, ∃ ψ : ℕ →
      ℕ, StrictMono ψ ∧ (S (m + 1 + d)).val = (S (m + 1)).val ∘ ψ := by
    intro d m
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      exact ⟨ψ ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property,
        hψ.comp (stepTau_mono (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property),
        congrArg (· ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property) heq⟩
  let φ : ℕ → ℕ := fun k ↦ (S (k + 1)).val k
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let τ := stepTau (k + 1) (S (k + 1)).val (S (k + 1)).property
    have hle : k + 1 ≤ τ (k + 1) :=
      (stepTau_mono (k + 1) (S (k + 1)).val (S (k + 1)).property).id_le (k + 1)
    change (S (k + 1)).val k < (S (k + 1)).val (τ (k + 1))
    exact (S (k + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
  have hdiag_mem : ∀ m k : ℕ, m ≤ k → ∃ p : ℕ, k ≤ p ∧ φ k = (S (m + 1)).val p := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    obtain ⟨ψ, hψ, heq⟩ := hS_sub d m
    have heq' : (S (m + d + 1)).val = (S (m + 1)).val ∘ ψ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
    exact ⟨ψ (m + d), hψ.id_le _, congrFun heq' (m + d)⟩
  have hdiag_conv : ∀ m : ℕ, TendstoChordallyOn (fun k ↦ f (φ k)) (g_fn m) atTop (U m) := by
    intro m
    rw [tendstoChordallyOn_iff_forall_isCompact (hU m)]
    intro K hKU hK ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((stepSpec m (S m).val
          (S m).property).2.eventually_sphericalChordalDist_lt_of_isCompact hKU hK hε)
    refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
    obtain ⟨p, hpk, hp⟩ := hdiag_mem m k ((le_max_left m N).trans hk)
    rw [hp]
    exact hN p (((le_max_right m N).trans hk).trans hpk) z hz
  let g : ℂ → OnePoint ℂ := fun z ↦
    if h : ∃ m : ℕ, z ∈ U m then g_fn (Nat.find h) z else ((0 : ℂ) : OnePoint ℂ)
  have hg_agree : ∀ m : ℕ, EqOn g (g_fn m) (U m) := fun m z hz ↦ by
    have hex : ∃ n : ℕ, z ∈ U n := ⟨m, hz⟩
    have hfind : z ∈ U (Nat.find hex) := Nat.find_spec hex
    simp only [g, hex, ↓reduceDIte]
    exact tendsto_nhds_unique ((hdiag_conv (Nat.find hex)).tendsto_at hfind)
      ((hdiag_conv m).tendsto_at hz)
  refine ⟨φ, g, hφ, ?_,
    tendstoChordallyOn_iUnion hU fun m ↦ (hdiag_conv m).congr_right (hg_agree m).symm⟩
  intro z hz
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  exact ((((stepSpec m (S m).val (S m).property).1 z hm).mdifferentiableAt
    ((hU m).mem_nhds hm)).congr_of_eventuallyEq
      (Eventually.mono ((hU m).mem_nhds hm) (hg_agree m))).mdifferentiableWithinAt

private lemma exists_open_superset_isNormalMeromorphicOn_of_isCompact
    {ℱ : Set (ℂ → OnePoint ℂ)} {D K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D)
    (hloc : ∀ z₀ ∈ D, IsNormalMeromorphicAt ℱ D z₀) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ D ∧ K ⊆ U ∧ IsNormalMeromorphicOn ℱ U := by
  classical
  have hcov : ∀ z ∈ K, ∃ r > 0, ball z r ⊆ D ∧ IsNormalMeromorphicOn ℱ (ball z r) :=
    fun z hz ↦ hloc z (hKD hz)
  choose r hr hballD hnorm using hcov
  obtain ⟨F, hF_sub⟩ := hK.elim_finite_subcover
    (fun z : K ↦ ball z.val (r z.val z.property))
    (fun _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
  refine ⟨⋃ x ∈ F, ball x.val (r x.val x.property), isOpen_biUnion fun _ _ ↦ isOpen_ball,
    iUnion₂_subset fun x _ ↦ hballD x.val x.property, hF_sub, ?_⟩
  clear hF_sub
  induction F using Finset.induction with
  | empty =>
    intro f _
    exact ⟨id, fun _ ↦ ((0 : ℂ) : OnePoint ℂ), strictMono_id,
      fun _ hz ↦ False.elim (by simp at hz), by simp⟩
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isNormalMeromorphicOn_union isOpen_ball (isOpen_biUnion fun _ _ ↦ isOpen_ball)
      (hnorm a.val a.property) ih

/-- **Normality is a local property on open planar sets**: on an open set `D ⊆ ℂ`, a family `ℱ` is
normal on `D` if and only if `ℱ` is normal at every point `z₀ ∈ D`. -/
theorem isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt {ℱ : Set (ℂ → OnePoint ℂ)}
    {D : Set ℂ} (hD : IsOpen D) :
    IsNormalMeromorphicOn ℱ D ↔ ∀ z₀ ∈ D, IsNormalMeromorphicAt ℱ D z₀ := by
  refine ⟨fun h z₀ hz₀ ↦ ?_, fun hloc ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
    exact ⟨r, hr, hball, h.mono hball⟩
  · classical
    rcases eq_or_ne D univ with rfl | hD_ne_univ
    · have hex : ∀ m : ℕ, ∃ U : Set ℂ, IsOpen U ∧ U ⊆ univ ∧
          closedBall (0 : ℂ) (m + 1) ⊆ U ∧ IsNormalMeromorphicOn ℱ U := fun m ↦
        exists_open_superset_isNormalMeromorphicOn_of_isCompact
          (isCompact_closedBall (0 : ℂ) (m + 1)) (subset_univ _) hloc
      choose U hU_open _ hU_sub hU_norm using hex
      have huniv : (⋃ m, U m) = univ := eq_univ_iff_forall.mpr fun z ↦
        mem_iUnion.mpr ⟨Nat.ceil ‖z‖, hU_sub _ (mem_closedBall_zero_iff.mpr
          ((Nat.le_ceil ‖z‖).trans (by linarith)))⟩
      simpa [huniv] using isNormalMeromorphicOn_iUnion hU_open hU_norm
    · have hcompl_ne : Dᶜ.Nonempty := nonempty_compl.mpr hD_ne_univ
      let K : ℕ → Set ℂ := fun m ↦
        closedBall (0 : ℂ) (m + 1) ∩ {z : ℂ | ((m + 2 : ℝ))⁻¹ ≤ infDist z Dᶜ}
      have hK_cpt : ∀ m, IsCompact (K m) := fun m ↦
        (isCompact_closedBall (0 : ℂ) (m + 1)).of_isClosed_subset
          (isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt Dᶜ)))
          inter_subset_left
      have hK_sub : ∀ m, K m ⊆ D := fun m z hz ↦ by
        by_contra hzD
        have hz2 : ((m + 2 : ℝ))⁻¹ ≤ infDist z Dᶜ := hz.2
        rw [infDist_zero_of_mem hzD] at hz2
        have hpos : (0 : ℝ) < ((m + 2 : ℝ))⁻¹ := by positivity
        exact not_le_of_gt hpos hz2
      have hex : ∀ m : ℕ, ∃ U : Set ℂ, IsOpen U ∧ U ⊆ D ∧ K m ⊆ U ∧
          IsNormalMeromorphicOn ℱ U := fun m ↦
        exists_open_superset_isNormalMeromorphicOn_of_isCompact (hK_cpt m) (hK_sub m) hloc
      choose U hU_open hU_D hK_U hU_norm using hex
      have hUnion : (⋃ m, U m) = D := by
        refine Subset.antisymm (iUnion_subset hU_D) fun z hz ↦ ?_
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z hz
        have hdist : r ≤ infDist z Dᶜ :=
          (le_infDist hcompl_ne).mpr fun y hy ↦ by
            by_contra hlt
            push Not at hlt
            rw [dist_comm] at hlt
            exact hy (hball hlt)
        let m : ℕ := max (Nat.ceil ‖z‖) (Nat.ceil r⁻¹)
        have hm1 : ‖z‖ ≤ m + 1 :=
          (Nat.le_ceil ‖z‖).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans
            (le_add_of_nonneg_right zero_le_one))
        have hm2 : ((m + 2 : ℝ))⁻¹ ≤ r := by
          have hrinv : r⁻¹ ≤ m + 2 :=
            (Nat.le_ceil r⁻¹).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans
              (le_add_of_nonneg_right zero_le_two))
          exact inv_le_of_inv_le₀ hr hrinv
        exact mem_iUnion.mpr ⟨m, hK_U m ⟨mem_closedBall_zero_iff.mpr hm1, hm2.trans hdist⟩⟩
      simpa [hUnion] using isNormalMeromorphicOn_iUnion hU_open hU_norm

/-- **Sequential normality is local on open planar sets**: for a sequence `F` of maps holomorphic
into `OnePoint ℂ` on an open set `D`, `F` is sequentially normal on `D` if and only if `F` is
sequentially normal at every point `z₀ ∈ D`. -/
theorem isNormalMeromorphicSeqOn_iff_forall_isNormalMeromorphicSeqAt {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsNormalMeromorphicSeqOn F D ↔ ∀ z₀ ∈ D, IsNormalMeromorphicSeqAt F D z₀ := by
  rw [isNormalMeromorphicSeqOn_iff_setOn hF,
    isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt hD]
  exact forall₂_congr fun z₀ _ ↦ (isNormalMeromorphicSeqAt_iff_setAt hF).symm

/-- **Concrete witness 1**: the constant maps `n ↦ ((n : ℂ) : OnePoint ℂ)` converge chordally to
`∞` on all of `ℂ`. -/
theorem tendstoChordallyOn_natCast_infty :
    TendstoChordallyOn (fun (n : ℕ) (_ : ℂ) ↦ ((n : ℂ) : OnePoint ℂ))
      (fun _ ↦ (∞ : OnePoint ℂ)) atTop univ := by
  rw [tendstoChordallyOn_coe_infty_iff_forall_isCompact isOpen_univ]
  intro M K _ _
  refine eventually_atTop.mpr ⟨Nat.ceil (max M 0), fun n hn _ _ ↦ ?_⟩
  have hn_real : (Nat.ceil (max M 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [Complex.norm_natCast]
  exact ((le_max_left M 0).trans (Nat.le_ceil _)).trans hn_real

/-- **Concrete witness 2**: the linear-rescaling family `z ↦ n * z` is NOT normal at `0` on the
unit disc `ball (0 : ℂ) 1`. -/
theorem not_isNormalMeromorphicAt_range_natCast_mul :
    ¬ IsNormalMeromorphicAt
      (Set.range fun (n : ℕ) (z : ℂ) ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ))
      (ball (0 : ℂ) 1) 0 := by
  rintro ⟨r, hr, -, hnorm⟩
  let f : ℕ → ℂ → OnePoint ℂ := fun n z ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ)
  obtain ⟨φ, g, hφ, hg, hconv⟩ := hnorm f fun n ↦ ⟨n, rfl⟩
  have hg0 : g 0 = ((0 : ℂ) : OnePoint ℂ) := by
    have h1 := hconv.tendsto_at (mem_ball_self hr)
    have h2 : Tendsto (fun k ↦ f (φ k) 0) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by simp [f]
    exact tendsto_nhds_unique h1 h2
  have hginf : ∀ x : ℝ, 0 < x → x < r → g (x : ℂ) = ∞ := by
    intro x hx0 hxr
    have hmem : (x : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx0.le]
      exact hxr
    have hlim_inf : Tendsto (fun k ↦ f (φ k) (x : ℂ)) atTop (𝓝 (∞ : OnePoint ℂ)) := by
      rw [← tendsto_sphericalChordalDist_iff, Metric.tendsto_atTop]
      intro ε hε
      let N : ℕ := Nat.ceil ((2 / ε) / x) + 1
      refine ⟨N, fun k hk ↦ ?_⟩
      have hφk : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ.id_le k))
      have hprod_gt : 2 / ε < ‖(φ k : ℂ) * (x : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, norm_real, Real.norm_of_nonneg hx0.le]
        have hN_gt : (2 / ε) / x < (N : ℝ) := by
          dsimp [N]
          push_cast
          linarith [Nat.le_ceil ((2 / ε) / x)]
        calc
          2 / ε = ((2 / ε) / x) * x := (div_mul_cancel₀ _ hx0.ne').symm
          _ < (N : ℝ) * x := mul_lt_mul_of_pos_right hN_gt hx0
          _ ≤ (φ k : ℝ) * x := mul_le_mul_of_nonneg_right hφk hx0.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphericalChordalDist_nonneg _ _)]
      dsimp [f]
      rw [sphericalChordalDist_coe_infty]
      have hsqrt : 2 / ε < Real.sqrt (1 + ‖(φ k : ℂ) * (x : ℂ)‖ ^ 2) := by
        calc
          2 / ε < ‖(φ k : ℂ) * (x : ℂ)‖ := hprod_gt
          _ = Real.sqrt (‖(φ k : ℂ) * (x : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (1 + ‖(φ k : ℂ) * (x : ℂ)‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      calc
        2 / Real.sqrt (1 + ‖(φ k : ℂ) * (x : ℂ)‖ ^ 2) < 2 / (2 / ε) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hsqrt
        _ = ε := by field_simp [hε.ne']
    exact tendsto_nhds_unique (hconv.tendsto_at hmem) hlim_inf
  have hg_cont0 : ContinuousAt g 0 :=
    (hg 0 (mem_ball_self hr)).mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
      |>.continuousAt
  let seq : ℕ → ℂ := fun m ↦ ((r / (2 * ((m : ℝ) + 1)) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun m : ℕ ↦ r / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (r / (2 * ε)), fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hm1 : r / (2 * ε) < (m : ℝ) + 1 :=
        lt_of_le_of_lt (Nat.le_ceil _) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm])
      have hlt : r < ε * (2 * ((m : ℝ) + 1)) := by
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm1
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr hlt
    simpa [seq, Function.comp_def] using (continuous_ofReal.tendsto 0).comp hreal
  have hseq_inf : ∀ m : ℕ, g (seq m) = ∞ := fun m ↦ by
    refine hginf (r / (2 * ((m : ℝ) + 1))) (by positivity) ?_
    have hge : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      r / (2 * ((m : ℝ) + 1)) ≤ r / 2 :=
        div_le_div_of_nonneg_left hr.le (by norm_num) hge
      _ < r := half_lt_self hr
  have hlim1 : Tendsto (g ∘ seq) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
    hg0 ▸ hg_cont0.tendsto.comp hseq_tendsto
  have hlim2 : Tendsto (g ∘ seq) atTop (𝓝 (∞ : OnePoint ℂ)) :=
    (tendsto_const_nhds (x := (∞ : OnePoint ℂ))).congr fun m ↦ (hseq_inf m).symm
  exact OnePoint.infty_ne_coe 0 (tendsto_nhds_unique hlim2 hlim1)

/-- Sequential non-normality of `z ↦ n * z` at `0` on `ball (0 : ℂ) 1`. -/
theorem not_isNormalMeromorphicSeqAt_natCast_mul :
    ¬ IsNormalMeromorphicSeqAt (fun (n : ℕ) (z : ℂ) ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ))
      (ball (0 : ℂ) 1) 0 := by
  rw [isNormalMeromorphicSeqAt_iff_setAt]
  · exact not_isNormalMeromorphicAt_range_natCast_mul
  · intro n z _
    exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_const (n : ℂ) |>.mul differentiableAt_id))).mdifferentiableWithinAt

end NormalFamilies

end Complex

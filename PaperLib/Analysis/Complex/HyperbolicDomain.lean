/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.Ball
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Hyperbolic Planar Domains: Local Equivalence, Schwarz–Pick, and Strict Contraction

This module re-exports `PaperLib.Analysis.Complex.HyperbolicDomain.Basic` and develops the
geometric and contractive theory of the curvature-`-1` hyperbolic metric on planar hyperbolic open
sets `W ⊆ ℂ`:

1. **Local Euclidean equivalence and small simply connected hyperbolic balls**:
   every hyperbolic ball contains a Euclidean ball
   (`Complex.exists_ball_subset_domainHyperbolicBall`), covering maps are injective on small
   lifted hyperbolic balls inside simply connected neighborhoods
   (`Complex.injOn_covering_of_domainHyperbolicBall_subset`), `domainHyperbolicDist W` agrees
   verbatim with `2 * TauCeti.hyperbolicDist` there
   (`Complex.domainHyperbolicDist_eq_two_mul_hyperbolicDist_of_injOn`), and every point `x ∈ W`
   has arbitrarily small simply connected hyperbolic balls biholomorphic to `Metric.ball (0 : ℂ) 1`
   with compact closure inside any prescribed Euclidean neighborhood
   (`Complex.exists_radius_closure_domainHyperbolicBall_subset`).
2. **Schwarz–Pick contraction, covering non-expansion, and strict contraction**:
   global Schwarz–Pick contraction (`Complex.domainHyperbolicDist_map_le`), domain inclusion
   monotonicity (`Complex.domainHyperbolicDist_le_of_subset`), covering inverse branch
   non-expansion (`Complex.domainHyperbolicDist_covering_inverse_le`), and uniform strict
   contraction `k ∈ (0, 1)` for covering inverse branches associated with strict component
   inclusions `W₁' ⊂ W₁` (`Complex.domainHyperbolicDist_covering_inverse_strict_contraction`).
3. **Concrete positive and negative witnesses**: unit disc, right half-plane step bound, strict
   sub-disc contraction, `Set.univ`, and disconnected hyperbolic open sets.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

private lemma isCoveringMap_congr_target {E B₁ B₂ : Set ℂ} {p : ℂ → ℂ} (hB : B₁ = B₂)
    {hm₁ : MapsTo p E B₁} (hc₁ : IsCoveringMap (hm₁.restrict p E B₁))
    {hm₂ : MapsTo p E B₂} : IsCoveringMap (hm₂.restrict p E B₂) := by
  subst hB; exact hc₁

/-! ### Section 4: Local Euclidean Equivalence and Small Simply Connected Balls -/

section LocalEquivalence

/-- Every hyperbolic ball `domainHyperbolicBall W x r` of positive radius centered at `x ∈ W`
contains a Euclidean ball `Metric.ball x δ` (`δ > 0`). -/
theorem exists_ball_subset_domainHyperbolicBall {W : Set ℂ} (hW : IsHyperbolicOpen W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ball x δ ⊆ domainHyperbolicBall W x r :=
  Metric.isOpen_iff.mp (isOpen_domainHyperbolicBall hW x r) x
    (mem_domainHyperbolicBall_self hW hx hr)

/-- If `domainHyperbolicBall W x (3 * r)` lies inside a simply connected open subset `s ⊆ W`,
then any holomorphic universal covering `p : ball 0 1 → connectedComponentIn W x` sending
`u₀ ↦ x` is injective on the lifted disc hyperbolic ball of radius `3 * r / 2`. -/
theorem injOn_covering_of_domainHyperbolicBall_subset {W s : Set ℂ}
    (hW : IsHyperbolicOpen W) (hs_sc : IsSimplyConnected s) (hsW : s ⊆ W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r) (hball_sub : domainHyperbolicBall W x (3 * r) ⊆ s)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W x)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W x)))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hpu₀ : p u₀ = x) :
    InjOn p {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist u₀ u < 3 * r} := by
  have hC := hW.isHyperbolicDomain_connectedComponentIn hx
  let B₃ : Set ℂ := {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist u₀ u < 3 * r}
  have hB₃_eq : B₃ = ball (TauCeti.pseudoHyperbolicCenter u₀ (Real.tanh (3 * r / 2)))
      (TauCeti.pseudoHyperbolicRadius u₀ (Real.tanh (3 * r / 2))) := by
    rw [← TauCeti.sep_ball_hyperbolicDist_lt_eq_ball (mem_ball_zero_iff.mp hu₀)]
    ext u
    simp only [B₃, mem_ofPred_eq, TauCeti.hyperbolicDist_comm]
    constructor <;> rintro ⟨hu, hlt⟩ <;> exact ⟨hu, by linarith⟩
  have hB₃_conv : Convex ℝ B₃ := hB₃_eq ▸ convex_ball _ _
  have : SimplyConnectedSpace s := hs_sc
  have hs_pre : IsPreconnected s := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hsC : s ⊆ connectedComponentIn W x := hs_pre.subset_connectedComponentIn
    (hball_sub (mem_domainHyperbolicBall_self hW hx (by positivity))) hsW
  have hp_im : ∀ u ∈ B₃, p u ∈ s := fun u hu ↦ by
    apply hball_sub
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC hdiff hcov hu₀ hpu₀ (3 * r)]
    exact ⟨u, hu, rfl⟩
  intro u₁ hu₁ u₂ hu₂ hpeq
  let γ : C(unitInterval, ℂ) := ⟨fun t ↦ (1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂, by fun_prop⟩
  have hγ_mem : ∀ t : unitInterval, γ t ∈ B₃ := fun t ↦
    hB₃_conv hu₁ hu₂ (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  let Γ : C(unitInterval, ball (0 : ℂ) 1) :=
    ⟨fun t ↦ ⟨γ t, (hγ_mem t).1⟩, Continuous.subtype_mk γ.continuous _⟩
  let δs : Path (⟨p u₁, hp_im u₁ hu₁⟩ : s) ⟨p u₁, hp_im u₁ hu₁⟩ :=
    { toFun t := ⟨p (γ t), hp_im (γ t) (hγ_mem t)⟩
      continuous_toFun := Continuous.subtype_mk
        (hdiff.continuousOn.comp_continuous γ.continuous fun t ↦ (hγ_mem t).1) _
      source' := Subtype.ext (by simp [γ])
      target' := Subtype.ext (by simp [γ, hpeq]) }
  let ιs : C(s, connectedComponentIn W x) :=
    ⟨fun y ↦ ⟨y.val, hsC y.property⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
  let δC : Path (⟨p u₁, hsC (hp_im u₁ hu₁)⟩ : connectedComponentIn W x)
      ⟨p u₁, hsC (hp_im u₁ hu₁)⟩ :=
    δs.map ιs.continuous
  have hhom_s : δs.toContinuousMap.HomotopicRel
      (Path.refl (⟨p u₁, hp_im u₁ hu₁⟩ : s)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic δs _
  have hhom_C : δC.toContinuousMap.HomotopicRel
      (Path.refl (⟨p u₁, hsC (hp_im u₁ hu₁)⟩ : connectedComponentIn W x)).toContinuousMap {0, 1} :=
    hhom_s.map fun H ↦ H.compContinuousMap ιs
  have hlift_eq := hcov.liftPath_apply_one_eq_of_homotopicRel hhom_C ⟨u₁, hu₁.1⟩
    (Subtype.ext (by simp [MapsTo.restrict, Subtype.map]))
    (Subtype.ext (by simp [MapsTo.restrict, Subtype.map]))
  have hΓ_eq : Γ = hcov.liftPath δC.toContinuousMap ⟨u₁, hu₁.1⟩
      (Subtype.ext (by simp [δC, δs, γ, ιs, MapsTo.restrict, Subtype.map])) :=
    (hcov.eq_liftPath_iff' _).mpr ⟨by ext t; rfl, Subtype.ext (by simp [Γ, γ])⟩
  have hconst_eq : ContinuousMap.const unitInterval (⟨u₁, hu₁.1⟩ : ball (0 : ℂ) 1) =
      hcov.liftPath
        (Path.refl (⟨p u₁, hsC (hp_im u₁ hu₁)⟩ : connectedComponentIn W x)).toContinuousMap
        ⟨u₁, hu₁.1⟩ (Subtype.ext (by simp [MapsTo.restrict, Subtype.map])) :=
    (hcov.eq_liftPath_iff' _).mpr ⟨by ext t; rfl, rfl⟩
  change (hcov.liftPath δC.toContinuousMap ⟨u₁, hu₁.1⟩ _) 1 =
    (hcov.liftPath
      (Path.refl (⟨p u₁, hsC (hp_im u₁ hu₁)⟩ : connectedComponentIn W x)).toContinuousMap
      ⟨u₁, hu₁.1⟩ _) 1 at hlift_eq
  rw [← hΓ_eq, ← hconst_eq] at hlift_eq
  simpa [Γ, γ] using (congrArg Subtype.val hlift_eq).symm

/-- If a holomorphic universal covering `p` is injective on the lifted disc hyperbolic ball of
radius `3 * r / 2` around `u₀`, then `domainHyperbolicDist W` on `domainHyperbolicBall W x r`
agrees verbatim with `2 * TauCeti.hyperbolicDist` on the lifted disc ball of radius `r / 2`. -/
theorem domainHyperbolicDist_eq_two_mul_hyperbolicDist_of_injOn {W : Set ℂ} {x : ℂ}
    (hC : IsHyperbolicDomain (connectedComponentIn W x))
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W x)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W x)))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hinj : InjOn p {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist u₀ u < 3 * r})
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1)
    (hdu : 2 * TauCeti.hyperbolicDist u₀ u < r)
    (hdv : 2 * TauCeti.hyperbolicDist u₀ v < r) :
    domainHyperbolicDist W (p u) (p v) =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist u v) := by
  have hCeq : connectedComponentIn W (p u) = connectedComponentIn W x :=
    (connectedComponentIn_eq (hmaps hu)).symm
  have hCu : IsHyperbolicDomain (connectedComponentIn W (p u)) := hCeq ▸ hC
  have hmaps' : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W (p u)) :=
    fun w hw ↦ hCeq ▸ hmaps hw
  have hcov' :
      IsCoveringMap (hmaps'.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W (p u))) :=
    isCoveringMap_congr_target hCeq.symm hcov
  obtain ⟨v', hv', hpv', heq⟩ :=
    exists_hyperbolicDist_eq_domainHyperbolicDist hCu (hCeq ▸ hmaps hv) hdiff hcov' hu rfl
  rw [heq]
  have hle : 2 * TauCeti.hyperbolicDist u v' ≤ 2 * TauCeti.hyperbolicDist u v := by
    have hnn : 0 ≤ 2 * TauCeti.hyperbolicDist u v :=
      mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg u v)
    refine (ENNReal.ofReal_le_ofReal_iff hnn).mp ?_
    rw [← heq, domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hCu (hCeq ▸ hmaps hv)
      hdiff hcov' hu rfl]
    exact iInf_le (fun v'' : {v'' : ℂ // v'' ∈ ball (0 : ℂ) 1 ∧ p v'' = p v} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist u v''.val)) ⟨v, hv, rfl⟩
  have htri_uv : TauCeti.hyperbolicDist u v ≤
      TauCeti.hyperbolicDist u₀ u + TauCeti.hyperbolicDist u₀ v := by
    simpa [TauCeti.hyperbolicDist_comm u₀ u] using TauCeti.hyperbolicDist_triangle hu hv hu₀
  have htri_u₀v' : TauCeti.hyperbolicDist u₀ v' ≤
      TauCeti.hyperbolicDist u₀ u + TauCeti.hyperbolicDist u v' :=
    TauCeti.hyperbolicDist_triangle hu₀ hv' hu
  have hnn : 0 ≤ TauCeti.hyperbolicDist u₀ v := TauCeti.hyperbolicDist_nonneg u₀ v
  rw [hinj ⟨hv', by linarith⟩ ⟨hv, by linarith⟩ hpv']

/-- On a small hyperbolic ball `D = domainHyperbolicBall W x r` with
`domainHyperbolicBall W x (3 * r) ⊆ s` for a simply connected set `s ⊆ W`, `D` is open,
connected, simply connected, and biholomorphic to `Metric.ball (0 : ℂ) 1` sending `x ↦ 0`. -/
theorem domainHyperbolicBall_isHyperbolicDomain_and_biholomorph {W s : Set ℂ}
    (hW : IsHyperbolicOpen W) (hs_sc : IsSimplyConnected s) (hsW : s ⊆ W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r)
    (hball_sub : domainHyperbolicBall W x (3 * r) ⊆ s) :
    IsHyperbolicDomain (domainHyperbolicBall W x r) ∧
      IsSimplyConnected (domainHyperbolicBall W x r) ∧
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        e.source = domainHyperbolicBall W x r ∧ e.target = ball (0 : ℂ) 1 ∧
          DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧ e x = 0 := by
  have hC := hW.isHyperbolicDomain_connectedComponentIn hx
  obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hx)
  have hinj3 := injOn_covering_of_domainHyperbolicBall_subset hW hs_sc hsW hx hr
    hball_sub hdiff hcov (mem_ball_self one_pos) hp0
  let ρ : ℝ := Real.tanh (r / 2)
  have hρ_pos : 0 < ρ :=
    Real.tanh_zero ▸ Real.tanh_lt_tanh_iff.mpr (by positivity : (0 : ℝ) < r / 2)
  have hρ_lt : ρ < 1 := Real.tanh_lt_one _
  have hD_eq : domainHyperbolicBall W x r = p '' ball (0 : ℂ) ρ := by
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC hdiff hcov (mem_ball_self one_pos) hp0 r,
      disc_hyperbolicBall_eq_ball]
  have hp_inj : InjOn p (ball (0 : ℂ) ρ) := hinj3.mono fun u hu ↦ by
    have hu' := (disc_hyperbolicBall_eq_ball r).symm ▸ hu
    exact ⟨hu'.1, by linarith [hu'.2]⟩
  have hp_diffρ : DifferentiableOn ℂ p (ball (0 : ℂ) ρ) := hdiff.mono (ball_subset_ball hρ_lt.le)
  have hD_open : IsOpen (domainHyperbolicBall W x r) := isOpen_domainHyperbolicBall hW x r
  have hD_sc : IsSimplyConnected (domainHyperbolicBall W x r) := by
    rw [hD_eq]
    exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      ((convex_ball (0 : ℂ) ρ).isSimplyConnected ⟨0, mem_ball_self hρ_pos⟩) hp_diffρ hp_inj
  have : SimplyConnectedSpace (domainHyperbolicBall W x r) := hD_sc
  have hD_conn : IsConnected (domainHyperbolicBall W x r) :=
    isConnected_iff_connectedSpace.mpr inferInstance
  let g : ℂ → ℂ := fun w ↦ p ((ρ : ℂ) * w)
  have hmul_mem : ∀ w ∈ ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ ball (0 : ℂ) ρ := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [mem_ball_zero_iff.mp hw]
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (domainHyperbolicBall W x r) := fun w hw ↦
    hD_eq ▸ ⟨(ρ : ℂ) * w, hmul_mem w hw, rfl⟩
  have hg_bij : BijOn g (ball (0 : ℂ) 1) (domainHyperbolicBall W x r) :=
    ⟨hg_maps,
      fun _ hw₁ _ hw₂ heq ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
        (hp_inj (hmul_mem _ hw₁) (hmul_mem _ hw₂) heq),
      fun z hz ↦ by
        rw [hD_eq] at hz; obtain ⟨u, hu, rfl⟩ := hz
        refine ⟨u / (ρ : ℂ), ?_,
          by simp [g, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]⟩
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          div_lt_one hρ_pos]
        exact mem_ball_zero_iff.mp hu⟩
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hp_diffρ.comp (differentiableOn_id.const_mul (ρ : ℂ)) hmul_mem
  let gInv : ℂ → ℂ := Function.invFunOn g (ball (0 : ℂ) 1)
  have hgInv_diff : DifferentiableOn ℂ gInv (domainHyperbolicBall W x r) := by
    have h := DifferentiableOn.invFunOn hg_diff isOpen_ball hg_bij.injOn
    rwa [hg_bij.image_eq] at h
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := gInv, invFun := g, source := domainHyperbolicBall W x r, target := ball (0 : ℂ) 1
      map_source' := fun z hz ↦ hg_bij.surjOn.mapsTo_invFunOn (hg_bij.image_eq ▸ hz)
      map_target' := hg_maps
      left_inv' := fun z hz ↦ by
        obtain ⟨u, hu, rfl⟩ := hg_bij.surjOn hz
        simp [gInv, hg_bij.injOn.leftInvOn_invFunOn hu]
      right_inv' := fun u hu ↦ hg_bij.injOn.leftInvOn_invFunOn hu
      open_source := hD_open, open_target := isOpen_ball
      continuousOn_toFun := hgInv_diff.continuousOn, continuousOn_invFun := hg_diff.continuousOn }
  let e_homeo : ball (0 : ℂ) 1 ≃ₜ domainHyperbolicBall W x r :=
    { toFun u := ⟨g u.val, hg_maps u.property⟩, invFun z := ⟨gInv z.val, e.map_source z.property⟩
      left_inv u := Subtype.ext (e.right_inv u.property), right_inv z :=
          Subtype.ext (e.left_inv z.property)
      continuous_toFun := Continuous.subtype_mk
        (hg_diff.continuousOn.comp_continuous continuous_subtypeVal fun u ↦ u.property) _
      continuous_invFun := Continuous.subtype_mk
        (hgInv_diff.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property) _ }
  refine ⟨⟨hD_open, hD_conn, g, hg_maps, hg_diff, e_homeo.isCoveringMap⟩,
    hD_sc, ⟨e, rfl, rfl, hgInv_diff, hg_diff, ?_⟩⟩
  change gInv x = 0
  rw [show x = g 0 by simp [g, hp0]]
  exact hg_bij.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)

/-- **Local equivalence of hyperbolic and Euclidean metrics**: for every `x ∈ W` and `ε > 0`
with `Metric.ball x ε ⊆ W`, there exists `r_W > 0` such that
`closure (domainHyperbolicBall W x (3 * r_W)) ⊆ Metric.ball x ε` (hence
`closure (domainHyperbolicBall W x r_W)` is compact inside `Metric.ball x ε`) and for all
`r ∈ Set.Ioc 0 r_W`, `domainHyperbolicBall W x r` is open, connected, simply connected, and
biholomorphic to `Metric.ball (0 : ℂ) 1` sending `x ↦ 0`. -/
theorem exists_radius_closure_domainHyperbolicBall_subset {W : Set ℂ} (hW : IsHyperbolicOpen W)
    {x : ℂ} (hx : x ∈ W) {ε : ℝ} (hε : 0 < ε) (hball : ball x ε ⊆ W) :
    ∃ r_W > 0, closure (domainHyperbolicBall W x (3 * r_W)) ⊆ ball x ε ∧
      IsCompact (closure (domainHyperbolicBall W x r_W)) ∧
      ∀ r ∈ Set.Ioc 0 r_W,
        IsHyperbolicDomain (domainHyperbolicBall W x r) ∧
        IsSimplyConnected (domainHyperbolicBall W x r) ∧
        ∃ e : OpenPartialHomeomorph ℂ ℂ,
          e.source = domainHyperbolicBall W x r ∧ e.target = ball (0 : ℂ) 1 ∧
            DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧ e x = 0 := by
  have hC := hW.isHyperbolicDomain_connectedComponentIn hx
  obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hx)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousAt_iff.mp
    (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt ε hε
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_lt : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let r_W : ℝ := (2 / 3) * Real.artanh δ₀
  have hrW_pos : 0 < r_W := mul_pos (by norm_num) (Real.artanh_pos ⟨hδ₀_pos, hδ₀_lt⟩)
  have hB₃_sub : {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist 0 u < 3 * r_W} ⊆
      closedBall (0 : ℂ) δ₀ := by
    rintro u ⟨hu, hlt⟩
    rw [mem_closedBall_zero_iff]
    have hlt' : TauCeti.hyperbolicDist u 0 ≤ 3 * r_W / 2 := by
      rw [TauCeti.hyperbolicDist_comm]; linarith
    rw [TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh (mem_ball_zero_iff.mp hu),
      show 3 * r_W / 2 = Real.artanh δ₀ by simp only [r_W]; ring,
      Real.tanh_artanh ⟨by linarith, hδ₀_lt⟩] at hlt'
    exact hlt'
  have hp_cl_sub : p '' closedBall (0 : ℂ) δ₀ ⊆ ball x ε := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← hp0, mem_ball]
    refine hδ_sub ?_
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.mp hu).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hp_cl_compact : IsCompact (p '' closedBall (0 : ℂ) δ₀) :=
    (isCompact_closedBall (0 : ℂ) δ₀).image_of_continuousOn
      (hdiff.continuousOn.mono (closedBall_subset_ball hδ₀_lt))
  have hcl_sub : closure (domainHyperbolicBall W x (3 * r_W)) ⊆ ball x ε := by
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC hdiff hcov (mem_ball_self one_pos) hp0
      (3 * r_W)]
    exact (closure_minimal (Set.image_mono hB₃_sub) hp_cl_compact.isClosed).trans hp_cl_sub
  have hcl_compact : IsCompact (closure (domainHyperbolicBall W x r_W)) := by
    refine hp_cl_compact.of_isClosed_subset isClosed_closure ?_
    refine (closure_mono
      (domainHyperbolicBall_mono x (by linarith [hrW_pos] : r_W ≤ 3 * r_W))).trans ?_
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC hdiff hcov (mem_ball_self one_pos) hp0
      (3 * r_W)]
    exact closure_minimal (Set.image_mono hB₃_sub) hp_cl_compact.isClosed
  refine ⟨r_W, hrW_pos, hcl_sub, hcl_compact, fun r ⟨hr0, hrrW⟩ ↦ ?_⟩
  exact domainHyperbolicBall_isHyperbolicDomain_and_biholomorph hW
    ((convex_ball x ε).isSimplyConnected ⟨x, mem_ball_self hε⟩) hball hx hr0
    ((domainHyperbolicBall_mono x (by linarith [hrrW] : 3 * r ≤ 3 * r_W)).trans
      (subset_closure.trans hcl_sub))

end LocalEquivalence

/-! ### Section 5: Schwarz–Pick Contraction, Covering Non-Expansion, and Strict Contraction -/

section Contraction

/-- **Global Schwarz–Pick contraction**: any holomorphic map `h : W₁ → W₂` between hyperbolic
open sets does not increase the hyperbolic distance. -/
theorem domainHyperbolicDist_map_le {W₁ W₂ : Set ℂ} (hW₁ : IsHyperbolicOpen W₁)
    (hW₂ : IsHyperbolicOpen W₂) {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h W₁)
    (hh_maps : MapsTo h W₁ W₂) {z : ℂ} (hz : z ∈ W₁) (w : ℂ) :
    domainHyperbolicDist W₂ (h z) (h w) ≤ domainHyperbolicDist W₁ z w := by
  by_cases hzw : w ∈ connectedComponentIn W₁ z
  · have hC₁ := hW₁.isHyperbolicDomain_connectedComponentIn hz
    have hC₁_sub_C₂ : h '' connectedComponentIn W₁ z ⊆ connectedComponentIn W₂ (h z) :=
      (hC₁.isPreconnected.image h (hh_diff.continuousOn.mono
        (connectedComponentIn_subset W₁ z))).subset_connectedComponentIn
        (mem_image_of_mem h (mem_connectedComponentIn hz))
        (image_subset_iff.mpr fun _ hy ↦ hh_maps (connectedComponentIn_subset W₁ z hy))
    have hC₂ := hW₂.isHyperbolicDomain_connectedComponentIn (hh_maps hz)
    obtain ⟨p₁, hmaps₁, hdiff₁, hcov₁, hp₁0⟩ :=
      exists_isCoveringMap_zero_eq hC₁ (mem_connectedComponentIn hz)
    obtain ⟨p₂, hmaps₂, hdiff₂, hcov₂, hp₂0⟩ :=
      exists_isCoveringMap_zero_eq hC₂ (mem_connectedComponentIn (hh_maps hz))
    obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hp₂φ⟩ := exists_holomorphic_lift_ball_of_isCoveringMap
      isOpen_ball (hh_diff.comp hdiff₁ (hmaps₁.mono_right (connectedComponentIn_subset W₁ z)))
      (fun u hu ↦ hC₁_sub_C₂ (mem_image_of_mem h (hmaps₁ hu))) Subset.rfl hmaps₂ hdiff₂ hcov₂
      (mem_ball_self one_pos) (mem_ball_self one_pos) (by simp [hp₁0, hp₂0])
    obtain ⟨v, hv, hp₁v, heq⟩ := exists_hyperbolicDist_eq_domainHyperbolicDist hC₁ hzw hdiff₁ hcov₁
      (mem_ball_self one_pos) hp₁0
    rw [heq, domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC₂
      (hC₁_sub_C₂ (mem_image_of_mem h hzw)) hdiff₂ hcov₂ (mem_ball_self one_pos) hp₂0]
    refine (iInf_le _ ⟨φ v, hφ_maps hv, (hp₂φ v hv).trans (by simp [hp₁v])⟩).trans ?_
    have hsp := TauCeti.hyperbolicDist_map_le hφ_diff hφ_maps (mem_ball_self one_pos) hv
    rw [hφ0] at hsp
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [domainHyperbolicDist_eq_top_of_notMem_right hzw]; exact le_top

/-- **Domain monotonicity**: shrinking a hyperbolic open set does not decrease its hyperbolic
distance. -/
theorem domainHyperbolicDist_le_of_subset {W W' : Set ℂ} (hW : IsHyperbolicOpen W)
    (hW'o : IsOpen W') (hsub : W' ⊆ W) (z w : ℂ) :
    domainHyperbolicDist W z w ≤ domainHyperbolicDist W' z w := by
  by_cases hz : z ∈ W'
  · simpa using domainHyperbolicDist_map_le (hW.mono hW'o hsub) hW differentiableOn_id hsub hz w
  · rw [domainHyperbolicDist_eq_top_of_notMem_left hz]; exact le_top

private lemma exists_covering_inverse_lift {W W₁' s : Set ℂ} (hW : IsHyperbolicOpen W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r)
    (hs_sc : IsSimplyConnected s) (hsW : s ⊆ W)
    (hball_sub : domainHyperbolicBall W x (3 * r) ⊆ s)
    {f F : ℂ → ℂ} (hW₁'o : IsOpen W₁') (hW₁'_sub : W₁' ⊆ connectedComponentIn W (F x))
    (hf_diff : DifferentiableOn ℂ f W₁') (hf_maps : MapsTo f W₁' (connectedComponentIn W x))
    (hf_cov : IsCoveringMap (hf_maps.restrict f W₁' (connectedComponentIn W x)))
    (hF_maps : MapsTo F (domainHyperbolicBall W x r) W₁')
    (hF_cont : ContinuousOn F (domainHyperbolicBall W x r))
    (hF_inv : ∀ z ∈ domainHyperbolicBall W x r, f (F z) = z) :
    ∃ (p₁ p₂ φ : ℂ → ℂ)
      (hmaps₁ : MapsTo p₁ (ball (0 : ℂ) 1) (connectedComponentIn W (F x)))
      (hmaps₂ : MapsTo p₂ (ball (0 : ℂ) 1) (connectedComponentIn W x)),
      DifferentiableOn ℂ p₁ (ball (0 : ℂ) 1) ∧
      IsCoveringMap (hmaps₁.restrict p₁ (ball (0 : ℂ) 1) (connectedComponentIn W (F x))) ∧
      DifferentiableOn ℂ p₂ (ball (0 : ℂ) 1) ∧
      IsCoveringMap (hmaps₂.restrict p₂ (ball (0 : ℂ) 1) (connectedComponentIn W x)) ∧
      p₂ 0 = x ∧
      InjOn p₂ {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist 0 u < 3 * r} ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ u ∈ ball (0 : ℂ) 1, p₁ (φ u) ∈ W₁') ∧
      p₁ '' (ball (0 : ℂ) 1) = connectedComponentIn W (F x) ∧
      ∀ z ∈ domainHyperbolicBall W x r, ∃ u ∈ ball (0 : ℂ) (Real.tanh (r / 2)),
        p₂ u = z ∧ F z = p₁ (φ u) ∧ 2 * TauCeti.hyperbolicDist 0 u < r := by
  have hxD := mem_domainHyperbolicBall_self hW hx hr
  have hFxW : F x ∈ W := connectedComponentIn_subset W (F x) (hW₁'_sub (hF_maps hxD))
  have hC₁ := hW.isHyperbolicDomain_connectedComponentIn hFxW
  have hC₂ := hW.isHyperbolicDomain_connectedComponentIn hx
  obtain ⟨p₁, hmaps₁, hdiff₁, hcov₁, hp₁0⟩ :=
    exists_isCoveringMap_zero_eq hC₁ (mem_connectedComponentIn hFxW)
  obtain ⟨p₂, hmaps₂, hdiff₂, hcov₂, hp₂0⟩ :=
    exists_isCoveringMap_zero_eq hC₂ (mem_connectedComponentIn hx)
  have hinj₂ := injOn_covering_of_domainHyperbolicBall_subset hW hs_sc hsW hx hr
    hball_sub hdiff₂ hcov₂ (mem_ball_self one_pos) hp₂0
  obtain ⟨ptilde, hptilde_diff, hptilde_maps, hptilde_0, hf_ptilde⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap hW₁'o hdiff₂ hmaps₂ Subset.rfl
      hf_maps hf_diff hf_cov (mem_ball_self one_pos) (hF_maps hxD) (hp₂0.trans (hF_inv x hxD).symm)
  obtain ⟨φ, hφ_diff, hφ_maps, _, hp₁φ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball hptilde_diff hptilde_maps hW₁'_sub
      hmaps₁ hdiff₁ hcov₁ (mem_ball_self one_pos) (mem_ball_self one_pos)
      (hptilde_0.trans hp₁0.symm)
  let ρ : ℝ := Real.tanh (r / 2)
  have hρ_pos : 0 < ρ :=
    Real.tanh_zero ▸ Real.tanh_lt_tanh_iff.mpr (by positivity : (0 : ℝ) < r / 2)
  have hρ_lt : ρ < 1 := Real.tanh_lt_one _
  have hD_eq : domainHyperbolicBall W x r = p₂ '' ball (0 : ℂ) ρ := by
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC₂ hdiff₂ hcov₂
        (mem_ball_self one_pos) hp₂0 r, disc_hyperbolicBall_eq_ball]
  have hp₂_mem_D : ∀ u : ball (0 : ℂ) ρ, p₂ u.val ∈ domainHyperbolicBall W x r := fun u ↦
    hD_eq ▸ ⟨u.val, u.property, rfl⟩
  let L₁ : ball (0 : ℂ) ρ → W₁' := fun u ↦ ⟨F (p₂ u.val), hF_maps (hp₂_mem_D u)⟩
  let L₂ : ball (0 : ℂ) ρ → W₁' :=
    fun u ↦ ⟨ptilde u.val, hptilde_maps (ball_subset_ball hρ_lt.le u.property)⟩
  have hL_comp : hf_maps.restrict f W₁' (connectedComponentIn W x) ∘ L₁ =
      hf_maps.restrict f W₁' (connectedComponentIn W x) ∘ L₂ := by
    ext u; change f (F (p₂ u.val)) = f (ptilde u.val)
    rw [hF_inv _ (hp₂_mem_D u), hf_ptilde _ (ball_subset_ball hρ_lt.le u.property)]
  have : PreconnectedSpace (ball (0 : ℂ) ρ) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) ρ).isPreconnected
  have hL_eq : L₁ = L₂ := hf_cov.eq_of_comp_eq
    (Continuous.subtype_mk (hF_cont.comp_continuous (hdiff₂.continuousOn.comp_continuous
      continuous_subtypeVal fun u ↦ ball_subset_ball hρ_lt.le u.property) hp₂_mem_D) _)
    (Continuous.subtype_mk (hptilde_diff.continuousOn.comp_continuous
      continuous_subtypeVal fun u ↦ ball_subset_ball hρ_lt.le u.property) _)
    hL_comp ⟨0, mem_ball_self hρ_pos⟩ (Subtype.ext <| by simp [L₁, L₂, hp₂0, hptilde_0])
  refine ⟨p₁, p₂, φ, hmaps₁, hmaps₂, hdiff₁, hcov₁, hdiff₂, hcov₂, hp₂0, hinj₂,
    hφ_diff, hφ_maps, fun u hu ↦ (hp₁φ u hu).symm ▸ hptilde_maps hu, ?_, fun z hz ↦ ?_⟩
  · ext y; exact ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ hmaps₁ hu, fun hy ↦ by
      obtain ⟨u, hu, rfl⟩ := surjective_of_isCoveringMap_ball hC₁.isConnected hcov₁ y hy
      exact ⟨u, hu, rfl⟩⟩
  · rw [hD_eq] at hz; obtain ⟨u, hu, rfl⟩ := hz
    have h1 := congrArg Subtype.val (congrFun hL_eq ⟨u, hu⟩)
    change F (p₂ u) = ptilde u at h1
    exact ⟨u, hu, rfl, h1.trans (hp₁φ u (ball_subset_ball hρ_lt.le hu)).symm,
      ((disc_hyperbolicBall_eq_ball r).symm ▸ hu).2⟩

private lemma domainHyperbolicDist_p_le_hyperbolicDist {W C : Set ℂ} (hW : IsHyperbolicOpen W)
    {y : ℂ} (hyW : y ∈ W) (hC_eq : C = connectedComponentIn W y)
    {p₁ : ℂ → ℂ} {hmaps₁ : MapsTo p₁ (ball (0 : ℂ) 1) C}
    (hdiff₁ : DifferentiableOn ℂ p₁ (ball (0 : ℂ) 1))
    (hcov₁ : IsCoveringMap (hmaps₁.restrict p₁ (ball (0 : ℂ) 1) C))
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    domainHyperbolicDist W (p₁ a) (p₁ b) ≤ ENNReal.ofReal (2 * TauCeti.hyperbolicDist a b) := by
  subst hC_eq
  have hC := hW.isHyperbolicDomain_connectedComponentIn hyW
  have hCeq : connectedComponentIn W (p₁ a) = connectedComponentIn W y :=
    (connectedComponentIn_eq (hmaps₁ ha)).symm
  have hmaps₁' : MapsTo p₁ (ball (0 : ℂ) 1) (connectedComponentIn W (p₁ a)) :=
    fun z hz ↦ hCeq ▸ hmaps₁ hz
  have hcov₁' : IsCoveringMap (hmaps₁'.restrict p₁ (ball (0 : ℂ) 1)
      (connectedComponentIn W (p₁ a))) := isCoveringMap_congr_target hCeq.symm hcov₁
  rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap (hCeq ▸ hC) (hCeq ▸ hmaps₁ hb)
    hdiff₁ hcov₁' ha rfl]
  exact iInf_le (fun v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p₁ v = p₁ b} ↦
    ENNReal.ofReal (2 * TauCeti.hyperbolicDist a v.val)) ⟨b, hb, rfl⟩

/-- **Covering inverse branch non-expansion** (Step 2 (2.3)): if `f` restricts to a holomorphic
covering from an open set `W₁' ⊆ W₁ ⊆ W` onto the connected component `W₂` of `W` containing `x`,
`D = domainHyperbolicBall W x r` has `domainHyperbolicBall W x (3 * r) ⊆ s` for a simply
connected set `s ⊆ W`, and `F : D → W₁'` is a holomorphic inverse branch of `f`, then `F` does
not increase `domainHyperbolicDist W`. -/
theorem domainHyperbolicDist_covering_inverse_le {W W₁' s : Set ℂ} (hW : IsHyperbolicOpen W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r)
    (hs_sc : IsSimplyConnected s) (hsW : s ⊆ W)
    (hball_sub : domainHyperbolicBall W x (3 * r) ⊆ s)
    {f F : ℂ → ℂ} (hW₁'o : IsOpen W₁') (hW₁'_sub : W₁' ⊆ connectedComponentIn W (F x))
    (hf_diff : DifferentiableOn ℂ f W₁')
    (hf_maps : MapsTo f W₁' (connectedComponentIn W x))
    (hf_cov : IsCoveringMap (hf_maps.restrict f W₁' (connectedComponentIn W x)))
    (hF_diff : DifferentiableOn ℂ F (domainHyperbolicBall W x r))
    (hF_maps : MapsTo F (domainHyperbolicBall W x r) W₁')
    (hF_inv : ∀ z ∈ domainHyperbolicBall W x r, f (F z) = z)
    {z w : ℂ} (hz : z ∈ domainHyperbolicBall W x r) (hw : w ∈ domainHyperbolicBall W x r) :
    domainHyperbolicDist W (F z) (F w) ≤ domainHyperbolicDist W z w := by
  obtain ⟨p₁, p₂, φ, hmaps₁, _, hdiff₁, hcov₁, hdiff₂, hcov₂, hp₂0, hinj₂, hφ_diff, hφ_maps,
      -, -, hpt⟩ :=
    exists_covering_inverse_lift hW hx hr hs_sc hsW hball_sub hW₁'o hW₁'_sub hf_diff hf_maps
      hf_cov hF_maps hF_diff.continuousOn hF_inv
  obtain ⟨u, hu, rfl, hFz, hdu⟩ := hpt z hz
  obtain ⟨v, hv, rfl, hFw, hdv⟩ := hpt w hw
  have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball (Real.tanh_lt_one _).le hu
  have hv1 : v ∈ ball (0 : ℂ) 1 := ball_subset_ball (Real.tanh_lt_one _).le hv
  rw [domainHyperbolicDist_eq_two_mul_hyperbolicDist_of_injOn
    (hW.isHyperbolicDomain_connectedComponentIn hx) hdiff₂ hcov₂
    (mem_ball_self one_pos) hinj₂ hu1 hv1 hdu hdv, hFz, hFw]
  have hFxW : F x ∈ W := connectedComponentIn_subset W (F x)
    (hW₁'_sub (hF_maps (mem_domainHyperbolicBall_self hW hx hr)))
  refine (domainHyperbolicDist_p_le_hyperbolicDist hW hFxW rfl hdiff₁ hcov₁
    (hφ_maps hu1) (hφ_maps hv1)).trans ?_
  have hsp := TauCeti.hyperbolicDist_map_le hφ_diff hφ_maps hu1 hv1
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma artanh_mul_le_mul_artanh {k p : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Real.artanh (k * p) ≤ k * Real.artanh p := by
  let g : ℝ → ℝ := fun t ↦ k * Real.artanh t - Real.artanh (k * t)
  have hmono : MonotoneOn g (Icc 0 p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 p) ?_ ?_ ?_
    · refine ContinuousOn.sub (continuousOn_const.mul (Real.continuousOn_artanh.mono fun t ht ↦
          ⟨by linarith [ht.1], ht.2.trans_lt hp1⟩)) ?_
      exact Real.continuousOn_artanh.comp (continuousOn_const.mul continuousOn_id) fun t ht ↦
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans hp1⟩
      have hkt_mem : k * t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      exact ((Real.differentiableAt_artanh ht_mem).const_mul k).sub
        ((Real.differentiableAt_artanh hkt_mem).comp t (differentiableAt_id.const_mul k))
        |>.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.trans hp1⟩
      have hkt_mem : k * t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hd1 : HasDerivAt (fun y : ℝ ↦ k * Real.artanh y) (k * (1 - t ^ 2)⁻¹) t :=
        (Real.hasDerivAt_artanh ht_mem).const_mul k
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.artanh (k * y)) ((1 - (k * t) ^ 2)⁻¹ * k) t :=
        (Real.hasDerivAt_artanh hkt_mem).comp t (by simpa using (hasDerivAt_id t).const_mul k)
      have hd := hd1.sub hd2
      change HasDerivAt (fun y ↦ k * Real.artanh y - Real.artanh (k * y)) _ t at hd
      change 0 ≤ deriv (fun y ↦ k * Real.artanh y - Real.artanh (k * y)) t
      rw [hd.deriv, sub_nonneg]
      have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
      have hsq : (k * t) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow]
        have hk2 : k ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg t) hk2
      have hinv : (1 - (k * t) ^ 2)⁻¹ ≤ (1 - t ^ 2)⁻¹ :=
        inv_anti₀ h1 (by linarith [hsq])
      calc (1 - (k * t) ^ 2)⁻¹ * k = k * (1 - (k * t) ^ 2)⁻¹ := mul_comm _ _
        _ ≤ k * (1 - t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hk0
  have h0p := hmono ⟨le_rfl, hp0⟩ ⟨hp0, le_rfl⟩ hp0
  rw [show g 0 = 0 by simp [g]] at h0p
  exact sub_nonneg.mp h0p

/-- **Strict contraction for strict inclusions** (Step 5 Claim 1): if `W₁' ⊂ W₁` is a strict
open subset of the connected component `W₁` of `W` containing `F x`, `f` restricts to a holomorphic
covering from `W₁'` onto the connected component `W₂` of `W` containing `x`,
`D = domainHyperbolicBall W x r` has `domainHyperbolicBall W x (3 * r) ⊆ s` for a simply
connected set `s ⊆ W`, and `F : D → W₁'` is a holomorphic inverse branch of `f`
(`∀ z ∈ D, f (F z) = z`), then there exists a uniform contraction factor `k ∈ Set.Ioo (0 : ℝ) 1`
such that for all `z, w ∈ D`,
`domainHyperbolicDist W (F z) (F w) ≤ ENNReal.ofReal k * domainHyperbolicDist W z w`. -/
theorem domainHyperbolicDist_covering_inverse_strict_contraction
    {W W₁' s : Set ℂ} (hW : IsHyperbolicOpen W)
    {x : ℂ} (hx : x ∈ W) {r : ℝ} (hr : 0 < r)
    (hs_sc : IsSimplyConnected s) (hsW : s ⊆ W)
    (hball_sub : domainHyperbolicBall W x (3 * r) ⊆ s)
    {f F : ℂ → ℂ} (hW₁'o : IsOpen W₁') (hW₁'_sub : W₁' ⊂ connectedComponentIn W (F x))
    (hf_diff : DifferentiableOn ℂ f W₁')
    (hf_maps : MapsTo f W₁' (connectedComponentIn W x))
    (hf_cov : IsCoveringMap (hf_maps.restrict f W₁' (connectedComponentIn W x)))
    (hF_diff : DifferentiableOn ℂ F (domainHyperbolicBall W x r))
    (hF_maps : MapsTo F (domainHyperbolicBall W x r) W₁')
    (hF_inv : ∀ z ∈ domainHyperbolicBall W x r, f (F z) = z) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ domainHyperbolicBall W x r,
      ∀ w ∈ domainHyperbolicBall W x r,
        domainHyperbolicDist W (F z) (F w) ≤ ENNReal.ofReal k * domainHyperbolicDist W z w := by
  obtain ⟨p₁, p₂, φ, hmaps₁, _, hdiff₁, hcov₁, hdiff₂, hcov₂, hp₂0, hinj₂, hφ_diff, hφ_maps,
      hφ_in_W₁', hp₁_surj, hpt⟩ :=
    exists_covering_inverse_lift hW hx hr hs_sc hsW hball_sub hW₁'o hW₁'_sub.subset hf_diff
      hf_maps hf_cov hF_maps hF_diff.continuousOn hF_inv
  have hφ_not_surj : ¬ ball (0 : ℂ) 1 ⊆ φ '' ball (0 : ℂ) 1 := by
    intro hsurj
    obtain ⟨y, hyW₁, hy_not⟩ := Set.exists_of_ssubset hW₁'_sub
    rw [← hp₁_surj] at hyW₁
    obtain ⟨w₀, hw₀, rfl⟩ := hyW₁
    obtain ⟨u, hu, huw₀⟩ := hsurj hw₀
    exact hy_not (huw₀ ▸ hφ_in_W₁' u hu)
  have hψ_not_rot : ∀ u ∈ ball (0 : ℂ) 1, ∀ c : ℂ, ‖c‖ = 1 →
      ¬ EqOn (TauCeti.schwarzPickConjugate φ u) (fun ζ ↦ c * ζ) (ball (0 : ℂ) 1) := by
    intro u hu c hc heq
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    apply hφ_not_surj
    intro w₀ hw₀
    let ξ : ℂ := (w₀ - φ u) / (1 - starRingEnd ℂ (φ u) * w₀)
    have hξ : ξ ∈ ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (mem_ball_zero_iff.mp (hφ_maps hu)) hw₀
    let η : ℂ := c⁻¹ * ξ
    have hη : η ∈ ball (0 : ℂ) 1 := by
      simpa [η, mem_ball_zero_iff, norm_inv, hc] using mem_ball_zero_iff.mp hξ
    let v : ℂ := (η - (-u)) / (1 - starRingEnd ℂ (-u) * η)
    have hv : v ∈ ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (by simpa [mem_ball_zero_iff] using hu) hη
    refine ⟨v, hv, ?_⟩
    have hη_eq : (v - u) / (1 - starRingEnd ℂ u * v) = η := by
      simpa [v, sub_neg_eq_add, map_neg, neg_mul] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
          (a := -u) (by simpa [mem_ball_zero_iff] using hu) hη
    have hψ_val := TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := φ)
      (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hv)
    have hce : TauCeti.schwarzPickConjugate φ u η = c * η := heq hη
    rw [hη_eq, hce, mul_inv_cancel_left₀ hc0 ξ] at hψ_val
    dsimp only [ξ] at hψ_val
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := φ u) (mem_ball_zero_iff.mp (hφ_maps hu)) hw₀
    have hinv' := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := φ u) (mem_ball_zero_iff.mp (hφ_maps hu)) (hφ_maps hv)
    dsimp only at hinv hinv'
    rw [hψ_val] at hinv
    exact hinv'.symm.trans hinv
  let θ : ℂ → ℝ := fun u ↦ ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖
  have hθ_eq : ∀ u ∈ ball (0 : ℂ) 1,
      θ u = ‖deriv φ u‖ * (1 - ‖u‖ ^ 2) / (1 - ‖φ u‖ ^ 2) := fun u hu ↦ by
    have hφu1 : ‖φ u‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hu)
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hd := (TauCeti.hasDerivAt_schwarzPickConjugate_zero
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hφu1.le hφu1)
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt).deriv
    rw [show θ u = ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖ from rfl, hd, norm_div, norm_mul,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hu1.le,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hφu1.le]
  have hθ_lt_one : ∀ u ∈ ball (0 : ℂ) 1, θ u < 1 := fun u hu ↦ by
    obtain ⟨hψ_diff, hψ_maps, hψ0⟩ :=
      TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
        hφ_diff hφ_maps (mem_ball_zero_iff.mp hu)
    have hψ_cl : MapsTo (TauCeti.schwarzPickConjugate φ u) (ball (0 : ℂ) 1)
        (closedBall (TauCeti.schwarzPickConjugate φ u 0) 1) := by
      rw [hψ0]; exact fun _ hw ↦ ball_subset_closedBall (hψ_maps hw)
    refine (Complex.norm_deriv_le_one_of_mapsTo_ball hψ_diff hψ_cl (by norm_num)).lt_of_ne
      fun heq ↦ ?_
    obtain ⟨c, hc, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hψ_diff hψ_cl ⟨0, mem_ball_self one_pos, by rw [dslope_same, div_one]; exact heq⟩
    exact hψ_not_rot u hu c (by simpa using hc) fun ζ hζ ↦ by
      simpa [hψ0, mul_comm] using haff hζ
  let ρ : ℝ := Real.tanh (r / 2)
  have hρ_pos : 0 < ρ :=
    Real.tanh_zero ▸ Real.tanh_lt_tanh_iff.mpr (by positivity : (0 : ℝ) < r / 2)
  have hρ_lt : ρ < 1 := Real.tanh_lt_one _
  let θ' : ℂ → ℝ := fun u ↦ ‖deriv φ u‖ * (1 - ‖u‖ ^ 2) / (1 - ‖φ u‖ ^ 2)
  have hθ'_cont : ContinuousOn θ' (closedBall (0 : ℂ) ρ) := by
    refine ((((hφ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
        (closedBall_subset_ball hρ_lt)).norm.mul
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn)).div
      (continuousOn_const.sub ((hφ_diff.continuousOn.mono
        (closedBall_subset_ball hρ_lt)).norm.pow 2)) fun u hu ↦ ?_
    have hφu1 : ‖φ u‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (closedBall_subset_ball hρ_lt hu))
    nlinarith [norm_nonneg (φ u)]
  obtain ⟨u₀, hu₀_cl, hu₀_max⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ_pos.le⟩ hθ'_cont
  let θ₀ : ℝ := θ' u₀
  have hθ₀_lt : θ₀ < 1 := by
    dsimp only [θ₀, θ']
    rw [← hθ_eq u₀ (closedBall_subset_ball hρ_lt hu₀_cl)]
    exact hθ_lt_one u₀ (closedBall_subset_ball hρ_lt hu₀_cl)
  let ρ₁ : ℝ := Real.tanh (2 * Real.artanh ρ)
  have hρ₁_nonneg : 0 ≤ ρ₁ :=
    Real.tanh_nonneg_iff.mpr (mul_nonneg (by norm_num) (Real.artanh_nonneg hρ_pos.le))
  have hρ₁_lt : ρ₁ < 1 := Real.tanh_lt_one _
  let k : ℝ := max (1 / 2) ((ρ₁ + θ₀) / (1 + ρ₁ * θ₀))
  have hθ₀_nonneg : 0 ≤ θ₀ := div_nonneg (mul_nonneg (norm_nonneg _)
    (by nlinarith [mem_ball_zero_iff.mp (closedBall_subset_ball hρ_lt hu₀_cl), norm_nonneg u₀]))
    (by nlinarith [mem_ball_zero_iff.mp (hφ_maps (closedBall_subset_ball hρ_lt hu₀_cl)),
      norm_nonneg (φ u₀)])
  have hk_mem : k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) ((div_lt_one (by nlinarith)).mpr (by nlinarith))⟩
  refine ⟨k, hk_mem, fun z hz w hw ↦ ?_⟩
  obtain ⟨u, hu, rfl, hFz, hdu⟩ := hpt z hz
  obtain ⟨v, hv, rfl, hFw, hdv⟩ := hpt w hw
  have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ_lt.le hu
  have hv1 : v ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ_lt.le hv
  rw [domainHyperbolicDist_eq_two_mul_hyperbolicDist_of_injOn
    (hW.isHyperbolicDomain_connectedComponentIn hx) hdiff₂ hcov₂
    (mem_ball_self one_pos) hinj₂ hu1 hv1 hdu hdv, hFz, hFw]
  have hFxW : F x ∈ W := connectedComponentIn_subset W (F x)
    (hW₁'_sub.subset (hF_maps (mem_domainHyperbolicBall_self hW hx hr)))
  refine (domainHyperbolicDist_p_le_hyperbolicDist hW hFxW rfl hdiff₁ hcov₁
    (hφ_maps hu1) (hφ_maps hv1)).trans ?_
  rw [← ENNReal.ofReal_mul hk_mem.1.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hhd_vu : TauCeti.hyperbolicDist v u ≤ 2 * Real.artanh ρ := by
    have htri := TauCeti.hyperbolicDist_triangle hv1 hu1 (mem_ball_self one_pos)
    have h1 : TauCeti.hyperbolicDist v 0 ≤ Real.artanh ρ := by
      rw [TauCeti.hyperbolicDist_zero_right]
      exact Real.artanh_le_artanh (by linarith [norm_nonneg v]) hρ_lt (mem_ball_zero_iff.mp hv).le
    have h2 : TauCeti.hyperbolicDist 0 u ≤ Real.artanh ρ := by
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
      exact Real.artanh_le_artanh (by linarith [norm_nonneg u]) hρ_lt (mem_ball_zero_iff.mp hu).le
    linarith
  have hp_vu_le : TauCeti.pseudoHyperbolicExpr v u ≤ ρ₁ := by
    have hp_lt1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hv1 hu1
    rw [TauCeti.hyperbolicDist_def] at hhd_vu
    have hle' := Real.tanh_strictMono.monotone hhd_vu
    rwa [Real.tanh_artanh ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg v u], hp_lt1⟩] at hle'
  let ξ : ℂ := (v - u) / (1 - starRingEnd ℂ u * v)
  have hξ_norm : ‖ξ‖ = TauCeti.pseudoHyperbolicExpr v u :=
    (TauCeti.pseudoHyperbolicExpr_def v u).symm
  obtain ⟨hψ_diff, hψ_maps, hψ0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
      hφ_diff hφ_maps (mem_ball_zero_iff.mp hu1)
  have hgen := Complex.norm_le_mul_div_of_mapsTo_ball_zero hψ_diff hψ_maps hψ0
    (hψ_not_rot u hu1) (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp hu1) hv1)
  have hderiv_le : ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖ ≤ θ₀ := by
    change θ u ≤ θ' u₀; rw [hθ_eq u hu1]; exact hu₀_max (ball_subset_closedBall hu)
  have hfrac_le : (‖ξ‖ + ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖) /
      (1 + ‖ξ‖ * ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖) ≤ k := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : ‖ξ‖ ≤ ρ₁ := hξ_norm.symm ▸ hp_vu_le
    have h2 : 0 ≤ ‖ξ‖ := norm_nonneg _
    have h3 : 0 ≤ ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖ := norm_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hθ₀_lt.le),
      mul_nonneg (sub_nonneg.mpr hρ₁_lt.le) (sub_nonneg.mpr hderiv_le)]
  have hph_le : TauCeti.pseudoHyperbolicExpr (φ v) (φ u) ≤
      k * TauCeti.pseudoHyperbolicExpr v u := by
    have hval : TauCeti.pseudoHyperbolicExpr (φ v) (φ u) =
        ‖TauCeti.schwarzPickConjugate φ u ξ‖ := by
      rw [TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula
        (mem_ball_zero_iff.mp hu1) (mem_ball_zero_iff.mp hv1), TauCeti.pseudoHyperbolicExpr_def]
    rw [hval, ← hξ_norm]
    calc ‖TauCeti.schwarzPickConjugate φ u ξ‖
        ≤ ‖ξ‖ * (‖ξ‖ + ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖) /
            (1 + ‖ξ‖ * ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖) := hgen
      _ = ‖ξ‖ * ((‖ξ‖ + ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖) /
            (1 + ‖ξ‖ * ‖deriv (TauCeti.schwarzPickConjugate φ u) 0‖)) := by ring
      _ ≤ ‖ξ‖ * k := mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg _)
      _ = k * ‖ξ‖ := mul_comm _ _
  have hφ_artanh : TauCeti.hyperbolicDist (φ u) (φ v) ≤ k * TauCeti.hyperbolicDist u v := by
    rw [TauCeti.hyperbolicDist_comm (φ u) (φ v), TauCeti.hyperbolicDist_comm u v,
      TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]
    exact (Real.artanh_le_artanh
      (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (φ v) (φ u)])
      (by nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg v u, hk_mem.1, hk_mem.2])
      hph_le).trans (artanh_mul_le_mul_artanh hk_mem.1.le hk_mem.2.le
        (TauCeti.pseudoHyperbolicExpr_nonneg v u)
        (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hv1 hu1))
  linarith

end Contraction

/-! ### Section 6: Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Concrete witness: the open unit disc is hyperbolic and has exact curvature-`-1` distance. -/
theorem witness_unitBall_hyperbolic :
    IsHyperbolicOpen (ball (0 : ℂ) 1) ∧
      domainHyperbolicDist (ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) =
        ENNReal.ofReal (2 * Real.artanh (1 / 2)) := by
  refine ⟨isHyperbolicDomain_ball_zero_one.isHyperbolicOpen, ?_⟩
  rw [domainHyperbolicDist_ball_zero_one (mem_ball_self one_pos) (by norm_num),
    TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
  norm_num

/-- Concrete witness: the right half-plane `{z | 0 < z.re}` is hyperbolic and satisfies the `1 / n`
step estimate at `w₀ = 1`, `n = 2`. -/
theorem witness_rightHalfPlane_step :
    IsHyperbolicOpen {z : ℂ | 0 < z.re} ∧
      domainHyperbolicDist {z : ℂ | 0 < z.re} 3 4 ≤ ENNReal.ofReal (1 / 2) := by
  refine ⟨(isHyperbolicDomain_rightHalfPlane 0).isHyperbolicOpen, ?_⟩
  convert domainHyperbolicDist_rightHalfPlane_add_nat_le (R := 0) (w₀ := 1)
    (by simp) (n := 2) (by norm_num) using 2 <;> norm_num

/-- Concrete witness: `z ↦ z / 2` on `ball (0 : ℂ) 1` is an inverse branch of `w ↦ 2 * w`
from `W₁' = ball (0 : ℂ) (1 / 2) ⊂ ball (0 : ℂ) 1`, strictly contracting `domainHyperbolicDist`
on any small hyperbolic ball around `0`. -/
theorem witness_strict_contraction_subBall :
    ∃ r > 0, ∃ k ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z ∈ domainHyperbolicBall (ball (0 : ℂ) 1) 0 r,
        ∀ w ∈ domainHyperbolicBall (ball (0 : ℂ) 1) 0 r,
          domainHyperbolicDist (ball (0 : ℂ) 1) (z / 2) (w / 2) ≤
            ENNReal.ofReal k * domainHyperbolicDist (ball (0 : ℂ) 1) z w := by
  have hW := isHyperbolicDomain_ball_zero_one.isHyperbolicOpen
  obtain ⟨r, hr, hcl_sub, -, -⟩ := exists_radius_closure_domainHyperbolicBall_subset hW
    (mem_ball_self one_pos) one_pos Subset.rfl
  let W₁' : Set ℂ := ball (0 : ℂ) (1 / 2)
  have hcc : connectedComponentIn (ball (0 : ℂ) 1) (0 / 2) = ball (0 : ℂ) 1 :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (by norm_num)
  have hcc0 : connectedComponentIn (ball (0 : ℂ) 1) 0 = ball (0 : ℂ) 1 := by simpa using hcc
  have hW₁'_sub : W₁' ⊂ connectedComponentIn (ball (0 : ℂ) 1) (0 / 2) := by
    rw [hcc]
    refine ⟨ball_subset_ball (by norm_num), fun h ↦ ?_⟩
    have : (3 / 4 : ℂ) ∈ W₁' := h (by norm_num)
    norm_num [W₁'] at this
  have hf_maps : MapsTo (fun w : ℂ ↦ 2 * w) W₁' (connectedComponentIn (ball (0 : ℂ) 1) 0) :=
    fun w hw ↦ by
      rw [hcc0, mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hw]
  have hinv_maps : ∀ z : connectedComponentIn (ball (0 : ℂ) 1) 0, z.val / 2 ∈ W₁' := fun z ↦ by
    have hz_ball : z.val ∈ ball (0 : ℂ) 1 :=
        connectedComponentIn_subset (ball (0 : ℂ) 1) 0 z.property
    simpa [W₁', mem_ball_zero_iff, norm_div] using by linarith [mem_ball_zero_iff.mp hz_ball]
  let e : W₁' ≃ₜ connectedComponentIn (ball (0 : ℂ) 1) 0 :=
    { toFun w := ⟨2 * w.val, hf_maps w.property⟩
      invFun z := ⟨z.val / 2, hinv_maps z⟩
      left_inv w := Subtype.ext (by ring), right_inv z := Subtype.ext (by ring)
      continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtypeVal.div_const 2) hinv_maps }
  have hF_maps : MapsTo (fun z : ℂ ↦ z / 2) (domainHyperbolicBall (ball (0 : ℂ) 1) 0 r) W₁' :=
    fun z hz ↦ by
      simpa [W₁', mem_ball_zero_iff, norm_div] using
        by linarith [mem_ball_zero_iff.mp (domainHyperbolicBall_subset _ _ _ hz)]
  obtain ⟨k, hk, hcontr⟩ := domainHyperbolicDist_covering_inverse_strict_contraction hW
    (mem_ball_self one_pos) hr
    ((convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩) Subset.rfl
    (subset_closure.trans hcl_sub) (W₁' := W₁') isOpen_ball hW₁'_sub
    (differentiableOn_id.const_mul 2) hf_maps e.isCoveringMap
    (differentiableOn_id.div_const 2) hF_maps (fun z _ ↦ by ring)
  exact ⟨r, hr, k, hk, hcontr⟩

/-- Negative witness: `Set.univ` is not a hyperbolic domain. -/
theorem not_isHyperbolicDomain_univ : ¬ IsHyperbolicDomain (Set.univ : Set ℂ) :=
  fun h ↦ h.ne_univ rfl

/-- Negative witness: two disjoint balls form a hyperbolic open set with infinite cross-component
distance, and not a hyperbolic domain. -/
theorem witness_disconnected_hyperbolicOpen :
    IsHyperbolicOpen (ball (0 : ℂ) 1 ∪ ball (4 : ℂ) 1) ∧
      ¬ IsHyperbolicDomain (ball (0 : ℂ) 1 ∪ ball (4 : ℂ) 1) ∧
      domainHyperbolicDist (ball (0 : ℂ) 1 ∪ ball (4 : ℂ) 1) 0 4 = ⊤ := by
  let W : Set ℂ := ball (0 : ℂ) 1 ∪ ball (4 : ℂ) 1
  have hdisj : Disjoint W (ball (2 : ℂ) (1 / 2)) := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) hz2
    · have h0 := mem_ball_zero_iff.mp hz
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [mem_ball, Complex.dist_eq] using hz2
      have hle : (2 : ℝ) ≤ ‖z‖ + ‖z - 2‖ := by simpa using norm_sub_le z (z - 2)
      linarith
    · have h4 : ‖z - 4‖ < 1 := by simpa [mem_ball, Complex.dist_eq] using hz
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [mem_ball, Complex.dist_eq] using hz2
      have hle : (2 : ℝ) ≤ ‖z - 2‖ + ‖z - 4‖ := by
        simpa [show (4 : ℂ) - 2 = 2 by norm_num] using norm_sub_le (z - 2) (z - 4)
      linarith
  have hhyp : IsHyperbolicOpen W :=
    isHyperbolicOpen_of_disjoint_ball (isOpen_ball.union isOpen_ball) (by norm_num) hdisj
  have hnot_conn : ¬ IsHyperbolicDomain W := fun h ↦ by
    rcases h.isPreconnected (ball (0 : ℂ) 1) (ball (4 : ℂ) 1) isOpen_ball isOpen_ball Subset.rfl
        ⟨0, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
        ⟨4, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩ with
      ⟨z, -, hz0, hz4⟩
    have h0 := mem_ball_zero_iff.mp hz0
    have h4 : ‖z - 4‖ < 1 := by simpa [mem_ball, Complex.dist_eq] using hz4
    have hle : (4 : ℝ) ≤ ‖z‖ + ‖z - 4‖ := by simpa using norm_sub_le z (z - 4)
    linarith
  have htop : domainHyperbolicDist W 0 4 = ⊤ := by
    refine domainHyperbolicDist_eq_top_of_notMem_right fun h4_in ↦ ?_
    have hclopen : IsClopen {z : W | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
      refine ⟨?_, isOpen_ball.preimage continuous_subtypeVal⟩
      rw [← isOpen_compl_iff]
      have heq : ({z : W | (z : ℂ) ∈ ball (0 : ℂ) 1} : Set W)ᶜ =
          (Subtype.val ⁻¹' ball (4 : ℂ) 1) := by
        ext ⟨z, hz⟩
        simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage]
        rcases hz with hz0 | hz4
        · refine ⟨fun h ↦ absurd hz0 h, fun hz4 ↦ ?_⟩
          have h0 := mem_ball_zero_iff.mp hz0
          have h4 : ‖z - 4‖ < 1 := by simpa [mem_ball, Complex.dist_eq] using hz4
          have hle : (4 : ℝ) ≤ ‖z‖ + ‖z - 4‖ := by simpa using norm_sub_le z (z - 4)
          linarith
        · exact ⟨fun _ ↦ hz4, fun _ hz0 ↦ by
            have h0 := mem_ball_zero_iff.mp hz0
            have h4 : ‖z - 4‖ < 1 := by simpa [mem_ball, Complex.dist_eq] using hz4
            have hle : (4 : ℝ) ≤ ‖z‖ + ‖z - 4‖ := by simpa using norm_sub_le z (z - 4)
            linarith⟩
      rw [heq]; exact isOpen_ball.preimage continuous_subtypeVal
    have hcc_sub := hclopen.connectedComponent_subset
      (show (⟨0, Or.inl (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)⟩ : W) ∈
        {z : W | (z : ℂ) ∈ ball (0 : ℂ) 1} from mem_ball_self one_pos)
    rw [connectedComponentIn_eq_image (Or.inl (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1))] at h4_in
    obtain ⟨z, hz, hz4⟩ := h4_in
    have hz_ball : (z : ℂ) ∈ ball (0 : ℂ) 1 := hcc_sub hz
    rw [hz4] at hz_ball
    norm_num [mem_ball_zero_iff] at hz_ball
  exact ⟨hhyp, hnot_conn, htop⟩

end Witnesses

end Complex

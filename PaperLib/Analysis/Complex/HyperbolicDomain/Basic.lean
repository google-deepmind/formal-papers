/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.Ball
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Hyperbolic Planar Domains, Open Sets, and Curvature-`-1` Distance

This module defines hyperbolic planar domains (`Complex.IsHyperbolicDomain`), hyperbolic open
sets (`Complex.IsHyperbolicOpen`), and the intrinsic curvature-`-1` hyperbolic distance
(`Complex.domainHyperbolicDist`) and hyperbolic balls (`Complex.domainHyperbolicBall`) on
arbitrary planar open sets `W ⊆ ℂ` under standard Lean axioms.

## Main declarations

* `Complex.IsHyperbolicDomain`, `Complex.IsHyperbolicOpen`,
  `Complex.isHyperbolicDomain_of_nonconstant_bounded_holomorphic`,
  `Complex.isHyperbolicDomain_of_disjoint_ball`, `Complex.isHyperbolicOpen_of_disjoint_ball`,
  `Complex.IsHyperbolicOpen.mono`.
* `Complex.domainHyperbolicDist`, `Complex.domainHyperbolicBall`,
  `Complex.domainHyperbolicDist_eq_iInf_of_isCoveringMap`,
  `Complex.domainHyperbolicDist_eq_iInf_right_of_isCoveringMap`,
  `Complex.exists_hyperbolicDist_eq_domainHyperbolicDist`, `Complex.domainHyperbolicDist_self`,
  `Complex.domainHyperbolicDist_comm`, `Complex.domainHyperbolicDist_triangle`,
  `Complex.domainHyperbolicDist_lt_top_iff`, `Complex.domainHyperbolicDist_eq_zero_iff`.
* `Complex.isHyperbolicDomain_ball_zero_one`, `Complex.domainHyperbolicDist_ball_zero_one`,
  `Complex.isHyperbolicDomain_rightHalfPlane`, `Complex.domainHyperbolicDist_rightHalfPlane`,
  `Complex.domainHyperbolicDist_rightHalfPlane_add_nat_le`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold

namespace Complex

/-! ### Section 1: Hyperbolic Domains and Hyperbolic Open Sets -/

section HyperbolicDomains

/-- A planar set `W : Set ℂ` is a **hyperbolic domain** if it is open, connected, and admits a
holomorphic covering map `p : Metric.ball (0 : ℂ) 1 → W`. -/
def IsHyperbolicDomain (W : Set ℂ) : Prop :=
  IsOpen W ∧ IsConnected W ∧
    ∃ (p : ℂ → ℂ) (hmaps : MapsTo p (ball (0 : ℂ) 1) W),
      DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
        IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W)

/-- Definitional characterization of `Complex.IsHyperbolicDomain`. -/
theorem isHyperbolicDomain_def (W : Set ℂ) :
    IsHyperbolicDomain W ↔
      IsOpen W ∧ IsConnected W ∧
        ∃ (p : ℂ → ℂ) (hmaps : MapsTo p (ball (0 : ℂ) 1) W),
          DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
            IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W) :=
  Iff.rfl

/-- Characterization of `Complex.IsHyperbolicDomain`. -/
@[simp, grind =]
theorem isHyperbolicDomain_iff {W : Set ℂ} :
    IsHyperbolicDomain W ↔
      IsOpen W ∧ IsConnected W ∧
        ∃ (p : ℂ → ℂ) (hmaps : MapsTo p (ball (0 : ℂ) 1) W),
          DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
            IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W) :=
  Iff.rfl

theorem IsHyperbolicDomain.isOpen {W : Set ℂ} (hW : IsHyperbolicDomain W) : IsOpen W := hW.1

theorem IsHyperbolicDomain.isConnected {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    IsConnected W := hW.2.1

theorem IsHyperbolicDomain.nonempty {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    W.Nonempty := hW.2.1.nonempty

theorem IsHyperbolicDomain.isPreconnected {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    IsPreconnected W := hW.2.1.isPreconnected

/-- Any covering map from `Metric.ball (0 : ℂ) 1` onto a connected set `W` is surjective. -/
theorem surjective_of_isCoveringMap_ball {W : Set ℂ} (hWc : IsConnected W)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) W}
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W)) :
    ∀ x ∈ W, ∃ u ∈ ball (0 : ℂ) 1, p u = x := by
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hWc.isPreconnected
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  intro x hx
  obtain ⟨⟨u, hu⟩, hpu⟩ := hcov.surjective ⟨x, hx⟩
  exact ⟨u, hu, congrArg Subtype.val hpu⟩

private noncomputable def ballMoebiusHomeomorph (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 where
  toFun u :=
    ⟨(u.val - (-a)) / (1 - starRingEnd ℂ (-a) * u.val),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (by simpa [mem_ball_zero_iff] using ha) u.property⟩
  invFun v :=
    ⟨(v.val - a) / (1 - starRingEnd ℂ a * v.val),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
        (mem_ball_zero_iff.mp ha) v.property⟩
  left_inv u := Subtype.ext <| by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
        (a := -a) (by simpa [mem_ball_zero_iff] using ha) u.property
  right_inv v := Subtype.ext <|
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := a)
      (mem_ball_zero_iff.mp ha) v.property
  continuous_toFun := Continuous.subtype_mk
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a)
      (by simpa [mem_ball_zero_iff] using ha)).continuousOn.comp_continuous
      continuous_subtypeVal fun u ↦ u.property) _
  continuous_invFun := Continuous.subtype_mk
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := a)
      (mem_ball_zero_iff.mp ha)).continuousOn.comp_continuous
      continuous_subtypeVal fun v ↦ v.property) _

/-- A hyperbolic domain `W` admits a holomorphic universal covering `p : ball 0 1 → W` sending
`0` to any prescribed point `x₀ ∈ W`. -/
theorem exists_isCoveringMap_zero_eq {W : Set ℂ} (hW : IsHyperbolicDomain W) {x₀ : ℂ}
    (hx₀ : x₀ ∈ W) :
    ∃ (p : ℂ → ℂ) (hmaps : MapsTo p (ball (0 : ℂ) 1) W),
      DifferentiableOn ℂ p (ball (0 : ℂ) 1) ∧
        IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) W) ∧ p 0 = x₀ := by
  obtain ⟨-, hWc, p₁, hmaps₁, hdiff₁, hcov₁⟩ := hW
  obtain ⟨u₀, hu₀, hpu₀⟩ := surjective_of_isCoveringMap_ball hWc hcov₁ x₀ hx₀
  let m : ℂ → ℂ := fun z ↦ (z - (-u₀)) / (1 - starRingEnd ℂ (-u₀) * z)
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa [mem_ball_zero_iff] using hu₀)
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa [mem_ball_zero_iff] using hu₀)
  refine ⟨p₁ ∘ m, hmaps₁.comp hm_maps, hdiff₁.comp hm_diff hm_maps, ?_, by simp [m, hpu₀]⟩
  exact hcov₁.comp_homeomorph (ballMoebiusHomeomorph u₀ hu₀)

private lemma isOpen_connectedComponentIn {W : Set ℂ} (hWo : IsOpen W) (x : ℂ) :
    IsOpen (connectedComponentIn W x) := by
  by_cases hx : x ∈ W
  · have : LocallyConnectedSpace W := hWo.locallyConnectedSpace
    rw [connectedComponentIn_eq_image hx]
    exact hWo.isOpenMap_subtypeVal _ isOpen_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isOpen_empty

private lemma localInverse_differentiableAt_of_isCoveringMap {E B : Set ℂ}
    {p : ℂ → ℂ} {hp_maps : MapsTo p E B} (hEo : IsOpen E)
    (hp_diff : DifferentiableOn ℂ p E)
    (hp_cov : IsCoveringMap (hp_maps.restrict p E B)) {e₀ : E} :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ E ∧ (e₀ : ℂ) ∈ U ∧ InjOn p U ∧
      IsOpen (p '' U) ∧ DifferentiableOn ℂ (Function.invFunOn p U) (p '' U) := by
  obtain ⟨V, hVo, he₀V, hVinj⟩ := hp_cov.isLocalHomeomorph.isLocallyInjective e₀
  let U : Set ℂ := Subtype.val '' V
  have hUo : IsOpen U := hEo.isOpenMap_subtypeVal V hVo
  have hU_sub : U ⊆ E := by rintro _ ⟨a, -, rfl⟩; exact a.property
  have hU_inj : InjOn p U := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg Subtype.val (hVinj ha hb (Subtype.ext hab))
  exact ⟨U, hUo, hU_sub, ⟨e₀, he₀V, rfl⟩, hU_inj,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo (hp_diff.mono hU_sub) hU_inj,
    DifferentiableOn.invFunOn (hp_diff.mono hU_sub) hUo hU_inj⟩

private lemma differentiableAt_lift_of_isCoveringMap {E B : Set ℂ}
    {p : ℂ → ℂ} {hp_maps : MapsTo p E B} (hEo : IsOpen E)
    (hp_diff : DifferentiableOn ℂ p E)
    (hp_cov : IsCoveringMap (hp_maps.restrict p E B))
    {g : ℂ → E} {h : ℂ → ℂ} {z : ℂ}
    (hg_cont : ContinuousAt g z) (hh_diff : DifferentiableAt ℂ h z)
    (hpg : ∀ᶠ w in 𝓝 z, p (g w) = h w) :
    DifferentiableAt ℂ (fun w ↦ (g w : ℂ)) z := by
  obtain ⟨U, hUo, -, hgU, hU_inj, hU_im_open, hinv_diff⟩ :=
    localInverse_differentiableAt_of_isCoveringMap hEo hp_diff hp_cov (e₀ := g z)
  have hinv_at : DifferentiableAt ℂ (Function.invFunOn p U) (h z) :=
    hinv_diff.differentiableAt (hU_im_open.mem_nhds ⟨g z, hgU, hpg.self_of_nhds⟩)
  refine (hinv_at.comp z hh_diff).congr_of_eventuallyEq ?_
  have hg_ev : ∀ᶠ w in 𝓝 z, (g w : ℂ) ∈ U :=
    (continuous_subtypeVal.continuousAt.comp hg_cont).eventually_mem (hUo.mem_nhds hgU)
  filter_upwards [hg_ev, hpg] with w hwg hpw
  dsimp only [Function.comp_apply]
  rw [← hpw]
  exact (hU_inj.leftInvOn_invFunOn hwg).symm

/-- Holomorphic lifting on `Metric.ball (0 : ℂ) 1` along any holomorphic covering map
`p : E → C` between planar open sets. -/
theorem exists_holomorphic_lift_ball_of_isCoveringMap {E B C : Set ℂ} {h p : ℂ → ℂ}
    (hEo : IsOpen E) (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_maps : MapsTo h (ball (0 : ℂ) 1) B) (hBC : B ⊆ C)
    (hp_maps : MapsTo p E C) (hp_diff : DifferentiableOn ℂ p E)
    (hp_cov : IsCoveringMap (hp_maps.restrict p E C))
    {u₁ e₂ : ℂ} (hu₁ : u₁ ∈ ball (0 : ℂ) 1) (he₂ : e₂ ∈ E) (heq : h u₁ = p e₂) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) E ∧ φ u₁ = e₂ ∧
      ∀ z ∈ ball (0 : ℂ) 1, p (φ z) = h z := by
  classical
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  let hC : C(ball (0 : ℂ) 1, C) :=
    ⟨fun z ↦ ⟨h z.val, hBC (hh_maps z.property)⟩, Continuous.subtype_mk
      (hh_diff.continuousOn.comp_continuous continuous_subtypeVal fun z ↦ z.property) _⟩
  obtain ⟨g, ⟨hg0, hpg⟩, -⟩ := hp_cov.existsUnique_continuousMap_lifts hC ⟨u₁, hu₁⟩ ⟨e₂, he₂⟩
    (Subtype.ext heq.symm)
  let φ : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then (g ⟨z, hz⟩ : ℂ) else 0
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun z hz ↦ by
    let g₀ : ℂ → E := fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 then g ⟨w, hw⟩ else ⟨e₂, he₂⟩
    have hg₀_on : ContinuousOn g₀ (ball (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq' : (ball (0 : ℂ) 1).domRestrict g₀ = g := by
        ext w; simp only [domRestrict_apply, g₀]
        split_ifs with hw
        · rfl
        · exact absurd w.property hw
      rw [heq']; exact g.continuous
    have hpg_ev : ∀ᶠ w in 𝓝 z, p (g₀ w) = h w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [g₀]; split_ifs
      exact congrArg Subtype.val (congrFun hpg ⟨w, hw⟩)
    have hdiff_at := differentiableAt_lift_of_isCoveringMap hEo hp_diff hp_cov
      (hg₀_on.continuousAt (isOpen_ball.mem_nhds hz))
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)) hpg_ev
    refine hdiff_at.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [φ, g₀, hw, ↓reduceDIte]
    · simp only [φ, g₀, hz, ↓reduceDIte]
  refine ⟨φ, hφ_diff,
    fun z hz ↦ by simp only [φ, hz, ↓reduceDIte]; exact (g ⟨z, hz⟩).property,
    by simp only [φ, hu₁, ↓reduceDIte]; exact congrArg Subtype.val hg0,
    fun z hz ↦ by
      simp only [φ, hz, ↓reduceDIte]
      exact congrArg Subtype.val (congrFun hpg ⟨z, hz⟩)⟩

private lemma mdifferentiableAt_subtypeVal_opens (U : TopologicalSpace.Opens ℂ) (x : U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → ℂ) x :=
  ((contMDiff_subtypeVal (n := ω) (U := U)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero x

private lemma isHyperbolicDomain_of_universalCover_map (W : TopologicalSpace.Opens ℂ)
    (hWc : IsConnected (W : Set ℂ)) (hW_ne_univ : (W : Set ℂ) ≠ Set.univ)
    [LocallyPathConnectedSpace W] [TauCeti.SemilocallySimplyConnectedSpace W] {x₀ : W}
    (f : TauCeti.UniversalCover x₀ → ℂ) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_nonconst : ∃ u₁ u₂ : TauCeti.UniversalCover x₀, f u₁ ≠ f u₂) :
    IsHyperbolicDomain (W : Set ℂ) := by
  classical
  have : Nonempty W := hWc.nonempty.to_subtype
  let U := TauCeti.UniversalCover x₀
  have hcov_proj := TauCeti.UniversalCover.isCoveringMap x₀
  have : T2Space U := hcov_proj.t2Space
  have : ConnectedSpace U := inferInstance
  have : SecondCountableTopology U := hcov_proj.secondCountableTopology
  have hU_sc : TopologicalSpace.IsSimplyConnectedSpace U :=
    TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace U
  have hU_nc : ¬ CompactSpace U := by
    intro hcomp
    have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hWc.isPreconnected
    have hW_comp : IsCompact (W : Set ℂ) := by
      have : (Subtype.val '' (TauCeti.UniversalCover.proj (x₀ := x₀) '' Set.univ)) =
          (W : Set ℂ) := by
        rw [Set.image_univ, hcov_proj.surjective.range_eq, Set.image_univ, Subtype.range_coe]
      rw [← this]
      exact (isCompact_univ.image hcov_proj.continuous).image continuous_subtypeVal
    exact hW_ne_univ (IsClopen.eq_univ ⟨hW_comp.isClosed, W.isOpen⟩ hWc.nonempty)
  obtain ⟨eU⟩ := Complex.nonempty_biholomorph_upperHalfPlane_of_noncompact_bounded_holomorphic
    U hU_sc hU_nc f hf_mdiff hf_bdd hf_nonconst
  let e := eU.trans Complex.cayleyBiholomorphBallUpperHalfPlane.symm
  let p : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then
    ((TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩) : W) : ℂ) else 0
  have hmaps : MapsTo p (ball (0 : ℂ) 1) (W : Set ℂ) := fun z hz ↦ by
    simp only [p, hz, ↓reduceDIte]
    exact (TauCeti.UniversalCover.proj (e.symm ⟨z, hz⟩)).property
  have hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := by
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    let hopen := (Metric.isOpen_ball : IsOpen (ball (0 : ℂ) 1)).isOpenEmbedding_subtypeVal
    have hsymm_cm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
        (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm
        (ball (0 : ℂ) 1) := by
      convert contMDiffOn_isOpenEmbedding_symm hopen
      exact Subtype.range_coe.symm
    have hcomp_cd : ContDiffOn ℂ ω
        ((Subtype.val ∘ TauCeti.UniversalCover.proj ∘ e.symm) ∘
          (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm)
        (ball (0 : ℂ) 1) :=
      contMDiffOn_iff_contDiffOn.mp
        ((((contMDiff_subtypeVal (n := ω) (U := W)).comp
          (TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) x₀)).comp
            e.symm.contMDiff).comp_contMDiffOn hsymm_cm)
    refine (hcomp_cd.differentiableOn (by simp)).congr fun w hw ↦ ?_
    have hleft :
        (hopen.toOpenPartialHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ)).symm w = ⟨w, hw⟩ :=
      Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨w, hw⟩, rfl⟩)
    simp only [Function.comp_apply, hleft, p, hw, ↓reduceDIte]
  have hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (W : Set ℂ)) := by
    have hrestr : hmaps.restrict p (ball (0 : ℂ) 1) (W : Set ℂ) =
        TauCeti.UniversalCover.proj ∘ e.symm.toHomeomorph := by
      ext ⟨z, hz⟩
      simp only [MapsTo.restrict, Subtype.map, Function.comp_apply, p, hz, ↓reduceDIte]
      rfl
    rw [hrestr]
    exact hcov_proj.comp_homeomorph e.symm.toHomeomorph
  exact ⟨W.isOpen, hWc, p, hmaps, hdiff, hcov⟩

/-- Any connected open set `W ⊆ ℂ` admitting a nonconstant bounded holomorphic function is a
hyperbolic domain. -/
theorem isHyperbolicDomain_of_nonconstant_bounded_holomorphic {W : Set ℂ}
    (hWo : IsOpen W) (hWc : IsConnected W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (hbdd : Bornology.IsBounded (f '' W))
    (hne : ∃ z₁ ∈ W, ∃ z₂ ∈ W, f z₁ ≠ f z₂) :
    IsHyperbolicDomain W := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := hne
  have hW_ne_univ : W ≠ Set.univ := fun huniv ↦ by
    have hf_all : Differentiable ℂ f := fun z ↦
      hf.differentiableAt (hWo.mem_nhds (huniv ▸ mem_univ z))
    exact hne12 (hf_all.apply_eq_apply_of_bounded (by rwa [← Set.image_univ, ← huniv]) z₁ z₂)
  let W_open : TopologicalSpace.Opens ℂ := ⟨W, hWo⟩
  let x₀ : W_open := ⟨z₁, hz₁⟩
  have : Nonempty W_open := hWc.nonempty.to_subtype
  have : LocallyPathConnectedSpace W_open :=
    _root_.ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) W_open
  have : TauCeti.SemilocallySimplyConnectedSpace W_open :=
    _root_.ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) W_open
  let g : TauCeti.UniversalCover x₀ → ℂ := f ∘ Subtype.val ∘ TauCeti.UniversalCover.proj
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := fun u ↦ by
    let p : W_open := TauCeti.UniversalCover.proj u
    have hproj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (TauCeti.UniversalCover.proj (x₀ := x₀)) u :=
      ((TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) x₀).of_le
        (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero u
    exact (mdifferentiableAt_iff_differentiableAt.mpr
      (hf.differentiableAt (hWo.mem_nhds p.property))).comp u
      ((mdifferentiableAt_subtypeVal_opens W_open p).comp u hproj)
  have hg_bdd : Bornology.IsBounded (Set.range g) := hbdd.subset <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨(TauCeti.UniversalCover.proj u).val, (TauCeti.UniversalCover.proj u).property, rfl⟩
  have : PreconnectedSpace W_open := isPreconnected_iff_preconnectedSpace.mp hWc.isPreconnected
  obtain ⟨u₁, hu₁⟩ := (TauCeti.UniversalCover.isCoveringMap x₀).surjective ⟨z₁, hz₁⟩
  obtain ⟨u₂, hu₂⟩ := (TauCeti.UniversalCover.isCoveringMap x₀).surjective ⟨z₂, hz₂⟩
  exact isHyperbolicDomain_of_universalCover_map W_open hWc hW_ne_univ g hg_mdiff hg_bdd
    ⟨u₁, u₂, by simpa [g, hu₁, hu₂] using hne12⟩

/-- Any connected open set `W ⊆ ℂ` disjoint from a Euclidean ball `Metric.ball w₀ δ` (`δ > 0`)
is a hyperbolic domain. -/
theorem isHyperbolicDomain_of_disjoint_ball {W : Set ℂ} (hWo : IsOpen W)
    (hWc : IsConnected W) {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint W (ball w₀ δ)) :
    IsHyperbolicDomain W := by
  let f : ℂ → ℂ := fun z ↦ (z - w₀)⁻¹
  have hne_w0 : ∀ z ∈ W, z - w₀ ≠ 0 := fun z hz hsub ↦
    Set.disjoint_left.mp hdisj hz
      (by simpa [sub_eq_zero.mp hsub] using mem_ball_self (x := w₀) hδ)
  have hf : DifferentiableOn ℂ f W := fun z hz ↦
    ((differentiableAt_id.sub_const w₀).inv (hne_w0 z hz)).differentiableWithinAt
  have hbdd : Bornology.IsBounded (f '' W) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨δ⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    have hle : δ ≤ ‖z - w₀‖ := not_lt.mp fun hlt ↦
      Set.disjoint_left.mp hdisj hz (mem_ball.mpr (by simpa [dist_eq_norm] using hlt))
    exact inv_anti₀ hδ hle
  obtain ⟨z₁, hz₁⟩ := hWc.nonempty
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hWo z₁ hz₁
  have hz₂ : z₁ + (r / 2 : ℝ) ∈ ball z₁ r := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  refine isHyperbolicDomain_of_nonconstant_bounded_holomorphic hWo hWc hf hbdd
    ⟨z₁, hz₁, z₁ + (r / 2 : ℝ), hr_sub hz₂, fun h ↦ ?_⟩
  have h1 : z₁ - w₀ = z₁ + (r / 2 : ℝ) - w₀ := inv_injective h
  have h2 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h1
  exact (by positivity : (0 : ℝ) < r / 2).ne' (Complex.ofReal_eq_zero.mp h2)

/-- A planar set `W : Set ℂ` is a **hyperbolic open set** if it is open and every connected
component of `W` is a hyperbolic domain. -/
def IsHyperbolicOpen (W : Set ℂ) : Prop :=
  IsOpen W ∧ ∀ x ∈ W, IsHyperbolicDomain (connectedComponentIn W x)

/-- Definitional characterization of `Complex.IsHyperbolicOpen`. -/
theorem isHyperbolicOpen_def (W : Set ℂ) :
    IsHyperbolicOpen W ↔ IsOpen W ∧ ∀ x ∈ W, IsHyperbolicDomain (connectedComponentIn W x) :=
  Iff.rfl

/-- Characterization of `Complex.IsHyperbolicOpen`. -/
@[simp, grind =]
theorem isHyperbolicOpen_iff {W : Set ℂ} :
    IsHyperbolicOpen W ↔ IsOpen W ∧ ∀ x ∈ W, IsHyperbolicDomain (connectedComponentIn W x) :=
  Iff.rfl

theorem IsHyperbolicOpen.isOpen {W : Set ℂ} (hW : IsHyperbolicOpen W) : IsOpen W := hW.1

theorem IsHyperbolicOpen.isHyperbolicDomain_connectedComponentIn {W : Set ℂ}
    (hW : IsHyperbolicOpen W) {x : ℂ} (hx : x ∈ W) :
    IsHyperbolicDomain (connectedComponentIn W x) :=
  hW.2 x hx

/-- Every hyperbolic domain is a hyperbolic open set. -/
theorem IsHyperbolicDomain.isHyperbolicOpen {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    IsHyperbolicOpen W :=
  ⟨hW.isOpen, fun _ hx ↦ by rwa [hW.isConnected.isPreconnected.connectedComponentIn hx]⟩

/-- The empty set is vacuously a hyperbolic open set. -/
theorem isHyperbolicOpen_empty : IsHyperbolicOpen ∅ :=
  ⟨isOpen_empty, fun _ hx ↦ hx.elim⟩

/-- Any open set `W ⊆ ℂ` disjoint from a Euclidean ball `Metric.ball w₀ δ` (`δ > 0`) is a
hyperbolic open set. -/
theorem isHyperbolicOpen_of_disjoint_ball {W : Set ℂ} (hWo : IsOpen W)
    {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint W (ball w₀ δ)) :
    IsHyperbolicOpen W :=
  ⟨hWo, fun x hx ↦ isHyperbolicDomain_of_disjoint_ball (isOpen_connectedComponentIn hWo x)
    (isConnected_connectedComponentIn_iff.mpr hx) hδ
    (hdisj.mono_left (connectedComponentIn_subset W x))⟩

/-- A hyperbolic domain cannot be the whole complex plane `Set.univ`. -/
theorem IsHyperbolicDomain.ne_univ {W : Set ℂ} (hW : IsHyperbolicDomain W) : W ≠ Set.univ := by
  intro huniv
  obtain ⟨-, -, p, hmaps, hdiff, hcov⟩ := hW
  have hmaps_univ : MapsTo p (ball (0 : ℂ) 1) Set.univ := fun _ _ ↦ mem_univ _
  let e : W ≃ₜ (Set.univ : Set ℂ) :=
    { toFun w := ⟨w.val, mem_univ _⟩, invFun w := ⟨w.val, by rw [huniv]; trivial⟩
      left_inv _ := rfl, right_inv _ := rfl }
  have hcov_C : IsCoveringMap (fun u : ball (0 : ℂ) 1 ↦ p u.val) := by
    have h1 : hmaps_univ.restrict p (ball (0 : ℂ) 1) Set.univ =
        e ∘ hmaps.restrict p (ball (0 : ℂ) 1) W := rfl
    have h2 : (fun u : ball (0 : ℂ) 1 ↦ p u.val) =
        Homeomorph.Set.univ ℂ ∘ hmaps_univ.restrict p (ball (0 : ℂ) 1) Set.univ := rfl
    rw [h2, h1]
    exact (hcov.homeomorph_comp e).homeomorph_comp (Homeomorph.Set.univ ℂ)
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  obtain ⟨v₀, hv₀⟩ := hcov_C.surjective 0
  obtain ⟨F, ⟨-, hpF⟩, -⟩ :=
    hcov_C.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) 0 v₀ hv₀
  have hF_diff : Differentiable ℂ (fun z : ℂ ↦ (F z : ℂ)) := fun z ↦
    differentiableAt_lift_of_isCoveringMap isOpen_ball hdiff hcov
      F.continuous.continuousAt differentiableAt_id (Eventually.of_forall fun w ↦ congrFun hpF w)
  have hF_bdd : Bornology.IsBounded (Set.range fun z : ℂ ↦ (F z : ℂ)) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr
      ⟨1, by rintro _ ⟨z, rfl⟩; exact ball_subset_closedBall (F z).property⟩
  have hp_eq : p (F 0 : ℂ) = p (F 1 : ℂ) :=
    congrArg p (hF_diff.apply_eq_apply_of_bounded hF_bdd 0 1)
  have h0 : p (F 0 : ℂ) = 0 := congrFun hpF 0
  have h1 : p (F 1 : ℂ) = 1 := congrFun hpF 1
  rw [h0, h1] at hp_eq
  exact zero_ne_one hp_eq

/-- **Monotonicity of hyperbolic open sets**: every open subset of a hyperbolic open set is a
hyperbolic open set. -/
theorem IsHyperbolicOpen.mono {W W' : Set ℂ} (hW : IsHyperbolicOpen W) (hW'o : IsOpen W')
    (hsub : W' ⊆ W) : IsHyperbolicOpen W' := by
  refine ⟨hW'o, fun x hx ↦ ?_⟩
  let C' := connectedComponentIn W' x
  let C := connectedComponentIn W x
  have hC'o : IsOpen C' := isOpen_connectedComponentIn hW'o x
  have hC'c : IsConnected C' := isConnected_connectedComponentIn_iff.mpr hx
  have hC'_sub : C' ⊆ C := connectedComponentIn_mono x hsub
  have hC_hyp : IsHyperbolicDomain C := hW.isHyperbolicDomain_connectedComponentIn (hsub hx)
  have hC'_ne_univ : C' ≠ Set.univ := fun h ↦
    hC_hyp.ne_univ (Set.eq_univ_of_univ_subset (h ▸ hC'_sub))
  obtain ⟨p, hmaps, hdiff, hcov, hp0⟩ :=
    exists_isCoveringMap_zero_eq hC_hyp (mem_connectedComponentIn (hsub hx))
  let C'_open : TopologicalSpace.Opens ℂ := ⟨C', hC'o⟩
  let x₀ : C'_open := ⟨x, mem_connectedComponentIn hx⟩
  have : Nonempty C'_open := ⟨x₀⟩
  have : LocallyPathConnectedSpace C'_open :=
    _root_.ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ) C'_open
  have : TauCeti.SemilocallySimplyConnectedSpace C'_open :=
    _root_.ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ) C'_open
  let U' := TauCeti.UniversalCover x₀
  have hU'_cov := TauCeti.UniversalCover.isCoveringMap x₀
  let ι : C(U', C) :=
    { toFun u := ⟨(TauCeti.UniversalCover.proj u).val,
        hC'_sub (TauCeti.UniversalCover.proj u).property⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp (TauCeti.UniversalCover.continuous_proj x₀)) _ }
  let u_base : U' := (TauCeti.UniversalCover.basepointLift x₀ : U')
  obtain ⟨g, ⟨-, hpg⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ι u_base
    ⟨0, mem_ball_self one_pos⟩
    (Subtype.ext <| by simpa [ι, u_base, TauCeti.UniversalCover.proj_basepointLift] using hp0)
  let f : U' → ℂ := fun u ↦ (g u : ℂ)
  have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun u ↦ by
    obtain ⟨U, hUo, -, hgU, hU_inj, hU_im_open, hinv_diff⟩ :=
      localInverse_differentiableAt_of_isCoveringMap isOpen_ball hdiff hcov (e₀ := g u)
    have hinv_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn p U)
        (TauCeti.UniversalCover.proj u).val :=
      mdifferentiableAt_iff_differentiableAt.mpr <|
        hinv_diff.differentiableAt
          (hU_im_open.mem_nhds ⟨g u, hgU, congrArg Subtype.val (congrFun hpg u)⟩)
    have hproj_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (TauCeti.UniversalCover.proj (x₀ := x₀)) u :=
      ((TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ)) (n := ω) x₀).of_le
        (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero u
    refine (hinv_at.comp u
      ((mdifferentiableAt_subtypeVal_opens C'_open _).comp u hproj_at)).congr_of_eventuallyEq ?_
    have hg_ev : ∀ᶠ v in 𝓝 u, (g v : ℂ) ∈ U :=
      (continuous_subtypeVal.continuousAt.comp g.continuous.continuousAt).eventually_mem
        (hUo.mem_nhds hgU)
    filter_upwards [hg_ev] with v hv
    have hpgv : p (g v) = (TauCeti.UniversalCover.proj v).val :=
      congrArg Subtype.val (congrFun hpg v)
    simp only [Function.comp_apply, f, ← hpgv]
    exact (hU_inj.leftInvOn_invFunOn hv).symm
  have hf_bdd : Bornology.IsBounded (Set.range f) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr
      ⟨1, by rintro _ ⟨u, rfl⟩; exact ball_subset_closedBall (g u).property⟩
  have hf_nonconst : ∃ u₁ u₂ : U', f u₁ ≠ f u₂ := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hC'o x (mem_connectedComponentIn hx)
    have hx₂ : x + (r / 2 : ℝ) ∈ C' := hr_sub (by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]; linarith)
    have : PreconnectedSpace C'_open := isPreconnected_iff_preconnectedSpace.mp hC'c.isPreconnected
    obtain ⟨u₁, hu₁⟩ := hU'_cov.surjective ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨u₂, hu₂⟩ := hU'_cov.surjective ⟨x + (r / 2 : ℝ), hx₂⟩
    refine ⟨u₁, u₂, fun heq ↦ ?_⟩
    have h1' := congrArg Subtype.val (congrFun hpg u₁)
    have h2' := congrArg Subtype.val (congrFun hpg u₂)
    have h1 : (TauCeti.UniversalCover.proj u₁).val = (TauCeti.UniversalCover.proj u₂).val :=
      h1'.symm.trans ((congrArg p heq).trans h2')
    have h2 : x = x + (r / 2 : ℝ) := by
      simpa only [hu₁, hu₂] using h1
    have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h2
    exact (by positivity : (0 : ℝ) < r / 2).ne' (Complex.ofReal_eq_zero.mp h3)
  exact isHyperbolicDomain_of_universalCover_map C'_open hC'c hC'_ne_univ f hf_mdiff hf_bdd
    hf_nonconst

end HyperbolicDomains

/-! ### Section 2: Curvature-`-1` Hyperbolic Distance and Hyperbolic Balls -/

section HyperbolicDist

private lemma isCoveringMap_congr_target {E B₁ B₂ : Set ℂ} {p : ℂ → ℂ} (hB : B₁ = B₂)
    {hm₁ : MapsTo p E B₁} (hc₁ : IsCoveringMap (hm₁.restrict p E B₁))
    {hm₂ : MapsTo p E B₂} : IsCoveringMap (hm₂.restrict p E B₂) := by
  subst hB; exact hc₁

private lemma iInf_right_le_iInf_right_of_isCoveringMap {C : Set ℂ}
    {p₁ p₂ : ℂ → ℂ} (hmaps₁ : MapsTo p₁ (ball (0 : ℂ) 1) C)
    (hmaps₂ : MapsTo p₂ (ball (0 : ℂ) 1) C)
    (hdiff₁ : DifferentiableOn ℂ p₁ (ball (0 : ℂ) 1))
    (hdiff₂ : DifferentiableOn ℂ p₂ (ball (0 : ℂ) 1))
    (hcov₂ : IsCoveringMap (hmaps₂.restrict p₂ (ball (0 : ℂ) 1) C))
    {z w : ℂ} {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ ball (0 : ℂ) 1) (hp₁u₁ : p₁ u₁ = z)
    (hu₂ : u₂ ∈ ball (0 : ℂ) 1) (hp₂u₂ : p₂ u₂ = z) :
    (⨅ (v₂ : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p₂ v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₂ v₂.val)) ≤
      ⨅ (v₁ : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p₁ v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₁ v₁.val) := by
  obtain ⟨φ, hφ_diff, hφ_maps, hφu₁, hp₂φ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball hdiff₁ hmaps₁ Subset.rfl
      hmaps₂ hdiff₂ hcov₂ hu₁ hu₂ (hp₁u₁.trans hp₂u₂.symm)
  refine le_iInf fun v₁ ↦ iInf_le_of_le ⟨φ v₁.val, hφ_maps v₁.property.1,
      (hp₂φ v₁.val v₁.property.1).trans v₁.property.2⟩ ?_
  have hsp := TauCeti.hyperbolicDist_map_le hφ_diff hφ_maps hu₁ v₁.property.1
  rw [hφu₁] at hsp
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma iInf_right_eq_of_isCoveringMap {C : Set ℂ}
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) C}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) C))
    {z w : ℂ} {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ ball (0 : ℂ) 1) (hpu₁ : p u₁ = z)
    (hu₂ : u₂ ∈ ball (0 : ℂ) 1) (hpu₂ : p u₂ = z) :
    (⨅ (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₁ v.val)) =
      ⨅ (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₂ v.val) :=
  le_antisymm
    (iInf_right_le_iInf_right_of_isCoveringMap hmaps hmaps hdiff hdiff hcov hu₂ hpu₂ hu₁ hpu₁)
    (iInf_right_le_iInf_right_of_isCoveringMap hmaps hmaps hdiff hdiff hcov hu₁ hpu₁ hu₂ hpu₂)

/-- The curvature-`-1` **hyperbolic distance** `Complex.domainHyperbolicDist W z w` on a
planar set `W : Set ℂ`, defined on each hyperbolic connected component as the infimum of
`ENNReal.ofReal (2 * TauCeti.hyperbolicDist u v)` over lifts `u, v ∈ Metric.ball (0 : ℂ) 1` in a
holomorphic universal cover, and `⊤` across distinct components or outside `W`. -/
noncomputable def domainHyperbolicDist (W : Set ℂ) (z w : ℂ) : ℝ≥0∞ := by
  classical
  exact if h : IsHyperbolicDomain (connectedComponentIn W z) ∧ w ∈ connectedComponentIn W z then
    let p := h.1.2.2.choose
    ⨅ (u : {u : ℂ // u ∈ ball (0 : ℂ) 1 ∧ p u = z})
      (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w}),
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist u.val v.val)
  else ⊤

/-- Universal-cover formula for `Complex.domainHyperbolicDist`, independent of the choice of
holomorphic covering map `p : ball (0 : ℂ) 1 → connectedComponentIn W z`. -/
theorem domainHyperbolicDist_eq_iInf_of_isCoveringMap {W : Set ℂ} {z w : ℂ}
    (hC : IsHyperbolicDomain (connectedComponentIn W z)) (hw : w ∈ connectedComponentIn W z)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W z)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W z))) :
    domainHyperbolicDist W z w =
      ⨅ (u : {u : ℂ // u ∈ ball (0 : ℂ) 1 ∧ p u = z})
        (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u.val v.val) := by
  classical
  have hcond : IsHyperbolicDomain (connectedComponentIn W z) ∧ w ∈ connectedComponentIn W z :=
    ⟨hC, hw⟩
  rw [domainHyperbolicDist, dite_eq_left_of_eq_true (eq_true hcond)]
  have hz : z ∈ connectedComponentIn W z :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hC.nonempty)
  let p₀ := hcond.1.2.2.choose
  have hmaps₀ := hcond.1.2.2.choose_spec.choose
  have hdiff₀ := hcond.1.2.2.choose_spec.choose_spec.1
  have hcov₀ := hcond.1.2.2.choose_spec.choose_spec.2
  have hle : ∀ (p₁ p₂ : ℂ → ℂ) (hm₁ : MapsTo p₁ (ball (0 : ℂ) 1) (connectedComponentIn W z))
      (hm₂ : MapsTo p₂ (ball (0 : ℂ) 1) (connectedComponentIn W z)),
      DifferentiableOn ℂ p₁ (ball (0 : ℂ) 1) → DifferentiableOn ℂ p₂ (ball (0 : ℂ) 1) →
      IsCoveringMap (hm₁.restrict p₁ (ball (0 : ℂ) 1) (connectedComponentIn W z)) →
      (⨅ (u : {u : ℂ // u ∈ ball (0 : ℂ) 1 ∧ p₁ u = z})
          (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p₁ v = w}),
          ENNReal.ofReal (2 * TauCeti.hyperbolicDist u.val v.val)) ≤
        ⨅ (u : {u : ℂ // u ∈ ball (0 : ℂ) 1 ∧ p₂ u = z})
          (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p₂ v = w}),
          ENNReal.ofReal (2 * TauCeti.hyperbolicDist u.val v.val) :=
    fun p₁ p₂ hm₁ hm₂ hd₁ hd₂ hc₁ ↦ by
      refine le_iInf fun u₂ ↦ ?_
      obtain ⟨u₁, hu₁, hp₁u₁⟩ := surjective_of_isCoveringMap_ball hC.isConnected hc₁ z hz
      exact iInf_le_of_le ⟨u₁, hu₁, hp₁u₁⟩
        (iInf_right_le_iInf_right_of_isCoveringMap hm₂ hm₁ hd₂ hd₁ hc₁ u₂.property.1 u₂.property.2
            hu₁ hp₁u₁)
  exact le_antisymm (hle p₀ p hmaps₀ hmaps hdiff₀ hdiff hcov₀)
    (hle p p₀ hmaps hmaps₀ hdiff hdiff₀ hcov)

/-- Single-lift universal-cover formula for `Complex.domainHyperbolicDist`: fixing any single
lift `u₀ ∈ ball (0 : ℂ) 1` with `p u₀ = z`, the distance is the infimum over lifts `v` of `w`. -/
theorem domainHyperbolicDist_eq_iInf_right_of_isCoveringMap {W : Set ℂ} {z w : ℂ}
    (hC : IsHyperbolicDomain (connectedComponentIn W z)) (hw : w ∈ connectedComponentIn W z)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W z)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W z)))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hpu₀ : p u₀ = z) :
    domainHyperbolicDist W z w =
      ⨅ (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₀ v.val) := by
  rw [domainHyperbolicDist_eq_iInf_of_isCoveringMap hC hw hdiff hcov]
  refine le_antisymm
    (iInf_le (fun u : {u : ℂ // u ∈ ball (0 : ℂ) 1 ∧ p u = z} ↦
      ⨅ v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = w},
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist u.val v.val)) ⟨u₀, hu₀, hpu₀⟩)
    (le_iInf fun u ↦ (iInf_right_eq_of_isCoveringMap hdiff hcov hu₀ hpu₀ u.property.1
        u.property.2).le)

/-- **Attainment of the hyperbolic infimum**: given any lift `u₀ ∈ ball (0 : ℂ) 1` of `z`, there
exists a lift `v ∈ ball (0 : ℂ) 1` of `w` attaining `domainHyperbolicDist W z w`. -/
theorem exists_hyperbolicDist_eq_domainHyperbolicDist {W : Set ℂ} {z w : ℂ}
    (hC : IsHyperbolicDomain (connectedComponentIn W z)) (hw : w ∈ connectedComponentIn W z)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W z)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W z)))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hpu₀ : p u₀ = z) :
    ∃ v ∈ ball (0 : ℂ) 1, p v = w ∧
      domainHyperbolicDist W z w = ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₀ v) := by
  obtain ⟨v₀, hv₀, hpv₀⟩ := surjective_of_isCoveringMap_ball hC.isConnected hcov w hw
  let u₀P : TauCeti.PoincareDisc :=
    Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk u₀ (mem_ball_zero_iff.mp hu₀))
  let v₀P : TauCeti.PoincareDisc :=
    Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk v₀ (mem_ball_zero_iff.mp hv₀))
  let K : Set TauCeti.PoincareDisc :=
    closedBall u₀P (dist u₀P v₀P) ∩
      {v : TauCeti.PoincareDisc | p (TauCeti.PoincareDisc.toUnitDisc v : ℂ) = w}
  have hK_closed_sub : IsClosed {v : TauCeti.PoincareDisc |
      p (TauCeti.PoincareDisc.toUnitDisc v : ℂ) = w} :=
    isClosed_singleton.preimage <| hdiff.continuousOn.comp_continuous
      (Complex.UnitDisc.continuous_coe.comp TauCeti.PoincareDisc.continuous_toUnitDisc)
      fun v ↦ TauCeti.PoincareDisc.coe_mem_ball v
  have hK_comp : IsCompact K := (isCompact_closedBall u₀P (dist u₀P v₀P)).inter_right hK_closed_sub
  obtain ⟨vP, hvPK, hvP_min⟩ := hK_comp.exists_isMinOn
    ⟨v₀P, mem_closedBall'.mpr le_rfl, hpv₀⟩
    (continuous_const.dist continuous_id :
      Continuous fun v : TauCeti.PoincareDisc ↦ dist u₀P v).continuousOn
  let v : ℂ := (TauCeti.PoincareDisc.toUnitDisc vP : ℂ)
  have hv : v ∈ ball (0 : ℂ) 1 := TauCeti.PoincareDisc.coe_mem_ball vP
  refine ⟨v, hv, hvPK.2, ?_⟩
  rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC hw hdiff hcov hu₀ hpu₀]
  refine le_antisymm
    (iInf_le (fun v' : {v' : ℂ // v' ∈ ball (0 : ℂ) 1 ∧ p v' = w} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist u₀ v'.val)) ⟨v, hv, hvPK.2⟩)
    (le_iInf fun v' ↦ ?_)
  let v'P : TauCeti.PoincareDisc :=
    Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk v'.val (mem_ball_zero_iff.mp v'.property.1))
  have hdist_le : TauCeti.hyperbolicDist u₀ v ≤ TauCeti.hyperbolicDist u₀ v'.val := by
    change dist u₀P vP ≤ dist u₀P v'P
    by_cases hv'R : dist u₀P v'P ≤ dist u₀P v₀P
    · exact hvP_min (a := v'P) ⟨mem_closedBall'.mpr hv'R, by simpa [v'P] using v'.property.2⟩
    · exact (mem_closedBall'.mp hvPK.1).trans (not_le.mp hv'R).le
  exact ENNReal.ofReal_le_ofReal (by linarith)

@[simp]
theorem domainHyperbolicDist_eq_top_of_notMem_left {W : Set ℂ} {z w : ℂ} (hz : z ∉ W) :
    domainHyperbolicDist W z w = ⊤ := by
  classical
  have hem : connectedComponentIn W z = ∅ := connectedComponentIn_eq_empty hz
  rw [domainHyperbolicDist,
    dite_eq_right_of_eq_false (eq_false fun ⟨_, hw⟩ ↦ by rw [hem] at hw; exact hw.elim)]

@[simp]
theorem domainHyperbolicDist_eq_top_of_notMem_right {W : Set ℂ} {z w : ℂ}
    (hw : w ∉ connectedComponentIn W z) : domainHyperbolicDist W z w = ⊤ := by
  classical
  rw [domainHyperbolicDist, dite_eq_right_of_eq_false (eq_false (fun h ↦ absurd h.2 hw))]

theorem domainHyperbolicDist_lt_top_iff {W : Set ℂ} (hW : IsHyperbolicOpen W) {z w : ℂ} :
    domainHyperbolicDist W z w < ⊤ ↔ z ∈ W ∧ w ∈ connectedComponentIn W z := by
  constructor
  · intro hlt
    by_contra hnot
    by_cases hz : z ∈ W
    · exact hlt.ne (domainHyperbolicDist_eq_top_of_notMem_right (fun hw ↦ hnot ⟨hz, hw⟩))
    · exact hlt.ne (domainHyperbolicDist_eq_top_of_notMem_left hz)
  · rintro ⟨hz, hw⟩
    have hC := hW.isHyperbolicDomain_connectedComponentIn hz
    obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hz)
    obtain ⟨v, -, -, heq⟩ :=
      exists_hyperbolicDist_eq_domainHyperbolicDist hC hw hdiff hcov (mem_ball_self one_pos) hp0
    rw [heq]; exact ENNReal.ofReal_lt_top

theorem domainHyperbolicDist_ne_top_iff {W : Set ℂ} (hW : IsHyperbolicOpen W) {z w : ℂ} :
    domainHyperbolicDist W z w ≠ ⊤ ↔ z ∈ W ∧ w ∈ connectedComponentIn W z := by
  rw [← lt_top_iff_ne_top, domainHyperbolicDist_lt_top_iff hW]

theorem domainHyperbolicDist_self {W : Set ℂ} (hW : IsHyperbolicOpen W) {z : ℂ} (hz : z ∈ W) :
    domainHyperbolicDist W z z = 0 := by
  have hC := hW.isHyperbolicDomain_connectedComponentIn hz
  obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hz)
  rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC (mem_connectedComponentIn hz)
    hdiff hcov (mem_ball_self one_pos) hp0]
  exact le_antisymm ((iInf_le _ ⟨0, mem_ball_self one_pos, hp0⟩).trans_eq (by simp)) bot_le

theorem domainHyperbolicDist_comm (W : Set ℂ) (z w : ℂ) :
    domainHyperbolicDist W z w = domainHyperbolicDist W w z := by
  classical
  by_cases h : IsHyperbolicDomain (connectedComponentIn W z) ∧ w ∈ connectedComponentIn W z
  · have hCeq : connectedComponentIn W z = connectedComponentIn W w := connectedComponentIn_eq h.2
    have hz_in_w : z ∈ connectedComponentIn W w := by
      rw [← hCeq]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp h.1.nonempty)
    obtain ⟨-, -, p, hmaps, hdiff, hcov⟩ := h.1
    have hmaps' : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W w) := hCeq ▸ hmaps
    have hcov' : IsCoveringMap (hmaps'.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W w)) :=
      isCoveringMap_congr_target hCeq hcov
    rw [domainHyperbolicDist_eq_iInf_of_isCoveringMap h.1 h.2 hdiff hcov,
      domainHyperbolicDist_eq_iInf_of_isCoveringMap (hCeq ▸ h.1) hz_in_w hdiff hcov', iInf_comm]
    refine iInf_congr fun v ↦ iInf_congr fun u ↦ ?_
    rw [TauCeti.hyperbolicDist_comm]
  · have h' : ¬ (IsHyperbolicDomain (connectedComponentIn W w) ∧ z ∈ connectedComponentIn W w) := by
      rintro ⟨hCw, hzw⟩
      have hCeq : connectedComponentIn W w = connectedComponentIn W z := connectedComponentIn_eq hzw
      refine h ⟨hCeq ▸ hCw, ?_⟩
      rw [← hCeq]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hCw.nonempty)
    rw [domainHyperbolicDist, dite_eq_right_of_eq_false (eq_false (fun hc ↦ absurd hc h)),
      domainHyperbolicDist, dite_eq_right_of_eq_false (eq_false (fun hc ↦ absurd hc h'))]

theorem domainHyperbolicDist_triangle (W : Set ℂ) (z w u : ℂ) :
    domainHyperbolicDist W z u ≤ domainHyperbolicDist W z w + domainHyperbolicDist W w u := by
  classical
  by_cases hzw : IsHyperbolicDomain (connectedComponentIn W z) ∧ w ∈ connectedComponentIn W z
  · have hCeq : connectedComponentIn W z = connectedComponentIn W w := connectedComponentIn_eq hzw.2
    by_cases hwu : u ∈ connectedComponentIn W w
    · have hzu : u ∈ connectedComponentIn W z := hCeq ▸ hwu
      have hCw : IsHyperbolicDomain (connectedComponentIn W w) := hCeq ▸ hzw.1
      have hz_in_w : z ∈ connectedComponentIn W w := by
        rw [← hCeq]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hzw.1.nonempty)
      obtain ⟨p, hmaps, hdiff, hcov, hpw⟩ := exists_isCoveringMap_zero_eq hzw.1 hzw.2
      have hmaps' : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W w) := hCeq ▸ hmaps
      have hcov' : IsCoveringMap (hmaps'.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W w)) :=
        isCoveringMap_congr_target hCeq hcov
      obtain ⟨v_z, hv_z, hp_vz, hdzw⟩ := exists_hyperbolicDist_eq_domainHyperbolicDist hCw
        hz_in_w hdiff hcov' (mem_ball_self one_pos) hpw
      obtain ⟨v_u, hv_u, hp_vu, hdwu⟩ := exists_hyperbolicDist_eq_domainHyperbolicDist hCw
        hwu hdiff hcov' (mem_ball_self one_pos) hpw
      have hdzu_le : domainHyperbolicDist W z u ≤
          ENNReal.ofReal (2 * TauCeti.hyperbolicDist v_z v_u) := by
        rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hzw.1 hzu hdiff hcov hv_z hp_vz]
        exact iInf_le (fun v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = u} ↦
          ENNReal.ofReal (2 * TauCeti.hyperbolicDist v_z v.val)) ⟨v_u, hv_u, hp_vu⟩
      have htri : TauCeti.hyperbolicDist v_z v_u ≤
          TauCeti.hyperbolicDist 0 v_z + TauCeti.hyperbolicDist 0 v_u := by
        simpa [TauCeti.hyperbolicDist_comm] using
          TauCeti.hyperbolicDist_triangle hv_z hv_u (mem_ball_self one_pos)
      calc
        domainHyperbolicDist W z u
            ≤ ENNReal.ofReal (2 * TauCeti.hyperbolicDist v_z v_u) := hdzu_le
        _ ≤ ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 v_z + 2 * TauCeti.hyperbolicDist 0 v_u) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 v_z) +
              ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 v_u) :=
            ENNReal.ofReal_add (by positivity [TauCeti.hyperbolicDist_nonneg 0 v_z])
              (by positivity [TauCeti.hyperbolicDist_nonneg 0 v_u])
        _ = domainHyperbolicDist W z w + domainHyperbolicDist W w u := by
            rw [← hdzw, ← hdwu, domainHyperbolicDist_comm W z w]
    · simp [domainHyperbolicDist_eq_top_of_notMem_right hwu]
  · simp [show domainHyperbolicDist W z w = ⊤ by
      rw [domainHyperbolicDist, dite_eq_right_of_eq_false (eq_false (fun h ↦ absurd h hzw))]]

theorem domainHyperbolicDist_eq_zero_iff {W : Set ℂ} (hW : IsHyperbolicOpen W)
    {z w : ℂ} (hz : z ∈ W) : domainHyperbolicDist W z w = 0 ↔ z = w := by
  refine ⟨fun h0 ↦ ?_, fun hzw ↦ hzw ▸ domainHyperbolicDist_self hW hz⟩
  obtain ⟨-, hw⟩ := (domainHyperbolicDist_lt_top_iff hW).mp (by rw [h0]; exact ENNReal.zero_lt_top)
  have hC := hW.isHyperbolicDomain_connectedComponentIn hz
  obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hz)
  obtain ⟨v, hv, hpv, heq⟩ :=
    exists_hyperbolicDist_eq_domainHyperbolicDist hC hw hdiff hcov (mem_ball_self one_pos) hp0
  rw [h0] at heq
  have hle0 : 2 * TauCeti.hyperbolicDist 0 v ≤ 0 := (ENNReal.ofReal_eq_zero).mp heq.symm
  have hhd0 : TauCeti.hyperbolicDist 0 v = 0 :=
    le_antisymm (by linarith) (TauCeti.hyperbolicDist_nonneg 0 v)
  have h0v : (0 : ℂ) = v :=
    (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball (mem_ball_self one_pos) hv).mp hhd0
  rw [← hp0, h0v, hpv]

theorem domainHyperbolicDist_pos_of_ne {W : Set ℂ} (hW : IsHyperbolicOpen W)
    {z w : ℂ} (hz : z ∈ W) (hne : z ≠ w) : 0 < domainHyperbolicDist W z w :=
  pos_iff_ne_zero.mpr (fun h0 ↦ hne ((domainHyperbolicDist_eq_zero_iff hW hz).mp h0))

/-- The **hyperbolic ball** `Complex.domainHyperbolicBall W x r` of center `x` and radius `r` in
`W`: `{z ∈ W | domainHyperbolicDist W x z < ENNReal.ofReal r}`. -/
def domainHyperbolicBall (W : Set ℂ) (x : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ W | domainHyperbolicDist W x z < ENNReal.ofReal r}

/-- Definitional formula for `Complex.domainHyperbolicBall`. -/
theorem domainHyperbolicBall_def (W : Set ℂ) (x : ℂ) (r : ℝ) :
    domainHyperbolicBall W x r = {z ∈ W | domainHyperbolicDist W x z < ENNReal.ofReal r} :=
  rfl

/-- Membership characterization for `Complex.domainHyperbolicBall`. -/
@[simp, grind =]
theorem mem_domainHyperbolicBall_iff {W : Set ℂ} {x z : ℂ} {r : ℝ} :
    z ∈ domainHyperbolicBall W x r ↔ z ∈ W ∧ domainHyperbolicDist W x z < ENNReal.ofReal r :=
  Iff.rfl

theorem domainHyperbolicBall_subset (W : Set ℂ) (x : ℂ) (r : ℝ) :
    domainHyperbolicBall W x r ⊆ W := fun _ hz ↦ hz.1

theorem domainHyperbolicBall_subset_connectedComponentIn {W : Set ℂ} (hW : IsHyperbolicOpen W)
    (x : ℂ) (r : ℝ) : domainHyperbolicBall W x r ⊆ connectedComponentIn W x := fun _ hz ↦
  ((domainHyperbolicDist_lt_top_iff hW).mp (hz.2.trans_le le_top)).2

theorem mem_domainHyperbolicBall_self {W : Set ℂ} (hW : IsHyperbolicOpen W) {x : ℂ} (hx : x ∈ W)
    {r : ℝ} (hr : 0 < r) : x ∈ domainHyperbolicBall W x r :=
  ⟨hx, by simpa [domainHyperbolicDist_self hW hx] using ENNReal.ofReal_pos.mpr hr⟩

theorem domainHyperbolicBall_mono {W : Set ℂ} (x : ℂ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    domainHyperbolicBall W x r₁ ⊆ domainHyperbolicBall W x r₂ := fun _ hz ↦
  ⟨hz.1, hz.2.trans_le (ENNReal.ofReal_le_ofReal hr)⟩

/-- On the open unit disc, the curvature-`-1` hyperbolic ball around `0` of radius `r` equals
`Metric.ball (0 : ℂ) (Real.tanh (r / 2))`. -/
theorem disc_hyperbolicBall_eq_ball (r : ℝ) :
    {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist 0 u < r} =
      ball (0 : ℂ) (Real.tanh (r / 2)) := by
  ext u
  simp only [mem_ofPred_eq, mem_ball_zero_iff, TauCeti.hyperbolicDist_comm (0 : ℂ) u]
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt.mpr ?_), fun hu ↦ ?_⟩
    · have := TauCeti.hyperbolicDist_nonneg u 0; linarith
    · have htanh : Real.tanh (r / 2) ≤ 0 := by
        simpa [Real.tanh_zero] using Real.tanh_strictMono.monotone (by linarith : r / 2 ≤ 0)
      linarith [norm_nonneg u]
  · constructor
    · rintro ⟨hu, hlt⟩
      have hlt' : TauCeti.hyperbolicDist u 0 < r / 2 := by linarith
      rw [TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh (by norm_num) hu] at hlt'
      simpa using hlt'
    · intro hu
      have hu1 : ‖u‖ < 1 := hu.trans (Real.tanh_lt_one _)
      have hlt' := (TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh (a := 0)
        (by norm_num) hu1).mpr (by simpa using hu)
      exact ⟨hu1, by linarith⟩

/-- Under any holomorphic universal covering `p : ball 0 1 → connectedComponentIn W x` sending
`u₀ ↦ x`, the hyperbolic ball `domainHyperbolicBall W x r` is the `p`-image of the lifted
disc hyperbolic ball `{u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist u₀ u < r}`. -/
theorem domainHyperbolicBall_eq_image_of_isCoveringMap {W : Set ℂ} {x : ℂ}
    (hC : IsHyperbolicDomain (connectedComponentIn W x))
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn W x)}
    (hdiff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hcov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) (connectedComponentIn W x)))
    {u₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hpu₀ : p u₀ = x) (r : ℝ) :
    domainHyperbolicBall W x r =
      p '' {u ∈ ball (0 : ℂ) 1 | 2 * TauCeti.hyperbolicDist u₀ u < r} := by
  ext z
  constructor
  · rw [mem_domainHyperbolicBall_iff]
    rintro ⟨-, hz_lt⟩
    have hzC : z ∈ connectedComponentIn W x := by
      by_contra hnot
      rw [domainHyperbolicDist_eq_top_of_notMem_right hnot] at hz_lt
      exact (lt_irrefl ⊤) (hz_lt.trans_le le_top)
    obtain ⟨v, hv, hpv, heq⟩ :=
      exists_hyperbolicDist_eq_domainHyperbolicDist hC hzC hdiff hcov hu₀ hpu₀
    rw [heq] at hz_lt
    exact ⟨v, ⟨hv, (ENNReal.ofReal_lt_ofReal_iff'.mp hz_lt).1⟩, hpv⟩
  · rintro ⟨u, ⟨hu, hu_lt⟩, rfl⟩
    refine ⟨connectedComponentIn_subset W x (hmaps hu), ?_⟩
    rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC (hmaps hu) hdiff hcov hu₀ hpu₀]
    exact (iInf_le _ ⟨u, hu, rfl⟩).trans_lt <| (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt (by positivity [TauCeti.hyperbolicDist_nonneg u₀ u]) hu_lt)).mpr hu_lt

theorem isOpen_domainHyperbolicBall {W : Set ℂ} (hW : IsHyperbolicOpen W) (x : ℂ) (r : ℝ) :
    IsOpen (domainHyperbolicBall W x r) := by
  by_cases hx : x ∈ W
  · have hC := hW.isHyperbolicDomain_connectedComponentIn hx
    obtain ⟨p, _, hdiff, hcov, hp0⟩ := exists_isCoveringMap_zero_eq hC (mem_connectedComponentIn hx)
    rw [domainHyperbolicBall_eq_image_of_isCoveringMap hC hdiff hcov (mem_ball_self one_pos) hp0 r,
      disc_hyperbolicBall_eq_ball]
    have hsub : ball (0 : ℂ) (Real.tanh (r / 2)) ⊆ ball (0 : ℂ) 1 :=
      ball_subset_ball (Real.tanh_lt_one _).le
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨u, hu, rfl⟩
    obtain ⟨U, hUo, _, huU, hU_inj, -, -⟩ :=
      localInverse_differentiableAt_of_isCoveringMap isOpen_ball hdiff hcov (e₀ := ⟨u, hsub hu⟩)
    exact ⟨p '' (U ∩ ball (0 : ℂ) (Real.tanh (r / 2))), Set.image_mono inter_subset_right,
      TauCeti.isOpen_image_of_differentiableOn_of_injOn (hUo.inter isOpen_ball)
        (hdiff.mono (inter_subset_right.trans hsub)) (hU_inj.mono inter_subset_left),
      mem_image_of_mem p ⟨huU, hu⟩⟩
  · have : domainHyperbolicBall W x r = ∅ := by
      ext z; simp [domainHyperbolicDist_eq_top_of_notMem_left hx]
    rw [this]; exact isOpen_empty

end HyperbolicDist

/-! ### Section 3: Exact Evaluations on the Unit Disc and Right Half-Planes -/

section ExactEvaluations

/-- The open unit disc `Metric.ball (0 : ℂ) 1` is a hyperbolic domain. -/
theorem isHyperbolicDomain_ball_zero_one : IsHyperbolicDomain (ball (0 : ℂ) 1) :=
  ⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩,
    id, mapsTo_id _, differentiableOn_id, IsCoveringMap.id⟩

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, `domainHyperbolicDist` equals
`ENNReal.ofReal (2 * TauCeti.hyperbolicDist z w)`. -/
theorem domainHyperbolicDist_ball_zero_one {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    domainHyperbolicDist (ball (0 : ℂ) 1) z w =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z w) := by
  have hcc : connectedComponentIn (ball (0 : ℂ) 1) z = ball (0 : ℂ) 1 :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hz
  have hC' : IsHyperbolicDomain (connectedComponentIn (ball (0 : ℂ) 1) z) := by
    rw [hcc]; exact isHyperbolicDomain_ball_zero_one
  have hmaps : MapsTo id (ball (0 : ℂ) 1) (connectedComponentIn (ball (0 : ℂ) 1) z) :=
    fun _ hu ↦ by rw [hcc]; exact hu
  have hcov : IsCoveringMap (hmaps.restrict id (ball (0 : ℂ) 1)
      (connectedComponentIn (ball (0 : ℂ) 1) z)) :=
    isCoveringMap_congr_target hcc.symm (hm₁ := mapsTo_id _) IsCoveringMap.id
  rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC' (by rw [hcc]; exact hw)
    differentiableOn_id hcov hz rfl]
  exact le_antisymm
    (iInf_le (fun v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ id v = w} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z v.val)) ⟨w, hw, rfl⟩)
    (le_iInf fun v ↦ by have hvw : (v : ℂ) = w := v.property.2; rw [hvw])

private noncomputable def rhpToBall (R : ℝ) (z : ℂ) : ℂ := (z - R - 1) / (z - R + 1)

private noncomputable def ballToRhp (R : ℝ) (u : ℂ) : ℂ := (R : ℂ) + (1 + u) / (1 - u)

private lemma rhpToBall_mapsTo (R : ℝ) :
    MapsTo (rhpToBall R) {z : ℂ | R < z.re} (ball (0 : ℂ) 1) := fun z hz ↦ by
  have him : 0 < (Complex.I * (z - R)).im := by simp; linarith [show R < z.re from hz]
  have hmem := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo him
  have heq : (Complex.I * (z - R) - Complex.I) / (Complex.I * (z - R) + Complex.I) =
      rhpToBall R z := by
    rw [rhpToBall, show Complex.I * (z - R) - Complex.I = Complex.I * (z - R - 1) by ring,
      show Complex.I * (z - R) + Complex.I = Complex.I * (z - R + 1) by ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
  rwa [← heq]

private lemma ballToRhp_mapsTo (R : ℝ) :
    MapsTo (ballToRhp R) (ball (0 : ℂ) 1) {z : ℂ | R < z.re} := fun u hu ↦ by
  have him : 0 < (Complex.I * (1 + u) / (1 - u)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hu
  have heq : (Complex.I * (1 + u) / (1 - u)).im = (ballToRhp R u).re - R := by
    rw [ballToRhp]
    simp [show Complex.I * (1 + u) / (1 - u) = Complex.I * ((1 + u) / (1 - u)) by ring]
  change R < (ballToRhp R u).re
  linarith

private lemma rhpToBall_leftInvOn (R : ℝ) :
    LeftInvOn (ballToRhp R) (rhpToBall R) {z : ℂ | R < z.re} := fun z hz ↦ by
  have hz1 : z - R + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith [show R < z.re from hz]
  rw [ballToRhp, rhpToBall]; field_simp [hz1]; ring

private lemma rhpToBall_rightInvOn (R : ℝ) :
    RightInvOn (ballToRhp R) (rhpToBall R) (ball (0 : ℂ) 1) := fun u hu ↦ by
  have hu1 : (1 : ℂ) - u ≠ 0 := fun h ↦ by
    have : u = 1 := (sub_eq_zero.mp h).symm; simp [this] at hu
  rw [rhpToBall, ballToRhp]; field_simp [hu1]; ring

private lemma differentiableOn_ballToRhp (R : ℝ) :
    DifferentiableOn ℂ (ballToRhp R) (ball (0 : ℂ) 1) := fun u hu ↦ by
  have hu1 : (1 : ℂ) - u ≠ 0 := fun h ↦ by
    have : u = 1 := (sub_eq_zero.mp h).symm; simp [this] at hu
  exact (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) hu1
    |>.const_add (R : ℂ)).differentiableWithinAt

private lemma continuousOn_rhpToBall (R : ℝ) :
    ContinuousOn (rhpToBall R) {z : ℂ | R < z.re} := fun z hz ↦ by
  have hz1 : z - R + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith [show R < z.re from hz]
  exact (ContinuousAt.div ((continuousAt_id.sub continuousAt_const).sub continuousAt_const)
    ((continuousAt_id.sub continuousAt_const).add continuousAt_const) hz1).continuousWithinAt

private noncomputable def rhpBallHomeomorph (R : ℝ) :
    ball (0 : ℂ) 1 ≃ₜ {z : ℂ | R < z.re} where
  toFun u := ⟨ballToRhp R u.val, ballToRhp_mapsTo R u.property⟩
  invFun z := ⟨rhpToBall R z.val, rhpToBall_mapsTo R z.property⟩
  left_inv u := Subtype.ext (rhpToBall_rightInvOn R u.property)
  right_inv z := Subtype.ext (rhpToBall_leftInvOn R z.property)
  continuous_toFun := Continuous.subtype_mk
    ((differentiableOn_ballToRhp R).continuousOn.comp_continuous
      continuous_subtypeVal fun u ↦ u.property) _
  continuous_invFun := Continuous.subtype_mk
    ((continuousOn_rhpToBall R).comp_continuous continuous_subtypeVal fun z ↦ z.property) _

/-- Every open right half-plane `{z : ℂ | R < z.re}` is a hyperbolic domain. -/
theorem isHyperbolicDomain_rightHalfPlane (R : ℝ) :
    IsHyperbolicDomain {z : ℂ | R < z.re} := by
  have hconv : Convex ℝ {z : ℂ | R < z.re} := fun z hz w hw a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * R < a * z.re := mul_lt_mul_of_pos_left hz ha_pos
      have h2 : b * R ≤ b * w.re := mul_le_mul_of_nonneg_left hw.le hb
      have h3 : R = a * R + b * R := by linear_combination -R * hab
      linarith
  have hcov : IsCoveringMap ((ballToRhp_mapsTo R).restrict (ballToRhp R) (ball (0 : ℂ) 1)
      {z : ℂ | R < z.re}) :=
    (rhpBallHomeomorph R).isCoveringMap
  exact ⟨isOpen_lt continuous_const Complex.continuous_re,
    hconv.isConnected ⟨((R + 1 : ℝ) : ℂ), by simp⟩,
    ballToRhp R, ballToRhp_mapsTo R, differentiableOn_ballToRhp R, hcov⟩

/-- Exact hyperbolic distance on the right half-plane `{z : ℂ | R < z.re}` via the Cayley map
`z ↦ (z - R - 1) / (z - R + 1)`. -/
theorem domainHyperbolicDist_rightHalfPlane {R : ℝ} {z w : ℂ}
    (hz : R < z.re) (hw : R < w.re) :
    domainHyperbolicDist {ζ : ℂ | R < ζ.re} z w =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist ((z - R - 1) / (z - R + 1))
        ((w - R - 1) / (w - R + 1))) := by
  have hC := isHyperbolicDomain_rightHalfPlane R
  have hcc : connectedComponentIn {ζ : ℂ | R < ζ.re} z = {ζ : ℂ | R < ζ.re} :=
    hC.isPreconnected.connectedComponentIn hz
  have hC' : IsHyperbolicDomain (connectedComponentIn {ζ : ℂ | R < ζ.re} z) := by
    rw [hcc]; exact hC
  have hmaps : MapsTo (ballToRhp R) (ball (0 : ℂ) 1) (connectedComponentIn {ζ : ℂ | R < ζ.re} z) :=
    fun _ hu ↦ by rw [hcc]; exact ballToRhp_mapsTo R hu
  have hcov₀ : IsCoveringMap ((ballToRhp_mapsTo R).restrict (ballToRhp R) (ball (0 : ℂ) 1)
      {ζ : ℂ | R < ζ.re}) := (rhpBallHomeomorph R).isCoveringMap
  have hcov : IsCoveringMap (hmaps.restrict (ballToRhp R) (ball (0 : ℂ) 1)
      (connectedComponentIn {ζ : ℂ | R < ζ.re} z)) :=
    isCoveringMap_congr_target hcc.symm hcov₀
  rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC' (by rw [hcc]; exact hw)
    (differentiableOn_ballToRhp R) hcov (rhpToBall_mapsTo R hz) (rhpToBall_leftInvOn R hz)]
  refine le_antisymm
    (iInf_le (fun v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ ballToRhp R v = w} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist (rhpToBall R z) v.val))
      ⟨rhpToBall R w, rhpToBall_mapsTo R hw, rhpToBall_leftInvOn R hw⟩)
    (le_iInf fun v ↦ ?_)
  have hv_eq : v.val = rhpToBall R w := by
    calc v.val = rhpToBall R (ballToRhp R v.val) := (rhpToBall_rightInvOn R v.property.1).symm
      _ = rhpToBall R w := by rw [v.property.2]
  rw [hv_eq]; rfl

/-- Explicit `1 / n` right half-plane hyperbolic step bound: for `R < w₀.re` and `1 ≤ n`,
`domainHyperbolicDist {z | R < z.re} (w₀ + n) (w₀ + n + 1) ≤ ENNReal.ofReal (1 / n)`. -/
theorem domainHyperbolicDist_rightHalfPlane_add_nat_le {R : ℝ} {w₀ : ℂ} (hw₀ : R < w₀.re)
    {n : ℕ} (hn : 1 ≤ n) :
    domainHyperbolicDist {z : ℂ | R < z.re} (w₀ + n) (w₀ + n + 1) ≤
      ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [domainHyperbolicDist_rightHalfPlane (by simp; linarith) (by simp; linarith)]
  let zH : UpperHalfPlane := ⟨Complex.I * (w₀ + n - R), by simp; linarith⟩
  let wH : UpperHalfPlane := ⟨Complex.I * (w₀ + n + 1 - R), by simp; linarith⟩
  have hcay_z : ((zH : ℂ) - Complex.I) / ((zH : ℂ) + Complex.I) =
      (w₀ + n - R - 1) / (w₀ + n - R + 1) := by
    change (Complex.I * (w₀ + n - R) - Complex.I) / (Complex.I * (w₀ + n - R) + Complex.I) = _
    rw [show Complex.I * (w₀ + n - R) - Complex.I = Complex.I * (w₀ + n - R - 1) by ring,
      show Complex.I * (w₀ + n - R) + Complex.I = Complex.I * (w₀ + n - R + 1) by ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
  have hcay_w : ((wH : ℂ) - Complex.I) / ((wH : ℂ) + Complex.I) =
      (w₀ + n + 1 - R - 1) / (w₀ + n + 1 - R + 1) := by
    change (Complex.I * (w₀ + n + 1 - R) - Complex.I) /
        (Complex.I * (w₀ + n + 1 - R) + Complex.I) = _
    rw [show Complex.I * (w₀ + n + 1 - R) - Complex.I = Complex.I * (w₀ + n + 1 - R - 1) by ring,
      show Complex.I * (w₀ + n + 1 - R) + Complex.I = Complex.I * (w₀ + n + 1 - R + 1) by ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
  rw [← hcay_z, ← hcay_w, ← Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley zH wH]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdist_coe : dist (zH : ℂ) (wH : ℂ) = 1 := by
    rw [Complex.dist_eq, show (zH : ℂ) - (wH : ℂ) = -Complex.I by
      change Complex.I * (w₀ + n - R) - Complex.I * (w₀ + n + 1 - R) = -Complex.I; ring,
      norm_neg, norm_I]
  have hsqrt : (n : ℝ) ≤ √(zH.im * wH.im) := by
    have hz_im : (n : ℝ) ≤ zH.im := by
      change (n : ℝ) ≤ (Complex.I * (w₀ + n - R)).im; simp; linarith
    have hw_im : (n : ℝ) ≤ wH.im := by
      change (n : ℝ) ≤ (Complex.I * (w₀ + n + 1 - R)).im; simp; linarith
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  calc dist zH wH ≤ dist (zH : ℂ) (wH : ℂ) / √(zH.im * wH.im) :=
        UpperHalfPlane.dist_le_dist_coe_div_sqrt zH wH
    _ = 1 / √(zH.im * wH.im) := by rw [hdist_coe]
    _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hsqrt

end ExactEvaluations

end Complex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm
import PaperLib.Geometry.Riemannian.BonnetMyers
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Topology.Covering.Homeomorph

/-!
# Spherical Space-Form Rigidity (Volume and Diameter)

Proves curvature-`k` (`k > 0`) spherical space-form covering, total-volume rigidity, diameter
rigidity, and the isometry converse for compact connected boundaryless smooth Riemannian
`n`-manifolds (`n ≥ 2`) of constant positive sectional curvature `k`, building on the Killing–Hopf
covering theorem (`PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm`) and the
Bonnet–Myers sharpness estimates (`PaperLib.Geometry.Riemannian.BonnetMyers`).

## Main declarations

* `TauCeti.Manifold.riemannianTotalVolume_eq_card_mul_of_isCoveringMap`: a finite-sheeted local
  Riemannian isometry covering between compact boundaryless manifolds multiplies total Riemannian
  volume by the fiber cardinality.
* `TauCeti.Manifold.riemannianTotalVolume_eq_of_riemannianIsometry`: global Riemannian isometries
  between compact manifolds (with boundaryless codomain) preserve total Riemannian volume across
  arbitrary model spaces.
* `TauCeti.Manifold.exists_spherical_covering_of_hasSectionalCurvatureAt`: every compact,
  connected, boundaryless, Hausdorff smooth `n`-manifold (`2 ≤ n`) of constant sectional curvature
  `k > 0` admits a surjective local Riemannian isometry covering from the round `n`-sphere of
  radius `1 / √k` whose fibers are the orbits of a finite freely acting isometry subgroup `Γ`, with
  `Vol(Sⁿ(1 / √k)) = |Γ| * Vol(M)`.
* `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_totalVolume_ge`:
  **volume rigidity** — if `Vol(Sⁿ(1 / √k)) ≤ Vol(M)`, then `M` is globally smoothly isometric to
  the round `n`-sphere of radius `1 / √k`.
* `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_diam_ge`:
  **diameter rigidity** — if two points lie at distance at least `π / √k`, or if
  `π / √k ≤ Metric.diam Set.univ`, then `M` is globally smoothly isometric to the round `n`-sphere
  of radius `1 / √k`.
* `TauCeti.Manifold.hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius`,
  `TauCeti.Manifold.curvature_and_totalVolume_of_riemannianIsometry_sphereRoundMetricOfRadius`:
  **isometry converse** — any manifold globally isometric to `Sⁿ(1 / √k)` has constant sectional
  curvature `k` and total volume equal to `Vol(Sⁿ(1 / √k))`.
* `TauCeti.Manifold.unitTwoSphere_sphericalRigidity_witness`: concrete `[Nontrivial]` witness on
  the round unit `2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Volume scaling under finite-sheeted local Riemannian isometry coverings -/

section CoveringVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- On a single evenly covered coordinate open set `U`, pushing forward the Riemannian volume of
one open sheet `V` along a local Riemannian isometry covering map reproduces the Riemannian volume
on `U`. -/
private theorem map_riemannianVolume_restrict_sheet_eq
    {p : N → M} (hp_isom : IsLocalRiemannianIsometry J I p)
    {x : M} (t : Bundle.Trivialization (p ⁻¹' {x}) p)
    [DiscreteTopology (p ⁻¹' {x})]
    (ht_smooth : ∀ a : p ⁻¹' {x},
      ContMDiffOn I J ∞ (fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)) t.baseSet)
    (a : p ⁻¹' {x}) :
    Measure.map p ((TauCeti.riemannianVolume J N).restrict
      (t.source ∩ t ⁻¹' ((t.baseSet ∩ (chartAt H x).source) ×ˢ {a}))) =
      (TauCeti.riemannianVolume I M).restrict (t.baseSet ∩ (chartAt H x).source) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let b := Module.finBasis ℝ E
  let U : Set M := t.baseSet ∩ (chartAt H x).source
  have hU_open : IsOpen U := t.open_baseSet.inter (chartAt H x).open_source
  have hU_base : U ⊆ t.baseSet := inter_subset_left
  let e := extChartAt I x
  have hU_src : U ⊆ e.source := by
    rw [extChartAt_source]
    exact inter_subset_right
  let Ω : Set E := e '' U
  have hΩ_eq : Ω = e.target ∩ e.symm ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_source (hU_src hz), by rw [mem_preimage, e.left_inv (hU_src hz)]; exact hz⟩
    · rintro ⟨hy, hzy⟩
      exact ⟨e.symm y, hzy, e.right_inv hy⟩
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]
    exact (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) hU_open
  have hΩ_tgt : Ω ⊆ e.target := by rw [hΩ_eq]; exact inter_subset_left
  let Ψ₀ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv :=
        { toFun := e.symm
          invFun := e
          source := Ω
          target := U
          map_source' := fun y hy ↦ by rw [hΩ_eq] at hy; exact hy.2
          map_target' := fun z hz ↦ mem_image_of_mem e hz
          left_inv' := fun y hy ↦ e.right_inv (hΩ_tgt hy)
          right_inv' := fun z hz ↦ e.left_inv (hU_src hz) }
      open_source := hΩ_open
      open_target := hU_open
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm (I := I) (x := x)).mono hΩ_tgt
      contMDiffOn_invFun := (contMDiffOn_extChartAt (I := I) (x := x)).mono inter_subset_right }
  let s : M → N := fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)
  let V : Set N := t.source ∩ t ⁻¹' (U ×ˢ {a})
  have hV_open : IsOpen V :=
    t.continuousOn_toFun.isOpen_inter_preimage t.open_source
      (hU_open.prod (isOpen_discrete {a}))
  have hp_s : ∀ z ∈ U, p (s z) = z := fun z hz ↦ t.proj_symm_apply' (hU_base hz)
  have hs_mem : ∀ z ∈ U, s z ∈ V := fun z hz ↦ by
    have hmem : (z, a) ∈ t.target := t.mem_target.mpr (hU_base hz)
    refine ⟨t.map_target hmem, ?_⟩
    change t.toOpenPartialHomeomorph (t.toOpenPartialHomeomorph.symm (z, a)) ∈ U ×ˢ {a}
    rw [t.toOpenPartialHomeomorph.right_inv hmem]
    exact ⟨hz, mem_singleton a⟩
  have hp_mem : ∀ z ∈ V, p z ∈ U := fun z hz ↦ by
    have h1 : (t z).1 = p z := t.proj_toFun z hz.1
    rw [← h1]
    exact hz.2.1
  have hs_p : ∀ z ∈ V, s (p z) = z := fun z hz ↦ by
    have hpair : (p z, a) = t z :=
      Prod.ext (t.proj_toFun z hz.1).symm (mem_singleton_iff.mp hz.2.2).symm
    change t.toOpenPartialHomeomorph.symm (p z, a) = z
    rw [hpair]
    exact t.toOpenPartialHomeomorph.left_inv hz.1
  let Ψa : PartialDiffeomorph 𝓘(ℝ, E) J E N 1 :=
    { toPartialEquiv :=
        { toFun := s ∘ e.symm
          invFun := e ∘ p
          source := Ω
          target := V
          map_source' := fun y hy ↦ hs_mem (e.symm y) (Ψ₀.map_source hy)
          map_target' := fun z hz ↦ mem_image_of_mem e (hp_mem z hz)
          left_inv' := fun y hy ↦ by
            simp only [Function.comp_apply, hp_s (e.symm y) (Ψ₀.map_source hy),
              e.right_inv (hΩ_tgt hy)]
          right_inv' := fun z hz ↦ by
            simp only [Function.comp_apply, e.left_inv (hU_src (hp_mem z hz)), hs_p z hz] }
      open_source := hΩ_open
      open_target := hV_open
      contMDiffOn_toFun :=
        ((ht_smooth a).mono hU_base |>.of_le (by simp)).comp Ψ₀.contMDiffOn_toFun
          (fun y hy ↦ Ψ₀.map_source hy)
      contMDiffOn_invFun :=
        Ψ₀.contMDiffOn_invFun.comp (hp_isom.contMDiff.of_le (by simp)).contMDiffOn hp_mem }
  have hjac : ∀ y ∈ Ω,
      TauCeti.riemannianJacobian (I := J) b Ψa y =
        TauCeti.riemannianJacobian (I := I) b Ψ₀ y := by
    intro y hy
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    congr 2
    ext i j
    have hΨa_diff : MDifferentiableAt 𝓘(ℝ, E) J Ψa y :=
      (Ψa.contMDiffOn_toFun.contMDiffAt (hΩ_open.mem_nhds hy)).mdifferentiableAt one_ne_zero
    have hp_diff : MDifferentiableAt J I p (Ψa y) := hp_isom.mdifferentiableAt (Ψa y)
    have hev : (p ∘ Ψa) =ᶠ[𝓝 y] Ψ₀ := by
      filter_upwards [hΩ_open.mem_nhds hy] with z hz
      exact hp_s (e.symm z) (Ψ₀.map_source hz)
    have hpy : Ψ₀ y = (p ∘ Ψa) y := (hp_s (e.symm y) (Ψ₀.map_source hy)).symm
    have hcast_inner : ∀ (q₁ q₂ : M) (hq : q₁ = q₂) (u v : TangentSpace I q₁),
        inner ℝ (tangentSpaceCast I q₁ q₂ u) (tangentSpaceCast I q₁ q₂ v) = inner ℝ u v := by
      rintro q _ rfl u v; rfl
    have hcomp_eq :
        (tangentSpaceCast I (Ψ₀ y) ((p ∘ Ψa) y)).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, E) I Ψ₀ y) =
          (mfderiv J I p (Ψa y)).comp (mfderiv 𝓘(ℝ, E) J Ψa y) :=
      hev.mfderiv_eq.symm.trans (mfderiv_comp y hp_diff hΨa_diff)
    let vi : TangentSpace 𝓘(ℝ, E) y := b i
    let vj : TangentSpace 𝓘(ℝ, E) y := b j
    have hi : tangentSpaceCast I (Ψ₀ y) ((p ∘ Ψa) y) (mfderiv 𝓘(ℝ, E) I Ψ₀ y vi) =
        mfderiv J I p (Ψa y) (mfderiv 𝓘(ℝ, E) J Ψa y vi) :=
      DFunLike.congr_fun hcomp_eq vi
    have hj : tangentSpaceCast I (Ψ₀ y) ((p ∘ Ψa) y) (mfderiv 𝓘(ℝ, E) I Ψ₀ y vj) =
        mfderiv J I p (Ψa y) (mfderiv 𝓘(ℝ, E) J Ψa y vj) :=
      DFunLike.congr_fun hcomp_eq vj
    change inner ℝ (mfderiv 𝓘(ℝ, E) J Ψa y vi) (mfderiv 𝓘(ℝ, E) J Ψa y vj) =
      inner ℝ (mfderiv 𝓘(ℝ, E) I Ψ₀ y vi) (mfderiv 𝓘(ℝ, E) I Ψ₀ y vj)
    rw [← hcast_inner (Ψ₀ y) ((p ∘ Ψa) y) hpy, hi, hj, hp_isom.inner_mfderiv]
  let μ := (b.addHaar.restrict Ω).withDensity
    (fun y ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := J) b Ψa y))
  have hwd : μ = (b.addHaar.restrict Ω).withDensity
      (fun y ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b Ψ₀ y)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with y hy
    rw [hjac y hy]
  have hmapN : Measure.map Ψa μ = (TauCeti.riemannianVolume J N).restrict V :=
    Ψa.map_withDensity_riemannianJacobian one_ne_zero b
  have hmapM : Measure.map Ψ₀ μ = (TauCeti.riemannianVolume I M).restrict U := by
    rw [hwd]
    exact Ψ₀.map_withDensity_riemannianJacobian one_ne_zero b
  have hp_meas : Measurable p := hp_isom.contMDiff.continuous.measurable
  have hΨa_aem : AEMeasurable Ψa μ :=
    (Ψa.contMDiffOn_toFun.continuousOn.aemeasurable hΩ_open.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hae : (p ∘ Ψa) =ᵐ[μ] Ψ₀ := by
    refine (withDensity_absolutelyContinuous _ _) ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with y hy
    exact hp_s (e.symm y) (Ψ₀.map_source hy)
  rw [← hmapN, AEMeasurable.map_map_of_aemeasurable hp_meas.aemeasurable hΨa_aem,
    Measure.map_congr hae, hmapM]

/-- Pushing forward the Riemannian volume along a finite-sheeted local Riemannian isometry covering
between compact manifolds scales the base Riemannian volume by the fiber cardinality. -/
private theorem map_riemannianVolume_eq_card_smul_of_isCoveringMap
    {p : N → M} (hp_isom : IsLocalRiemannianIsometry J I p)
    (hp_loc : IsLocalDiffeomorph J I ∞ p)
    (hp_cov : IsCoveringMap p) (hp_surj : Surjective p)
    {Γ : Type*} [Fintype Γ] (hfib : ∀ x : M, Nonempty (Γ ≃ p ⁻¹' {x})) :
    Measure.map p (TauCeti.riemannianVolume J N) =
      (Fintype.card Γ : ℝ≥0∞) • TauCeti.riemannianVolume I M := by
  have htriv : ∀ x : M, ∃ t : Bundle.Trivialization (p ⁻¹' {x}) p,
      x ∈ t.baseSet ∧
      ∀ a : p ⁻¹' {x},
        ContMDiffOn I J ∞ (fun z ↦ t.toOpenPartialHomeomorph.symm (z, a)) t.baseSet := fun x ↦ by
    obtain ⟨t, hx, -, hsm⟩ :=
      hp_cov.exists_trivialization_contMDiffOn_symm hp_loc (hp_surj.range_eq.symm ▸ mem_univ x)
    exact ⟨t, hx, hsm⟩
  choose t ht_mem ht_sm using htriv
  let U : M → Set M := fun x ↦ (t x).baseSet ∩ (chartAt H x).source
  have hU_nhds : ∀ x : M, U x ∈ 𝓝 x := fun x ↦
    ((t x).open_baseSet.inter (chartAt H x).open_source).mem_nhds ⟨ht_mem x, mem_chart_source H x⟩
  obtain ⟨c, hc, hcover⟩ := LindelofSpace.elim_nhds_subcover U hU_nhds
  refine Measure.ext_of_biUnion_eq_univ hc hcover fun x _ ↦ ?_
  have hU_open : IsOpen (U x) := (t x).open_baseSet.inter (chartAt H x).open_source
  have _ : DiscreteTopology (p ⁻¹' {x}) := (hp_cov x).discreteTopology_fiber
  obtain ⟨eΓ⟩ := hfib x
  let _ : Fintype (p ⁻¹' {x}) := Fintype.ofEquiv Γ eΓ
  have hcard : Fintype.card (p ⁻¹' {x}) = Fintype.card Γ := Fintype.card_congr eΓ.symm
  let V : p ⁻¹' {x} → Set N := fun a ↦ (t x).source ∩ (t x) ⁻¹' (U x ×ˢ {a})
  have hV_open : ∀ a, IsOpen (V a) := fun a ↦
    (t x).continuousOn_toFun.isOpen_inter_preimage (t x).open_source
      (hU_open.prod (isOpen_discrete {a}))
  have hV_disj : Pairwise (Disjoint on V) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun z hza hzb ↦ hab ?_
    exact (mem_singleton_iff.mp hza.2.2).symm.trans (mem_singleton_iff.mp hzb.2.2)
  have hpre_U : p ⁻¹' (U x) = ⋃ a : p ⁻¹' {x}, V a := by
    ext z
    simp only [mem_preimage, mem_iUnion, V, mem_inter_iff, mem_prod, mem_singleton_iff]
    constructor
    · intro hz
      have hsrc : z ∈ (t x).source := (t x).mem_source.mpr hz.1
      have hproj : ((t x) z).1 = p z := (t x).proj_toFun z hsrc
      exact ⟨((t x) z).2, hsrc, by rwa [hproj], rfl⟩
    · rintro ⟨a, hsrc, hzU, -⟩
      have hproj : ((t x) z).1 = p z := (t x).proj_toFun z hsrc
      rwa [← hproj]
  have hp_meas : Measurable p := hp_isom.contMDiff.continuous.measurable
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply hp_meas (hs.inter hU_open.measurableSet), preimage_inter, hpre_U,
    inter_iUnion, measure_iUnion (hV_disj.mono fun a b h ↦ h.mono inter_subset_right
      inter_subset_right) (fun a ↦ (hs.preimage hp_meas).inter (hV_open a).measurableSet)]
  have hterm : ∀ a : p ⁻¹' {x},
      TauCeti.riemannianVolume J N (p ⁻¹' s ∩ V a) =
        TauCeti.riemannianVolume I M (s ∩ U x) := fun a ↦ by
    have hsheet := congrArg (fun μ ↦ μ s)
      (map_riemannianVolume_restrict_sheet_eq hp_isom (t x) (ht_sm x) a)
    simpa only [Measure.map_apply hp_meas hs, Measure.restrict_apply (hs.preimage hp_meas),
      Measure.restrict_apply hs] using hsheet
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- **Volume formula for finite-sheeted Riemannian coverings**: if `p : N → M` is a surjective
local Riemannian isometry covering between compact boundaryless manifolds whose fibers are all in
bijection with a finite type `Γ`, then `Vol(N) = |Γ| * Vol(M)`. -/
theorem riemannianTotalVolume_eq_card_mul_of_isCoveringMap [J.Boundaryless]
    {p : N → M} (hp_isom : IsLocalRiemannianIsometry J I p)
    (hp_cov : IsCoveringMap p) (hp_surj : Surjective p)
    {Γ : Type*} [Fintype Γ] (hfib : ∀ x : M, Nonempty (Γ ≃ p ⁻¹' {x})) :
    TauCeti.riemannianTotalVolume J N =
      (Fintype.card Γ : ℝ) * TauCeti.riemannianTotalVolume I M := by
  have hp_loc : IsLocalDiffeomorph J I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_isom.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hp_isom.isInvertible_mfderiv
  have hmap := congrArg (fun μ ↦ μ univ)
    (map_riemannianVolume_eq_card_smul_of_isCoveringMap hp_isom hp_loc hp_cov hp_surj hfib)
  rw [Measure.map_apply hp_isom.contMDiff.continuous.measurable MeasurableSet.univ, preimage_univ,
    smul_apply, smul_eq_mul] at hmap
  rw [TauCeti.riemannianTotalVolume_def, TauCeti.riemannianTotalVolume_def, Measure.real,
    Measure.real, hmap, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- **Isometry invariance of total Riemannian volume across arbitrary model spaces**: a smooth
Riemannian isometry between compact manifolds (with boundaryless codomain) preserves total
Riemannian volume. -/
theorem riemannianTotalVolume_eq_of_riemannianIsometry (Φ : RiemannianIsometry J I N M) :
    TauCeti.riemannianTotalVolume J N = TauCeti.riemannianTotalVolume I M := by
  have hcov : IsCoveringMap Φ := Φ.toDiffeomorph.toHomeomorph.isCoveringMap
  have hloc : IsLocalDiffeomorph J I ∞ Φ := Φ.toDiffeomorph.isLocalDiffeomorph
  have hfib : ∀ x : M, Nonempty (Unit ≃ Φ ⁻¹' {x}) := fun x ↦
    ⟨{ toFun := fun _ ↦ ⟨Φ.symm x, Φ.apply_symm_apply x⟩
       invFun := fun _ ↦ ()
       left_inv := fun _ ↦ rfl
       right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
         change Φ.symm x = y
         rw [← mem_singleton_iff.mp hy, Φ.symm_apply_apply]) }⟩
  have hmap := congrArg (fun μ ↦ μ univ)
    (map_riemannianVolume_eq_card_smul_of_isCoveringMap Φ.isLocalRiemannianIsometry hloc hcov
      Φ.surjective hfib)
  rw [Measure.map_apply Φ.isLocalRiemannianIsometry.contMDiff.continuous.measurable
    MeasurableSet.univ, preimage_univ, smul_apply, smul_eq_mul, Fintype.card_unit,
    Nat.cast_one, one_mul] at hmap
  rw [TauCeti.riemannianTotalVolume_def, TauCeti.riemannianTotalVolume_def, Measure.real,
    Measure.real, hmap]

end CoveringVolume

/-! ### 2. Curvature-`k` spherical covering and deck-group volume formula -/

section CurvatureKCovering

/-- Underlying smooth diffeomorphism on `WithMetric (sphereRoundMetricOfRadius r hr)` induced by
an isometry of the unit sphere `Sⁿ`. -/
private def isomWithMetricSphereDiffeo {n : ℕ} {r : ℝ} (hr : 0 < r)
    (γ : Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr) :=
  ((TauCeti.WithMetric.diffeomorph _ ∞).trans γ.toDiffeomorph).trans
    (TauCeti.WithMetric.diffeomorph _ ∞).symm

private theorem isomWithMetricSphereDiffeo_apply {n : ℕ} {r : ℝ} (hr : 0 < r)
    (γ : Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (z : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) :
    isomWithMetricSphereDiffeo hr γ z =
      TauCeti.WithMetric.toWithMetric _ (γ z.ofWithMetric) := by
  dsimp only [isomWithMetricSphereDiffeo, Diffeomorph.coe_trans, Function.comp_apply]
  rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.coe_diffeomorph_symm]
  rfl

private theorem isomWithMetricSphereDiffeo_inner_mfderiv {n : ℕ} {r : ℝ} (hr : 0 < r)
    (γ : Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (x : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr))
    (v w : TangentSpace (𝓡 n) x) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (isomWithMetricSphereDiffeo hr γ) x v)
        (mfderiv (𝓡 n) (𝓡 n) (isomWithMetricSphereDiffeo hr γ) x w) =
      inner ℝ v w := by
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  let f : TauCeti.WithMetric gS → TauCeti.WithMetric gS := isomWithMetricSphereDiffeo hr γ
  have hfx : (f x).ofWithMetric = γ x.ofWithMetric := by
    change (isomWithMetricSphereDiffeo hr γ x).ofWithMetric = _
    rw [isomWithMetricSphereDiffeo_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hof_f : TauCeti.WithMetric.ofWithMetric ∘ f =
      (γ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) ∘
        TauCeti.WithMetric.ofWithMetric := by
    funext z
    change (isomWithMetricSphereDiffeo hr γ z).ofWithMetric = _
    rw [isomWithMetricSphereDiffeo_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
    rfl
  have hcomp : ∀ u : TangentSpace (𝓡 n) x,
      (mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x u) : EuclideanSpace ℝ (Fin n)) =
        (mfderiv (𝓡 n) (𝓡 n) γ x.ofWithMetric
          (mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric x u) :
            EuclideanSpace ℝ (Fin n)) := fun u ↦ by
    have h1 := mfderiv_comp_apply x
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (f x)).mdifferentiableAt
      ((isomWithMetricSphereDiffeo hr γ).contMDiff.mdifferentiableAt (by simp)) u
    have h12 : (mfderiv (𝓡 n) (𝓡 n) (TauCeti.WithMetric.ofWithMetric ∘ f) x u :
          EuclideanSpace ℝ (Fin n)) =
        (mfderiv (𝓡 n) (𝓡 n)
          ((γ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) ∘
            TauCeti.WithMetric.ofWithMetric) x u : EuclideanSpace ℝ (Fin n)) := by
      generalize hq : TauCeti.WithMetric.ofWithMetric ∘ f = q at hof_f ⊢
      subst hof_f
      rfl
    have h2 := mfderiv_comp_apply x
      (γ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt u
    exact (congrArg (fun z : TangentSpace (𝓡 n) _ ↦ (z : EuclideanSpace ℝ (Fin n))) h1).symm.trans
      (h12.trans (congrArg (fun z : TangentSpace (𝓡 n) _ ↦ (z : EuclideanSpace ℝ (Fin n))) h2))
  change inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) = inner ℝ v w
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def,
    TauCeti.sphereRoundMetricOfRadius_inner (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) hr,
    TauCeti.sphereRoundMetricOfRadius_inner (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) hr]
  congr 1
  have hinner_pt :
      ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hq : q = γ x.ofWithMetric)
        (a b : TangentSpace (𝓡 n) q) (a' b' : TangentSpace (𝓡 n) (γ x.ofWithMetric)),
        (a : EuclideanSpace ℝ (Fin n)) = a' → (b : EuclideanSpace ℝ (Fin n)) = b' →
        inner ℝ a b = inner ℝ a' b' := by
    intro q hq a b a' b' ha hb
    subst hq
    rw [show a = a' from ha, show b = b' from hb]
  exact (hinner_pt (f x).ofWithMetric hfx _ _ _ _ (hcomp v) (hcomp w)).trans
    (γ.inner_mfderiv x.ofWithMetric _ _)

/-- Conjugating an isometry of the unit sphere `Sⁿ` to an isometry of the radius-`r` sphere
`WithMetric (sphereRoundMetricOfRadius r hr)`. -/
private def isomWithMetricSphereRoundMetricOfRadiusHom {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →*
      Isom (𝓡 n) (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) where
  toFun γ :=
    { toDiffeomorph := isomWithMetricSphereDiffeo hr γ
      inner_mfderiv' := isomWithMetricSphereDiffeo_inner_mfderiv hr γ }
  map_one' := by
    apply RiemannianIsometry.ext
    intro z
    change isomWithMetricSphereDiffeo hr 1 z = _
    rw [isomWithMetricSphereDiffeo_apply, RiemannianIsometry.one_apply,
      RiemannianIsometry.one_apply, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  map_mul' γ₁ γ₂ := by
    apply RiemannianIsometry.ext
    intro z
    rw [RiemannianIsometry.mul_apply]
    change isomWithMetricSphereDiffeo hr (γ₁ * γ₂) z =
      isomWithMetricSphereDiffeo hr γ₁ (isomWithMetricSphereDiffeo hr γ₂ z)
    rw [isomWithMetricSphereDiffeo_apply, isomWithMetricSphereDiffeo_apply,
      isomWithMetricSphereDiffeo_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      RiemannianIsometry.mul_apply]

private theorem isomWithMetricSphereRoundMetricOfRadiusHom_apply {n : ℕ} {r : ℝ} (hr : 0 < r)
    (γ : Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (z : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) :
    isomWithMetricSphereRoundMetricOfRadiusHom hr γ z =
      TauCeti.WithMetric.toWithMetric _ (γ z.ofWithMetric) :=
  isomWithMetricSphereDiffeo_apply hr γ z

private theorem ofWithMetric_isomWithMetricSphereRoundMetricOfRadiusHom_apply
    {n : ℕ} {r : ℝ} (hr : 0 < r)
    (γ : Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (z : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)) :
    (isomWithMetricSphereRoundMetricOfRadiusHom hr γ z).ofWithMetric = γ z.ofWithMetric := by
  rw [isomWithMetricSphereRoundMetricOfRadiusHom_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric]

private theorem isomWithMetricSphereRoundMetricOfRadiusHom_injective {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Injective (isomWithMetricSphereRoundMetricOfRadiusHom (n := n) hr) := by
  intro γ₁ γ₂ h
  apply RiemannianIsometry.ext
  intro x
  have hx := congrArg (fun g ↦ (g (TauCeti.WithMetric.toWithMetric _ x)).ofWithMetric) h
  simpa only [ofWithMetric_isomWithMetricSphereRoundMetricOfRadiusHom_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric] using hx

/-- Core curvature-`k` spherical covering construction without measure-space hypotheses: rescales
the metric by `k` to constant curvature `1` and applies the Killing–Hopf covering theorem. -/
private theorem exists_spherical_covering_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ E = n)
    {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k) :
    let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
    ∃ (Γ₀ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
      (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M),
      Finite Γ₀ ∧
      IsCancelSMul Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsCoveringMap p₀ ∧ Surjective p₀ ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 n) I p₀) ∧
      (∀ x y, p₀ x = p₀ y ↔
        MulAction.orbitRel Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hgM_eq :
      RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = gM.toRiemannianMetric := by
    have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
        gM.toRiemannianMetric.inner := by
      ext x v w
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
    cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
    cases h2 : gM.toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  have ht : (leviCivitaConnection I M).torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hgM_curv : gM.IsConstantCurvatureTensor k := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq hgM_eq]
    exact fun x w u v ↦ (hK x).curvatureTensor_eq_smul_inner_sub ht w u v
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  have hg₁_curv : g₁.IsConstantCurvatureTensor 1 := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff gM hk 1, mul_one]
    exact hgM_curv
  exact exists_spherical_covering_of_isConstantCurvatureTensor hn hdim g₁ hg₁_curv

/-- Lift a local Riemannian isometry `p₀ : Sⁿ → (M, k • g)` to a local Riemannian isometry from the
radius-`1 / √k` round sphere `WithMetric (sphereRoundMetricOfRadius (1 / √k) _)` to `(M, g)`. -/
private theorem isLocalRiemannianIsometry_of_rescale_covering
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {k : ℝ} (hk : 0 < k)
    {p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hp₀_isom :
      let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsLocalRiemannianIsometry (𝓡 n) I p₀) :
    IsLocalRiemannianIsometry (𝓡 n) I
      (p₀ ∘ (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))) →
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  set r : ℝ := 1 / Real.sqrt k
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hk)
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  have hp₀_sm : ContMDiff (𝓡 n) I ∞ p₀ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.contMDiff
  have hp₀_inv : ∀ y, (mfderiv (𝓡 n) I p₀ y).IsInvertible := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.isInvertible_mfderiv
  refine ⟨hp₀_sm.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := gS) (k := ∞)), fun z ↦ ?_,
    fun z v w ↦ ?_⟩
  · rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric p₀ z]
    have hof_inv : (mfderiv (𝓡 n) (𝓡 n)
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _) z).IsInvertible := by
      have h := (TauCeti.WithMetric.diffeomorph gS ∞).isInvertible_mfderiv (by simp) (x := z)
      rwa [TauCeti.WithMetric.coe_diffeomorph] at h
    exact (hp₀_inv z.ofWithMetric).comp hof_inv
  · let v' : TangentSpace (𝓡 n) z.ofWithMetric :=
      mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric z v
    let w' : TangentSpace (𝓡 n) z.ofWithMetric :=
      mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric z w
    have hp_inner : k * inner ℝ (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
        (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = inner ℝ v' w' := by
      have h1 : g₁.inner (p₀ z.ofWithMetric) (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
          (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = inner ℝ v' w' := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
        exact (ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _).symm.trans
          (hp₀_isom.inner_mfderiv z.ofWithMetric v' w')
      rwa [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
    have hr_sq : r ^ 2 = k⁻¹ := by
      dsimp only [r]
      rw [div_pow, one_pow, Real.sq_sqrt hk.le, one_div]
    rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric p₀ z,
      TauCeti.WithMetric.inner_def, TauCeti.sphereRoundMetricOfRadius_inner]
    dsimp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    change inner ℝ (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
        (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = r ^ 2 * inner ℝ v' w'
    rw [hr_sq, ← hp_inner, inv_mul_cancel_left₀ hk.ne']

/-- Promote a bijective local Riemannian isometry to a global `RiemannianIsometry`. -/
private def riemannianIsometryOfBijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {p : N → M} (hp_isom : IsLocalRiemannianIsometry J I p) (hbij : Bijective p) :
    RiemannianIsometry J I N M :=
  let hp_loc : IsLocalDiffeomorph J I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_isom.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hp_isom.isInvertible_mfderiv
  { toDiffeomorph := hp_loc.diffeomorphOfBijective hbij
    inner_mfderiv' := fun x v w ↦ by
      have hcoe : ⇑(hp_loc.diffeomorphOfBijective hbij) = p :=
        IsLocalDiffeomorph.coe_diffeomorphOfBijective hp_loc hbij
      change inner ℝ (mfderiv J I (⇑(hp_loc.diffeomorphOfBijective hbij)) x v)
          (mfderiv J I (⇑(hp_loc.diffeomorphOfBijective hbij)) x w) = inner ℝ v w
      rw [hcoe]
      exact hp_isom.inner_mfderiv x v w }

private theorem lift_spherical_covering_to_radius {M : Type*} [TopologicalSpace M]
    {n : ℕ} {r : ℝ} (hr : 0 < r)
    (Γ₀ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M)
    (hΓ₀_fin : Finite Γ₀)
    (hcancel₀ : IsCancelSMul Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hcov₀ : IsCoveringMap p₀) (hsurj₀ : Surjective p₀)
    (hfib₀ : ∀ x y, p₀ x = p₀ y ↔
      MulAction.orbitRel Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) :
    let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
    ∃ (Γ : Subgroup (Isom (𝓡 n) (TauCeti.WithMetric gS))) (_ : Fintype Γ),
      IsCancelSMul Γ (TauCeti.WithMetric gS) ∧
      IsCoveringMap (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) ∧
      Surjective (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) ∧
      (∀ x y : TauCeti.WithMetric gS,
        p₀ x.ofWithMetric = p₀ y.ofWithMetric ↔
          MulAction.orbitRel Γ (TauCeti.WithMetric gS) x y) ∧
      (∀ x : M, Nonempty (Γ ≃
        (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) ⁻¹' {x})) := by
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  let Φ := isomWithMetricSphereRoundMetricOfRadiusHom (n := n) hr
  let Γ : Subgroup (Isom (𝓡 n) (TauCeti.WithMetric gS)) := Γ₀.map Φ
  have hΦ_inj : Injective Φ := isomWithMetricSphereRoundMetricOfRadiusHom_injective hr
  have hΓ_fin : Finite Γ :=
    Finite.of_equiv Γ₀ (Subgroup.equivMapOfInjective Γ₀ Φ hΦ_inj).toEquiv
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcancel : IsCancelSMul Γ (TauCeti.WithMetric gS) := by
    refine ⟨fun γ₁ γ₂ z hz ↦ ?_⟩
    obtain ⟨g₁, hg₁, hγ₁⟩ := Subgroup.mem_map.mp γ₁.property
    obtain ⟨g₂, hg₂, hγ₂⟩ := Subgroup.mem_map.mp γ₂.property
    have hz' : (⟨g₁, hg₁⟩ : Γ₀) • z.ofWithMetric = (⟨g₂, hg₂⟩ : Γ₀) • z.ofWithMetric := by
      have hval : (γ₁.val z).ofWithMetric = (γ₂.val z).ofWithMetric :=
        congrArg TauCeti.WithMetric.ofWithMetric hz
      rw [← hγ₁, ← hγ₂,
        ofWithMetric_isomWithMetricSphereRoundMetricOfRadiusHom_apply,
        ofWithMetric_isomWithMetricSphereRoundMetricOfRadiusHom_apply] at hval
      exact hval
    have hg : g₁ = g₂ := congrArg (fun a : Γ₀ ↦ a.val)
      (hcancel₀.right_cancel (⟨g₁, hg₁⟩ : Γ₀) ⟨g₂, hg₂⟩ z.ofWithMetric hz')
    exact Subtype.ext (by rw [← hγ₁, ← hγ₂, hg])
  have hcov : IsCoveringMap
      (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) := by
    rw [← TauCeti.WithMetric.coe_homeomorph gS]
    exact hcov₀.comp_homeomorph (TauCeti.WithMetric.homeomorph gS)
  have hsurj : Surjective (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) := by
    rw [← TauCeti.WithMetric.coe_homeomorph gS]
    exact hsurj₀.comp (TauCeti.WithMetric.homeomorph gS).surjective
  have hfib : ∀ x y : TauCeti.WithMetric gS,
      p₀ x.ofWithMetric = p₀ y.ofWithMetric ↔
        MulAction.orbitRel Γ (TauCeti.WithMetric gS) x y := by
    intro x y
    rw [hfib₀]
    constructor
    · rintro ⟨⟨g, hg⟩, hgx⟩
      refine ⟨⟨Φ g, Subgroup.mem_map_of_mem Φ hg⟩, ?_⟩
      change Φ g y = x
      rw [isomWithMetricSphereRoundMetricOfRadiusHom_apply]
      exact TauCeti.WithMetric.ext (by simpa using hgx)
    · rintro ⟨⟨γ, hγ⟩, hγx⟩
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
      refine ⟨⟨g, hg⟩, ?_⟩
      have hval : (Φ g y).ofWithMetric = x.ofWithMetric :=
        congrArg TauCeti.WithMetric.ofWithMetric hγx
      rw [ofWithMetric_isomWithMetricSphereRoundMetricOfRadiusHom_apply] at hval
      exact hval
  have hfib_equiv : ∀ x : M,
      Nonempty (Γ ≃ (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) ⁻¹' {x}) :=
    fun x ↦ by
      obtain ⟨u₀, hu₀⟩ := hsurj₀ x
      let e₁ : Γ ≃ Γ₀ := (Subgroup.equivMapOfInjective Γ₀ Φ hΦ_inj).symm.toEquiv
      let f₀ : Γ₀ → p₀ ⁻¹' {x} := fun g ↦ ⟨g • u₀, by
        rw [mem_preimage, mem_singleton_iff, ← hu₀]
        exact (hfib₀ (g • u₀) u₀).mpr ⟨g, rfl⟩⟩
      let e₂ : Γ₀ ≃ p₀ ⁻¹' {x} := Equiv.ofBijective f₀ ⟨
        fun g₁ g₂ h ↦ hcancel₀.right_cancel g₁ g₂ u₀ (congrArg Subtype.val h),
        fun ⟨u, hu⟩ ↦ by
          obtain ⟨g, hg⟩ := (hfib₀ u u₀).mp ((mem_singleton_iff.mp hu).trans hu₀.symm)
          exact ⟨g, Subtype.ext hg⟩⟩
      let e₃ : p₀ ⁻¹' {x} ≃
          (p₀ ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _)) ⁻¹' {x} :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨TauCeti.WithMetric.toWithMetric gS u, by
            simpa [mem_preimage, mem_singleton_iff, Function.comp_apply,
              TauCeti.WithMetric.ofWithMetric_toWithMetric] using hu⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z.ofWithMetric, hz⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (TauCeti.WithMetric.ofWithMetric_toWithMetric gS u)
          right_inv := fun ⟨z, _⟩ ↦
            Subtype.ext (TauCeti.WithMetric.toWithMetric_ofWithMetric gS z) }
      exact ⟨e₁.trans (e₂.trans e₃)⟩
  exact ⟨Γ, inferInstance, hcancel, hcov, hsurj, hfib, hfib_equiv⟩

/-- **Curvature-`k` spherical space-form covering with deck-group volume formula**: every compact,
connected, boundaryless, Hausdorff smooth Riemannian `n`-manifold (`2 ≤ n`) of constant sectional
curvature `k > 0` admits a surjective local Riemannian isometry covering from the round `n`-sphere
of radius `1 / √k` onto `M` whose fibers are the orbits of a finite freely acting subgroup
`Γ ≤ Isom(Sⁿ(1 / √k))`, and whose total volumes satisfy
`Vol(Sⁿ(1 / √k)) = |Γ| * Vol(M)`. -/
theorem exists_spherical_covering_of_hasSectionalCurvatureAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ E = n)
    {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∃ (Γ : Subgroup (Isom (𝓡 n) (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))))
      (_ : Fintype Γ)
      (p : TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))) → M),
      IsCancelSMul Γ (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalRiemannianIsometry (𝓡 n) I p ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) x y) ∧
      TauCeti.riemannianTotalVolume (𝓡 n) (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) =
        (Fintype.card Γ : ℝ) * TauCeti.riemannianTotalVolume I M) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨Γ₀, p₀, hΓ₀_fin, hcancel₀, hcov₀, hsurj₀, hp₀_isom, hfib₀⟩ :=
    exists_spherical_covering_core hn hdim hk hK
  obtain ⟨Γ, hΓ_fintype, hcancel, hcov, hsurj, hfib, hfib_equiv⟩ :=
    lift_spherical_covering_to_radius (one_div_pos.mpr (Real.sqrt_pos.mpr hk))
      Γ₀ p₀ hΓ₀_fin hcancel₀ hcov₀ hsurj₀ hfib₀
  have hp_isom : IsLocalRiemannianIsometry (𝓡 n) I
      (p₀ ∘ (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))) → _)) :=
    isLocalRiemannianIsometry_of_rescale_covering hk hp₀_isom
  have hvol :=
    riemannianTotalVolume_eq_card_mul_of_isCoveringMap hp_isom hcov hsurj hfib_equiv
  exact ⟨Γ, hΓ_fintype, p₀ ∘ TauCeti.WithMetric.ofWithMetric,
    hcancel, hcov, hsurj, hp_isom, hfib, hvol⟩

end CurvatureKCovering

/-! ### 3. Volume rigidity for compact spherical space forms -/

section VolumeRigidity

/-- **Spherical volume rigidity**: if `(M, g)` is a compact, connected, boundaryless, Hausdorff
smooth Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) of constant sectional curvature
`k > 0` whose total Riemannian volume is at least the total volume of the round `n`-sphere of
radius `1 / √k`, then `(M, g)` is globally smoothly isometric to that round `n`-sphere. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_totalVolume_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k)
    (hvol : TauCeti.riemannianTotalVolume (𝓡 (Module.finrank ℝ E))
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) ≤
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x);
       TauCeti.riemannianTotalVolume I M)) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨Γ, _, p, -, -, hsurj, hp_isom, hfib, hvol_eq⟩ :=
    exists_spherical_covering_of_hasSectionalCurvatureAt hn rfl hk hK
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  have hM_pos : 0 < TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_pos
  have hcard_le_real : (Fintype.card Γ : ℝ) ≤ 1 := by
    have hmul : (Fintype.card Γ : ℝ) * TauCeti.riemannianTotalVolume I M ≤
        1 * TauCeti.riemannianTotalVolume I M := by
      rw [one_mul, ← hvol_eq]
      exact hvol
    exact le_of_mul_le_mul_right hmul hM_pos
  have hcard_le : Fintype.card Γ ≤ 1 := by exact_mod_cast hcard_le_real
  have hsub : Subsingleton Γ := Fintype.card_le_one_iff_subsingleton.mp hcard_le
  have hinj : Injective p := by
    intro x y hpxy
    obtain ⟨γ, hγ⟩ := (hfib x y).mp hpxy
    have hγ1 : γ = 1 := Subsingleton.elim γ 1
    dsimp only at hγ
    rw [hγ1, one_smul] at hγ
    exact hγ.symm
  exact ⟨(riemannianIsometryOfBijective hp_isom ⟨hinj, hsurj⟩).symm⟩

end VolumeRigidity

/-! ### 4. Diameter rigidity for compact spherical space forms -/

section DiameterRigidity

/-- On the round unit `n`-sphere (`n ≥ 1`), the only point at intrinsic Riemannian distance at
least `π` from `u` is its antipode `-u`. -/
private theorem eq_neg_of_pi_le_riemannianEDist_sphere
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] {n : ℕ}
    [Fact (Module.finrank ℝ E₀ = n + 1)] (u v : sphere (0 : E₀) 1)
    (hdist : ENNReal.ofReal Real.pi ≤ riemannianEDist (𝓡 n) u v) :
    v = -u := by
  by_contra hne_neg
  by_cases heq : v = u
  · subst heq
    rw [riemannianEDist_self] at hdist
    have h0 : Real.pi ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hdist bot_le)
    linarith [Real.pi_pos]
  · set c : ℝ := ⟪(u : E₀), (v : E₀)⟫_ℝ with hc_def
    have hu1 : ‖(u : E₀)‖ = 1 := norm_eq_of_mem_sphere u
    have hv1 : ‖(v : E₀)‖ = 1 := norm_eq_of_mem_sphere v
    have hc_abs : |c| ≤ 1 := by
      have := abs_real_inner_le_norm (u : E₀) (v : E₀)
      rwa [hu1, hv1, mul_one] at this
    have hc_ge : -1 ≤ c := (abs_le.mp hc_abs).1
    have hc_le : c ≤ 1 := (abs_le.mp hc_abs).2
    have hc_gt : -1 < c := by
      refine lt_of_le_of_ne hc_ge fun hneg ↦ hne_neg ?_
      have hnsq : ‖(v : E₀) + (u : E₀)‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hv1, hu1, real_inner_comm, ← hc_def, ← hneg]; ring
      exact Subtype.ext (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
    have hc_lt : c < 1 := by
      refine lt_of_le_of_ne hc_le fun hpos ↦ heq ?_
      have hnsq : ‖(v : E₀) - (u : E₀)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv1, hu1, real_inner_comm, ← hc_def, hpos]; ring
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
    let θ : ℝ := Real.arccos c
    have hθ_pos : 0 < θ := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos hc_ge hc_lt le_rfl
    have hθ_lt : θ < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (by linarith) hc_gt hc_le
    have hcosθ : Real.cos θ = c := Real.cos_arccos hc_ge hc_le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    let w : E₀ := (v : E₀) - c • (u : E₀)
    have hw_orth : ⟪(u : E₀), w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1,
        one_pow, mul_one, c, sub_self]
    have hw_norm_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      simp only [w, norm_sub_sq_real, hv1, norm_smul, Real.norm_eq_abs, hu1, mul_one,
        real_inner_smul_right, sq_abs, one_pow]
      rw [real_inner_comm (u : E₀) (v : E₀), ← hc_def]
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at hsc
      nlinarith
    have hw_norm : ‖w‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg w) hsin_pos.le).mp hw_norm_sq
    let q : sphere (0 : E₀) 1 := ⟨(Real.sin θ)⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hw_norm,
        inv_mul_cancel₀ hsin_pos.ne'])⟩
    have huq : ⟪(u : E₀), (q : E₀)⟫_ℝ = 0 := by
      change ⟪(u : E₀), (Real.sin θ)⁻¹ • w⟫_ℝ = 0
      rw [real_inner_smul_right, hw_orth, mul_zero]
    have hγ_end : sphereGreatCircle u q huq θ = v := by
      apply Subtype.ext
      rw [coe_sphereGreatCircle, hcosθ]
      change c • (u : E₀) + Real.sin θ • ((Real.sin θ)⁻¹ • ((v : E₀) - c • (u : E₀))) = (v : E₀)
      rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (sphereGreatCircle u q huq) (Icc 0 θ) :=
      ((isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle u q huq)).mono
        (uniqueDiffOn_Icc hθ_pos) (subset_univ _)).contMDiffOn.of_le (by norm_num)
    have hle : riemannianEDist (𝓡 n) u v ≤ ENNReal.ofReal θ := by
      calc riemannianEDist (𝓡 n) u v
          = riemannianEDist (𝓡 n) (sphereGreatCircle u q huq 0)
              (sphereGreatCircle u q huq θ) := by rw [sphereGreatCircle_zero, hγ_end]
        _ ≤ pathELength (𝓡 n) (sphereGreatCircle u q huq) 0 θ :=
            riemannianEDist_le_pathELength hγ_sm rfl rfl hθ_pos.le
        _ = ENNReal.ofReal θ := by
            simpa only [sub_zero] using pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 n)
              (a := 0) (b := θ) (fun t _ ↦ norm_curveVelocity_sphereGreatCircle u q huq t)
    have hpi_le : Real.pi ≤ θ :=
      (ENNReal.ofReal_le_ofReal_iff hθ_pos.le).mp (hdist.trans hle)
    linarith

/-- A local Riemannian isometry `p₀ : Sⁿ → (M, k • g)` contracts Riemannian extended distance by a
factor `1 / √k`: `√k * riemannianEDist_M (p₀ u) (p₀ v) ≤ riemannianEDist_{Sⁿ} u v`. -/
private theorem sqrt_mul_riemannianEDist_le_of_rescale_localIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {k : ℝ} (hk : 0 < k)
    {p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hp₀_isom :
      let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsLocalRiemannianIsometry (𝓡 n) I p₀)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ u) (p₀ v) ≤
      riemannianEDist (𝓡 n) u v := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  have hp₀_sm : ContMDiff (𝓡 n) I ∞ p₀ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.contMDiff
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  have hcomp_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (p₀ ∘ γ) (Icc 0 1) :=
    (hp₀_sm.of_le (by simp)).comp_contMDiffOn hγ
  have hlen : ENNReal.ofReal (Real.sqrt k) * pathELength I (p₀ ∘ γ) 0 1 =
      pathELength (𝓡 n) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
      (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hp₀t : MDifferentiableAt (𝓡 n) I p₀ (γ t) :=
      hp₀_sm.mdifferentiableAt (by simp)
    set w : TangentSpace (𝓡 n) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)
    have hmf : mfderiv 𝓘(ℝ, ℝ) I (p₀ ∘ γ) t (1 : ℝ) = mfderiv (𝓡 n) I p₀ (γ t) w :=
      mfderiv_comp_apply t hp₀t hγt (1 : ℝ)
    have hinner : k * inner ℝ (mfderiv (𝓡 n) I p₀ (γ t) w) (mfderiv (𝓡 n) I p₀ (γ t) w) =
        inner ℝ w w := by
      have h1 : g₁.inner (p₀ (γ t)) (mfderiv (𝓡 n) I p₀ (γ t) w)
          (mfderiv (𝓡 n) I p₀ (γ t) w) = inner ℝ w w := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
        exact (ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _).symm.trans
          (hp₀_isom.inner_mfderiv (γ t) w w)
      rwa [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
    have hnorm : Real.sqrt k * ‖mfderiv (𝓡 n) I p₀ (γ t) w‖ = ‖w‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← Real.sqrt_mul hk.le, hinner]
    change ENNReal.ofReal (Real.sqrt k) * ‖mfderiv 𝓘(ℝ, ℝ) I (p₀ ∘ γ) t (1 : ℝ)‖ₑ = ‖w‖ₑ
    rw [hmf, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg k), hnorm]
  calc ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ u) (p₀ v)
      ≤ ENNReal.ofReal (Real.sqrt k) * pathELength I (p₀ ∘ γ) 0 1 := by
        refine mul_le_mul_right ?_ _
        exact riemannianEDist_le_pathELength hcomp_sm (by simp [hγ0]) (by simp [hγ1]) zero_le_one
    _ = pathELength (𝓡 n) γ 0 1 := hlen

/-- **Spherical diameter rigidity (pointwise distance form)**: if `(M, g)` is a compact, connected,
boundaryless smooth Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) of constant sectional
curvature `k > 0` admitting two points at distance at least `π / √k`, then `(M, g)` is globally
smoothly isometric to the round `n`-sphere of radius `1 / √k`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k)
    (hdist : ∃ x y : M, Real.pi / Real.sqrt k ≤ dist x y) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  obtain ⟨x, y, hxy⟩ := hdist
  obtain ⟨Γ₀, p₀, -, hcancel₀, -, hsurj₀, hp₀_isom, hfib₀⟩ :=
    exists_spherical_covering_core hn rfl hk hK
  obtain ⟨x0, hx0⟩ := hsurj₀ x
  obtain ⟨y0, hy0⟩ := hsurj₀ y
  have hpi_le_of_mem : ∀ z, p₀ z = y → ENNReal.ofReal Real.pi ≤
      riemannianEDist (𝓡 (Module.finrank ℝ E)) x0 z := fun z hz ↦ by
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hed : ENNReal.ofReal (Real.pi / Real.sqrt k) ≤ riemannianEDist I (p₀ x0) (p₀ z) := by
      rw [hx0, hz, ← IsRiemannianManifold.out (I := I) x y, edist_dist]
      exact ENNReal.ofReal_le_ofReal hxy
    calc ENNReal.ofReal Real.pi
        = ENNReal.ofReal (Real.sqrt k) * ENNReal.ofReal (Real.pi / Real.sqrt k) := by
          rw [← ENNReal.ofReal_mul hsqrt_pos.le, mul_div_cancel₀ _ hsqrt_pos.ne']
      _ ≤ ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ x0) (p₀ z) :=
          mul_le_mul_right hed _
      _ ≤ riemannianEDist (𝓡 (Module.finrank ℝ E)) x0 z :=
          sqrt_mul_riemannianEDist_le_of_rescale_localIsometry hk hp₀_isom x0 z
  have hsub : Subsingleton Γ₀ := by
    refine ⟨fun γ₁ γ₂ ↦ ?_⟩
    have h1 : γ₁ • y0 = -x0 := eq_neg_of_pi_le_riemannianEDist_sphere x0 (γ₁ • y0)
      (hpi_le_of_mem (γ₁ • y0) (((hfib₀ (γ₁ • y0) y0).mpr ⟨γ₁, rfl⟩).trans hy0))
    have h2 : γ₂ • y0 = -x0 := eq_neg_of_pi_le_riemannianEDist_sphere x0 (γ₂ • y0)
      (hpi_le_of_mem (γ₂ • y0) (((hfib₀ (γ₂ • y0) y0).mpr ⟨γ₂, rfl⟩).trans hy0))
    exact IsCancelSMul.right_cancel γ₁ γ₂ y0 (h1.trans h2.symm)
  have hinj₀ : Injective p₀ := by
    intro u v hpuv
    obtain ⟨γ, hγ⟩ := (hfib₀ u v).mp hpuv
    dsimp only at hγ
    rw [Subsingleton.elim γ 1, one_smul] at hγ
    exact hγ.symm
  let gS := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
    (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))
  let p : TauCeti.WithMetric gS → M := p₀ ∘ TauCeti.WithMetric.ofWithMetric
  have hp_isom : IsLocalRiemannianIsometry (𝓡 (Module.finrank ℝ E)) I p :=
    isLocalRiemannianIsometry_of_rescale_covering hk hp₀_isom
  have hof_surj : Surjective (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _) := by
    rw [← TauCeti.WithMetric.coe_homeomorph gS]
    exact (TauCeti.WithMetric.homeomorph gS).surjective
  have hp_bij : Bijective p :=
    ⟨hinj₀.comp TauCeti.WithMetric.ofWithMetric_injective, hsurj₀.comp hof_surj⟩
  exact ⟨(riemannianIsometryOfBijective hp_isom hp_bij).symm⟩

/-- **Spherical diameter rigidity**: if `(M, g)` is a compact, connected, boundaryless smooth
Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) of constant sectional curvature `k > 0`
satisfying `π / √k ≤ Metric.diam (Set.univ : Set M)`, then `(M, g)` is globally smoothly isometric
to the round `n`-sphere of radius `1 / √k`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_diam_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k)
    (hdiam : Real.pi / Real.sqrt k ≤ Metric.diam (Set.univ : Set M)) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  have hne : (Set.univ : Set (M × M)).Nonempty := Set.univ_nonempty
  obtain ⟨⟨x, y⟩, -, hmax⟩ := (isCompact_univ (X := M × M)).exists_isMaxOn hne
    continuous_dist.continuousOn
  have hdiam_le : Metric.diam (Set.univ : Set M) ≤ dist x y :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun a _ b _ ↦ hmax (mem_univ (a, b))
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge hn hk hK
    ⟨x, y, hdiam.trans hdiam_le⟩

end DiameterRigidity

/-! ### 5. Isometry converse and concrete round-sphere witness -/

section IsometryConverse

/-- The round `n`-sphere of radius `r > 0`, realized as
`WithMetric (sphereRoundMetricOfRadius r hr)`, has constant sectional curvature `(r ^ 2)⁻¹`. -/
theorem hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    {n : ℕ} [Fact (Module.finrank ℝ E₀ = n + 1)] {r : ℝ} (hr : 0 < r) :
    let _ : T2Space (TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := E₀) (n := n) r hr)) :=
      (TauCeti.WithMetric.homeomorph _).symm.t2Space
    (leviCivitaConnection (𝓡 n) (TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := E₀) (n := n) r hr))).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 n)) (r ^ 2)⁻¹ := by
  let gS := TauCeti.sphereRoundMetricOfRadius (E := E₀) (n := n) r hr
  let _ : T2Space (TauCeti.WithMetric gS) := (TauCeti.WithMetric.homeomorph gS).symm.t2Space
  let _ : RiemannianBundle (fun x : sphere (0 : E₀) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E₀) 1 ↦ TangentSpace (𝓡 n) x) :=
    Bundle.instIsContMDiffRiemannianBundle gS
  let Φ : RiemannianIsometry (𝓡 n) (𝓡 n) (TauCeti.WithMetric gS) (sphere (0 : E₀) 1) :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph gS ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.inner_def]
        rfl }
  exact (Φ.hasConstantSectionalCurvature_iff (r ^ 2)⁻¹).mp
    (TauCeti.hasConstantSectionalCurvature_sphereRoundMetricOfRadius (E := E₀) (n := n) hr)

/-- **Isometry converse for spherical rigidity**: if `(M, g)` is globally smoothly isometric to the
round `n`-sphere of radius `1 / √k` (`k > 0`), then `(M, g)` has constant sectional curvature `k`
everywhere and the same total Riemannian volume as that round sphere. -/
theorem curvature_and_totalVolume_of_riemannianIsometry_sphereRoundMetricOfRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℝ} (hk : 0 < k)
    (Φ : RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) :
    (∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k) ∧
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
        (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x);
       TauCeti.riemannianTotalVolume I M) =
        TauCeti.riemannianTotalVolume (𝓡 (Module.finrank ℝ E))
          (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
            (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
            (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (∞ : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : T2Space (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
      (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk)))) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  have hcurv_eq : ((1 / Real.sqrt k) ^ 2)⁻¹ = k := by
    rw [one_div, inv_pow, inv_inv, Real.sq_sqrt hk.le]
  have hK_S := hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius
    (E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
    (one_div_pos.mpr (Real.sqrt_pos.mpr hk))
  rw [hcurv_eq] at hK_S
  have hK_M := (Φ.hasConstantSectionalCurvature_iff k).mp hK_S
  exact ⟨fun x ↦ hK_M.hasSectionalCurvatureAt x,
    riemannianTotalVolume_eq_of_riemannianIsometry Φ⟩

/-- **Concrete witness on the round unit `2`-sphere**: `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3))
1` is nontrivial, has constant sectional curvature `1`, attains the rigidity total-volume and
diameter bounds for `k = 1`, and is globally smoothly isometric to the radius-`1 / √1` round
sphere `WithMetric (sphereRoundMetricOfRadius (1 / √1) _)`. -/
theorem unitTwoSphere_sphericalRigidity_witness :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x 1) ∧
    TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos)))) =
      TauCeti.riemannianTotalVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
      let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        TauCeti.connectedSpace_euclideanSphere (by decide)
      Real.pi / Real.sqrt 1 ≤
        @Metric.diam (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
            (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toPseudoMetricSpace Set.univ) ∧
    Nonempty (RiemannianIsometry (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))) := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  have hnt : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨p₀, -p₀, ne_neg_of_mem_unit_sphere ℝ p₀⟩⟩
  have hK : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x 1 :=
    fun x ↦ (hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x
  let g1 := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))
  let Φ : RiemannianIsometry (𝓡 2) (𝓡 2)
      (TauCeti.WithMetric g1) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph g1 ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.inner_def,
          TauCeti.sphereRoundMetricOfRadius_inner, Real.sqrt_one, div_one, one_pow, one_mul] }
  have hvol : TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric g1) =
      TauCeti.riemannianTotalVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    riemannianTotalVolume_eq_of_riemannianIsometry Φ
  have hdiam : Real.pi / Real.sqrt 1 ≤
      @Metric.diam (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toPseudoMetricSpace Set.univ := by
    rw [Real.sqrt_one, div_one]
    exact (TauCeti.diam_ofRiemannianMetric_sphere_eq_pi
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) le_rfl).ge
  exact ⟨hnt, hK, hvol, hdiam, ⟨Φ.symm⟩⟩

end IsometryConverse

end TauCeti.Manifold

end

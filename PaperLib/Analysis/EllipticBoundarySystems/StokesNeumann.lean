/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesChart
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart test-function pullback and Neumann boundary trace bridge

This module constructs the localized chart pullback `chartPullbackTestL` from the half-space
`normalHalfSpace 0` into a bounded Lipschitz domain `Ω ⊆ ℝ^d`, proves that it preserves
`W^{1,2}_0` and annihilates the partial boundary trace on any closed subset `ΓD` disjoint from
`tsupport η_Ω`, and establishes the exact Neumann boundary trace bridge
(`exists_neumann_chart_trace_bridge`) converting a `ΓN`-trace pairing against
`G_s ∈ W^{k+1,2}(Ω)` into a half-space trace pairing against `G_eff ∈ W^{k+1,2}(H)` with linear
norm control.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

section NeumannTraceBridge

variable {d : ℕ}

private theorem coe_chartEpigraph_eq_preimage
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hcont : Continuous ψ_loc) :
    (chartEpigraph g_chart hcont : Set (EuclideanSpace ℝ (Fin d))) =
      g_chart ⁻¹' (normalEpigraph ⟨ψ_loc, hcont⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
  Set.ext fun x => by simp [mem_chartEpigraph, mem_normalEpigraph]

private theorem value_restrictL_ofTestFunction_ae {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (U : Opens F) (φ : 𝓓((⊤ : Opens F), ℝ)) :
    W1p.value (W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
      volume.restrict (U : Set F)] (φ : F → ℝ) := by
  have htop : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[volume] (φ : F → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) φ
  exact (W1p.value_restrictL_ae (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans
    (ae_restrict_of_ae htop)

private theorem measurePreserving_graphFlattening_symm_halfSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ψ_loc : E → ℝ} (hcont : Continuous ψ_loc) :
    MeasurePreserving (graphFlattening ψ_loc hcont).symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E)))) := by
  have hmp_symm : MeasurePreserving (graphFlattening ψ_loc hcont).symm volume volume :=
    (measurePreserving_graphFlattening ψ_loc hcont).symm
      (graphFlattening ψ_loc hcont).toMeasurableEquiv
  have hmp := hmp_symm.restrict_preimage_emb
    (graphFlattening ψ_loc hcont).symm.measurableEmbedding
    (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E)))
  have hpre : (graphFlattening ψ_loc hcont).symm ⁻¹'
        (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext z
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_normalEpigraph,
      mem_normalHalfSpace, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    change ψ_loc z.snd < z.fst + ψ_loc z.snd ↔ 0 < z.fst
    exact lt_add_iff_pos_left _
  rwa [hpre] at hmp

private theorem hasCompactSupport_of_subset_preimage_normalCylinder
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {a_c δ : ℝ} {η_Ω : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    HasCompactSupport η_Ω := by
  have hK : IsCompact (g_chart.toHomeomorph '' tsupport η_Ω) :=
    (isBounded_normalCylinder a_c δ).isCompact_closure.of_isClosed_subset
      (g_chart.toHomeomorph.isClosed_image.2 (isClosed_tsupport η_Ω))
      ((Set.image_mono hη_supp).trans <|
        (Set.image_preimage_subset _ _).trans subset_closure)
  have himg : IsCompact (g_chart.symm '' (g_chart.toHomeomorph '' tsupport η_Ω)) :=
    hK.image g_chart.symm.continuous
  simpa [HasCompactSupport, Set.image_image] using himg

private theorem denseRange_restrictL_ofTestFunction_halfSpace :
    DenseRange fun ψ :
        𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ) =>
      W1p.restrictL (le_top : normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) := by
  have hsurj : Function.Surjective
      (W1p.restrictL (p := 2) (mu := volume)
        (le_top : normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)) :=
    fun w => ⟨W1p.extendByReflectionL 0 w, W1p.restrictL_extendByReflectionL 0 w⟩
  exact hsurj.denseRange.comp
    (W1p.denseRange_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top)
    (W1p.restrictL le_top).continuous

private theorem denseRange_restrictL_ofTestFunction_boundedLipschitz (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) =>
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e_sp := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω_sp : Opens (WithLp 2 (ℝ × E)) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e_sp ⁻¹' (Ω_sp : Set _) := by
    ext x
    exact ⟨fun hx => ⟨x, hx, rfl⟩,
      fun ⟨y, hy, hyx⟩ => by rwa [← (euclideanSplitEquiv hd).injective hyx]⟩
  have hΩ_sp_eq : (Ω_sp : Set _) = e_sp.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hd_sp := W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω_sp) (p := 2)
    ENNReal.ofNat_ne_top hLD.choose_spec.1 hLD.choose_spec.2
  let T : W1p volume Ω_sp 2 →L[ℝ] W1p volume Ω 2 :=
    W1p.compAffineIsometryEquivL e_sp hΩ_eq
  have hsurj : Function.Surjective T := fun u => by
    refine ⟨W1p.compAffineIsometryEquivL e_sp.symm hΩ_sp_eq u, ?_⟩
    have hmp : MeasurePreserving e_sp (volume.restrict (Ω : Set _))
        (volume.restrict (Ω_sp : Set _)) :=
      hΩ_eq ▸ e_sp.measurePreserving.restrict_preimage Ω_sp.isOpen.measurableSet
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e_sp hΩ_eq
        (W1p.compAffineIsometryEquivL e_sp.symm hΩ_sp_eq u),
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e_sp.symm hΩ_sp_eq u)]
      with x h1 h2
    rw [h1, h2, e_sp.symm_apply_apply]
  have hd_T : DenseRange fun φ_sp : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) =>
      T (W1p.restrictL (le_top : Ω_sp ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_sp)) :=
    hsurj.denseRange.comp hd_sp T.continuous
  refine hd_T.mono ?_
  rintro _ ⟨φ_sp, rfl⟩
  let φ_Ω : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨fun x => φ_sp (e_sp x), φ_sp.contDiff.comp (contDiff_affineIsometryEquiv e_sp),
      φ_sp.hasCompactSupport.comp_homeomorph e_sp.toHomeomorph, fun _ _ => trivial⟩
  refine ⟨φ_Ω, ?_⟩
  have hmp : MeasurePreserving e_sp (volume.restrict (Ω : Set _))
      (volume.restrict (Ω_sp : Set _)) :=
    hΩ_eq ▸ e_sp.measurePreserving.restrict_preimage Ω_sp.isOpen.measurableSet
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := value_restrictL_ofTestFunction_ae Ω φ_Ω
  have h2 := W1p.value_compAffineIsometryEquivL_ae e_sp hΩ_eq
    (W1p.restrictL (le_top : Ω_sp ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_sp))
  have h3 := hmp.quasiMeasurePreserving.ae (value_restrictL_ofTestFunction_ae Ω_sp φ_sp)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  rfl

private theorem measurePreserving_affineIsometryEquiv_hausdorff
    (g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    MeasurePreserving g_chart
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
  refine ⟨g_chart.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply g_chart.continuous.measurable hs, finrank_euclideanSpace_fin]
  have hpre : g_chart ⁻¹' s = g_chart.symm '' s := by
    ext x
    exact ⟨fun hx => ⟨g_chart x, hx, g_chart.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by
        rw [← hyx, Set.mem_preimage, g_chart.apply_symm_apply]; exact hy⟩
  rw [hpre]
  exact g_chart.symm.isometry.euclideanHausdorffMeasure_image s

/-- Pull back a half-space test function `w ∈ W^{1,2}(H)` through a localized Lipschitz boundary
chart `(g_chart, ψ_loc)` and smooth cutoff `η_Ω` supported in the chart cylinder, extending by
zero to `W^{1,2}(Ω)`. -/
def chartPullbackTestL {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 →L[ℝ]
      W1p volume Ω 2 :=
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  have hU_eq : (U_chart : Set (EuclideanSpace ℝ (Fin d))) =
      g_chart ⁻¹' (normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have hsub :
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η_Ω ⊆ (U_chart ⊓ Ω : Opens _) :=
    fun _ hx => ⟨inter_tsupport_subset_chartEpigraph hchart hη_supp hx, hx.1⟩
  (W1p.localizeL (inf_le_right : U_chart ⊓ Ω ≤ Ω) η_Ω hη_cd hM_η
      (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub).comp <|
    (W1p.restrictL (inf_le_left : U_chart ⊓ Ω ≤ U_chart)).comp <|
      (W1p.compAffineIsometryEquivL g_chart hU_eq).comp
        (W1p.normalEpigraphEquivL (p := 2)
          (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩)
          hchart.lipschitzWith).symm.toContinuousLinearMap

theorem value_chartPullbackTestL_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w) x =
        (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _).indicator
          (fun y => η_Ω y * W1p.value w (graphFlattening ψ_loc hchart.lipschitzWith.continuous
            (g_chart y))) x := by
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hU_eq : (U_chart : Set (EuclideanSpace ℝ (Fin d))) = g_chart ⁻¹' epi :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have hsub :
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η_Ω ⊆ (U_chart ⊓ Ω : Opens _) :=
    fun _ hx => ⟨inter_tsupport_subset_chartEpigraph hchart hη_supp hx, hx.1⟩
  let w_epi := (W1p.normalEpigraphEquivL (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith).symm w
  let w_U := W1p.compAffineIsometryEquivL g_chart hU_eq w_epi
  have hloc := W1p.value_localizeL_ae (μ := volume) (inf_le_right : U_chart ⊓ Ω ≤ Ω)
    hη_cd hM_η (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub
    (W1p.restrictL (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U)
  have hres := (ae_restrict_iff' (U_chart ⊓ Ω).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U)
  have hmp_U : MeasurePreserving g_chart (volume.restrict (U_chart : Set _))
      (volume.restrict (epi : Set _)) :=
    hU_eq ▸ g_chart.measurePreserving.restrict_preimage epi.isOpen.measurableSet
  have hcomp := (ae_restrict_iff' U_chart.isOpen.measurableSet).1
    ((W1p.value_compAffineIsometryEquivL_ae g_chart hU_eq w_epi).trans
      (hmp_U.quasiMeasurePreserving.ae (W1p.value_normalEpigraphEquivL_symm_ae
        (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith w)))
  filter_upwards [hloc, ae_restrict_of_ae hres, ae_restrict_of_ae hcomp,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxΩ
  change W1p.value (W1p.localizeL (inf_le_right : U_chart ⊓ Ω ≤ Ω) η_Ω hη_cd hM_η
    (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub
    (W1p.restrictL (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U)) x = _
  rw [hx1]
  by_cases hxU : x ∈ (U_chart : Set (EuclideanSpace ℝ (Fin d)))
  · have hxUO : x ∈ (U_chart ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) := ⟨hxU, hxΩ⟩
    rw [indicator_of_mem hxUO, indicator_of_mem hxU, hx2 hxUO, hx3 hxU, smul_eq_mul]
    rfl
  · have hxUO : x ∉ (U_chart ⊓ Ω : Opens (EuclideanSpace ℝ (Fin d))) := fun h => hxU h.1
    rw [indicator_of_notMem hxUO, indicator_of_notMem hxU]

private theorem value_chartPullbackTestL_ofTestFunction_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    W1p.value (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
      (W1p.restrictL (le_top : normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))) =ᵐ[volume.restrict (Ω : Set _)]
      fun x =>
        η_Ω x * ψ (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)) := by
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let w := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have hw_ae : W1p.value w =ᵐ[volume.restrict (H : Set _)] (ψ : _ → ℝ) :=
    value_restrictL_ofTestFunction_ae H ψ
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hU_eq : (U_chart : Set _) = g_chart ⁻¹' (epi : Set _) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have hmp_U : MeasurePreserving g_chart (volume.restrict (U_chart : Set _))
      (volume.restrict (epi : Set _)) :=
    hU_eq ▸ g_chart.measurePreserving.restrict_preimage epi.isOpen.measurableSet
  have hmp_fl : MeasurePreserving (graphFlattening ψ_loc hchart.lipschitzWith.continuous)
      (volume.restrict (epi : Set _)) (volume.restrict (H : Set _)) := by
    have h1 := (measurePreserving_graphFlattening ψ_loc
      hchart.lipschitzWith.continuous).restrict_preimage_emb
      (graphFlattening ψ_loc hchart.lipschitzWith.continuous).measurableEmbedding
      (H : Set _)
    have hpre : graphFlattening ψ_loc hchart.lipschitzWith.continuous ⁻¹' (H : Set _) =
        (epi : Set _) := by
      ext z
      dsimp only [H, epi]
      rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_normalHalfSpace,
        mem_normalEpigraph, graphFlattening_apply]
      simp only [ContinuousMap.coe_mk]
      exact sub_pos
    rwa [hpre] at h1
  have hw_pull := (ae_restrict_iff' U_chart.isOpen.measurableSet).1
    ((hmp_fl.comp hmp_U).quasiMeasurePreserving.ae hw_ae)
  filter_upwards [value_chartPullbackTestL_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w,
    ae_restrict_of_ae hw_pull, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
  rw [hx1]
  by_cases hxU : x ∈ (U_chart : Set (EuclideanSpace ℝ (Fin d)))
  · have h2 := hx2 hxU
    dsimp only [Function.comp_apply] at h2
    rw [indicator_of_mem hxU, h2]
  · rw [indicator_of_notMem hxU]
    have hnot : x ∉ tsupport η_Ω := fun hm =>
      hxU (inter_tsupport_subset_chartEpigraph hchart hη_supp ⟨hxΩ, hm⟩)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

theorem chartPullbackTestL_mem_w1p0Submodule {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2}
    (hw : w ∈ w1p0Submodule volume
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w ∈
      w1p0Submodule volume Ω 2 := by
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  have hU_eq : (U_chart : Set (EuclideanSpace ℝ (Fin d))) =
      g_chart ⁻¹' (normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  let w_epi := (W1p.normalEpigraphEquivL (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith).symm w
  have hw_epi : w_epi ∈ w1p0Submodule volume
      (normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) 2 := by
    rw [← W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
      (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith]
    simpa [w_epi] using hw
  have hw_U : W1p.compAffineIsometryEquivL g_chart hU_eq w_epi ∈
      w1p0Submodule volume U_chart 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule g_chart hU_eq hw_epi
  exact W1p.localizeL_restrictL_mem_w1p0Submodule hη_cd hM_η
    (fun x _ => hη_bd x) (fun x _ => hη_grad x)
    (inter_tsupport_subset_chartEpigraph hchart hη_supp)
    (chartEpigraph_inter_tsupport_subset hchart hη_supp) hw_U

theorem chartPullbackTestL_partialBoundaryTraceL_eq_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj : Disjoint (tsupport η_Ω) ΓD) (hΓD_closed : IsClosed ΓD)
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    partialBoundaryTraceL hd hΩ ΓD
      (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w) = 0 := by
  let L := (partialBoundaryTraceL hd hΩ ΓD).comp
    (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp)
  change L w = 0
  refine (denseRange_restrictL_ofTestFunction_halfSpace (d := d)).induction_on w
    (isClosed_eq L.continuous continuous_const) fun ψ => ?_
  let w_ψ := W1p.restrictL
    (le_top : normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => η_Ω x * ψ (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x))
  have hf_cont : Continuous f :=
    hη_cd.continuous.mul (ψ.continuous.comp
      ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).continuous.comp g_chart.continuous))
  have hval := value_chartPullbackTestL_ofTestFunction_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad
    hη_supp ψ
  have htr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hf_cont.continuousOn hval
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓD
      (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w_ψ),
    ae_restrict_of_ae htr, ae_restrict_mem hΓD_closed.measurableSet] with x hx1 hx2 hxΓD
  have hη0 : η_Ω x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => Set.disjoint_left.1 hdisj hm hxΓD
  change partialBoundaryTraceL hd hΩ ΓD
    (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w_ψ) x = 0
  rw [hx1, hx2]
  simp [f, hη0]

/-- Forward chart localization from `W^{1,2}(Ω)` to `W^{1,2}(normalHalfSpace 0)`, multiplying by
`η_Ω`, extending by zero to the chart epigraph, and flattening via `graphFlattening`. -/
def chartForwardLocalizeL {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  (W1p.normalEpigraphEquivL (p := 2)
      (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩)
      hchart.lipschitzWith).toContinuousLinearMap.comp <|
    (W1p.compAffineIsometryEquivL g_chart.symm
      (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous)).comp <|
      (W1p.localizeL (inf_le_right : Ω ⊓ U_chart ≤ U_chart) η_Ω hη_cd hM_η
        (fun x _ => hη_bd x) (fun x _ => hη_grad x)
        (fun _ hx => ⟨chartEpigraph_inter_tsupport_subset hchart hη_supp hx, hx.1⟩)).comp
        (W1p.restrictL inf_le_left)

theorem value_chartForwardLocalizeL_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (u : W1p volume Ω 2) :
    ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      W1p.value (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u) z =
        (Ω : Set _).indicator (fun x => η_Ω x * W1p.value u x)
          (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hsub : (U_chart : Set _) ∩ tsupport η_Ω ⊆ (Ω ⊓ U_chart : Opens _) :=
    fun _ hx => ⟨chartEpigraph_inter_tsupport_subset hchart hη_supp hx, hx.1⟩
  let u_U := W1p.localizeL (inf_le_right : Ω ⊓ U_chart ≤ U_chart) η_Ω hη_cd hM_η
    (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub (W1p.restrictL inf_le_left u)
  let u_epi := W1p.compAffineIsometryEquivL g_chart.symm
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) u_U
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hloc := W1p.value_localizeL_ae (μ := volume) (inf_le_right : Ω ⊓ U_chart ≤ U_chart)
    hη_cd hM_η (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub
    (W1p.restrictL inf_le_left u)
  have hres := (ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) u)
  have hu_U : W1p.value u_U =ᵐ[volume.restrict (U_chart : Set _)]
      fun x => (Ω : Set _).indicator (fun y => η_Ω y * W1p.value u y) x := by
    filter_upwards [hloc, ae_restrict_of_ae hres, ae_restrict_mem U_chart.isOpen.measurableSet]
      with x h1 h2 hxU
    rw [h1]
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hxOU : x ∈ (Ω ⊓ U_chart : Opens _) := ⟨hxΩ, hxU⟩
      rw [indicator_of_mem hxOU, indicator_of_mem hxΩ, h2 hxOU, smul_eq_mul]
    · have hxOU : x ∉ (Ω ⊓ U_chart : Opens _) := fun h => hxΩ h.1
      rw [indicator_of_notMem hxOU, indicator_of_notMem hxΩ]
  have h1 := W1p.value_normalEpigraphEquivL_ae
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith u_epi
  have h2 := hmp_fl.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae g_chart.symm
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) u_U)
  have h3 := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae hu_U
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact hz1.trans (hz2.trans hz3)

private theorem neumann_chart_area_integral_eq {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let fl := graphFlattening ψ_loc hchart.lipschitzWith.continuous
    ∫ x in frontier (Ω : Set _),
        φ x * (η_Ω x * ψ (fl (g_chart x))) ∂(μHE[d - 1] : Measure _) =
      ∫ y : E,
        (Real.sqrt (1 + ‖_root_.gradient ψ_loc y‖ ^ 2) *
          (η_Ω (g_chart.symm (fl.symm (WithLp.toLp 2 (0, y)))) *
            φ (g_chart.symm (fl.symm (WithLp.toLp 2 (0, y)))))) *
          ψ (WithLp.toLp 2 (0, y)) := by
  intro E fl
  let f_w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η_Ω x * ψ (fl (g_chart x))
  let patch : Set (EuclideanSpace ℝ (Fin d)) :=
    frontier (Ω : Set _) ∩ g_chart ⁻¹' normalCylinder a_c δ
  have hpatch_meas : MeasurableSet patch :=
    isClosed_frontier.measurableSet.inter
      ((isOpen_normalCylinder a_c δ).measurableSet.preimage g_chart.continuous.measurable)
  have hpatch_eq :
      ∫ x in frontier (Ω : Set _), φ x * f_w x ∂(μHE[d - 1] : Measure _) =
      ∫ x in patch, φ x * f_w x ∂(μHE[d - 1] : Measure _) := by
    rw [← integral_indicator isClosed_frontier.measurableSet,
      ← integral_indicator hpatch_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hxF : x ∈ frontier (Ω : Set _)
    · by_cases hxC : x ∈ g_chart ⁻¹' normalCylinder a_c δ
      · rw [indicator_of_mem hxF, indicator_of_mem (show x ∈ patch from ⟨hxF, hxC⟩)]
      · have hnot : x ∉ tsupport η_Ω := fun hm => hxC (hη_supp hm)
        rw [indicator_of_mem hxF, indicator_of_notMem (show x ∉ patch from fun h => hxC h.2)]
        simp [f_w, image_eq_zero_of_notMem_tsupport hnot]
    · rw [indicator_of_notMem hxF, indicator_of_notMem (show x ∉ patch from fun h => hxF h.1)]
  change ∫ x in frontier (Ω : Set _), φ x * f_w x ∂(μHE[d - 1] : Measure _) = _
  rw [hpatch_eq]
  let s_cyl : Set E := normalGraphEmbedding ψ_loc ⁻¹' normalCylinder a_c δ
  have hs_meas : MeasurableSet s_cyl :=
    ((isOpen_normalCylinder a_c δ).measurableSet).preimage
      hchart.lipschitzWith.normalGraphEmbedding.continuous.measurable
  have hmp_gH := measurePreserving_affineIsometryEquiv_hausdorff g_chart
  have hpatch_pre : patch = g_chart ⁻¹' (normalGraphEmbedding ψ_loc '' s_cyl) := by
    have hbp := hchart.image_boundaryParametrization
    dsimp only [patch]
    rw [← hbp]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (g_chart.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, g_chart.injective (by rw [g_chart.apply_symm_apply, hyx])⟩
  have hmp_patch : MeasurePreserving g_chart
      ((μHE[d - 1] : Measure _).restrict patch)
      ((μHE[Module.finrank ℝ E] : Measure _).restrict
        (normalGraphEmbedding ψ_loc '' s_cyl)) := by
    rw [hpatch_pre]
    exact hmp_gH.restrict_preimage_emb g_chart.toHomeomorph.measurableEmbedding _
  have hpush : ∫ x in patch, φ x * f_w x ∂(μHE[d - 1] : Measure _) =
      ∫ z in normalGraphEmbedding ψ_loc '' s_cyl,
        φ (g_chart.symm z) * f_w (g_chart.symm z)
          ∂(μHE[Module.finrank ℝ E] : Measure _) := by
    have hcomp_eq : (fun x => φ x * f_w x) =
        fun x => φ (g_chart.symm (g_chart x)) * f_w (g_chart.symm (g_chart x)) := by
      ext x; rw [g_chart.symm_apply_apply]
    rw [hcomp_eq]
    exact hmp_patch.integral_comp g_chart.toHomeomorph.measurableEmbedding
      (fun z => φ (g_chart.symm z) * f_w (g_chart.symm z))
  rw [hpush]
  rw [TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
    hs_meas (fun y _ => (hψ_cd.differentiable (by simp)).differentiableAt)]
  have hfl0 : ∀ y : E,
      fl (normalGraphEmbedding ψ_loc y) = WithLp.toLp 2 ((0 : ℝ), y) := fun y => by
    apply WithLp.ofLp_injective 2
    ext <;> simp [fl, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
  have hfl0_symm : ∀ y : E, fl.symm (WithLp.toLp 2 ((0 : ℝ), y)) =
      normalGraphEmbedding ψ_loc y := fun y => by
    apply WithLp.ofLp_injective 2
    ext <;> simp [fl]
  have hcongr_s : ∫ y in s_cyl,
        Real.sqrt (1 + ‖fderiv ℝ ψ_loc y‖ ^ 2) •
          (φ (g_chart.symm (normalGraphEmbedding ψ_loc y)) *
            f_w (g_chart.symm (normalGraphEmbedding ψ_loc y))) =
      ∫ y in s_cyl,
        (Real.sqrt (1 + ‖_root_.gradient ψ_loc y‖ ^ 2) *
          (η_Ω (g_chart.symm (fl.symm (WithLp.toLp 2 (0, y)))) *
            φ (g_chart.symm (fl.symm (WithLp.toLp 2 (0, y)))))) *
          ψ (WithLp.toLp 2 (0, y)) := by
    refine setIntegral_congr_fun hs_meas fun y _ => ?_
    have hgrad_norm : ‖_root_.gradient ψ_loc y‖ = ‖fderiv ℝ ψ_loc y‖ := by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    simp only [smul_eq_mul, f_w, g_chart.apply_symm_apply, hfl0, hfl0_symm, hgrad_norm]
    ring
  rw [hcongr_s]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have hnot : g_chart.symm (normalGraphEmbedding ψ_loc y) ∉ tsupport η_Ω := fun hm => by
    have hcyl : g_chart (g_chart.symm (normalGraphEmbedding ψ_loc y)) ∈
        normalCylinder a_c δ := hη_supp hm
    rw [g_chart.apply_symm_apply] at hcyl
    exact hy hcyl
  simp [hfl0_symm, image_eq_zero_of_notMem_tsupport hnot]

private theorem exists_bound_val_grad_of_isBoundedContDiff_one {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x : F, |ψ x| ≤ M) ∧ ∀ x : F, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hψ.bounded
  let b := stdOrthonormalBasis ℝ F
  have hMi : ∀ i, ∃ M_i : ℝ, ∀ x : F, |fderiv ℝ ψ x (b i)| ≤ M_i :=
    fun i => (hψ.deriv (b i)).bounded
  choose M_i hM_i using hMi
  let M : ℝ := max 0 (max M₀ (∑ i, max 0 (M_i i)))
  refine ⟨M, le_max_left _ _,
    fun x => (hM₀ x).trans ((le_max_left _ _).trans (le_max_right _ _)), fun x => ?_⟩
  have hrep : ∇ ψ x = ∑ i, ⟪b i, ∇ ψ x⟫_ℝ • b i := (b.sum_repr' (∇ ψ x)).symm
  have hnorm : ‖∇ ψ x‖ ≤ ∑ i, max 0 (M_i i) := by
    rw [hrep]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one,
      real_inner_comm, inner_gradient_left (𝕜 := ℝ)]
    exact (hM_i i x).trans (le_max_right _ _)
  exact hnorm.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem hasWeakFDerivOn_smul_gradient_one {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {a ψ : F → ℝ} {g : F → F}
    (h : HasWeakFDerivOn (volume : Measure F) Ω a fun x => innerSL ℝ (g x))
    (hψ : ContDiff ℝ (1 : ℕ) ψ) :
    HasWeakFDerivOn (volume : Measure F) Ω (fun x => ψ x • a x)
      (fun x => innerSL ℝ (ψ x • g x + a x • ∇ ψ x)) := by
  have hv := h.contDiffOn_smul_of_ne_zero hψ.contDiffOn (by simp)
  convert hv using 2 with x
  ext w
  simp [inner_gradient_left (𝕜 := ℝ) (f := ψ) (x := x), mul_comm]

private theorem memLp_boundedSMul_value {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) (u : W1p volume Ω 2) :
    MemLp (fun x => ψ x * W1p.value u x) 2 (volume.restrict (Ω : Set F)) := by
  obtain ⟨M, hM, hψM, _⟩ := exists_bound_val_grad_of_isBoundedContDiff_one hψ
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
    (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hψM x) (abs_nonneg _)

private theorem memLp_boundedSMul_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) (u : W1p volume Ω 2) :
    MemLp (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) 2
      (volume.restrict (Ω : Set F)) := by
  obtain ⟨M, hM, hψM, hgM⟩ := exists_bound_val_grad_of_isBoundedContDiff_one hψ
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M)
      (hψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards with x
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
      ((Lp.aestronglyMeasurable _).smul
        (hψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hgM x) (abs_nonneg _)

private def w1pBoundedSMulRaw {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) (u : W1p volume Ω 2) :
    W1p volume Ω 2 :=
  W1p.mk ((memLp_boundedSMul_value hψ u).toLp _)
    ((memLp_boundedSMul_gradient hψ u).toLp _)
    (by
      have hv := (memLp_boundedSMul_value (Ω := Ω) hψ u).coeFn_toLp
      have hg := (memLp_boundedSMul_gradient (Ω := Ω) hψ u).coeFn_toLp
      refine ((hasWeakFDerivOn_smul_gradient_one (W1p.hasWeakFDerivOn u)
        hψ.contDiff).congr_ae (hv.symm.mono fun x hx => by simpa [smul_eq_mul] using hx))
          |>.congr_ae_deriv (hg.mono fun x hx => by simp only [hx]))

/-- Native `W^{1,2}` multiplication operator by a bounded $C^1$ function `ψ`, avoiding `Wkp ... 1`
coercions and supplying both value and Leibniz gradient formulas. -/
def w1pBoundedSMulL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ) :
    W1p (volume : Measure F) Ω 2 →L[ℝ] W1p (volume : Measure F) Ω 2 :=
  let hbd := exists_bound_val_grad_of_isBoundedContDiff_one hψ
  let M := hbd.choose
  have hM : 0 ≤ M := hbd.choose_spec.1
  have hψM : ∀ x : F, |ψ x| ≤ M := hbd.choose_spec.2.1
  have hgM : ∀ x : F, ‖∇ ψ x‖ ≤ M := hbd.choose_spec.2.2
  LinearMap.mkContinuous
    { toFun := w1pBoundedSMulRaw hψ
      map_add' := fun u v => by
        refine W1p.ext_value (Lp.ext ?_)
        have hv : ∀ w, W1p.value (w1pBoundedSMulRaw hψ w) =ᵐ[volume.restrict (Ω : Set F)]
            fun x => ψ x * W1p.value w x := fun w => by
          rw [w1pBoundedSMulRaw, W1p.value_mk]; exact (memLp_boundedSMul_value hψ w).coeFn_toLp
        have hadd : ∀ w z : W1p volume Ω 2, W1p.value (w + z) = W1p.value w + W1p.value z :=
          fun w z => map_add W1p.value w z
        rw [hadd]
        filter_upwards [hv (u + v), hv u, hv v,
          Lp.coeFn_add (W1p.value (w1pBoundedSMulRaw hψ u)) (W1p.value (w1pBoundedSMulRaw hψ v)),
          Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h h1 h2 ha1 ha2
        simp only [h, h1, h2, ha1, ha2, hadd u v, Pi.add_apply]; ring
      map_smul' := fun c u => by
        refine W1p.ext_value (Lp.ext ?_)
        have hv : ∀ w, W1p.value (w1pBoundedSMulRaw hψ w) =ᵐ[volume.restrict (Ω : Set F)]
            fun x => ψ x * W1p.value w x := fun w => by
          rw [w1pBoundedSMulRaw, W1p.value_mk]; exact (memLp_boundedSMul_value hψ w).coeFn_toLp
        have hsm : ∀ (a : ℝ) (w : W1p volume Ω 2), W1p.value (a • w) = a • W1p.value w :=
          fun a w => map_smul W1p.value a w
        rw [hsm]
        filter_upwards [hv (c • u), hv u,
          Lp.coeFn_smul c (W1p.value (w1pBoundedSMulRaw hψ u)),
          Lp.coeFn_smul c (W1p.value u)] with x h h1 hs1 hs2
        simp only [RingHom.id_apply, h, h1, hs1, hs2, hsm c u, Pi.smul_apply, smul_eq_mul]; ring }
    (2 * M) fun u => by
      have hle : ‖(w1pBoundedSMulRaw hψ u : Sobolev1JetLp volume Ω 2)‖ ≤
          ‖(2 * M) • (u : Sobolev1JetLp volume Ω 2)‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        have hv : W1p.value (w1pBoundedSMulRaw hψ u) =ᵐ[volume.restrict (Ω : Set F)]
            fun x => ψ x * W1p.value u x := by
          rw [w1pBoundedSMulRaw, W1p.value_mk]; exact (memLp_boundedSMul_value hψ u).coeFn_toLp
        have hg : W1p.gradient (w1pBoundedSMulRaw hψ u) =ᵐ[volume.restrict (Ω : Set F)]
            fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x := by
          rw [w1pBoundedSMulRaw, W1p.gradient_mk]
          exact (memLp_boundedSMul_gradient hψ u).coeFn_toLp
        filter_upwards [W1p.norm_apply_sq_ae (w1pBoundedSMulRaw hψ u), W1p.norm_apply_sq_ae u,
          hv, hg, Lp.coeFn_smul (2 * M) (u : Sobolev1JetLp volume Ω 2)] with x hsq hsq' hvx hgx hs
        have ha : (0 : ℝ) ≤ ‖W1p.value u x‖ := norm_nonneg _
        have hb : (0 : ℝ) ≤ ‖W1p.gradient u x‖ := norm_nonneg _
        have h1 : ‖ψ x * W1p.value u x‖ ≤ M * ‖W1p.value u x‖ := by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψM x) ha
        have h2 : ‖ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x‖ ≤
            M * ‖W1p.gradient u x‖ + ‖W1p.value u x‖ * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hψM x) hb
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hgM x) ha
        have hsqle : ‖(w1pBoundedSMulRaw hψ u : Sobolev1JetLp volume Ω 2) x‖ ^ 2 ≤
            (2 * M * ‖(u : Sobolev1JetLp volume Ω 2) x‖) ^ 2 := by
          rw [hsq, hvx, hgx, mul_pow, hsq']
          have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          nlinarith [sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖), sq_nonneg M,
            mul_nonneg ha hb, mul_nonneg (mul_nonneg hM hM) (mul_nonneg ha hb)]
        have hfin := Real.sqrt_le_sqrt hsqle
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hfin
        rw [hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hfin
      calc ‖w1pBoundedSMulRaw hψ u‖
          ≤ ‖(2 * M) • (u : Sobolev1JetLp volume Ω 2)‖ := hle
        _ = 2 * M * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; rfl

theorem value_w1pBoundedSMulL_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ)
    (u : W1p (volume : Measure F) Ω 2) :
    (W1p.value (w1pBoundedSMulL (Ω := Ω) hψ u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ψ x * W1p.value u x := by
  change W1p.value (w1pBoundedSMulRaw hψ u) =ᵐ[volume.restrict (Ω : Set F)] _
  rw [w1pBoundedSMulRaw, W1p.value_mk]
  exact (memLp_boundedSMul_value hψ u).coeFn_toLp

theorem gradient_w1pBoundedSMulL_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 1 ψ)
    (u : W1p (volume : Measure F) Ω 2) :
    (W1p.gradient (w1pBoundedSMulL (Ω := Ω) hψ u) : F → F) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x := by
  change W1p.gradient (w1pBoundedSMulRaw hψ u) =ᵐ[volume.restrict (Ω : Set F)] _
  rw [w1pBoundedSMulRaw, W1p.gradient_mk]
  exact (memLp_boundedSMul_gradient hψ u).coeFn_toLp

/-- Multiplying in `W^{1,2}(Ω)` by a constant function equals scalar multiplication. -/
@[simp]
theorem w1pBoundedSMulL_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (c : ℝ) (u : W1p (volume : Measure F) Ω 2) :
    w1pBoundedSMulL (Ω := Ω) (IsBoundedContDiff.const 1 c) u = c • u := by
  refine W1p.ext_value (Lp.ext ?_)
  have hval : W1p.value (c • u) = c • W1p.value u := map_smul W1p.value c u
  filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) (IsBoundedContDiff.const 1 c) u,
    Lp.coeFn_smul c (W1p.value u)] with x h1 h2
  rw [h1, hval, h2, Pi.smul_apply, smul_eq_mul]

private theorem value_neumann_chart_forward_ofTestFunction_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hJ1 : IsBoundedContDiff 1
      (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2)))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    W1p.value (((w1pBoundedSMulL
        (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hJ1).comp
      (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp))
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)))
      =ᵐ[volume.restrict
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)] fun z =>
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
          (η_Ω (g_chart.symm
            ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) *
            φ (g_chart.symm
              ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let fl := graphFlattening ψ_loc hchart.lipschitzWith.continuous
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let u_φ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hu_ae : W1p.value u_φ =ᵐ[volume.restrict (Ω : Set _)] (φ : _ → ℝ) :=
    value_restrictL_ofTestFunction_ae Ω φ
  have hmp_fl :=
    measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm
      (volume.restrict (normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hu_pull := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hu_ae))
  have hmul_ae := value_w1pBoundedSMulL_ae (Ω := H) hJ1
    (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u_φ)
  filter_upwards [hmul_ae,
    value_chartForwardLocalizeL_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u_φ,
    hu_pull, ae_restrict_mem H.isOpen.measurableSet] with z h1 h2 h3 hzH
  rw [ContinuousLinearMap.comp_apply, h1, h2]
  let x := g_chart.symm (fl.symm z)
  have hxU : x ∈ (U_chart : Set _) := by
    dsimp only [U_chart, x, fl]
    rw [coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous, Set.mem_preimage,
      g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
    change ψ_loc z.snd < z.fst + ψ_loc z.snd
    linarith
  by_cases hxΩ : x ∈ (Ω : Set _)
  · have h3' : W1p.value u_φ x = φ x := by
      simpa only [Function.comp_apply] using h3 hxΩ
    rw [indicator_of_mem hxΩ, h3']
  · rw [indicator_of_notMem hxΩ]
    have hnot : x ∉ tsupport η_Ω := fun hm =>
      hxΩ (chartEpigraph_inter_tsupport_subset hchart hη_supp ⟨hxU, hm⟩)
    have hη0 : η_Ω x = 0 := image_eq_zero_of_notMem_tsupport hnot
    change Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) * 0 =
      Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) * (η_Ω x * φ x)
    rw [hη0, zero_mul, mul_zero]

private theorem neumann_chart_trace_pairing_smooth_lhs (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdisj_DN : Disjoint ΓD ΓN)
    {K : ℝ≥0} {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj_ηD : Disjoint (tsupport η_Ω) ΓD)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    ⟪partialBoundaryTraceL hd hΩ ΓN
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
      partialBoundaryTraceL hd hΩ ΓN
        (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
          (W1p.restrictL (le_top :
            normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)))⟫_ℝ =
    ∫ x in frontier (Ω : Set _),
      φ x * (η_Ω x * ψ (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)))
        ∂(μHE[d - 1] : Measure _) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let fl := graphFlattening ψ_loc hchart.lipschitzWith.continuous
  let u_φ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let w_ψ := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  let pw : W1p volume Ω 2 :=
    chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w_ψ
  let f_w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η_Ω x * ψ (fl (g_chart x))
  have hf_w_cont : Continuous f_w :=
    hη_cd.continuous.mul (ψ.continuous.comp (fl.continuous.comp g_chart.continuous))
  have hu_ae : W1p.value u_φ =ᵐ[volume.restrict (Ω : Set _)] (φ : _ → ℝ) :=
    value_restrictL_ofTestFunction_ae Ω φ
  have htr_u := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn hu_ae
  have htr_w : (frontierTraceEuclidL hd hΩ pw : _ → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] f_w :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hf_w_cont.continuousOn
      (value_chartPullbackTestL_ofTestFunction_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad
        hη_supp ψ)
  change ⟪partialBoundaryTraceL hd hΩ ΓN u_φ, partialBoundaryTraceL hd hΩ ΓN pw⟫_ℝ =
    ∫ x in frontier (Ω : Set _), φ x * f_w x ∂(μHE[d - 1] : Measure _)
  rw [L2.inner_def]
  have hcongr_N :
      ∫ x, ⟪partialBoundaryTraceL hd hΩ ΓN u_φ x,
          partialBoundaryTraceL hd hΩ ΓN pw x⟫_ℝ
        ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict ΓN =
      ∫ x in ΓN, φ x * f_w x ∂euclideanSurfaceMeasure (Ω : Set _) := by
    refine integral_congr_ae ?_
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓN u_φ,
      partialBoundaryTraceL_ae_eq hd hΩ ΓN pw,
      ae_restrict_of_ae htr_u, ae_restrict_of_ae htr_w] with x h1 h2 h3 h4
    have h1' : partialBoundaryTraceL hd hΩ ΓN u_φ x = φ x := h1.trans h3
    have h2' : partialBoundaryTraceL hd hΩ ΓN pw x = f_w x := h2.trans h4
    rw [h1', h2', RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr_N]
  have hint_all :
      Integrable (fun x => φ x * f_w x) (euclideanSurfaceMeasure (Ω : Set _)) := by
    refine (L2.integrable_inner (frontierTraceEuclidL hd hΩ u_φ)
      (frontierTraceEuclidL hd hΩ pw)).congr ?_
    filter_upwards [htr_u, htr_w] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hzero_D : ∫ x in ΓD, φ x * f_w x ∂euclideanSurfaceMeasure (Ω : Set _) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hxD => ?_
    have hη0 : η_Ω x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => Set.disjoint_left.1 hdisj_ηD hm hxD
    simp [f_w, hη0]
  have hunion_int := setIntegral_union hdisj_DN hΓN_closed.measurableSet
    hint_all.integrableOn hint_all.integrableOn
  have hfront :
      ∫ x in frontier (Ω : Set _), φ x * f_w x ∂euclideanSurfaceMeasure (Ω : Set _) =
      ∫ x in frontier (Ω : Set _), φ x * f_w x ∂(μHE[d - 1] : Measure _) := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict_of_subset Subset.rfl]
  rw [hunion, hfront] at hunion_int
  linarith

private theorem neumann_chart_trace_pairing_smooth_rhs
    (g_φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
    (hg_cont : Continuous g_φ)
    (tu : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (htu_ae : W1p.value tu =ᵐ[volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)] g_φ)
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))), ℝ)) :
    ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 tu,
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.restrictL (le_top :
          normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))⟫_ℝ =
    ∫ y : EuclideanSpace ℝ (Fin (d - 1)),
      g_φ (WithLp.toLp 2 (0, y)) * ψ (WithLp.toLp 2 (0, y)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let w_ψ := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have htr_TG := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
    hg_cont.continuousOn htu_ae
  have htr_wH := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
    ψ.continuous.continuousOn (value_restrictL_ofTestFunction_ae H ψ)
  change ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 tu,
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w_ψ⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [htr_TG, htr_wH] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem neumann_chart_trace_pairing {k : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdisj_DN : Disjoint ΓD ΓN)
    {K : ℝ≥0} {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hJ_cont : Continuous fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
      Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj_ηD : Disjoint (tsupport η_Ω) ΓD)
    (T_G : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hT_G : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      W1p.value (T_G (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)))
        =ᵐ[volume.restrict
          (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)] fun z =>
          Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
            (η_Ω (g_chart.symm
              ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) *
              φ (g_chart.symm
                ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))))
    (u : W1p volume Ω 2)
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ⟪partialBoundaryTraceL hd hΩ ΓN u,
      partialBoundaryTraceL hd hΩ ΓN
        (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w)⟫_ℝ =
    ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (T_G u),
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ := by
  refine (denseRange_restrictL_ofTestFunction_halfSpace (d := d)).induction_on w
    (isClosed_eq
      (continuous_const.inner ((partialBoundaryTraceL hd hΩ ΓN).continuous.comp
        (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp).continuous))
      (continuous_const.inner
        (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous)) fun ψ => ?_
  refine (denseRange_restrictL_ofTestFunction_boundedLipschitz hd hΩ).induction_on u
    (isClosed_eq
      ((partialBoundaryTraceL hd hΩ ΓN).continuous.inner continuous_const)
      (((W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.comp
        T_G.continuous).inner continuous_const)) fun φ => ?_
  let fl := graphFlattening ψ_loc hchart.lipschitzWith.continuous
  let g_φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun z =>
    Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
      (η_Ω (g_chart.symm (fl.symm z)) * φ (g_chart.symm (fl.symm z)))
  have hg_cont : Continuous g_φ :=
    hJ_cont.mul ((hη_cd.continuous.comp (g_chart.symm.continuous.comp fl.symm.continuous)).mul
      (φ.continuous.comp (g_chart.symm.continuous.comp fl.symm.continuous)))
  have hlhs := neumann_chart_trace_pairing_smooth_lhs hd hΩ hΓN_closed hunion hdisj_DN
    hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp hdisj_ηD φ ψ
  have hrhs := neumann_chart_trace_pairing_smooth_rhs g_φ hg_cont
    (T_G (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))) (hT_G φ) ψ
  have hmid := neumann_chart_area_integral_eq hψ_cd hchart η_Ω hη_supp φ ψ
  exact hlhs.trans (hmid.trans hrhs.symm)

private theorem firstOrder_eq_of_value_ae {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {H : Opens G} {k : ℕ} (u : Wkp volume H 2 (k + 1)) (v : W1p volume H 2)
    (h : Wkp.value (k + 1) u =ᵐ[volume.restrict (H : Set G)] W1p.value v) :
    Wkp.firstOrder k u = v := by
  refine W1p.ext_value (Lp.ext ?_)
  rw [Wkp.value_firstOrder]
  exact h

private theorem value_firstOrder_ae_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {H : Opens G} {k : ℕ} (u : Wkp volume H 2 (k + 1)) :
    (W1p.value (Wkp.firstOrder k u) : G → ℝ) = Wkp.value (k + 1) u := by
  rw [Wkp.value_firstOrder]

private theorem firstOrder_neumann_bridge_eq {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hJ1 : IsBoundedContDiff 1
      (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2)))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (G_s : Wkp volume Ω 2 (k + 1))
    (G_eff : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (k + 1))
    (hG_eff_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (k + 1) G_eff z =
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
          (Ω : Set _).indicator (fun x => η_Ω x * Wkp.value (k + 1) G_s x)
            (g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z))) :
    Wkp.firstOrder k G_eff =
      ((w1pBoundedSMulL
        (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hJ1).comp
        (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp))
          (Wkp.firstOrder k G_s) := by
  refine firstOrder_eq_of_value_ae G_eff _ ?_
  have hfs := value_firstOrder_ae_eq G_s
  have hTG1 := value_w1pBoundedSMulL_ae
    (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hJ1
    (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
      (Wkp.firstOrder k G_s))
  have hTG2 := value_chartForwardLocalizeL_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
    (Wkp.firstOrder k G_s)
  filter_upwards [hG_eff_ae, hTG1, hTG2] with z h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, hfs]

private theorem exists_neumann_chart_lift_data {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y,
      ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ G_s : Wkp volume Ω 2 (k + 1),
        ∃ G_eff : Wkp volume
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (k + 1),
          ‖G_eff‖ ≤ C * ‖G_s‖ ∧
          ∀ᵐ z ∂volume.restrict
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            Wkp.value (k + 1) G_eff z =
              Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
                (Ω : Set _).indicator (fun x => η_Ω x * Wkp.value (k + 1) G_s x)
                  (g_chart.symm
                    ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩
  have hη_cpt : HasCompactSupport η_Ω :=
    hasCompactSupport_of_subset_preimage_normalCylinder hη_supp
  have hη_bcd : IsBoundedContDiff (k + 1) η_Ω :=
    IsBoundedContDiff.of_hasCompactSupport (hη_cd.of_le (by simp)) hη_cpt
  have hJ_bcd : IsBoundedContDiff (k + 1)
      (fun z : WithLp 2 (ℝ × E) => Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2)) :=
    isBoundedContDiff_sqrt_one_add_norm_sq (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) hψ_grad
  have hcov : Wkp.IsChangeOfVariables (k + 1) H epi
      (graphFlattening ψ_loc hψ_cd.continuous).symm (1 + L_fl) 1 :=
    isChangeOfVariables_graphFlattening_symm (by omega) hL_fl
      (hψ_cd.of_le (by norm_cast; omega)) (fun i hi1 him y => hψ_bd i hi1 (by omega) y)
  let M_ηL := wkpBoundedSMulL (Ω := Ω) (k + 1) hη_bcd
  let R_inL := Wkp.restrictL (mu := volume) (p := 2) (inf_le_left : Ω ⊓ U_chart ≤ Ω) (k + 1)
  let A_L := wkpCompAffineIsometryEquivL g_chart.symm
    (coe_normalEpigraph_eq_preimage g_chart hψ_cd.continuous) (k + 1)
  let F_L := Wkp.compL (mu := volume) (p := 2) hcov
  let J_L := wkpBoundedSMulL (Ω := H) (k + 1) hJ_bcd
  let C_tot : ℝ := ‖J_L‖ * ‖F_L‖ * ‖A_L‖ * ‖R_inL‖ * ‖M_ηL‖ + 1
  refine ⟨C_tot, by positivity, fun G_s => ?_⟩
  let g1 : Wkp volume (Ω ⊓ U_chart) 2 (k + 1) := R_inL (M_ηL G_s)
  have hg1_ae : Wkp.value (k + 1) g1 =ᵐ[volume.restrict ((Ω ⊓ U_chart : Opens _) : Set _)]
      fun x => η_Ω x * Wkp.value (k + 1) G_s x := by
    have h1 := Wkp.value_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) (k + 1) (M_ηL G_s)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ U_chart ≤ Ω))
      (value_wkpBoundedSMulL_ae (Ω := Ω) (k + 1) hη_bcd G_s)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hg1_zero : ∀ᵐ x ∂volume.restrict ((Ω ⊓ U_chart : Opens _) : Set _),
      x ∉ tsupport η_Ω → Wkp.value (k + 1) g1 x = 0 := by
    filter_upwards [hg1_ae] with x hx hnot
    rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hsub_ext : (U_chart : Set _) ∩ tsupport η_Ω ⊆ (Ω ⊓ U_chart : Opens _) :=
    fun _ hx => ⟨chartEpigraph_inter_tsupport_subset hchart hη_supp hx, hx.1⟩
  have hex := exists_wkp_extendByZero_of_isClosed_norm_le
    (Ω := Ω ⊓ U_chart) (V := U_chart) (isClosed_tsupport η_Ω) hsub_ext (k + 1) g1 hg1_zero
  rcases hex with ⟨g2, hg2_ae, hg2_norm⟩
  let G_eff : Wkp volume H 2 (k + 1) := J_L (F_L (A_L g2))
  refine ⟨G_eff, ?_, ?_⟩
  · calc ‖G_eff‖
        ≤ ‖J_L‖ * ‖F_L (A_L g2)‖ := J_L.le_opNorm _
      _ ≤ ‖J_L‖ * (‖F_L‖ * ‖A_L g2‖) :=
          mul_le_mul_of_nonneg_left (F_L.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖J_L‖ * (‖F_L‖ * (‖A_L‖ * ‖g2‖)) := by
          gcongr; exact A_L.le_opNorm _
      _ ≤ ‖J_L‖ * (‖F_L‖ * (‖A_L‖ * ‖g1‖)) := by gcongr
      _ ≤ ‖J_L‖ * (‖F_L‖ * (‖A_L‖ * (‖R_inL‖ * ‖M_ηL G_s‖))) := by
          gcongr; exact R_inL.le_opNorm _
      _ ≤ ‖J_L‖ * (‖F_L‖ * (‖A_L‖ * (‖R_inL‖ * (‖M_ηL‖ * ‖G_s‖)))) := by
          gcongr; exact M_ηL.le_opNorm _
      _ = (‖J_L‖ * ‖F_L‖ * ‖A_L‖ * ‖R_inL‖ * ‖M_ηL‖) * ‖G_s‖ := by ring
      _ ≤ C_tot * ‖G_s‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (norm_nonneg _)
  · have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hψ_cd.continuous
    have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
        (volume.restrict (U_chart : Set _)) :=
      (coe_normalEpigraph_eq_preimage g_chart hψ_cd.continuous) ▸
        g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
    have hJ_ae := value_wkpBoundedSMulL_ae (Ω := H) (k + 1) hJ_bcd (F_L (A_L g2))
    have hF_ae := Wkp.value_compL_ae hcov (A_L g2)
    have hA_ae := hmp_fl.quasiMeasurePreserving.ae
      (value_wkpCompAffineIsometryEquivL_ae g_chart.symm
        (coe_normalEpigraph_eq_preimage g_chart hψ_cd.continuous) (k + 1) g2)
    have hg2_p := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae hg2_ae
    have hg1_p := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1 hg1_ae))
    filter_upwards [hJ_ae, hF_ae, hA_ae, hg2_p, hg1_p,
      ae_restrict_mem H.isOpen.measurableSet] with z hz1 hz2 hz3 hz4 hz5 hzH
    dsimp only [Function.comp_apply] at hz4
    rw [hz1, hz2, hz3, hz4]
    let x := g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z)
    have hxU : x ∈ (U_chart : Set _) := by
      dsimp only [U_chart, x]
      rw [coe_chartEpigraph_eq_preimage hψ_cd.continuous, Set.mem_preimage,
        g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
      simp only [ContinuousMap.coe_mk]
      have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
      change ψ_loc z.snd < z.fst + ψ_loc z.snd
      linarith
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hxOU : x ∈ (Ω ⊓ U_chart : Opens _) := ⟨hxΩ, hxU⟩
      have hz5' : Wkp.value (k + 1) g1 x = η_Ω x * Wkp.value (k + 1) G_s x := by
        simpa only [Function.comp_apply] using hz5 hxOU
      rw [indicator_of_mem hxOU, indicator_of_mem hxΩ, hz5']
    · have hxOU : x ∉ (Ω ⊓ U_chart : Opens _) := fun h => hxΩ h.1
      rw [indicator_of_notMem hxOU, indicator_of_notMem hxΩ]

private theorem neumann_chart_trace_bridge_step {k : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdisj_DN : Disjoint ΓD ΓN)
    {K : ℝ≥0} {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj_ηD : Disjoint (tsupport η_Ω) ΓD)
    (G_s : Wkp volume Ω 2 (k + 1))
    (G_eff : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (k + 1))
    (hG_eff_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value (k + 1) G_eff z =
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2) *
          (Ω : Set _).indicator (fun x => η_Ω x * Wkp.value (k + 1) G_s x)
            (g_chart.symm
              ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)))
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ⟪partialBoundaryTraceL hd hΩ ΓN (Wkp.firstOrder k G_s),
      partialBoundaryTraceL hd hΩ ΓN
        (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w)⟫_ℝ =
    ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder k G_eff),
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ := by
  have hJ1 : IsBoundedContDiff 1
      (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
        Real.sqrt (1 + ‖_root_.gradient ψ_loc z.snd‖ ^ 2)) :=
    (isBoundedContDiff_sqrt_one_add_norm_sq
      (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) hψ_grad).of_le (by omega)
  let T_G : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
    (w1pBoundedSMulL
      (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) hJ1).comp
      (chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp)
  have hfo : Wkp.firstOrder k G_eff = T_G (Wkp.firstOrder k G_s) :=
    firstOrder_neumann_bridge_eq (d := d) hJ1 hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
      G_s G_eff hG_eff_ae
  have hpair := neumann_chart_trace_pairing hd hΩ hΓN_closed hunion hdisj_DN hψ_cd hJ1.continuous
    hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp hdisj_ηD T_G
    (value_neumann_chart_forward_ofTestFunction_ae (d := d) hJ1 hchart η_Ω hη_cd hM_η hη_bd
      hη_grad hη_supp) (Wkp.firstOrder k G_s) w
  exact hpair.trans (congrArg
    (fun u => ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u,
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ) hfo.symm)

/-- Exact Neumann boundary trace bridge on a localized $C^{k+2}$ chart whose cutoff support is
disjoint from `ΓD`: converts the `ΓN`-trace pairing against `G_s ∈ W^{k+1,2}(Ω)` into a
half-space trace pairing against a lifted `G_eff ∈ W^{k+1,2}(H)` with linear norm bound. -/
theorem exists_neumann_chart_trace_bridge {k : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (_hΓD_closed : IsClosed ΓD) (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdisj_DN : Disjoint ΓD ΓN)
    {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 → ∀ y,
      ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hψ_grad : IsBoundedContDiffVec (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (k + 1)
      (fun y => _root_.gradient ψ_loc y))
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj_ηD : Disjoint (tsupport η_Ω) ΓD) :
    ∃ C : ℝ, 0 < C ∧
      ∀ G_s : Wkp volume Ω 2 (k + 1),
        ∃ G_eff : Wkp volume
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 (k + 1),
          ‖G_eff‖ ≤ C * ‖G_s‖ ∧
          ∀ w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
            ⟪partialBoundaryTraceL hd hΩ ΓN (Wkp.firstOrder k G_s),
              partialBoundaryTraceL hd hΩ ΓN
                (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w)⟫_ℝ =
            ⟪W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (Wkp.firstOrder k G_eff),
              W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w⟫_ℝ :=
  (exists_neumann_chart_lift_data hL_fl hψ_cd hψ_bd hψ_grad hchart η_Ω hη_cd hη_supp).imp
    fun _ ⟨hC, hlift⟩ => ⟨hC, fun G_s =>
      (hlift G_s).imp fun G_eff ⟨hnorm, hG_eff_ae⟩ => ⟨hnorm, fun w =>
        neumann_chart_trace_bridge_step hd hΩ hΓN_closed hunion hdisj_DN hψ_cd hψ_grad hchart
          η_Ω hη_cd hM_η hη_bd hη_grad hη_supp hdisj_ηD G_s G_eff hG_eff_ae w⟩⟩

/-- On a bounded Lipschitz domain `Ω`, the frontier trace commutes with multiplication by a
bounded $C^1$ function `η`. -/
theorem frontierTraceEuclidL_w1pBoundedSMulL_ae (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsBoundedContDiff 1 η) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      frontierTraceEuclidL hd hΩ (w1pBoundedSMulL (Ω := Ω) hη u) x =
        η x * frontierTraceEuclidL hd hΩ u x := by
  let μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨M, hM⟩ := hη.bounded
  have hη_mem : MemLp η ∞ μ :=
    memLp_top_of_bound hη.continuous.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
  let B : Lp ℝ ∞ μ := hη_mem.toLp η
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 B
  have hT (f : Lp ℝ 2 μ) : T f =ᵐ[μ] fun x => η x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) B f,
      hη_mem.coeFn_toLp] with x hx hbx
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, B, hbx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  let mulΩ := w1pBoundedSMulL (Ω := Ω) hη
  have heq : frontierTraceEuclidL hd hΩ (mulΩ u) = T (frontierTraceEuclidL hd hΩ u) := by
    refine (denseRange_restrictL_ofTestFunction_boundedLipschitz hd hΩ).induction_on u
      (isClosed_eq
        ((frontierTraceEuclidL hd hΩ).continuous.comp mulΩ.continuous)
        (T.continuous.comp (frontierTraceEuclidL hd hΩ).continuous)) fun φ => ?_
    let u_φ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hu_ae : W1p.value u_φ =ᵐ[volume.restrict (Ω : Set _)] (φ : _ → ℝ) :=
      value_restrictL_ofTestFunction_ae Ω φ
    have hmul_ae : (W1p.value (mulΩ u_φ) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun x => η x * φ x := by
      filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) hη u_φ, hu_ae] with x h1 h2
      exact h1.trans (by rw [h2])
    have htr1 := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (hη.continuous.mul φ.continuous).continuousOn hmul_ae
    have htr2 := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn hu_ae
    refine Lp.ext ?_
    filter_upwards [htr1, htr2, hT (frontierTraceEuclidL hd hΩ u_φ)] with x h1 h2 h3
    rw [h1, h3, h2]
    rfl
  rw [show w1pBoundedSMulL (Ω := Ω) hη u = mulΩ u from rfl, heq]
  exact hT (frontierTraceEuclidL hd hΩ u)

private theorem chartForwardLocalizeL_mem_w1p0Submodule_of_mem
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η x‖ ≤ M_η)
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {u : W1p volume Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    chartForwardLocalizeL hchart η hη_cd hM_η hη_bd hη_grad hη_supp u ∈
      w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 := by
  let U_chart := chartEpigraph g_chart hchart.lipschitzWith.continuous
  have hU_mem : W1p.localizeL (inf_le_right : Ω ⊓ U_chart ≤ U_chart) η hη_cd hM_η
      (fun x _ => hη_bd x) (fun x _ => hη_grad x)
      (fun _ hx => ⟨chartEpigraph_inter_tsupport_subset hchart hη_supp hx, hx.1⟩)
      (W1p.restrictL inf_le_left u) ∈ w1p0Submodule volume U_chart 2 :=
    W1p.localizeL_restrictL_mem_w1p0Submodule hη_cd hM_η
      (fun x _ => hη_bd x) (fun x _ => hη_grad x)
      (chartEpigraph_inter_tsupport_subset hchart hη_supp)
      (inter_tsupport_subset_chartEpigraph hchart hη_supp) hu
  have hepi_mem := W1p.compAffineIsometryEquivL_mem_w1p0Submodule g_chart.symm
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) hU_mem
  exact (W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith _).2 hepi_mem

private theorem w1pBoundedSMulL_mem_w1p0Submodule_of_trace_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsBoundedContDiff 1 η)
    (hdisj_ηN : Disjoint (tsupport η) ΓN)
    {u : W1p volume Ω 2} (huD : partialBoundaryTraceL hd hΩ ΓD u = 0) :
    w1pBoundedSMulL (Ω := Ω) hη u ∈ w1p0Submodule volume Ω 2 := by
  refine (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).2 ?_
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  let μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hμ_union : μ.restrict (ΓD ∪ ΓN) = μ := by
    dsimp only [μ]
    rw [hunion, euclideanSurfaceMeasure_def, Measure.restrict_restrict_of_subset Subset.rfl]
  change ∀ᵐ x ∂μ, frontierTraceEuclidL hd hΩ (w1pBoundedSMulL (Ω := Ω) hη u) x = 0
  rw [← hμ_union, ae_restrict_union_iff]
  constructor
  · have huD_ae : (frontierTraceEuclidL hd hΩ u : _ → ℝ) =ᵐ[μ.restrict ΓD] 0 := by
      filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓD u,
        Lp.eq_zero_iff_ae_eq_zero.1 huD] with x h1 h2
      rw [← h1, h2]
    filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_w1pBoundedSMulL_ae hd hΩ hη u),
      huD_ae] with x h1 h2
    exact h1.trans (by rw [h2, Pi.zero_apply, mul_zero])
  · filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_w1pBoundedSMulL_ae hd hΩ hη u),
      ae_restrict_mem hΓN_closed.measurableSet] with x h1 hxN
    have hη0 : η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => Set.disjoint_left.1 hdisj_ηN hm hxN
    exact h1.trans (by rw [hη0, zero_mul])

private theorem chartForwardLocalizeL_eq_of_mul_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η M₂ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_ts : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hη₂_one : ∀ x ∈ tsupport η_Ω, η₂ x = 1)
    {u u_mul : W1p volume Ω 2}
    (hu_mul_ae : (W1p.value u_mul : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x => η_Ω x * W1p.value u x) :
    chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u =
      chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad hη₂_ts u_mul := by
  refine W1p.ext_value (Lp.ext ?_)
  let U_chart := chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_eq_preimage g_chart hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hmul_pull := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hu_mul_ae))
  filter_upwards [
    value_chartForwardLocalizeL_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u,
    value_chartForwardLocalizeL_ae hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
      hη₂_ts u_mul,
    hmul_pull] with z h1 h2 h3
  rw [h1, h2]
  let x := g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)
  by_cases hxΩ : x ∈ (Ω : Set _)
  · have h3' : W1p.value u_mul x = η_Ω x * W1p.value u x := by
      simpa only [Function.comp_apply] using h3 hxΩ
    rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, h3']
    by_cases hxt : x ∈ tsupport η_Ω
    · rw [hη₂_one x hxt, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxt, zero_mul, mul_zero]
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]

/-- If `u ∈ W^{1,2}(Ω)` has zero partial boundary trace on `ΓD` and `η_Ω` is supported in the
chart cylinder and disjoint from `ΓN` (`ΓD ∪ ΓN = frontier Ω`), then its localized flattened
image `chartForwardLocalizeL ... u` vanishes on `∂H` (belongs to `w1p0Submodule volume H 2`). -/
theorem chartForwardLocalizeL_mem_w1p0Submodule (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (_hΓD_closed : IsClosed ΓD) (hΓN_closed : IsClosed ΓN)
    (hunion : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (hdisj_ηN : Disjoint (tsupport η_Ω) ΓN)
    {u : W1p volume Ω 2} (huD : partialBoundaryTraceL hd hΩ ΓD u = 0) :
    chartForwardLocalizeL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp u ∈
      w1p0Submodule volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 := by
  have hη_cpt : HasCompactSupport η_Ω :=
    hasCompactSupport_of_subset_preimage_normalCylinder hη_supp
  have hcut := hη_cpt.isCompact.exists_contDiff_cutoff_with_bounds
    ((isOpen_normalCylinder a_c δ).preimage g_chart.continuous) hη_supp
  rcases hcut with
    ⟨η₂, M₂, hη₂_cd, -, hη₂_one, -, hη₂_ts, hM₂_nn, hη₂_bd, hη₂_grad⟩
  have hη_bcd : IsBoundedContDiff 1 η_Ω :=
    IsBoundedContDiff.of_hasCompactSupport (hη_cd.of_le (by simp)) hη_cpt
  have hu_mul_0 : w1pBoundedSMulL (Ω := Ω) hη_bcd u ∈ w1p0Submodule volume Ω 2 :=
    w1pBoundedSMulL_mem_w1p0Submodule_of_trace_zero hd hΩ hΓN_closed hunion hη_bcd hdisj_ηN huD
  have hη₂_eq : ∀ x ∈ tsupport η_Ω, η₂ x = 1 :=
    fun x hx => interior_subset (hη₂_one hx)
  have heq := chartForwardLocalizeL_eq_of_mul_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp
    η₂ hη₂_cd hM₂_nn hη₂_bd hη₂_grad hη₂_ts hη₂_eq
    (value_w1pBoundedSMulL_ae (Ω := Ω) hη_bcd u)
  exact heq.symm ▸ chartForwardLocalizeL_mem_w1p0Submodule_of_mem hchart η₂ hη₂_cd hM₂_nn
    hη₂_bd hη₂_grad hη₂_ts hu_mul_0

end NeumannTraceBridge

end TauCeti.PDE

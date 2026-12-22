module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Topology.Sets.Opens

/-!
# Exact Gauss–Green Identities, Reduced-Boundary Frontier Identification, and 1D Specialization

This module complements `PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence` with exact
Gauss–Green and Green integration-by-parts identities on bounded Lipschitz domains and
one-dimensional open intervals:

1. **Open-subset locality of the reduced boundary and outer normal**: on open sets `U ≤ Ω` where `s`
   has locally finite perimeter in `Ω`, `TauCeti.reducedBoundary μ U s` coincides with
   `TauCeti.reducedBoundary μ Ω s ∩ U`, and `TauCeti.outerNormal μ U s` agrees with
   `TauCeti.outerNormal μ Ω s` on `TauCeti.reducedBoundary μ U s`.
2. **Reduced-boundary frontier identification**: for every bounded Lipschitz domain `Ω` (both
   `Set.IsLipschitzDomainWith` on `WithLp 2 (ℝ × E)` and `MeasureTheory.IsBoundedLipschitzDomain`
   on `EuclideanSpace ℝ (Fin d)`), the reduced boundary coincides with the topological frontier
   `μHE[dim - 1]`-almost everywhere (and literally everywhere when `dim = 1`).
3. **Exact Gauss–Green and scalar–vector Green integration by parts**: extending `C¹` fields defined
   on an open neighborhood `U` of `closure Ω` via smooth compactly supported cutoffs yields exact
   divergence and scalar–vector Green identities against `frontier Ω` and
   `TauCeti.PDE.euclideanSurfaceMeasure Ω`.
4. **One-dimensional open interval specialization**: defines `MeasureTheory.euclideanInterval a b`
   in `EuclideanSpace ℝ (Fin 1)`, identifies it with an open Euclidean ball for `a < b`, computes
   its exact frontier, reduced boundary, and endpoint outer normals `± EuclideanSpace.single 0 1`,
   evaluates `μHE[0]` frontier integrals, and recovers endpoint boundary differences.

## Main declarations

* `MeasureTheory.reducedBoundary_mono_opens`,
  `MeasureTheory.outerNormal_mono_opens`,
  `MeasureTheory.reducedBoundary_eq_frontier_of_finrank_eq_zero`.
* `Set.IsLipschitzDomainWith.reducedBoundary_ae_eq_frontier`,
  `Set.IsLipschitzDomainWith.integral_trace_fderiv_eq_frontier_on`,
  `Set.IsLipschitzDomainWith.integral_trace_fderiv_eq_frontier`.
* `MeasureTheory.IsBoundedLipschitzDomain.reducedBoundary_ae_eq_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_frontier_on`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_euclideanSurfaceMeasure_on`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_eq_euclideanSurfaceMeasure`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_inner_gradient_add_mul_trace_eq_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_inner_gradient_add_mul_trace_eq_surface`.
* `MeasureTheory.euclideanInterval`, `MeasureTheory.euclideanInterval_def`,
  `MeasureTheory.mem_euclideanInterval`, `MeasureTheory.isOpen_euclideanInterval`,
  `MeasureTheory.euclideanInterval_eq_ball`,
  `MeasureTheory.isBoundedLipschitzDomain_euclideanInterval`,
  `MeasureTheory.frontier_euclideanInterval`, `MeasureTheory.reducedBoundary_euclideanInterval`,
  `MeasureTheory.outerNormal_euclideanInterval_left`,
  `MeasureTheory.outerNormal_euclideanInterval_right`,
  `MeasureTheory.setIntegral_frontier_euclideanInterval`,
  `MeasureTheory.integral_trace_fderiv_euclideanInterval`,
  `MeasureTheory.integral_inner_gradient_add_mul_trace_euclideanInterval`.

## References

* Angèle Bouley, Claudio Landim, *Thermodynamics of Nonequilibrium Driven Diffusive Systems in
  Mild Contact with Boundary Reservoirs*, arXiv:2112.01091 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TestFunction TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology

namespace MeasureTheory

open TauCeti

/-! ### 1. Open-Subset Locality of the Reduced Boundary and Outer Normal -/

section OpensLocality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {U Ω : Opens E} {s : Set E}

private lemma polarDensity_mono_opens_ae {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn μ V u ≠ ⊤)
    (hU : U ≤ Ω) :
    polarDensity μ U u =ᵐ[variationMeasure μ U u]
      fun y ↦ polarDensity μ Ω u (Opens.inclusion hU y) := by
  have := U.isOpen.locallyCompactSpace
  have := Ω.isOpen.locallyCompactSpace
  let ι : U → Ω := Opens.inclusion hU
  have hemb := Opens.isOpenEmbedding_of_le hU
  have hmap : (variationMeasure μ U u).map ι =
      (variationMeasure μ Ω u).restrict ((↑) ⁻¹' (U : Set E)) :=
    map_inclusion_variationMeasure hu hfin hU
  let σ : U → E := fun y ↦ polarDensity μ Ω u (ι y)
  have hσm : Measurable σ := measurable_polarDensity.comp hemb.continuous.measurable
  have hae1 : ∀ᵐ y : U ∂variationMeasure μ U u, ‖σ y‖ = 1 := by
    let T : Set Ω := {z : Ω | ‖polarDensity μ Ω u z‖ ≠ 1}
    have hTm : MeasurableSet T :=
      (measurableSet_eq_fun measurable_polarDensity.norm measurable_const).compl
    have hT0 : variationMeasure μ Ω u T = 0 := ae_iff.mp (ae_norm_polarDensity_eq_one hu hfin)
    have hS0 : variationMeasure μ U u (ι ⁻¹' T) = 0 := by
      have hmap_apply := congrArg (fun ν : Measure Ω ↦ ν T) hmap
      rw [Measure.map_apply hemb.continuous.measurable hTm,
        Measure.restrict_apply hTm] at hmap_apply
      exact le_antisymm (hmap_apply.le.trans ((measure_mono inter_subset_left).trans_eq hT0))
        bot_le
    exact ae_iff.mpr hS0
  have hσ_loc : LocallyIntegrable σ (variationMeasure μ U u) :=
    locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      hσm.aestronglyMeasurable (M := 1) ((ae_restrict_of_ae hae1).mono fun _ h ↦ h.le)
  refine (ae_eq_polarDensity (hu.mono_set hU) (fun K hK hKU ↦ hfin K hK (hKU.trans hU))
    hσ_loc fun φ ↦ ?_).symm
  let ψ : 𝓓(Ω, E) := monoCLM ℝ φ
  have hdiv : ∀ x : E, divergenceCLM φ x = divergenceCLM ψ x := fun x ↦ by
    simpa only [ψ] using (congrFun (divergenceCLM_monoCLM hU φ) x).symm
  simp_rw [hdiv]
  rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin ψ]
  congr 1
  have hι_emb : MeasurableEmbedding ι := hemb.measurableEmbedding
  let SΩ : Set Ω := ((↑) : Ω → E) ⁻¹' (U : Set E)
  have hSΩ_off : ∀ z ∉ SΩ, ⟪ψ z, polarDensity μ Ω u z⟫_ℝ = 0 := fun z hz ↦ by
    have hz_nt : (z : E) ∉ tsupport φ := fun hmem ↦ hz (φ.tsupport_subset hmem)
    have hψz : ψ z = 0 := by
      change ((monoCLM ℝ φ : 𝓓(Ω, E)) : E → E) z = 0
      simp only [monoCLM_apply, le_rfl, hU, and_self, ↓reduceIte]
      exact image_eq_zero_of_notMem_tsupport hz_nt
    rw [hψz, inner_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSΩ_off,
    ← hmap, hι_emb.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ⟪((monoCLM ℝ φ : 𝓓(Ω, E)) : E → E) (ι y), σ y⟫_ℝ = ⟪φ y, σ y⟫_ℝ
  simp only [monoCLM_apply, le_rfl, hU, and_self, ↓reduceIte]
  rfl

private lemma setAverage_polarDensity_mono_opens_eventually {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn μ V u ≠ ⊤)
    (hU : U ≤ Ω) {x : E} (hxU : x ∈ U) :
    ∀ᶠ r in 𝓝[>] 0,
      (⨍ y in ((↑) : U → E) ⁻¹' closedBall x r, polarDensity μ U u y ∂variationMeasure μ U u) =
        ⨍ z in ((↑) : Ω → E) ⁻¹' closedBall x r, polarDensity μ Ω u z ∂variationMeasure μ Ω u := by
  have := U.isOpen.locallyCompactSpace
  have := Ω.isOpen.locallyCompactSpace
  let ι : U → Ω := Opens.inclusion hU
  have hemb := Opens.isOpenEmbedding_of_le hU
  have hι_emb : MeasurableEmbedding ι := hemb.measurableEmbedding
  have hmap : (variationMeasure μ U u).map ι =
      (variationMeasure μ Ω u).restrict ((↑) ⁻¹' (U : Set E)) :=
    map_inclusion_variationMeasure hu hfin hU
  have hσ := polarDensity_mono_opens_ae hu hfin hU
  obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hxU)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hcb_sub : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hr₀U
  let BU : Set U := ((↑) : U → E) ⁻¹' closedBall x r
  let BΩ : Set Ω := ((↑) : Ω → E) ⁻¹' closedBall x r
  let SΩ : Set Ω := ((↑) : Ω → E) ⁻¹' (U : Set E)
  have hBΩ_m : MeasurableSet BΩ :=
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
  have hBΩ_sub : BΩ ⊆ SΩ := fun z hz ↦ hcb_sub hz
  have hι_pre : ι ⁻¹' BΩ = BU := rfl
  have hmeas_eq : variationMeasure μ U u BU = variationMeasure μ Ω u BΩ := by
    have hm := congrArg (fun ν : Measure Ω ↦ ν BΩ) hmap
    rw [Measure.map_apply hemb.continuous.measurable hBΩ_m, hι_pre,
      Measure.restrict_apply hBΩ_m, inter_eq_left.mpr hBΩ_sub] at hm
    exact hm
  rw [average_congr (ae_restrict_of_ae hσ), setAverage_eq, setAverage_eq,
    measureReal_def, hmeas_eq, ← measureReal_def]
  congr 1
  change (∫ y in BU, polarDensity μ Ω u (ι y) ∂variationMeasure μ U u) =
    ∫ z in BΩ, polarDensity μ Ω u z ∂variationMeasure μ Ω u
  rw [← hι_pre, ← hι_emb.setIntegral_map, hmap,
    Measure.restrict_restrict hBΩ_m, inter_eq_left.mpr hBΩ_sub]

/-- **Open-subset locality of the reduced boundary.** If `s` has locally finite perimeter on `Ω`
and `U ≤ Ω`, then `TauCeti.reducedBoundary μ U s = TauCeti.reducedBoundary μ Ω s ∩ U`. -/
theorem reducedBoundary_mono_opens
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) :
    reducedBoundary μ U s = reducedBoundary μ Ω s ∩ U := by
  ext x
  simp only [mem_reducedBoundary, mem_inter_iff]
  constructor
  · rintro ⟨hxU, ν, hν1, hν⟩
    refine ⟨⟨hU hxU, ν, hν1, hν.congr' ?_⟩, hxU⟩
    exact setAverage_polarDensity_mono_opens_eventually hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hU hxU
  · rintro ⟨⟨_, ν, hν1, hν⟩, hxU⟩
    refine ⟨hxU, ν, hν1, hν.congr' ?_⟩
    exact (setAverage_polarDensity_mono_opens_eventually hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hU hxU).mono fun _ h ↦ h.symm

/-- **Open-subset locality of the outer unit normal.** If `s` has locally finite perimeter on `Ω`
and `U ≤ Ω`, then `TauCeti.outerNormal μ U s` agrees with `TauCeti.outerNormal μ Ω s` on
`TauCeti.reducedBoundary μ U s`. -/
theorem outerNormal_mono_opens
    (hs : HasLocallyFinitePerimeterOn μ Ω s) (hU : U ≤ Ω) {x : E}
    (hx : x ∈ reducedBoundary μ U s) :
    outerNormal μ U s x = outerNormal μ Ω s x := by
  have hxΩ : x ∈ reducedBoundary μ Ω s := by
    rw [reducedBoundary_mono_opens hs hU] at hx
    exact hx.1
  have ht := (tendsto_setAverage_polarDensity hxΩ).congr'
    ((setAverage_polarDensity_mono_opens_eventually hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hU (reducedBoundary_subset hx)).mono
      fun _ h ↦ h.symm)
  exact (outerNormal_eq_of_tendsto ht).trans (neg_neg _)

end OpensLocality

/-! ### 2. Frontier Identification and Exact Gauss–Green on Product Lipschitz Domains -/

section ProductFrontierAndGaussGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_fst_le_norm_prod (w : WithLp 2 (ℝ × E)) : |w.fst| ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, sq_abs]
  change w.fst ^ 2 ≤ ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_snd_le_norm_prod (w : WithLp 2 (ℝ × E)) : ‖w.snd‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change ‖w.snd‖ ^ 2 ≤ ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **One-dimensional product frontier equality.** When `finrank ℝ E = 0`, every bounded
`L`-Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)` satisfies literal equality
`TauCeti.reducedBoundary volume ⊤ Ω = frontier Ω`. -/
theorem reducedBoundary_eq_frontier_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω = frontier Ω := by
  let W := WithLp 2 (ℝ × E)
  have hsub : Subsingleton E := finrank_zero_iff.mp h0
  refine Subset.antisymm reducedBoundary_subset_frontier fun x hxfr ↦ ?_
  obtain ⟨_, hΩchart⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
  obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 (hΩchart x hxfr)
  have ha : 0 < a := hchart.toIsLipschitzChart.height_pos
  have hb' : 0 < b := hchart.toIsLipschitzChart.radius_pos
  let r : ℝ := a / 2
  have hr : 0 < r := half_pos ha
  let c : W := e.symm (WithLp.toLp 2 (r, (0 : E)))
  have hxsph : x ∈ sphere c r := by
    rw [mem_sphere, ← e.isometry.dist_eq, hex]
    dsimp only [c]
    rw [e.apply_symm_apply, dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) hr.le,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [r, abs_of_pos ha]
  have hxc_rb : x ∈ reducedBoundary volume (⊤ : Opens W) (ball c r) := by
    rw [reducedBoundary_ball hr]
    exact hxsph
  let U : Opens W := ⟨ball x r, isOpen_ball⟩
  have hagree : Ω =ᵐ[volume.restrict U] ball c r := by
    refine ae_restrict_of_forall_mem U.isOpen.measurableSet fun z hz ↦ ?_
    have hze_norm : ‖e z‖ < r := by
      have h1 : dist (e z) 0 < r := by
        simpa only [← hex, e.isometry.dist_eq] using mem_ball.mp hz
      rwa [dist_zero_right] at h1
    have hfst_lt : |((e z).fst)| < r := (abs_fst_le_norm_prod (e z)).trans_lt hze_norm
    have hfst_a : |(e z).fst| < a := hfst_lt.trans (half_lt_self ha)
    have hsnd0 : (e z).snd = 0 := Subsingleton.elim _ _
    have hz_cyl : e z ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      refine ⟨(abs_lt.mp hfst_a).1, (abs_lt.mp hfst_a).2, ?_⟩
      simp [hsnd0, hb']
    have hφ0 : φ (e z).snd = 0 := by rw [hsnd0, hchart.apply_zero]
    have hmem_ball : z ∈ ball c r ↔ 0 < (e z).fst := by
      rw [mem_ball, ← e.isometry.dist_eq]
      have hdist : dist (e z) (e c) = |(e z).fst - r| := by
        dsimp only [c]
        rw [e.apply_symm_apply, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖(e z).fst - r‖ ^ 2 + ‖(e z).snd - 0‖ ^ 2 = |(e z).fst - r| ^ 2
        rw [hsnd0, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs]
      rw [hdist, abs_sub_lt_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith [(abs_lt.mp hfst_lt).2], by linarith⟩⟩
    exact (hchart.mem_iff hz_cyl).trans (by rw [hφ0]; exact hmem_ball.symm)
  have hper_ball : HasLocallyFinitePerimeterOn volume (⊤ : Opens W) (ball c r) :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
      rw [perimeter_ball hr]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        measure_ball_lt_top.ne
  have hper_Ω : HasLocallyFinitePerimeterOn volume (⊤ : Opens W) Ω :=
    hΩ.hasLocallyFinitePerimeterOn hb
  have hxU : x ∈ (U : Set W) := mem_ball_self hr
  have hx_U_ball : x ∈ reducedBoundary volume U (ball c r) := by
    rw [reducedBoundary_mono_opens hper_ball le_top]
    exact ⟨hxc_rb, hxU⟩
  have hx_U_Ω : x ∈ reducedBoundary volume U Ω := by
    rwa [reducedBoundary_congr_ae hagree]
  rw [reducedBoundary_mono_opens hper_Ω le_top] at hx_U_Ω
  exact hx_U_Ω.1

private lemma frontier_subset_essentialBoundary_of_pos (h1 : 1 ≤ finrank ℝ E)
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L) :
    frontier Ω ⊆ essentialBoundary volume Ω := by
  let W := WithLp 2 (ℝ × E)
  obtain ⟨hΩopen, hΩchart⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
  have hdim2 : 2 ≤ finrank ℝ W := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
      finrank_prod, finrank_self]
    omega
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ W)
  intro x hxfr
  obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 (hΩchart x hxfr)
  have ha : 0 < a := hchart.toIsLipschitzChart.height_pos
  have hb' : 0 < b := hchart.toIsLipschitzChart.radius_pos
  let K : ℝ := (L : ℝ) + 4
  have hK : 0 < K := by positivity
  let κ : ℝ≥0∞ := ENNReal.ofReal (K⁻¹ ^ finrank ℝ W) * volume (ball (0 : W) 1)
  have hκ_pos : 0 < κ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hK) _)).ne'
      (measure_ball_pos volume (0 : W) one_pos).ne'
  have hκ_ne_top : κ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hκ_inv_ne_top : κ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hκ_pos.ne'
  have hvol_scale (r : ℝ) (hr : 0 < r) :
      ENNReal.ofReal (r ^ finrank ℝ W) =
        κ⁻¹ * volume (ball (0 : W) (r / K)) := by
    have hδ : 0 ≤ r / K := (div_pos hr hK).le
    rw [Measure.addHaar_ball volume (0 : W) hδ, div_eq_mul_inv, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_assoc]
    change ENNReal.ofReal (r ^ finrank ℝ W) = κ⁻¹ * (ENNReal.ofReal (r ^ finrank ℝ W) * κ)
    rw [mul_left_comm, ENNReal.inv_mul_cancel hκ_pos.ne' hκ_ne_top, mul_one]
  have hlower (S : Set W)
      (hS : ∀ r ∈ Ioo 0 (min a b), ∃ p : W, ball p (r / K) ⊆ S ∩ ball x r) :
      ¬ HasDensityAt volume S x 0 := by
    refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hκ_inv_ne_top ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb')] with r hr
    obtain ⟨p, hp⟩ := hS r hr
    rw [hvol_scale r hr.1]
    have hball_eq : volume (ball p (r / K)) = volume (ball (0 : W) (r / K)) := by
      rw [Measure.addHaar_ball volume p (div_pos hr.1 hK).le,
        Measure.addHaar_ball volume (0 : W) (div_pos hr.1 hK).le]
    calc κ⁻¹ * volume (ball (0 : W) (r / K))
        = κ⁻¹ * volume (ball p (r / K)) := by rw [hball_eq]
      _ ≤ κ⁻¹ * volume (S ∩ ball x r) := by gcongr
  have hpos_witness : ¬ HasDensityAt volume Ω x 0 := hlower Ω fun r hr ↦ by
    let δ : ℝ := r / K
    have hδ : 0 < δ := div_pos hr.1 hK
    have hr_lt_a : r < a := hr.2.trans_le (min_le_left _ _)
    have hr_lt_b : r < b := hr.2.trans_le (min_le_right _ _)
    let s : ℝ := ((L : ℝ) + 2) * δ
    let q : W := WithLp.toLp 2 (s, (0 : E))
    refine ⟨e.symm q, fun z hz ↦ ?_⟩
    have hez_q : dist (e z) q < δ := by
      simpa only [e.apply_symm_apply] using (e.isometry.dist_eq z (e.symm q)).trans_lt hz
    rw [dist_eq_norm] at hez_q
    have hfst_diff : |(e z).fst - s| < δ := by
      change |(e z - q).fst| < δ
      exact (abs_fst_le_norm_prod (e z - q)).trans_lt hez_q
    have hsnd_norm : ‖(e z).snd‖ < δ := by
      rw [← sub_zero (e z).snd]
      change ‖(e z - q).snd‖ < δ
      exact (norm_snd_le_norm_prod (e z - q)).trans_lt hez_q
    have hδK : ((L : ℝ) + 4) * δ = r := by
      dsimp only [δ, K]; field_simp [hK.ne']
    have hLδ_nn : 0 ≤ (L : ℝ) * δ := mul_nonneg L.coe_nonneg hδ.le
    have hcyl : e z ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      have hfst_bnd := abs_lt.mp hfst_diff
      dsimp only [s] at hfst_bnd
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hfst_bnd.1, hfst_bnd.2]
    have hφ_le : φ (e z).snd ≤ (L : ℝ) * δ := by
      have h1 : dist (φ (e z).snd) (φ 0) ≤ L * dist (e z).snd 0 :=
        hchart.lipschitzWith.dist_le_mul _ _
      rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at h1
      exact (le_abs_self _).trans
        (h1.trans (mul_le_mul_of_nonneg_left hsnd_norm.le L.coe_nonneg))
    refine ⟨(hchart.mem_iff hcyl).mpr ?_, ?_⟩
    · have hfst1 := (abs_lt.mp hfst_diff).1
      dsimp only [s] at hfst1
      linarith
    · rw [mem_ball, ← e.isometry.dist_eq, hex, dist_zero_right]
      have hs0 : 0 ≤ s := by positivity
      have hq0 : ‖q‖ = s := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hs0, WithLp.prod_norm_sq_eq_of_L2]
        change ‖s‖ ^ 2 + ‖(0 : E)‖ ^ 2 = s ^ 2
        rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      calc ‖e z‖ = ‖(e z - q) + q‖ := by rw [sub_add_cancel]
        _ ≤ ‖e z - q‖ + ‖q‖ := norm_add_le _ _
        _ < δ + s := by linarith [hq0]
        _ < r := by rw [← hδK]; dsimp only [s]; linarith
  have hneg_witness : ¬ HasDensityAt volume Ωᶜ x 0 := hlower Ωᶜ fun r hr ↦ by
    let δ : ℝ := r / K
    have hδ : 0 < δ := div_pos hr.1 hK
    have hr_lt_a : r < a := hr.2.trans_le (min_le_left _ _)
    have hr_lt_b : r < b := hr.2.trans_le (min_le_right _ _)
    let s : ℝ := ((L : ℝ) + 2) * δ
    let q : W := WithLp.toLp 2 (-s, (0 : E))
    refine ⟨e.symm q, fun z hz ↦ ?_⟩
    have hez_q : dist (e z) q < δ := by
      simpa only [e.apply_symm_apply] using (e.isometry.dist_eq z (e.symm q)).trans_lt hz
    rw [dist_eq_norm] at hez_q
    have hfst_diff : |(e z).fst + s| < δ := by
      rw [← sub_neg_eq_add]
      change |(e z - q).fst| < δ
      exact (abs_fst_le_norm_prod (e z - q)).trans_lt hez_q
    have hsnd_norm : ‖(e z).snd‖ < δ := by
      rw [← sub_zero (e z).snd]
      change ‖(e z - q).snd‖ < δ
      exact (norm_snd_le_norm_prod (e z - q)).trans_lt hez_q
    have hδK : ((L : ℝ) + 4) * δ = r := by
      dsimp only [δ, K]; field_simp [hK.ne']
    have hLδ_nn : 0 ≤ (L : ℝ) * δ := mul_nonneg L.coe_nonneg hδ.le
    have hcyl : e z ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      have hfst_bnd := abs_lt.mp hfst_diff
      dsimp only [s] at hfst_bnd
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hfst_bnd.1, hfst_bnd.2]
    have hφ_ge : -(L : ℝ) * δ ≤ φ (e z).snd := by
      have h1 : dist (φ (e z).snd) (φ 0) ≤ L * dist (e z).snd 0 :=
        hchart.lipschitzWith.dist_le_mul _ _
      rw [hchart.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at h1
      have hle : |φ (e z).snd| ≤ (L : ℝ) * δ :=
        h1.trans (mul_le_mul_of_nonneg_left hsnd_norm.le L.coe_nonneg)
      linarith [(abs_le.mp hle).1]
    refine ⟨?_, ?_⟩
    · rw [mem_compl_iff, hchart.mem_iff hcyl, not_lt]
      have hfst2 := (abs_lt.mp hfst_diff).2
      dsimp only [s] at hfst2
      linarith
    · rw [mem_ball, ← e.isometry.dist_eq, hex, dist_zero_right]
      have hs0 : 0 ≤ s := by positivity
      have hq0 : ‖q‖ = s := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hs0, WithLp.prod_norm_sq_eq_of_L2]
        change ‖-s‖ ^ 2 + ‖(0 : E)‖ ^ 2 = s ^ 2
        rw [norm_neg, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      calc ‖e z‖ = ‖(e z - q) + q‖ := by rw [sub_add_cancel]
        _ ≤ ‖e z - q‖ + ‖q‖ := norm_add_le _ _
        _ < δ + s := by linarith [hq0]
        _ < r := by rw [← hδK]; dsimp only [s]; linarith
  rw [mem_essentialBoundary]
  refine ⟨fun hx_int ↦ hneg_witness ?_, fun hx_ext ↦ hpos_witness (mem_essentialExterior.mp hx_ext)⟩
  rw [← mem_essentialExterior, essentialExterior_compl hΩopen.measurableSet.nullMeasurableSet]
  exact hx_int

private lemma exists_contDiff_extension_closure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω U : Set F} (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {φ : F → G} (hφ : ContDiffOn ℝ 1 φ U) :
    ∃ φ' : F → G, ContDiff ℝ 1 φ' ∧ HasCompactSupport φ' ∧
      ∀ x ∈ closure Ω, φ' =ᶠ[𝓝 x] φ := by
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, hχU⟩ := hKc.exists_contDiff_cutoff hU hΩU
  refine ⟨fun x ↦ χ x • φ x,
    hφ.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU,
    hχc.smul_right, fun x hx ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
  simp [show χ y = 1 from interior_subset hy]

private lemma integral_trace_fderiv_eq_reducedBoundary_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Ω : Set F} (hΩopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens F) Ω)
    {U : Set F} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {φ : F → F} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ y in reducedBoundary volume (⊤ : Opens F) Ω,
        ⟪φ y, outerNormal volume (⊤ : Opens F) Ω y⟫_ℝ ∂μHE[finrank ℝ F - 1] := by
  obtain ⟨φ', hφ', hφ'_cpt, h_eq_on⟩ := exists_contDiff_extension_closure hb hU hΩU hφ
  have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hφ' hφ'_cpt (subset_univ _)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ' x : F →ₗ[ℝ] F) :=
    setIntegral_congr_fun hΩopen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in reducedBoundary volume (⊤ : Opens F) Ω,
        ⟪φ' y, outerNormal volume (⊤ : Opens F) Ω y⟫_ℝ ∂μHE[finrank ℝ F - 1] =
      ∫ y in reducedBoundary volume (⊤ : Opens F) Ω,
        ⟪φ y, outerNormal volume (⊤ : Opens F) Ω y⟫_ℝ ∂μHE[finrank ℝ F - 1] :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure (reducedBoundary_subset_frontier hy))).eq_of_nhds]
  rw [hLHS, hGG, hRHS]

end ProductFrontierAndGaussGreen

end MeasureTheory

namespace Set

section ProductFrontierAndGaussGreenPublic

open MeasureTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Reduced boundary coincides `μHE`-almost everywhere with the topological frontier on bounded
Lipschitz domains in `WithLp 2 (ℝ × E)`.** -/
theorem IsLipschitzDomainWith.reducedBoundary_ae_eq_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω) :
    reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω =ᵐ[
      μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]] frontier Ω := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | hne
  · rw [MeasureTheory.reducedBoundary_eq_frontier_of_finrank_eq_zero h0 hΩ hb]
  · have h1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hne
    have hdim2 : 2 ≤ finrank ℝ (WithLp 2 (ℝ × E)) := by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
        finrank_prod, finrank_self]
      omega
    have hrb_sub : reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω ⊆ frontier Ω :=
      reducedBoundary_subset_frontier
    have hfr_sub : frontier Ω ⊆ essentialBoundary volume Ω ∩ ↑(⊤ : Opens (WithLp 2 (ℝ × E))) :=
      subset_inter (MeasureTheory.frontier_subset_essentialBoundary_of_pos h1 hΩ) (subset_univ _)
    have hnull : μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]
        (frontier Ω \ reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hfr_sub)
        ((hΩ.hasLocallyFinitePerimeterOn
          hb).euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary hdim2)
    rw [eventuallyEqSet_iff]
    have hae : ∀ᵐ x ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1],
        x ∉ frontier Ω \ reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)
    filter_upwards [hae] with x hx
    exact ⟨fun hxrb ↦ hrb_sub hxrb, fun hxfr ↦ by_contra fun hxrb ↦ hx ⟨hxfr, hxrb⟩⟩

/-- **Exact Gauss–Green divergence identity on bounded Lipschitz domains in `WithLp 2 (ℝ × E)` for
vector fields `C¹` on an open neighborhood of `closure Ω`.** -/
theorem IsLipschitzDomainWith.integral_trace_fderiv_eq_frontier_on
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {U : Set (WithLp 2 (ℝ × E))} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ y in frontier Ω,
        ⟪φ y, outerNormal volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω y⟫_ℝ
          ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] := by
  obtain ⟨hΩopen, -⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
  rw [MeasureTheory.integral_trace_fderiv_eq_reducedBoundary_of_contDiffOn hΩopen hb
    (hΩ.hasLocallyFinitePerimeterOn hb) hU hΩU hφ]
  exact setIntegral_congr_set (hΩ.reducedBoundary_ae_eq_frontier hb)

/-- **Exact Gauss–Green divergence identity on bounded Lipschitz domains in `WithLp 2 (ℝ × E)` for
globally `C¹` vector fields.** -/
theorem IsLipschitzDomainWith.integral_trace_fderiv_eq_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ y in frontier Ω,
        ⟪φ y, outerNormal volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω y⟫_ℝ
          ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] :=
  hΩ.integral_trace_fderiv_eq_frontier_on hb isOpen_univ (subset_univ _) hφ.contDiffOn

end ProductFrontierAndGaussGreenPublic

end Set

namespace MeasureTheory

/-! ### 3. Exact Euclidean Gauss–Green and Scalar–Vector Green Integration by Parts -/

section EuclideanGaussGreenEq

open TauCeti TauCeti.PDE

private lemma measurePreserving_euclideanHausdorffMeasure_split {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (euclideanSplitEquiv hd) μHE[d - 1] μHE[d - 1] where
  measurable := (euclideanSplitEquiv hd).continuous.measurable
  map_eq := by
    ext s hs
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨_, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ ↦ by
          subst hxy; rwa [mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]⟩
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs, hpre]
    simpa using
      (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image (d := d - 1) (s := s)

/-- **Euclidean reduced-boundary frontier identification.** For every bounded Lipschitz domain
`Ω ⊆ ℝ^d`, `TauCeti.reducedBoundary volume ⊤ Ω` coincides with `frontier Ω`
`μHE[d - 1]`-almost everywhere. -/
theorem IsBoundedLipschitzDomain.reducedBoundary_ae_eq_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω =ᵐ[μHE[d - 1]]
      frontier Ω := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := euclideanSplitEquiv hd
  let Y := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hdim : finrank ℝ Y - 1 = d - 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hrb_pre : TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω =
      e ⁻¹' TauCeti.reducedBoundary volume (⊤ : Opens Y) (e '' Ω) := by
    ext x
    have htop : Opens.comap (ContinuousMap.ofClass e) (⊤ : Opens Y) = ⊤ := by ext; simp
    have hpre : e ⁻¹' (e '' Ω) = Ω := e.injective.preimage_image Ω
    have hm := (TauCeti.mem_reducedBoundary_preimage_lie e e.measurePreserving
      (Ω := (⊤ : Opens Y)) (s := e '' Ω) (x := x))
    rwa [htop, hpre] at hm
  have hfr_pre : frontier Ω = e ⁻¹' frontier (e '' Ω) := by
    change frontier Ω = e.toHomeomorph ⁻¹' frontier (e.toHomeomorph '' Ω)
    rw [← e.toHomeomorph.image_frontier Ω]
    exact (e.toHomeomorph.injective.preimage_image (frontier Ω)).symm
  have hae_img : TauCeti.reducedBoundary volume (⊤ : Opens Y) (e '' Ω) =ᵐ[μHE[d - 1]]
      frontier (e '' Ω) := by
    have h0 := hLD.reducedBoundary_ae_eq_frontier hbdd
    rwa [show finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) - 1 = d - 1 from hdim]
      at h0
  have hmp := measurePreserving_euclideanHausdorffMeasure_split hd
  rw [hrb_pre, hfr_pre, eventuallyEqSet_iff]
  exact hmp.quasiMeasurePreserving.ae (eventuallyEqSet_iff.mp hae_img)

/-- **Exact Euclidean Gauss–Green divergence identity on `frontier Ω` for vector fields `C¹` on an
open neighborhood of `closure Ω`.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_frontier_on {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in frontier Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
          ∂μHE[d - 1] := by
  have hd : 0 < d := hΩ.dim_pos
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hid := integral_trace_fderiv_eq_reducedBoundary_of_contDiffOn
    hΩ.isOpen hbdd hΩ.hasLocallyFinitePerimeterOn hU hΩU hφ
  rw [hdim] at hid
  rw [hid]
  exact setIntegral_congr_set hΩ.reducedBoundary_ae_eq_frontier

/-- **Exact Euclidean Gauss–Green divergence identity on `frontier Ω` for globally `C¹` vector
fields.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in frontier Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
          ∂μHE[d - 1] :=
  hΩ.integral_trace_fderiv_eq_frontier_on isOpen_univ (subset_univ _) hφ.contDiffOn

/-- **Exact Euclidean Gauss–Green divergence identity against `TauCeti.PDE.euclideanSurfaceMeasure`
for vector fields `C¹` on an open neighborhood of `closure Ω`.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_euclideanSurfaceMeasure_on {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y, ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂euclideanSurfaceMeasure Ω := by
  simpa only [euclideanSurfaceMeasure_def] using
    hΩ.integral_trace_fderiv_eq_frontier_on hU hΩU hφ

/-- **Exact Euclidean Gauss–Green divergence identity against `TauCeti.PDE.euclideanSurfaceMeasure`
for globally `C¹` vector fields.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y, ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂euclideanSurfaceMeasure Ω :=
  hΩ.integral_trace_fderiv_eq_euclideanSurfaceMeasure_on isOpen_univ (subset_univ _) hφ.contDiffOn

private lemma continuousOn_gradient_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U : Set F} (hU : IsOpen U) {f : F → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := fun x hx ↦ by
  have hfc : ContinuousAt (fderiv ℝ f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero
  exact ((InnerProductSpace.toDual ℝ F).symm.continuous.continuousAt.comp hfc).continuousWithinAt

private lemma continuousOn_fderiv_of_contDiffOn {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F} (hU : IsOpen U) {φ : F → G} (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fderiv ℝ φ) U := fun _ hx ↦
  ((hφ.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt

/-- **Scalar–vector Green integration by parts on bounded Lipschitz domains (`frontier Ω` form).**
For scalar `f ∈ C¹(U; ℝ)` and vector field `φ ∈ C¹(U; ℝ^d)` on an open set `U ⊇ closure Ω`,
`∫_Ω ⟪∇ f, φ⟫ + ∫_Ω f div φ = ∫_{∂Ω} f ⟪φ, ν_Ω⟫ dμHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_inner_gradient_add_mul_trace_eq_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    (∫ x in Ω, ⟪∇ f x, φ x⟫_ℝ) +
        ∫ x in Ω, f x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y in frontier Ω,
        f y * ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
          ∂μHE[d - 1] := by
  let X := EuclideanSpace ℝ (Fin d)
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_grad : IntegrableOn (fun x ↦ ⟪∇ f x, φ x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪∇ f x, φ x⟫_ℝ) U :=
      continuous_inner.comp_continuousOn
        ((continuousOn_gradient_of_contDiffOn hU hf).prodMk hφ.continuousOn)
    exact (hcont.mono hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hint_div : IntegrableOn (fun x ↦ f x *
      LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)) Ω := by
    let b := stdOrthonormalBasis ℝ X
    have htr_cont : ContinuousOn (fun x ↦ LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)) U := by
      have heq : (fun x ↦ LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)) =
          fun x ↦ ∑ i, ⟪b i, (fderiv ℝ φ x) (b i)⟫_ℝ := funext fun x ↦
        LinearMap.trace_eq_sum_inner (fderiv ℝ φ x : X →ₗ[ℝ] X) b
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuous_inner.comp_continuousOn
        (continuousOn_const.prodMk ((continuousOn_fderiv_of_contDiffOn hU hφ).clm_apply
          continuousOn_const))
    exact ((hf.continuousOn.mul htr_cont).mono hΩU).integrableOn_compact hKc |>.mono_set
      subset_closure
  have hgg := hΩ.integral_trace_fderiv_eq_frontier_on hU hΩU (hf.smul hφ)
  have hpt : ∀ x ∈ Ω,
      LinearMap.trace ℝ X (fderiv ℝ (f • φ) x : X →ₗ[ℝ] X) =
        ⟪∇ f x, φ x⟫_ℝ + f x * LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X) := fun x hx ↦ by
    have hf_at : DifferentiableAt ℝ f x :=
      (hf.differentiableOn one_ne_zero x (hΩU (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hΩU (subset_closure hx)))
    have hφ_at : DifferentiableAt ℝ φ x :=
      (hφ.differentiableOn one_ne_zero x (hΩU (subset_closure hx))).differentiableAt
        (hU.mem_nhds (hΩU (subset_closure hx)))
    change LinearMap.trace ℝ X (fderiv ℝ (fun y ↦ f y • φ y) x : X →ₗ[ℝ] X) = _
    rw [TauCeti.trace_fderiv_smul hf_at hφ_at, add_comm, inner_gradient_left]
  have hRHS : ∫ y in frontier Ω, ⟪(f • φ) y,
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in frontier Ω, f y * ⟪φ y,
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun _ _ ↦
      real_inner_smul_left _ _ _
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, integral_add hint_grad hint_div,
    hRHS] at hgg
  dsimp only [X] at hgg
  exact hgg

/-- **Scalar–vector Green integration by parts on bounded Lipschitz domains
(`TauCeti.PDE.euclideanSurfaceMeasure` form).** -/
theorem IsBoundedLipschitzDomain.integral_inner_gradient_add_mul_trace_eq_surface {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    (∫ x in Ω, ⟪∇ f x, φ x⟫_ℝ) +
        ∫ x in Ω, f x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y, f y * ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
        ∂euclideanSurfaceMeasure Ω := by
  simpa only [euclideanSurfaceMeasure_def] using
    hΩ.integral_inner_gradient_add_mul_trace_eq_frontier hU hΩU hf hφ

end EuclideanGaussGreenEq

/-! ### 4. One-Dimensional Open Interval Specialization -/

section OneDimInterval

/-- The open bounded interval `(a, b)` inside `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def euclideanInterval (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | a < x 0 ∧ x 0 < b}

/-- Definitional unfolding of `MeasureTheory.euclideanInterval`. -/
theorem euclideanInterval_def (a b : ℝ) :
    euclideanInterval a b = {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := rfl

/-- Membership characterization for `MeasureTheory.euclideanInterval`. -/
@[simp, grind =]
theorem mem_euclideanInterval {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ euclideanInterval a b ↔ a < x 0 ∧ x 0 < b := Iff.rfl

/-- Every `MeasureTheory.euclideanInterval a b` is open in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isOpen_euclideanInterval (a b : ℝ) : IsOpen (euclideanInterval a b) :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0)), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_one, Real.norm_eq_abs]

/-- `MeasureTheory.euclideanInterval a b` coincides with the open Euclidean ball centered at
`EuclideanSpace.single 0 ((a + b) / 2)` of radius `(b - a) / 2`. -/
theorem euclideanInterval_eq_ball (a b : ℝ) :
    euclideanInterval a b =
      ball (EuclideanSpace.single (0 : Fin 1) ((a + b) / 2)) ((b - a) / 2) := by
  ext x
  rw [mem_euclideanInterval, mem_ball, dist_eq_norm, norm_fin_one]
  simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- When `a < b`, `MeasureTheory.euclideanInterval a b` is a bounded Lipschitz domain in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isBoundedLipschitzDomain_euclideanInterval {a b : ℝ} (hab : a < b) :
    IsBoundedLipschitzDomain (euclideanInterval a b) := by
  rw [euclideanInterval_eq_ball]
  exact isBoundedLipschitzDomain_ball one_pos _ (half_pos (sub_pos.mpr hab))

/-- For `a < b`, the frontier of `MeasureTheory.euclideanInterval a b` is the two-point endpoint set
`{EuclideanSpace.single 0 a, EuclideanSpace.single 0 b}`. -/
theorem frontier_euclideanInterval {a b : ℝ} (hab : a < b) :
    frontier (euclideanInterval a b) =
      {EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b} := by
  have hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  rw [euclideanInterval_eq_ball, frontier_ball _ hr.ne']
  ext x
  rw [mem_sphere, dist_eq_norm, norm_fin_one, mem_insert_iff, mem_singleton_iff]
  simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
  have hpt (c : ℝ) : x = EuclideanSpace.single (0 : Fin 1) c ↔ x 0 = c := by
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp [h]
  rw [hpt a, hpt b, abs_eq hr.le]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- For `a < b`, the reduced boundary of `MeasureTheory.euclideanInterval a b` is the two-point
endpoint set `{EuclideanSpace.single 0 a, EuclideanSpace.single 0 b}`. -/
theorem reducedBoundary_euclideanInterval {a b : ℝ} (hab : a < b) :
    TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (euclideanInterval a b) =
      {EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b} := by
  have hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  rw [euclideanInterval_eq_ball, TauCeti.reducedBoundary_ball hr, ← frontier_ball _ hr.ne',
    ← euclideanInterval_eq_ball, frontier_euclideanInterval hab]

/-- At the left endpoint of `MeasureTheory.euclideanInterval a b` (`a < b`), the measure-theoretic
outer unit normal is `-EuclideanSpace.single 0 1`. -/
theorem outerNormal_euclideanInterval_left {a b : ℝ} (hab : a < b) :
    TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (euclideanInterval a b) (EuclideanSpace.single (0 : Fin 1) a) =
      -EuclideanSpace.single (0 : Fin 1) 1 := by
  have hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  rw [euclideanInterval_eq_ball, TauCeti.outerNormal_ball hr]
  · ext i
    obtain rfl := Subsingleton.elim i 0
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, PiLp.neg_apply,
      smul_eq_mul]
    field_simp [hr.ne']
    ring
  · rw [mem_sphere, dist_eq_norm, norm_fin_one]
    simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
    have hval : a - (a + b) / 2 = -((b - a) / 2) := by ring
    rw [hval, abs_neg, abs_of_pos hr]

/-- At the right endpoint of `MeasureTheory.euclideanInterval a b` (`a < b`), the measure-theoretic
outer unit normal is `EuclideanSpace.single 0 1`. -/
theorem outerNormal_euclideanInterval_right {a b : ℝ} (hab : a < b) :
    TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (euclideanInterval a b) (EuclideanSpace.single (0 : Fin 1) b) =
      EuclideanSpace.single (0 : Fin 1) 1 := by
  have hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  rw [euclideanInterval_eq_ball, TauCeti.outerNormal_ball hr]
  · ext i
    obtain rfl := Subsingleton.elim i 0
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
    field_simp [hr.ne']
    ring
  · rw [mem_sphere, dist_eq_norm, norm_fin_one]
    simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
    have hval : b - (a + b) / 2 = (b - a) / 2 := by ring
    rw [hval, abs_of_pos hr]

/-- Integrating any real function over the frontier of `MeasureTheory.euclideanInterval a b`
(`a < b`) against `μHE[0]` sums its endpoint values. -/
theorem setIntegral_frontier_euclideanInterval {a b : ℝ} (hab : a < b)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ y in frontier (euclideanInterval a b), g y ∂μHE[1 - 1] =
      g (EuclideanSpace.single (0 : Fin 1) a) + g (EuclideanSpace.single (0 : Fin 1) b) := by
  rw [Nat.sub_self, Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
    frontier_euclideanInterval hab]
  have hne : EuclideanSpace.single (0 : Fin 1) a ≠ EuclideanSpace.single (0 : Fin 1) b := fun h ↦
    hab.ne (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)
  have hpair : ({EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b} :
      Set (EuclideanSpace ℝ (Fin 1))) =
      {EuclideanSpace.single (0 : Fin 1) a} ∪ {EuclideanSpace.single (0 : Fin 1) b} := by
    ext x; simp [or_comm]
  rw [hpair, setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
    (integrableOn_singleton (hx := by simp)) (integrableOn_singleton (hx := by simp))]
  simp

/-- **One-dimensional Gauss–Green theorem on `MeasureTheory.euclideanInterval a b`.** For `a < b`
and `φ ∈ C¹(U; ℝ¹)` on an open neighborhood `U` of `closure (euclideanInterval a b)`,
`∫_{(a, b)} tr(Dφ) = (φ (single 0 b)) 0 - (φ (single 0 a)) 0`. -/
theorem integral_trace_fderiv_euclideanInterval {a b : ℝ} (hab : a < b)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (euclideanInterval a b) ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in euclideanInterval a b, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      φ (EuclideanSpace.single (0 : Fin 1) b) 0 - φ (EuclideanSpace.single (0 : Fin 1) a) 0 := by
  rw [(isBoundedLipschitzDomain_euclideanInterval hab).integral_trace_fderiv_eq_frontier_on
    hU hΩU hφ, setIntegral_frontier_euclideanInterval hab,
    outerNormal_euclideanInterval_left hab, outerNormal_euclideanInterval_right hab,
    inner_neg_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

/-- **One-dimensional scalar–vector integration by parts on `MeasureTheory.euclideanInterval a b`.**
-/
theorem integral_inner_gradient_add_mul_trace_euclideanInterval {a b : ℝ} (hab : a < b)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hΩU : closure (euclideanInterval a b) ⊆ U)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hφ : ContDiffOn ℝ 1 φ U) :
    (∫ x in euclideanInterval a b, ⟪∇ f x, φ x⟫_ℝ) +
        ∫ x in euclideanInterval a b, f x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      f (EuclideanSpace.single (0 : Fin 1) b) * φ (EuclideanSpace.single (0 : Fin 1) b) 0 -
        f (EuclideanSpace.single (0 : Fin 1) a) * φ (EuclideanSpace.single (0 : Fin 1) a) 0 := by
  rw [(isBoundedLipschitzDomain_euclideanInterval
      hab).integral_inner_gradient_add_mul_trace_eq_frontier hU hΩU hf hφ,
    setIntegral_frontier_euclideanInterval hab, outerNormal_euclideanInterval_left hab,
    outerNormal_euclideanInterval_right hab, inner_neg_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

end OneDimInterval

end MeasureTheory

end

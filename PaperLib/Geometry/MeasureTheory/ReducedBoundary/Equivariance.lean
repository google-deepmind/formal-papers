module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Haar, Linear-Isometric, Translation, and Zero-Dimensional Equivariance of the Reduced Boundary

This module establishes the invariance and symmetry reductions for De Giorgi's reduced boundary
`TauCeti.reducedBoundary`, outer unit normal `TauCeti.outerNormal`, and variation measure
`TauCeti.variationMeasure`:

- Independence of `TauCeti.reducedBoundary` from the choice of additive Haar measure
  (`TauCeti.reducedBoundary_eq_volume`).
- Pullback equivariance of `TauCeti.variationMeasure`, `TauCeti.reducedBoundary`, and
  `TauCeti.outerNormal` under measure-preserving linear isometry equivalences
  (`TauCeti.variationMeasure_preimage_closedBall_preimage_lie`,
  `TauCeti.mem_reducedBoundary_preimage_lie`, `TauCeti.outerNormal_preimage_lie`).
- Pullback equivariance under translations against any right-invariant Borel measure
  (`TauCeti.mem_reducedBoundary_preimage_addRight`, `TauCeti.outerNormal_preimage_addRight`).
- Vanishing of `TauCeti.reducedBoundary` and `TauCeti.variationMeasure` in dimension zero
  (`TauCeti.reducedBoundary_eq_empty_of_finrank_eq_zero`,
  `TauCeti.variationMeasure_eq_zero_of_finrank_eq_zero`).

## Main declarations

- `TauCeti.reducedBoundary_eq_volume`: additive Haar independence of the reduced boundary.
- `TauCeti.variationMeasure_preimage_closedBall_preimage_lie`,
  `TauCeti.mem_reducedBoundary_preimage_lie`, `TauCeti.outerNormal_preimage_lie`: linear-isometric
  pullback equivariance of variation measure, reduced boundary, and outer normal.
- `TauCeti.mem_reducedBoundary_preimage_addRight`, `TauCeti.outerNormal_preimage_addRight`:
  translation pullback equivariance of reduced boundary and outer normal.
- `TauCeti.reducedBoundary_eq_empty_of_finrank_eq_zero`,
  `TauCeti.variationMeasure_eq_zero_of_finrank_eq_zero`: zero-dimensional collapse.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace TauCeti

section EquivarianceAndZeroDim

private def lieOpens {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    [NormedSpace ℝ E] [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E') (Ω : Opens E') :
    Opens.comap (ContinuousMap.ofClass e) Ω ≃ₜ Ω where
  toFun x := ⟨e x, Opens.mem_comap.mp x.property⟩
  invFun y := ⟨e.symm y, Opens.mem_comap.mpr (by simp)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private def addRightOpens {E : Type*} [NormedAddCommGroup E] (h : E) (Ω : Opens E) :
    Opens.comap (ContinuousMap.addRight h) Ω ≃ₜ Ω where
  toFun x := ⟨(x : E) + h, Opens.mem_comap.mp x.property⟩
  invFun y := ⟨(y : E) - h, Opens.mem_comap.mpr (by simp)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right (x : E) h)
  right_inv y := Subtype.ext (sub_add_cancel (y : E) h)
  continuous_toFun := (continuous_subtypeVal.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.sub continuous_const).subtype_mk _

private lemma locallyIntegrableOn_comp_lie {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E] [InnerProductSpace ℝ E']
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'} (he : MeasurePreserving e μ ν)
    {Ω : Opens E'} {u : E' → ℝ} (hu : LocallyIntegrableOn u Ω ν) :
    LocallyIntegrableOn (u ∘ e) (Opens.comap (ContinuousMap.ofClass e) Ω) μ := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu (e x) (Opens.mem_comap.mp hx)
  refine ⟨e ⁻¹' t, e.continuous.continuousWithinAt.tendsto_nhdsWithin
    (fun _ hz ↦ Opens.mem_comap.mp hz) ht,
    (he.integrableOn_comp_preimage e.toHomeomorph.measurableEmbedding).mpr hut⟩

private lemma locallyIntegrableOn_comp_lie_iff {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E] [InnerProductSpace ℝ E']
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'} (he : MeasurePreserving e μ ν)
    (Ω : Opens E') (u : E' → ℝ) :
    LocallyIntegrableOn (u ∘ e) (Opens.comap (ContinuousMap.ofClass e) Ω) μ ↔
      LocallyIntegrableOn u Ω ν := by
  refine ⟨fun h ↦ ?_, locallyIntegrableOn_comp_lie e he⟩
  have h1 := locallyIntegrableOn_comp_lie e.symm
    (by simpa using MeasurePreserving.symm e.toMeasurableEquiv he) h
  have hdom : (Opens.comap (ContinuousMap.ofClass e.symm)
      (Opens.comap (ContinuousMap.ofClass e) Ω) : Set E') = Ω := by
    ext y; simp
  have hfun : (u ∘ e) ∘ e.symm = u := by ext y; simp
  rwa [hdom, hfun] at h1

private lemma locallyIntegrableOn_comp_addRight_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) (Ω : Opens E) (u : E → ℝ) :
    LocallyIntegrableOn (fun x ↦ u (x + h)) (Opens.comap (ContinuousMap.addRight h) Ω) μ ↔
      LocallyIntegrableOn u Ω μ := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.comp_add_right_of_mapsTo fun _ hx ↦ Opens.mem_comap.mp hx⟩
  simpa [sub_eq_add_neg] using hu.comp_add_right_of_mapsTo (V := (Ω : Set E)) (h := -h)
    (fun y hy ↦ Opens.mem_comap.mpr (by simpa [sub_eq_add_neg] using hy))

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

private lemma variationMeasure_smul_measure {c : ℝ≥0} (hc0 : c ≠ 0) (μ : Measure E)
    (Ω : Opens E) (u : E → ℝ) :
    variationMeasure (c • μ) Ω u = c • variationMeasure μ Ω u := by
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc0
  have hli : LocallyIntegrableOn u Ω (c • μ) ↔ LocallyIntegrableOn u Ω μ :=
    ⟨fun h ↦ by
      rw [← inv_smul_smul₀ hc0 μ, ENNReal.smul_def]
      exact h.smul_measure ENNReal.coe_ne_top,
     fun h ↦ by rw [ENNReal.smul_def]; exact h.smul_measure ENNReal.coe_ne_top⟩
  have hiff : (LocallyIntegrableOn u Ω (c • μ) ∧
      ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn (c • μ) U u ≠ ∞) ↔
      (LocallyIntegrableOn u Ω μ ∧
        ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :=
    and_congr hli (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ by
        rw [totalVariationOn_smul_measure]; simp [ENNReal.mul_eq_top, hc_enn])
  by_cases h : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have h' := hiff.mpr h
    have := Ω.isOpen.locallyCompactSpace
    refine (eq_variationMeasure h'.1 h'.2 fun U hU ↦ ?_).symm
    rw [smul_apply, variationMeasure_preimage_coe h.1 h.2 hU,
      totalVariationOn_smul_measure, ENNReal.smul_def, smul_eq_mul]
  · rw [variationMeasure_eq_zero_of_not (mt hiff.mp h),
      variationMeasure_eq_zero_of_not h, smul_zero]

private lemma polarDensity_smul_measure_ae {c : ℝ≥0} (hc0 : c ≠ 0) (μ : Measure E)
    (Ω : Opens E) (u : E → ℝ) :
    polarDensity (c • μ) Ω u =ᵐ[variationMeasure μ Ω u] polarDensity μ Ω u := by
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc0
  by_cases h : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have h' : LocallyIntegrableOn u Ω (c • μ) ∧
        ∀ K, IsCompact K → K ⊆ Ω →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn (c • μ) U u ≠ ∞ :=
      ⟨by rw [ENNReal.smul_def]; exact h.1.smul_measure ENNReal.coe_ne_top,
       fun K hK hKΩ ↦ let ⟨U, hKU, hU⟩ := h.2 K hK hKΩ
         ⟨U, hKU, by rw [totalVariationOn_smul_measure]
                     exact ENNReal.mul_ne_top ENNReal.coe_ne_top hU⟩⟩
    have hlam := variationMeasure_smul_measure hc0 μ Ω u
    have hσ' : LocallyIntegrable (polarDensity μ Ω u) (variationMeasure (c • μ) Ω u) := by
      rw [hlam, ENNReal.smul_def, ← locallyIntegrableOn_univ]
      exact (locallyIntegrableOn_univ.mpr locallyIntegrable_polarDensity).smul_measure
        ENNReal.coe_ne_top
    have hae := ae_eq_polarDensity h'.1 h'.2 hσ' fun φ ↦ by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity h.1 h.2 φ,
        hlam, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_neg]
    rw [hlam] at hae
    exact Filter.EventuallyEq.symm ((Measure.ae_smul_measure_iff hc0).mp hae)
  · rw [variationMeasure_eq_zero_of_not h]; simp [EventuallyEq]

/-- Every additive Haar measure `μ` on `E` yields the same reduced boundary as Lebesgue `volume`. -/
theorem reducedBoundary_eq_volume {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (s : Set E) :
    reducedBoundary μ Ω s = reducedBoundary volume Ω s := by
  have hμ := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume : Measure E)
  have hc0 : c ≠ 0 := fun h0 ↦
    (measure_ball_pos μ (0 : E) one_pos).ne' (by simp [hμ, h0])
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
  rw [hμ]
  ext x; simp only [mem_reducedBoundary]
  have havg (r : ℝ) :
      (⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
        polarDensity (c • (volume : Measure E)) Ω (s.indicator 1) y
          ∂variationMeasure (c • (volume : Measure E)) Ω (s.indicator 1)) =
      ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
        polarDensity volume Ω (s.indicator 1) y
          ∂variationMeasure volume Ω (s.indicator 1) := by
    rw [variationMeasure_smul_measure hc0, setAverage_eq, setAverage_eq,
      Measure.restrict_smul, integral_smul_nnreal_measure,
      measureReal_def, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, mul_inv, NNReal.smul_def, smul_smul, ← measureReal_def]
    have hmul : (c : ℝ)⁻¹ * ((variationMeasure volume Ω (s.indicator 1)).real
        (((↑) : Ω → E) ⁻¹' closedBall x r))⁻¹ * (c : ℝ) =
        ((variationMeasure volume Ω (s.indicator 1)).real
          (((↑) : Ω → E) ⁻¹' closedBall x r))⁻¹ := by field_simp [hc_pos.ne']
    rw [hmul]
    exact congrArg _ <| setIntegral_congr_ae
      (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
      ((polarDensity_smul_measure_ae hc0 volume Ω (s.indicator 1)).mono fun _ h _ ↦ h)
  simp_rw [havg]

private lemma variationMeasure_comp_lie (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'}
    (he : MeasurePreserving e μ ν) (Ω : Opens E') (u : E' → ℝ) :
    variationMeasure μ (Opens.comap (ContinuousMap.ofClass e) Ω) (u ∘ e) =
      Measure.map (lieOpens e Ω).symm (variationMeasure ν Ω u) := by
  let V := Opens.comap (ContinuousMap.ofClass e) Ω
  let hhomeo := lieOpens e Ω
  have hemb := hhomeo.measurableEmbedding
  have hmeq : Measure.comap hhomeo (variationMeasure ν Ω u) =
      Measure.map hhomeo.symm (variationMeasure ν Ω u) := by
    ext s hs
    rw [hemb.comap_apply, Measure.map_apply hhomeo.symm.continuous.measurable hs]
    congr 1; ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
      fun hy ↦ ⟨hhomeo.symm y, hy, hhomeo.apply_symm_apply y⟩⟩
  rw [← hmeq]
  have hfin_iff : (∀ K, IsCompact K → K ⊆ (V : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (u ∘ e) ≠ ∞) ↔
      (∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E', K ⊆ (U : Set E') ∧ totalVariationOn ν U u ≠ ∞) := by
    constructor
    · intro h K hK hKΩ
      obtain ⟨U, hKU, hU⟩ := h (e.symm '' K) (hK.image e.symm.continuous)
        (image_subset_iff.mpr fun y hy ↦ Opens.mem_comap.mpr (by simpa using hKΩ hy))
      refine ⟨Opens.comap (ContinuousMap.ofClass e.symm) U,
        fun y hy ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hy)), ?_⟩
      have htv := e.symm.totalVariationOn_comap
        (by simpa using MeasurePreserving.symm e.toMeasurableEquiv he) e.continuous.measurable
        (Ω := U) (u := u ∘ e)
      rw [show (u ∘ e) ∘ e.symm = u by ext; simp] at htv; rwa [htv]
    · intro h K hK hKV
      obtain ⟨U, hKU, hU⟩ := h (e '' K) (hK.image e.continuous)
        (image_subset_iff.mpr fun x hx ↦ Opens.mem_comap.mp (hKV hx))
      exact ⟨Opens.comap (ContinuousMap.ofClass e) U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)),
        by rwa [e.totalVariationOn_comap he e.symm.continuous.measurable]⟩
  have hiff := and_congr (locallyIntegrableOn_comp_lie_iff e he Ω u) hfin_iff
  by_cases h : LocallyIntegrableOn u Ω ν ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E', K ⊆ (U : Set E') ∧ totalVariationOn ν U u ≠ ∞
  · have h' := hiff.mpr h
    have := Ω.isOpen.locallyCompactSpace
    have := V.isOpen.locallyCompactSpace
    have := Measure.OuterRegular.comap' (variationMeasure ν Ω u) hhomeo.continuous hemb
    refine (eq_variationMeasure h'.1 h'.2 fun U hU ↦ ?_).symm
    let U' : Opens E' := Opens.comap (ContinuousMap.ofClass e.symm) U
    have hU'Ω : U' ≤ Ω := fun y hy ↦ by simpa using Opens.mem_comap.mp (hU (Opens.mem_comap.mp hy))
    have himg : hhomeo '' (((↑) : V → E) ⁻¹' (U : Set E)) = ((↑) : Ω → E') ⁻¹' (U' : Set E') := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact Opens.mem_comap.mpr (by simpa [hhomeo, lieOpens] using hx)
      · intro hy; exact ⟨⟨e.symm y, Opens.mem_comap.mpr (by simp)⟩,
          Opens.mem_comap.mp hy, by ext; simp [hhomeo, lieOpens]⟩
    rw [hemb.comap_apply, himg, variationMeasure_preimage_coe h.1 h.2 hU'Ω,
      ← e.totalVariationOn_comap he e.symm.continuous.measurable (Ω := U') (u := u),
      show Opens.comap (ContinuousMap.ofClass e) U' = U by ext; simp [U']]
  · rw [variationMeasure_eq_zero_of_not (mt hiff.mp h), variationMeasure_eq_zero_of_not h,
      Measure.comap_zero]

private lemma polarDensity_comp_lie_ae (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'}
    (he : MeasurePreserving e μ ν) (Ω : Opens E') (u : E' → ℝ) :
    polarDensity μ (Opens.comap (ContinuousMap.ofClass e) Ω) (u ∘ e) =ᵐ[
      variationMeasure μ (Opens.comap (ContinuousMap.ofClass e) Ω) (u ∘ e)]
      fun x ↦ e.symm (polarDensity ν Ω u (lieOpens e Ω x)) := by
  let V := Opens.comap (ContinuousMap.ofClass e) Ω
  let hhomeo := lieOpens e Ω
  have hlam := variationMeasure_comp_lie e he Ω u
  by_cases h : LocallyIntegrableOn u Ω ν ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E', K ⊆ (U : Set E') ∧ totalVariationOn ν U u ≠ ∞
  · have h' : LocallyIntegrableOn (u ∘ e) V μ ∧
        ∀ K, IsCompact K → K ⊆ (V : Set E) →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (u ∘ e) ≠ ∞ := by
      refine ⟨(locallyIntegrableOn_comp_lie_iff e he Ω u).mpr h.1, fun K hK hKV ↦ ?_⟩
      obtain ⟨U, hKU, hU⟩ := h.2 (e '' K) (hK.image e.continuous)
        (image_subset_iff.mpr fun x hx ↦ Opens.mem_comap.mp (hKV hx))
      exact ⟨Opens.comap (ContinuousMap.ofClass e) U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)),
        by rwa [e.totalVariationOn_comap he e.symm.continuous.measurable]⟩
    have := Ω.isOpen.locallyCompactSpace
    have := V.isOpen.locallyCompactSpace
    have hσ_loc : LocallyIntegrable (fun x : V ↦ e.symm (polarDensity ν Ω u (hhomeo x)))
        (variationMeasure μ V (u ∘ e)) := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded
        hK.measure_lt_top.ne
        (e.symm.continuous.measurable.comp
          (measurable_polarDensity.comp hhomeo.continuous.measurable)).aestronglyMeasurable
        (M := 1) ?_
      have hae1 : ∀ᵐ x : V ∂variationMeasure μ V (u ∘ e),
          ‖polarDensity ν Ω u (hhomeo x)‖ = 1 := by
        rw [hlam]
        refine (ae_map_iff hhomeo.symm.continuous.aemeasurable
          (measurableSet_eq_fun (measurable_polarDensity.comp hhomeo.continuous.measurable).norm
            measurable_const)).mpr ?_
        filter_upwards [ae_norm_polarDensity_eq_one h.1 h.2] with y hy
        simpa [hhomeo.apply_symm_apply y] using hy
      filter_upwards [ae_restrict_of_ae hae1] with x hx
      rw [LinearIsometryEquiv.norm_map, hx]
    refine (ae_eq_polarDensity h'.1 h'.2 hσ_loc fun φ ↦ ?_).symm
    let e' : E ≃L[ℝ] E' := e.toContinuousLinearEquiv
    have hVO : MapsTo e' V Ω := fun _ hx ↦ Opens.mem_comap.mp hx
    let ψ : 𝓓(Ω, E') := postcompCLM (e' : E →L[ℝ] E') (e'.transportTestFunction ℝ hVO φ)
    have hpair : (∫ x, divergenceCLM φ x * (u ∘ e) x ∂μ) = ∫ y, divergenceCLM ψ y * u y ∂ν := by
      rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
      simp [ψ, ContinuousLinearEquiv.divergenceCLM_postcompCLM_transportTestFunction, e']
    rw [hpair, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity h.1 h.2 ψ,
      neg_inj, hlam, hhomeo.symm.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have happly : hhomeo (hhomeo.symm y) = y := hhomeo.apply_symm_apply y
    simp only [happly]
    have hψy : ψ y = e (φ (e.symm y)) := by simp [ψ, e']
    have hhy : (hhomeo.symm y : E) = e.symm y := rfl
    rw [hψy, hhy, ← LinearIsometryEquiv.inner_map_eq_flip]
  · rw [hlam, variationMeasure_eq_zero_of_not h, Measure.map_zero]; simp [EventuallyEq]

/-- Pulling back `s` and `Ω` along a measure-preserving linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] E'` identifies the perimeter measure of `closedBall x r` with that of
`closedBall (e x) r`. -/
theorem variationMeasure_preimage_closedBall_preimage_lie (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E}
    {ν : Measure E'} (he : MeasurePreserving e μ ν) (Ω : Opens E') (s : Set E') (x : E) (r : ℝ) :
    variationMeasure μ (Opens.comap (ContinuousMap.ofClass e) Ω) ((e ⁻¹' s).indicator 1)
        (((↑) : Opens.comap (ContinuousMap.ofClass e) Ω → E) ⁻¹' closedBall x r) =
      variationMeasure ν Ω (s.indicator 1) (((↑) : Ω → E') ⁻¹' closedBall (e x) r) := by
  let hhomeo := lieOpens e Ω
  have hind : (e ⁻¹' s).indicator (1 : E → ℝ) = s.indicator 1 ∘ e :=
    funext fun _ ↦ Set.indicator_comp_right (s := s) (g := fun _ ↦ (1 : ℝ)) e
  rw [hind, variationMeasure_comp_lie e he Ω (s.indicator 1),
    Measure.map_apply hhomeo.symm.continuous.measurable
      (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet]
  congr 1; ext z; simp [hhomeo, lieOpens, dist_eq_norm, ← e.symm.norm_map, map_sub]

private lemma setAverage_polarDensity_preimage_lie (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E}
    {ν : Measure E'} (he : MeasurePreserving e μ ν) (Ω : Opens E') (s : Set E') (x : E) (r : ℝ) :
    (⨍ y in ((↑) : Opens.comap (ContinuousMap.ofClass e) Ω → E) ⁻¹' closedBall x r,
      polarDensity μ (Opens.comap (ContinuousMap.ofClass e) Ω) ((e ⁻¹' s).indicator 1) y
        ∂variationMeasure μ (Opens.comap (ContinuousMap.ofClass e) Ω) ((e ⁻¹' s).indicator 1)) =
    e.symm (⨍ z in ((↑) : Ω → E') ⁻¹' closedBall (e x) r,
      polarDensity ν Ω (s.indicator 1) z ∂variationMeasure ν Ω (s.indicator 1)) := by
  let V := Opens.comap (ContinuousMap.ofClass e) Ω
  let hhomeo := lieOpens e Ω
  have hind : (e ⁻¹' s).indicator (1 : E → ℝ) = s.indicator 1 ∘ e :=
    funext fun _ ↦ Set.indicator_comp_right (s := s) (g := fun _ ↦ (1 : ℝ)) e
  have hlam := variationMeasure_comp_lie e he Ω (s.indicator 1)
  have hσ := polarDensity_comp_lie_ae e he Ω (s.indicator 1)
  have hpre : hhomeo.symm ⁻¹' (((↑) : V → E) ⁻¹' closedBall x r) =
      ((↑) : Ω → E') ⁻¹' closedBall (e x) r := by
    ext z; simp [hhomeo, lieOpens, dist_eq_norm, ← e.symm.norm_map, map_sub]
  have hemb := hhomeo.symm.measurableEmbedding
  have hmeasV : MeasurableSet (((↑) : V → E) ⁻¹' closedBall x r) :=
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
  rw [hind, average_congr (ae_restrict_of_ae hσ), hlam, setAverage_eq, setAverage_eq,
    map_smul, measureReal_def, Measure.map_apply hhomeo.symm.continuous.measurable hmeasV,
    hpre, ← measureReal_def]
  congr 1
  rw [Measure.restrict_map hhomeo.symm.continuous.measurable hmeasV, hemb.integral_map, hpre]
  have hcomm := e.symm.toLinearIsometry.integral_comp_comm
    (μ := (variationMeasure ν Ω (s.indicator 1)).restrict (((↑) : Ω → E') ⁻¹' closedBall (e x) r))
    (polarDensity ν Ω (s.indicator 1))
  refine (setIntegral_congr_fun
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet fun z _ ↦ ?_).trans hcomm
  exact congrArg (fun w ↦ e.symm (polarDensity ν Ω (s.indicator 1) w)) (hhomeo.apply_symm_apply z)

/-- Linear-isometric pullback equivariance of membership in `TauCeti.reducedBoundary`. -/
theorem mem_reducedBoundary_preimage_lie (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'}
    (he : MeasurePreserving e μ ν) {Ω : Opens E'} {s : Set E'} {x : E} :
    x ∈ reducedBoundary μ (Opens.comap (ContinuousMap.ofClass e) Ω) (e ⁻¹' s) ↔
      e x ∈ reducedBoundary ν Ω s := by
  simp only [mem_reducedBoundary, Opens.mem_comap,
    setAverage_polarDensity_preimage_lie e he Ω s x]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw1, hwt⟩
    exact ⟨e w, by simpa using hw1,
      by simpa [Function.comp_def] using (e.continuous.tendsto w).comp hwt⟩
  · rintro ⟨w, hw1, hwt⟩
    exact ⟨e.symm w, by simpa using hw1, (e.symm.continuous.tendsto w).comp hwt⟩

/-- Linear-isometric pullback equivariance of `TauCeti.outerNormal` on `TauCeti.reducedBoundary`. -/
theorem outerNormal_preimage_lie (e : E ≃ₗᵢ[ℝ] E') {μ : Measure E} {ν : Measure E'}
    (he : MeasurePreserving e μ ν) {Ω : Opens E'} {s : Set E'} {x : E}
    (hx : e x ∈ reducedBoundary ν Ω s) :
    outerNormal μ (Opens.comap (ContinuousMap.ofClass e) Ω) (e ⁻¹' s) x =
      e.symm (outerNormal ν Ω s (e x)) := by
  have ht := (e.symm.continuous.tendsto (-outerNormal ν Ω s (e x))).comp
    (tendsto_setAverage_polarDensity hx)
  simp only [Function.comp_def, ← setAverage_polarDensity_preimage_lie e he Ω s x, map_neg] at ht
  simpa using outerNormal_eq_of_tendsto ht

private lemma variationMeasure_comp_addRight {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) (Ω : Opens E) (u : E → ℝ) :
    variationMeasure μ (Opens.comap (ContinuousMap.addRight h) Ω) (fun x ↦ u (x + h)) =
      Measure.map (addRightOpens h Ω).symm (variationMeasure μ Ω u) := by
  let V := Opens.comap (ContinuousMap.addRight h) Ω
  let hhomeo := addRightOpens h Ω
  have hemb := hhomeo.measurableEmbedding
  have hmeq : Measure.comap hhomeo (variationMeasure μ Ω u) =
      Measure.map hhomeo.symm (variationMeasure μ Ω u) := by
    ext s hs
    rw [hemb.comap_apply, Measure.map_apply hhomeo.symm.continuous.measurable hs]
    congr 1; ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
      fun hy ↦ ⟨hhomeo.symm y, hy, hhomeo.apply_symm_apply y⟩⟩
  rw [← hmeq]
  have hfin_iff : (∀ K, IsCompact K → K ⊆ (V : Set E) →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ u (x + h)) ≠ ∞) ↔
      (∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) := by
    constructor
    · intro hf K hK hKΩ
      obtain ⟨U, hKU, hU⟩ := hf ((· - h) '' K) (hK.image (by fun_prop))
        (image_subset_iff.mpr fun y hy ↦ Opens.mem_comap.mpr (by simpa using hKΩ hy))
      refine ⟨Opens.comap (ContinuousMap.addRight (-h)) U,
        fun y hy ↦ Opens.mem_comap.mpr
          (by simpa [sub_eq_add_neg] using hKU (mem_image_of_mem _ hy)), ?_⟩
      have htv := totalVariationOn_comap_add_right (μ := μ) (Ω := U) (h := -h)
        (u := fun x ↦ u (x + h))
      rw [show (fun x ↦ u (x + -h + h)) = u by ext; simp] at htv; rwa [htv]
    · intro hf K hK hKV
      obtain ⟨U, hKU, hU⟩ := hf ((· + h) '' K) (hK.image (by fun_prop))
        (image_subset_iff.mpr fun x hx ↦ Opens.mem_comap.mp (hKV hx))
      exact ⟨Opens.comap (ContinuousMap.addRight h) U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)),
        by rwa [totalVariationOn_comap_add_right]⟩
  have hiff := and_congr (locallyIntegrableOn_comp_addRight_iff (μ := μ) h Ω u) hfin_iff
  by_cases hp : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have hp' := hiff.mpr hp
    have := Ω.isOpen.locallyCompactSpace
    have := V.isOpen.locallyCompactSpace
    have := Measure.OuterRegular.comap' (variationMeasure μ Ω u) hhomeo.continuous hemb
    refine (eq_variationMeasure hp'.1 hp'.2 fun U hU ↦ ?_).symm
    let U' : Opens E := Opens.comap (ContinuousMap.addRight (-h)) U
    have hU'Ω : U' ≤ Ω := fun y hy ↦ by
      simpa [sub_eq_add_neg] using Opens.mem_comap.mp (hU (Opens.mem_comap.mp hy))
    have himg : hhomeo '' (((↑) : V → E) ⁻¹' (U : Set E)) = ((↑) : Ω → E) ⁻¹' (U' : Set E) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact Opens.mem_comap.mpr (by simpa [hhomeo, addRightOpens, sub_eq_add_neg] using hx)
      · intro hy; exact ⟨⟨(y : E) - h, Opens.mem_comap.mpr (by simp)⟩,
          by simpa [sub_eq_add_neg] using Opens.mem_comap.mp hy,
          by ext; simp [hhomeo, addRightOpens]⟩
    rw [hemb.comap_apply, himg, variationMeasure_preimage_coe hp.1 hp.2 hU'Ω,
      ← totalVariationOn_comap_add_right (μ := μ) (h := h) (Ω := U') (u := u),
      show Opens.comap (ContinuousMap.addRight h) U' = U by ext; simp [U']]
  · rw [variationMeasure_eq_zero_of_not (mt hiff.mp hp), variationMeasure_eq_zero_of_not hp,
      Measure.comap_zero]

private lemma polarDensity_comp_addRight_ae {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) (Ω : Opens E) (u : E → ℝ) :
    polarDensity μ (Opens.comap (ContinuousMap.addRight h) Ω) (fun x ↦ u (x + h)) =ᵐ[
      variationMeasure μ (Opens.comap (ContinuousMap.addRight h) Ω) (fun x ↦ u (x + h))]
      fun x ↦ polarDensity μ Ω u (addRightOpens h Ω x) := by
  let V := Opens.comap (ContinuousMap.addRight h) Ω
  let hhomeo := addRightOpens h Ω
  have hlam := variationMeasure_comp_addRight (μ := μ) h Ω u
  by_cases hp : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have hp' : LocallyIntegrableOn (fun x ↦ u (x + h)) V μ ∧
        ∀ K, IsCompact K → K ⊆ (V : Set E) →
          ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ u (x + h)) ≠ ∞ := by
      refine ⟨(locallyIntegrableOn_comp_addRight_iff h Ω u).mpr hp.1, fun K hK hKV ↦ ?_⟩
      obtain ⟨U, hKU, hU⟩ := hp.2 ((· + h) '' K) (hK.image (by fun_prop))
        (image_subset_iff.mpr fun x hx ↦ Opens.mem_comap.mp (hKV hx))
      exact ⟨Opens.comap (ContinuousMap.addRight h) U,
        fun x hx ↦ Opens.mem_comap.mpr (hKU (mem_image_of_mem _ hx)),
        by rwa [totalVariationOn_comap_add_right]⟩
    have := Ω.isOpen.locallyCompactSpace
    have := V.isOpen.locallyCompactSpace
    have hσ_loc : LocallyIntegrable (fun x : V ↦ polarDensity μ Ω u (hhomeo x))
        (variationMeasure μ V (fun x ↦ u (x + h))) := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ Measure.integrableOn_of_bounded
        hK.measure_lt_top.ne
        (measurable_polarDensity.comp hhomeo.continuous.measurable).aestronglyMeasurable
        (M := 1) ?_
      have hae1 : ∀ᵐ x : V ∂variationMeasure μ V (fun x ↦ u (x + h)),
          ‖polarDensity μ Ω u (hhomeo x)‖ = 1 := by
        rw [hlam]
        refine (ae_map_iff hhomeo.symm.continuous.aemeasurable
          (measurableSet_eq_fun (measurable_polarDensity.comp hhomeo.continuous.measurable).norm
            measurable_const)).mpr ?_
        filter_upwards [ae_norm_polarDensity_eq_one hp.1 hp.2] with y hy
        simpa [hhomeo.apply_symm_apply y] using hy
      exact (ae_restrict_of_ae hae1).mono fun _ hx ↦ hx.le
    refine (ae_eq_polarDensity hp'.1 hp'.2 hσ_loc fun φ ↦ ?_).symm
    have hVO : MapsTo (· + h) V Ω := fun _ hx ↦ Opens.mem_comap.mp hx
    let ψ : 𝓓(Ω, E) := translateTestFunction hVO φ
    have hpair : (∫ x, divergenceCLM φ x * u (x + h) ∂μ) = ∫ y, divergenceCLM ψ y * u y ∂μ := by
      simpa only [ψ, divergenceCLM_translateTestFunction, translateTestFunction_apply,
        add_sub_cancel_right] using
        integral_add_right_eq_self (μ := μ) (fun y ↦ divergenceCLM ψ y * u y) h
    rw [hpair, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hp.1 hp.2 ψ,
      neg_inj, hlam, hhomeo.symm.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hhomeo.apply_symm_apply y, translateTestFunction_apply hVO φ y]
    rfl
  · rw [hlam, variationMeasure_eq_zero_of_not hp, Measure.map_zero]; simp [EventuallyEq]

private lemma setAverage_polarDensity_preimage_addRight {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) (Ω : Opens E) (s : Set E) (x : E) (r : ℝ) :
    (⨍ y in ((↑) : Opens.comap (ContinuousMap.addRight h) Ω → E) ⁻¹' closedBall x r,
      polarDensity μ (Opens.comap (ContinuousMap.addRight h) Ω) (((· + h) ⁻¹' s).indicator 1) y
        ∂variationMeasure μ (Opens.comap (ContinuousMap.addRight h) Ω)
          (((· + h) ⁻¹' s).indicator 1)) =
    (⨍ z in ((↑) : Ω → E) ⁻¹' closedBall (x + h) r,
      polarDensity μ Ω (s.indicator 1) z ∂variationMeasure μ Ω (s.indicator 1)) := by
  let V := Opens.comap (ContinuousMap.addRight h) Ω
  let hhomeo := addRightOpens h Ω
  have hind : ((· + h) ⁻¹' s).indicator (1 : E → ℝ) = fun y ↦ s.indicator 1 (y + h) :=
    funext fun _ ↦ Set.indicator_comp_right (s := s) (g := fun _ ↦ (1 : ℝ)) (· + h)
  have hlam := variationMeasure_comp_addRight (μ := μ) h Ω (s.indicator 1)
  have hσ := polarDensity_comp_addRight_ae (μ := μ) h Ω (s.indicator 1)
  have hpre : hhomeo.symm ⁻¹' (((↑) : V → E) ⁻¹' closedBall x r) =
      ((↑) : Ω → E) ⁻¹' closedBall (x + h) r := by
    ext z; simp only [mem_preimage, mem_closedBall, dist_eq_norm, hhomeo, addRightOpens]
    change ‖(z : E) - h - x‖ ≤ r ↔ ‖(z : E) - (x + h)‖ ≤ r
    rw [show (z : E) - h - x = (z : E) - (x + h) by abel]
  have hemb := hhomeo.symm.measurableEmbedding
  have hmeasV : MeasurableSet (((↑) : V → E) ⁻¹' closedBall x r) :=
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
  rw [hind, average_congr (ae_restrict_of_ae hσ), hlam, setAverage_eq, setAverage_eq,
    measureReal_def, Measure.map_apply hhomeo.symm.continuous.measurable hmeasV,
    hpre, ← measureReal_def]
  congr 1
  rw [Measure.restrict_map hhomeo.symm.continuous.measurable hmeasV, hemb.integral_map, hpre]
  refine setIntegral_congr_fun
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet fun z _ ↦ ?_
  have happly : hhomeo (hhomeo.symm z) = z := hhomeo.apply_symm_apply z
  exact congrArg (polarDensity μ Ω (s.indicator 1)) happly

/-- Translation pullback equivariance of membership in `TauCeti.reducedBoundary` against any
right-invariant Borel measure `μ`. -/
theorem mem_reducedBoundary_preimage_addRight {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) {Ω : Opens E} {s : Set E} {x : E} :
    x ∈ reducedBoundary μ (Opens.comap (ContinuousMap.addRight h) Ω) ((· + h) ⁻¹' s) ↔
      x + h ∈ reducedBoundary μ Ω s := by
  simp only [mem_reducedBoundary, Opens.mem_comap,
    setAverage_polarDensity_preimage_addRight h Ω s x]
  rfl

/-- Translation pullback equivariance of `TauCeti.outerNormal` on `TauCeti.reducedBoundary` against
any right-invariant Borel measure `μ`. -/
theorem outerNormal_preimage_addRight {μ : Measure E} [μ.IsAddRightInvariant]
    (h : E) {Ω : Opens E} {s : Set E} {x : E} (hx : x + h ∈ reducedBoundary μ Ω s) :
    outerNormal μ (Opens.comap (ContinuousMap.addRight h) Ω) ((· + h) ⁻¹' s) x =
      outerNormal μ Ω s (x + h) := by
  have ht := tendsto_setAverage_polarDensity hx
  simp only [← setAverage_polarDensity_preimage_addRight h Ω s x] at ht
  simpa using outerNormal_eq_of_tendsto ht

/-- In dimension zero (`Module.finrank ℝ E = 0`), `TauCeti.reducedBoundary μ Ω s` is empty because
`E` contains no unit vectors. -/
theorem reducedBoundary_eq_empty_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    (μ : Measure E) (Ω : Opens E) (s : Set E) :
    reducedBoundary μ Ω s = ∅ := by
  have := finrank_zero_iff.mp h0
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨_, ν, hν1, _⟩ := mem_reducedBoundary.mp hx
  rw [Subsingleton.elim ν 0, norm_zero] at hν1
  exact zero_ne_one hν1

/-- In dimension zero (`Module.finrank ℝ E = 0`), `TauCeti.variationMeasure μ Ω u` is zero. -/
theorem variationMeasure_eq_zero_of_finrank_eq_zero (h0 : finrank ℝ E = 0)
    (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    variationMeasure μ Ω u = 0 := by
  have := finrank_zero_iff.mp h0
  by_cases h : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have := Ω.isOpen.locallyCompactSpace
    refine (eq_variationMeasure h.1 h.2 (ν := 0) fun U _ ↦ ?_).symm
    rw [FunLike.coe_zero, Pi.zero_apply, totalVariationOn_def]
    have hdiv0 (φ : 𝓓(U, E)) (x : E) : divergenceCLM φ x = 0 := by
      have hφ0 : (φ : E → E) = 0 := funext fun _ ↦ Subsingleton.elim _ _
      simp [divergenceCLM_apply, hφ0]
    simp [hdiv0]
  · exact variationMeasure_eq_zero_of_not h

end EquivarianceAndZeroDim

end TauCeti

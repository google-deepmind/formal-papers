module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic

import PaperLib.Geometry.MeasureTheory.RectifiableSlicing
import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Rectifiable Area and Coarea Formulas, Isometric Rigidity, and Graph Area

Building on `PaperLib.Geometry.MeasureTheory.TangentialDerivative`, we establish Federer's
weighted multiplicity and Banach-valued Bochner rectifiable area formulas, Federer's weighted
rectifiable coarea formula via `(1 ± ε)`-near-isometric Borel patch decompositions and
singular-value comparison, isometric tangential rigidity (`J^M_k f = 1` `μHE[k]`-almost everywhere
on `M` with `μHE[k]`-measure preservation), and the graphical hypersurface area formula for
Lipschitz functions `Φ : E → ℝ`.

## Main declarations

- `MeasureTheory.lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber`,
  `MeasureTheory.lintegral_approxTangentialJacobian_eq_lintegral_measure_fiber`,
  `MeasureTheory.euclideanHausdorffMeasure_image_eq_lintegral_approxTangentialJacobian`,
  `MeasureTheory.lintegral_image_eq_lintegral_approxTangentialJacobian_mul`,
  `MeasureTheory.integrableOn_image_iff_integrableOn_approxTangentialJacobian_smul`,
  `MeasureTheory.integral_image_eq_integral_approxTangentialJacobian_smul`
- `MeasureTheory.lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber`,
  `MeasureTheory.lintegral_approxTangentialCojacobian_eq_lintegral_measure_fiber`
- `MeasureTheory.euclideanHausdorffMeasure_image_eq_of_dist_eq`,
  `MeasureTheory.ae_approxTangentialJacobian_eq_one_of_dist_eq`,
  `MeasureTheory.ae_approxTangentialJacobian_eq_one_and_measure_image_of_dist_eq`,
  `MeasureTheory.euclideanHausdorffMeasure_lipschitzGraph_eq_lintegral`
-/

@[expose] public section

open Set Filter Metric Module Topology MeasureTheory Measure TauCeti
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Federer's Rectifiable Area Formula -/

section RectifiableAreaPrelims
private lemma measurableSet_subset_inter_preimage_singleton {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [T1Space F] [MeasurableSpace F] [BorelSpace F]
    {M S : Set E} (hMm : MeasurableSet M) (hSm : MeasurableSet S) (hSM : S ⊆ M)
    {f : E → F} (hf : ContinuousOn f M) (y : F) :
    MeasurableSet (S ∩ f ⁻¹' {y}) := by
  have heq : S ∩ f ⁻¹' {y} = Subtype.val '' (M.domRestrict f ⁻¹' {y}) ∩ S := by
    ext x; constructor
    · rintro ⟨hxS, hfx⟩; exact ⟨⟨⟨x, hSM hxS⟩, hfx, rfl⟩, hxS⟩
    · rintro ⟨⟨⟨_, _⟩, hw, rfl⟩, hxS⟩; exact ⟨hxS, hw⟩
  rw [heq]; exact ((MeasurableEmbedding.subtypeVal hMm).measurableSet_image.mpr
    ((measurableSet_singleton y).preimage
      (continuousOn_iff_continuous_domRestrict.mp hf).measurable)).inter hSm

private lemma tsum_indicator_fiber_of_injOn {E F : Type*} {M S : Set E} {f : E → F} (hSM : S ⊆ M)
    (hinj : InjOn f M) (y : F) :
    (∑' x : ↥(M ∩ f ⁻¹' {y}), S.indicator (1 : E → ℝ≥0∞) x) = (f '' S).indicator 1 y := by
  by_cases hy : y ∈ f '' S
  · rw [indicator_of_mem hy, Pi.one_apply]
    obtain ⟨x₀, hx₀S, rfl⟩ := hy
    rw [tsum_eq_single (⟨x₀, hSM hx₀S, rfl⟩ : ↥(M ∩ f ⁻¹' {f x₀}))]
    · exact indicator_of_mem hx₀S 1
    · intro z hz; exact False.elim (hz (Subtype.ext (hinj z.property.1 (hSM hx₀S) z.property.2)))
  · rw [indicator_of_notMem hy]
    have h0 (z : ↥(M ∩ f ⁻¹' {y})) : S.indicator (1 : E → ℝ≥0∞) z.val = 0 :=
      indicator_of_notMem (fun hzS ↦ hy ⟨z.val, hzS, z.property.2⟩) 1
    simp_rw [h0]; simp

private lemma aemeasurable_ofReal_approxTangentialJacobian {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {M : Set E} [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x))
      (μHE[k].restrict M) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (aemeasurable_approxTangentialJacobian hM hMm.nullMeasurableSet hf)
end RectifiableAreaPrelims

section RectifiableAreaFormula
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Federer's rectifiable area formula with multiplicity.** For Borel measurable countably
`k`-rectifiable `M ⊆ E` with locally finite `μHE[k].restrict M` measure, `K`-Lipschitz `f : E → F`
on `M`, and Borel measurable `g : E → ℝ≥0∞`, integrating `approxTangentialJacobian k f M x * g x`
over `M` with respect to `μHE[k]` equals integrating `∑' x : ↥(M ∩ f ⁻¹' {y}), g x` over `F`. -/
theorem lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) * g x ∂μHE[k] =
      ∫⁻ y : F, ∑' x : ↥(M ∩ f ⁻¹' {y}), g x ∂μHE[k] := by
  classical
  obtain ⟨B, φ, hBm, hLip_ex, _, hAnti, hBM, hdisj, hSm, hcov⟩ :=
    hM.exists_disjoint_nearIsometric_cover hMm.nullMeasurableSet (ε := 1 / 2)
      (by norm_num) (by norm_num)
  choose Kφ hLip using hLip_ex
  let S_all : Set E := ⋃ n, φ n '' B n; have hS_sub : S_all ⊆ M := iUnion_subset hBM
  rw [← lintegral_inter_add_sdiff _ M (MeasurableSet.iUnion hSm), inter_eq_right.mpr hS_sub,
    setLIntegral_measure_zero _ _ hcov, add_zero, lintegral_iUnion hSm hdisj]
  have hpiece (n : ℕ) :
      (∫⁻ x in φ n '' B n, ENNReal.ofReal (approxTangentialJacobian k f M x) * g x ∂μHE[k] =
        ∫⁻ y : F, ∑' x : ↥(φ n '' B n ∩ f ⁻¹' {y}), g x ∂μHE[k]) ∧
      AEMeasurable (fun y : F ↦ ∑' x : ↥(φ n '' B n ∩ f ⁻¹' {y}), g x) μHE[k] := by
    have hinj_n : InjOn (φ n) (B n) := injOn_iff_injective.mpr (hAnti n).injective
    have hfφ := hf.comp (hLip n).lipschitzOnWith (mapsTo_iff_image_subset.mpr (hBM n))
    obtain ⟨ψ, hLipψ, hψ_eq⟩ := hfφ.extend_finite_dimension
    have harea_φ := (hLip n).lintegral_image_eq_lintegral_normDet_fderiv_mul (hBm n) hinj_n
      (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x) * g x)
    rw [finrank_euclideanSpace_fin] at harea_φ
    have hae_u := ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM
      hMm.nullMeasurableSet hf (hBm n) (hLip n) (hAnti n) (hBM n) hLipψ hψ_eq.symm
    have hjac_congr :
        (∫⁻ u in B n, ENNReal.ofReal (fderiv ℝ (φ n) u).normDet *
            (ENNReal.ofReal (approxTangentialJacobian k f M (φ n u)) * g (φ n u))) =
          ∫⁻ u in B n, ENNReal.ofReal (fderiv ℝ ψ u).normDet * g (φ n u) := by
      refine setLIntegral_congr_fun_ae (hBm n) (hae_u.mono fun u hu huB ↦ ?_)
      obtain ⟨_, _, _, hrange, _, _, hchain, _, _, _⟩ := hu huB
      have hmult : (fderiv ℝ ψ u).normDet =
          approxTangentialJacobian k f M (φ n u) * (fderiv ℝ (φ n) u).normDet := by
        rw [hchain]
        change ((approxTangentialFDeriv k f M (φ n u)).toLinearMap ∘ₗ
          (fderiv ℝ (φ n) u).toLinearMap).normDet = _
        rw [LinearMap.normDet_comp]; refine congrArg (· * _) ?_
        exact congrArg (fun W : Submodule ℝ E ↦
          ((approxTangentialFDeriv k f M (φ n u)).comp W.subtypeL).normDet) hrange
      rw [← mul_assoc, ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _),
        mul_comm _ (approxTangentialJacobian _ _ _ _), ← hmult]
    have hmult_ψ := hLipψ.lintegral_normDet_fderiv_mul_eq_lintegral_tsum
      (hBm n).nullMeasurableSet (hg.comp (hLip n).continuous.measurable)
    have haem_ψ := hLipψ.aemeasurable_tsum_fiber
      (hBm n).nullMeasurableSet (hg.comp (hLip n).continuous.measurable)
    rw [finrank_euclideanSpace_fin] at hmult_ψ haem_ψ
    have hfib_eq : (fun y : F ↦ ∑' u : ↥(B n ∩ ψ ⁻¹' {y}), (g ∘ φ n) u) =
        fun y : F ↦ ∑' x : ↥(φ n '' B n ∩ f ⁻¹' {y}), g x := funext fun y ↦ by
      let e : ↥(B n ∩ ψ ⁻¹' {y}) ≃ ↥(φ n '' B n ∩ f ⁻¹' {y}) :=
        { toFun := fun u ↦ ⟨φ n u.val, ⟨u.val, u.property.1, rfl⟩,
            (hψ_eq u.property.1).trans (show ψ u.val = y from u.property.2)⟩
          invFun := fun x ↦ ⟨Function.invFunOn (φ n)
              (B n) x.val, Function.invFunOn_mem x.property.1,
            (hψ_eq (Function.invFunOn_mem x.property.1)).symm.trans
              ((congrArg f (Function.invFunOn_eq x.property.1)).trans (show f x.val =
                  y from x.property.2))⟩
          left_inv := fun u ↦ Subtype.ext (hinj_n.leftInvOn_invFunOn u.property.1)
          right_inv := fun x ↦ Subtype.ext (Function.invFunOn_eq x.property.1) }
      exact e.tsum_eq fun x ↦ g x.val
    rw [hfib_eq] at hmult_ψ haem_ψ
    exact ⟨harea_φ.trans (hjac_congr.trans hmult_ψ), haem_ψ⟩
  simp_rw [(hpiece _).1]; rw [← lintegral_tsum fun n ↦ (hpiece n).2]
  have hfN_null : μHE[k] (f '' (M \ S_all)) = 0 := nonpos_iff_eq_zero.mp <|
    ((hf.mono sdiff_subset).euclideanHausdorffMeasure_image_le k).trans_eq (by rw [hcov, mul_zero])
  refine lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hfN_null).mono fun y hy ↦ ?_)
  dsimp only
  have hsum_u : (∑' n, ∑' x : ↥(φ n '' B n ∩ f ⁻¹' {y}), g x) =
      ∑' x : ↥(S_all ∩ f ⁻¹' {y}), g x := by
    dsimp only [S_all]; rw [iUnion_inter, _root_.tsum_iUnion]
    exact fun i _ j _ hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
  rw [hsum_u]; refine tsum_congr_set_coe g ?_; ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨hxS, hfx⟩ ↦ ⟨hS_sub hxS, hfx⟩,
    fun ⟨hxM, hfx⟩ ↦ ⟨by_contra fun hxS ↦ hy ⟨x, ⟨hxM, hxS⟩, hfx⟩, hfx⟩⟩

/-- **Unweighted rectifiable multiplicity area formula.** Integrating `approxTangentialJacobian`
over `M` equals the `μHE[k]`-integral over `F` of `μHE[0] (M ∩ f ⁻¹' {y})`. -/
theorem lintegral_approxTangentialJacobian_eq_lintegral_measure_fiber {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] =
      ∫⁻ y : F, μHE[0] (M ∩ f ⁻¹' {y}) ∂μHE[k] := by
  have h1 := lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber hMm hM hf
    (g := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h1; rw [h1]; refine lintegral_congr fun y ↦ ?_
  rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
    Measure.count_apply
      (measurableSet_subset_inter_preimage_singleton hMm hMm Subset.rfl hf.continuousOn y),
    ENNReal.tsum_set_one]

private lemma restrict_map_withDensity_approxTangentialJacobian_eq {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hinj : InjOn f M) :
    Measure.map (M.domRestrict f)
        (comap (↑) ((μHE[k].restrict M).withDensity fun x ↦
          ENNReal.ofReal (approxTangentialJacobian k f M x))) =
      μHE[k].restrict (f '' M) := by
  have he := hf.continuousOn.measurableEmbedding hMm hinj
  have hc := MeasurableEmbedding.subtypeVal hMm
  ext t ht
  let r : Set E := ((↑) : M → E) '' (M.domRestrict f ⁻¹' t)
  have hr : MeasurableSet r := hc.measurableSet_image.mpr (he.measurable ht)
  have himg_r : f '' r = t ∩ f '' M := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, huM⟩, hut, rfl⟩, rfl⟩; exact ⟨hut, u, huM, rfl⟩
    · rintro ⟨hyt, u, huM, rfl⟩; exact ⟨u, ⟨⟨u, huM⟩, hyt, rfl⟩, rfl⟩
  rw [Measure.map_apply he.measurable ht,
    comap_apply _ hc.injective (fun _ h ↦ hc.measurableSet_image.mpr h) _ (he.measurable ht),
    withDensity_apply _ hr, Measure.restrict_apply ht, ← lintegral_indicator hr,
    show (∫⁻ x in M, r.indicator (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x)) x
      ∂μHE[k]) = ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) * r.indicator 1 x
      ∂μHE[k] from lintegral_congr fun x ↦ by by_cases hxr : x ∈ r <;> simp [hxr],
    lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber hMm hM hf
      (measurable_one.indicator hr),
    lintegral_congr (tsum_indicator_fiber_of_injOn (Subtype.coe_image_subset M _) hinj), himg_r,
    lintegral_indicator_one (ht.inter (hMm.image_of_continuousOn_injOn hf.continuousOn hinj))]

/-- **Injective rectifiable area formula.** When `f` is `K`-Lipschitz and injective on `M`,
`μHE[k] (f '' M) = ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k]`. -/
theorem euclideanHausdorffMeasure_image_eq_lintegral_approxTangentialJacobian {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hinj : InjOn f M) :
    μHE[k] (f '' M) = ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] := by
  have he := hf.continuousOn.measurableEmbedding hMm hinj
  have hc := MeasurableEmbedding.subtypeVal hMm
  have huniv := congrArg (· univ)
    (restrict_map_withDensity_approxTangentialJacobian_eq hMm hM hf hinj)
  simp only [Measure.restrict_apply_univ, Measure.map_apply he.measurable MeasurableSet.univ,
    preimage_univ] at huniv
  rw [← huniv,
    comap_apply _ hc.injective (fun _ h ↦ hc.measurableSet_image.mpr h) _ MeasurableSet.univ,
    Subtype.coe_image_univ, withDensity_apply _ hMm, Measure.restrict_restrict hMm, inter_self]

/-- **Weighted injective rectifiable `ℝ≥0∞` area formula.** -/
theorem lintegral_image_eq_lintegral_approxTangentialJacobian_mul {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hinj : InjOn f M) (g : F → ℝ≥0∞) :
    ∫⁻ y in f '' M, g y ∂μHE[k] =
      ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) * g (f x) ∂μHE[k] := by
  rw [← restrict_map_withDensity_approxTangentialJacobian_eq hMm hM hf hinj,
    (hf.continuousOn.measurableEmbedding hMm hinj).lintegral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := g)]
  rw [← (MeasurableEmbedding.subtypeVal hMm).lintegral_map, map_comap_subtypeVal hMm,
    restrict_withDensity hMm, Measure.restrict_restrict hMm, inter_self,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (aemeasurable_ofReal_approxTangentialJacobian hMm hM hf)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; rfl

/-- **Banach-valued Bochner area integrability transfer on rectifiable sets.** When `f` is
`K`-Lipschitz and injective on `M`, `h : F → V` is `μHE[k]`-Bochner integrable on `f '' M` if and
only if `x ↦ approxTangentialJacobian k f M x • h (f x)` is `μHE[k]`-Bochner integrable on `M`. -/
theorem integrableOn_image_iff_integrableOn_approxTangentialJacobian_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hinj : InjOn f M) (h : F → V) :
    IntegrableOn h (f '' M) μHE[k] ↔
      IntegrableOn (fun x ↦ approxTangentialJacobian k f M x • h (f x)) M μHE[k] := by
  rw [IntegrableOn, ← restrict_map_withDensity_approxTangentialJacobian_eq hMm hM hf hinj,
    (hf.continuousOn.measurableEmbedding hMm hinj).integrable_map_iff]
  simp only [domRestrict_eq, ← Function.comp_assoc]
  rw [← (MeasurableEmbedding.subtypeVal hMm).integrable_map_iff, map_comap_subtypeVal hMm,
    restrict_withDensity hMm, Measure.restrict_restrict hMm, inter_self,
    integrable_withDensity_iff_integrable_smul₀'
      (aemeasurable_ofReal_approxTangentialJacobian hMm hM hf)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (approxTangentialJacobian_nonneg k f M _),
    Function.comp_apply, IntegrableOn]

/-- **Banach-valued Bochner rectifiable area formula.** When `f` is `K`-Lipschitz and injective on
`M`, `∫ y in f '' M, h y ∂μHE[k] = ∫ x in M, approxTangentialJacobian k f M x • h (f x) ∂μHE[k]`. -/
theorem integral_image_eq_integral_approxTangentialJacobian_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hinj : InjOn f M) (h : F → V) :
    ∫ y in f '' M, h y ∂μHE[k] =
      ∫ x in M, approxTangentialJacobian k f M x • h (f x) ∂μHE[k] := by
  rw [← restrict_map_withDensity_approxTangentialJacobian_eq hMm hM hf hinj,
    (hf.continuousOn.measurableEmbedding hMm hinj).integral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := h)]
  rw [← (MeasurableEmbedding.subtypeVal hMm).integral_map, map_comap_subtypeVal hMm,
    restrict_withDensity hMm, Measure.restrict_restrict hMm, inter_self,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_ofReal_approxTangentialJacobian hMm hM hf)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (approxTangentialJacobian_nonneg k f M _)]

end RectifiableAreaFormula

/-! ### Part 2: Federer's Rectifiable Coarea Formula -/

section RectifiableCoareaHelpers

private lemma setLIntegral_image_euclideanHausdorffMeasure_le {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {d : ℕ} {A : Set X} (hAm : MeasurableSet A) {ψ : X → Y} {K : ℝ≥0}
    (hLip : LipschitzOnWith K ψ A) (he : MeasurableEmbedding (A.domRestrict ψ)) (g : Y → ℝ≥0∞) :
    ∫⁻ y in ψ '' A, g y ∂μHE[d] ≤ (K : ℝ≥0∞) ^ d * ∫⁻ u in A, g (ψ u) ∂μHE[d] := by
  let ν₂ : Measure Y := Measure.map (A.domRestrict ψ) (comap (↑) (μHE[d].restrict A))
  have hc := MeasurableEmbedding.subtypeVal hAm
  have hle_meas : μHE[d].restrict (ψ '' A) ≤ ((K : ℝ≥0∞) ^ d) • ν₂ := Measure.le_iff.mpr fun t ht ↦
    by
    let U : Set X := ((↑) : A → X) '' (A.domRestrict ψ ⁻¹' t)
    have hUm : MeasurableSet U := hc.measurableSet_image.mpr (he.measurable ht)
    have himg : ψ '' U = t ∩ ψ '' A := by
      ext y; constructor
      · rintro ⟨_, ⟨⟨u, huA⟩, hut, rfl⟩, rfl⟩; exact ⟨hut, u, huA, rfl⟩
      · rintro ⟨hyt, u, huA, rfl⟩; exact ⟨u, ⟨⟨u, huA⟩, hyt, rfl⟩, rfl⟩
    rw [Measure.restrict_apply ht, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply he.measurable ht,
      comap_apply _ hc.injective (fun _ h ↦ hc.measurableSet_image.mpr h) _ (he.measurable ht),
      Measure.restrict_apply hUm, inter_eq_left.mpr (Subtype.coe_image_subset A _), ← himg]
    exact (hLip.mono (Subtype.coe_image_subset A _)).euclideanHausdorffMeasure_image_le d
  refine (lintegral_mono' hle_meas le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul, he.lintegral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := g)]
  rw [← hc.lintegral_map, map_comap_subtypeVal hAm, Measure.restrict_restrict hAm, inter_self]

private lemma normDet_le_mul_of_norm_apply_le {U₁ V₁ V₂ : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [FiniteDimensional ℝ U₁]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {A : U₁ →ₗ[ℝ] V₁} {B : U₁ →ₗ[ℝ] V₂} {c : ℝ} (h : ∀ x, ‖B x‖ ≤ c * ‖A x‖) :
    B.normDet ≤ c ^ finrank ℝ U₁ * A.normDet := by
  rw [LinearMap.normDet_eq_prod_singularValues, LinearMap.normDet_eq_prod_singularValues]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ B.singularValues_nonneg i) fun i _ ↦
    LinearMap.singularValues_le_mul_of_norm_apply_le h i).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma cojacobian_and_jacobian_comp_bounds {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {P : Submodule ℝ E} (L : E →L[ℝ] F) (T : EuclideanSpace ℝ (Fin k) →L[ℝ] E)
    (hT_inj : Function.Injective T) (hT_range : LinearMap.range T.toLinearMap = P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hlower : ∀ v, a * ‖v‖ ≤ ‖T v‖) (hupper : ∀ v, ‖T v‖ ≤ b * ‖v‖) :
    a ^ finrank ℝ F * ((L.comp P.subtypeL).adjoint).normDet ≤ ((L.comp T).adjoint).normDet ∧
      ((L.comp T).adjoint).normDet ≤ b ^ finrank ℝ F * ((L.comp P.subtypeL).adjoint).normDet ∧
      a ^ k ≤ T.normDet ∧ T.normDet ≤ b ^ k := by
  let T₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] P := T.codRestrict P fun v ↦ hT_range ▸ ⟨v, rfl⟩
  have hT₀_surj : Function.Surjective T₀ := fun ⟨y, hy⟩ ↦ by
    rw [← hT_range] at hy; obtain ⟨v, hv⟩ := hy; exact ⟨v, Subtype.ext hv⟩
  let e₀ : EuclideanSpace ℝ (Fin k) ≃L[ℝ] P := (LinearEquiv.ofBijective T₀.toLinearMap
    ⟨fun u v h ↦ hT_inj (congrArg P.subtypeL h), hT₀_surj⟩).toContinuousLinearEquiv
  let S : P →L[ℝ] F := L.comp P.subtypeL
  have hup_T₀ : ‖T₀‖ ≤ b := ContinuousLinearMap.opNorm_le_bound T₀ hb hupper
  have hup_inv : ‖e₀.symm.toContinuousLinearMap‖ ≤ a⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le) fun w ↦ by
      rw [inv_mul_eq_div, le_div_iff₀' ha]
      have h := hlower (e₀.symm w)
      have heq : T (e₀.symm w) = P.subtypeL (e₀ (e₀.symm w)) := rfl
      rwa [heq, e₀.apply_symm_apply] at h
  have h1 : ((L.comp T).adjoint).normDet ≤ b ^ finrank ℝ F * S.adjoint.normDet :=
    normDet_le_mul_of_norm_apply_le fun y ↦ by
      simp only [show L.comp T = S.comp T₀ from rfl, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
      exact (T₀.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by rwa [LinearIsometryEquiv.norm_map]) (norm_nonneg _))
  have h2 : a ^ finrank ℝ F * S.adjoint.normDet ≤ ((L.comp T).adjoint).normDet := by
    have hS_eq : S = (L.comp T).comp e₀.symm.toContinuousLinearMap := by
      ext w; exact (congrArg S (e₀.apply_symm_apply w : T₀ (e₀.symm w) = w)).symm
    have hinv_le : S.adjoint.normDet ≤ (a⁻¹) ^ finrank ℝ F * ((L.comp T).adjoint).normDet := by
      conv_lhs => rw [hS_eq]
      refine normDet_le_mul_of_norm_apply_le fun y ↦ ?_
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply]
      exact (e₀.symm.toContinuousLinearMap.adjoint.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by rwa [LinearIsometryEquiv.norm_map]) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hinv_le (pow_nonneg ha.le _)).trans_eq
      (by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul])
  have h3 : T.normDet ≤ b ^ k := by
    simpa [finrank_euclideanSpace_fin] using normDet_le_mul_of_norm_apply_le
      (A := LinearMap.id) (B := T.toLinearMap) fun v ↦ by simpa using hupper v
  have h4 : a ^ k ≤ T.normDet := by
    have h := normDet_le_mul_of_norm_apply_le (A := T.toLinearMap) (B := LinearMap.id) (c := a⁻¹)
      fun v ↦ by rw [LinearMap.id_apply, inv_mul_eq_div, le_div_iff₀' ha]; exact hlower v
    rw [LinearMap.normDet_id, finrank_euclideanSpace_fin] at h
    calc a ^ k = a ^ k * 1 := (mul_one _).symm
      _ ≤ a ^ k * ((a⁻¹) ^ k * T.normDet) := mul_le_mul_of_nonneg_left h (pow_nonneg ha.le k)
      _ = T.normDet := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul]
  exact ⟨h2, h1, h4, h3⟩

private lemma aemeasurable_setLIntegral_fiber_on_patch {E F : Type*}
    [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {k : ℕ} (hdim : finrank ℝ F ≤ k)
    {G : Set (EuclideanSpace ℝ (Fin k))} (hGm : MeasurableSet G)
    {ψ : EuclideanSpace ℝ (Fin k) → E} {Kψ : ℝ≥0} (hLipψ : LipschitzWith Kψ ψ)
    {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f (ψ '' G)) {g : E → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun y : F ↦
      ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F]) volume := by
  set d := k - finrank ℝ F
  refine Measurable.ennreal_induction ?_ ?_ ?_ hg
  · intro c t ht
    simp_rw [lintegral_indicator ht, Measure.restrict_restrict ht, lintegral_const,
      Measure.restrict_apply_univ]
    have hset (y : F) : t ∩ ((ψ '' G) ∩ f ⁻¹' {y}) = (ψ '' (G ∩ ψ ⁻¹' t)) ∩ f ⁻¹' {y} := by
      ext x; constructor
      · rintro ⟨hxt, ⟨u, huG, rfl⟩, hfx⟩; exact ⟨⟨u, ⟨huG, hxt⟩, rfl⟩, hfx⟩
      · rintro ⟨⟨u, ⟨huG, hxt⟩, rfl⟩, hfx⟩
        have hxt' : ψ u ∈ t := hxt; exact ⟨hxt', ⟨u, huG, rfl⟩, hfx⟩
    simp_rw [hset]
    let Gt : Set (EuclideanSpace ℝ (Fin k)) := G ∩ ψ ⁻¹' t
    obtain ⟨U, hUGt, hU_sc, hU_ae⟩ :=
      ((hGm.inter (ht.preimage hLipψ.continuous.measurable)).nullMeasurableSet
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))).exists_isSigmaCompact_subset_ae_eq
    have hnull_k : μHE[k] ((ψ '' Gt) \ (ψ '' U)) = 0 := by
      have hdiff_sub : (ψ '' Gt) \ (ψ '' U) ⊆ ψ '' (Gt \ U) := by
        rintro _ ⟨⟨u, huGt, rfl⟩, hxU⟩; exact ⟨u, ⟨huGt, fun huU ↦ hxU ⟨u, huU, rfl⟩⟩, rfl⟩
      refine measure_mono_null hdiff_sub (nonpos_iff_eq_zero.mp ?_)
      have hle := (hLipψ.lipschitzOnWith (s := Gt \ U)).euclideanHausdorffMeasure_image_le k
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, (ae_eq_set.mp hU_ae).2, mul_zero]
        at hle
    have hnull_H : μH[finrank ℝ F + (d : ℝ)] ((ψ '' Gt) \ (ψ '' U)) = 0 := by
      rw [show finrank ℝ F + (d : ℝ) = (k : ℝ) from mod_cast Nat.add_sub_of_le hdim]
      exact Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hnull_k
    simp only [euclideanHausdorffMeasure_def, _root_.smul_apply]
    exact (((hf.mono (image_mono inter_subset_left)).aemeasurable_hausdorffMeasure_inter_preimage
      volume (image_mono hUGt) (hU_sc.image hLipψ.continuous) hnull_H).const_smul _).const_mul c
  · intro _ _ _ hg₁ _ ih₁ ih₂; simp_rw [Pi.add_apply, lintegral_add_left hg₁]; exact ih₁.add ih₂
  · intro _ hgn hmono ih; simp_rw [lintegral_iSup hgn hmono]; exact AEMeasurable.iSup ih

end RectifiableCoareaHelpers

section RectifiableCoareaFormula
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma fiber_setLIntegral_distortion_bounds {k d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin k))} (hGm : MeasurableSet G)
    {ψ : EuclideanSpace ℝ (Fin k) → E} {Kψ ε : ℝ≥0} (hLip_glob : LipschitzWith Kψ ψ)
    (hLip_on : LipschitzOnWith (1 + ε) ψ G) (hAnti : AntilipschitzWith (1 - ε)⁻¹ (G.domRestrict ψ))
    {f : E → F} {Φ : EuclideanSpace ℝ (Fin k) → F} {KΦ : ℝ≥0} (hLipΦ : LipschitzWith KΦ Φ)
    (hΦ_eq : EqOn (f ∘ ψ) Φ G) (g : E → ℝ≥0∞) (y : F) :
    ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[d] ≤
        (((1 + ε : ℝ≥0) : ℝ≥0∞) ^ d) * ∫⁻ u in G ∩ Φ ⁻¹' {y}, (g ∘ ψ) u ∂μHE[d] ∧
      ∫⁻ u in G ∩ Φ ⁻¹' {y}, (g ∘ ψ) u ∂μHE[d] ≤
        ((((1 - ε : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d) * ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[d] := by
  have hinj : InjOn ψ G := injOn_iff_injective.mpr hAnti.injective
  let A_y := G ∩ Φ ⁻¹' {y}
  have hAy_m : MeasurableSet A_y :=
    hGm.inter ((measurableSet_singleton y).preimage hLipΦ.continuous.measurable)
  have himg_Ay : ψ '' A_y = (ψ '' G) ∩ f ⁻¹' {y} := by
    ext x; constructor
    · rintro ⟨u, ⟨huG, huΦ⟩, rfl⟩
      exact ⟨⟨u, huG, rfl⟩, (hΦ_eq huG).trans (show Φ u = y from huΦ)⟩
    · rintro ⟨⟨u, huG, rfl⟩, hfx⟩
      exact ⟨u, ⟨huG, (hΦ_eq huG).symm.trans (show f (ψ u) = y from hfx)⟩, rfl⟩
  have hfwd := setLIntegral_image_euclideanHausdorffMeasure_le (d := d) hAy_m
    (hLip_on.mono inter_subset_left)
    (hLip_glob.continuous.continuousOn.measurableEmbedding hAy_m
      (hinj.mono inter_subset_left)) g
  rw [himg_Ay] at hfwd
  rcases A_y.eq_empty_or_nonempty with hemp | hne_Ay
  · simp [A_y] at hemp; simp [A_y, hemp, ← himg_Ay]
  have _ : Nonempty (EuclideanSpace ℝ (Fin k)) := ⟨hne_Ay.some⟩
  let B_y := (ψ '' G) ∩ f ⁻¹' {y}
  have hBy_m : MeasurableSet B_y := by
    rw [show B_y = ψ '' A_y from himg_Ay.symm]
    exact hAy_m.image_of_continuousOn_injOn hLip_glob.continuous.continuousOn
      (hinj.mono inter_subset_left)
  let invψ := Function.invFunOn ψ G
  have hinv_lip : LipschitzOnWith (1 - ε)⁻¹ invψ B_y :=
    (lipschitzOnWith_iff_restrict.mpr (hAnti.to_rightInvOn'
      (fun _ hz ↦ Function.invFunOn_mem hz) fun _ hz ↦ Function.invFunOn_eq hz)).mono
      inter_subset_left
  have hinv_inj : InjOn invψ B_y := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 : ψ (invψ x₁) = x₁ := Function.invFunOn_eq hx₁.1
    have h2 : ψ (invψ x₂) = x₂ := Function.invFunOn_eq hx₂.1
    rw [← h1, ← h2, heq]
  have hrev := setLIntegral_image_euclideanHausdorffMeasure_le (d := d) hBy_m hinv_lip
    (hinv_lip.continuousOn.measurableEmbedding hBy_m hinv_inj) (g ∘ ψ)
  have himg_By : invψ '' B_y = A_y := by
    rw [show B_y = ψ '' A_y from himg_Ay.symm]
    exact hinj.leftInvOn_invFunOn.image_image' inter_subset_left
  have hcongr_By : ∫⁻ x in B_y, (g ∘ ψ) (invψ x) ∂μHE[d] = ∫⁻ x in B_y, g x ∂μHE[d] :=
    setLIntegral_congr_fun hBy_m fun x hx ↦ congrArg g (Function.invFunOn_eq hx.1)
  rw [himg_By, hcongr_By] at hrev
  exact ⟨hfwd, hrev⟩

private lemma patch_coarea_distortion_bounds {k : ℕ} (hdim : finrank ℝ F ≤ k) {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {g : E → ℝ≥0∞} (hg : Measurable g) {ε : ℝ≥0} (hε1 : ε < 1)
    {G : Set (EuclideanSpace ℝ (Fin k))} (hGm : MeasurableSet G)
    {ψ : EuclideanSpace ℝ (Fin k) → E} {Kψ : ℝ≥0} (hLip_glob : LipschitzWith Kψ ψ)
    (hLip_on : LipschitzOnWith (1 + ε) ψ G) (hAnti : AntilipschitzWith (1 - ε)⁻¹ (G.domRestrict ψ))
    (hGM : ψ '' G ⊆ M) :
    let τ : ℝ≥0∞ := (((1 + ε) * (1 - ε)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 * k)
    ∫⁻ x in ψ '' G, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] ≤
        τ * ∫⁻ y : F, ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F] ∧
      ∫⁻ y : F, ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F] ≤
        τ * ∫⁻ x in ψ '' G, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] := by
  set m := finrank ℝ F; set d := k - m; set r : ℝ≥0 := (1 + ε) * (1 - ε)⁻¹
  have h1mε_pos : (0 : ℝ) < ((1 - ε : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hε1)
  have h1pε_pos : (0 : ℝ) < ((1 + ε : ℝ≥0) : ℝ) := by positivity
  have hr_ge : (1 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ r by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_inv,
        le_mul_inv_iff₀ h1mε_pos, NNReal.coe_sub hε1.le, NNReal.coe_add, NNReal.coe_one]
      linarith [NNReal.coe_nonneg ε])
  have hinj : InjOn ψ G := injOn_iff_injective.mpr hAnti.injective
  obtain ⟨Φ, hLipΦ, hΦ_eq⟩ :=
    (hf.comp hLip_glob.lipschitzOnWith (mapsTo_iff_image_subset.mpr hGM)).extend_finite_dimension
  have hcoarea_Φ := hLipΦ.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hGm.nullMeasurableSet (hg.comp hLip_glob.continuous.measurable).aemeasurable
  have harea_ψ := hLip_glob.lintegral_image_eq_lintegral_normDet_fderiv_mul hGm hinj
    (fun x ↦ ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x)
  rw [finrank_euclideanSpace_fin] at hcoarea_Φ harea_ψ
  have hae_u := ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM
    hMm.nullMeasurableSet hf hGm hLip_glob hAnti hGM hLipΦ hΦ_eq.symm
  have hd1_G : ∀ᵐ u ∂volume, u ∈ G →
      Tendsto (fun ρ ↦ volume (G ∩ closedBall u ρ) / volume (closedBall u ρ)) (𝓝[>] 0) (𝓝 1) := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ by obtain ⟨huG, hnot⟩ := not_imp.mp hu; exact ⟨hnot, huG⟩)
      (nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq
        (ae_iff.mp (Besicovitch.ae_tendsto_measure_inter_div volume G))))
  let c₁ : ℝ≥0∞ := ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k * (((1 - ε : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m
  let c₂ : ℝ≥0∞ := ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ m * (((1 - ε : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k
  have hae_bounds : ∀ᵐ u ∂volume, u ∈ G →
      ENNReal.ofReal (fderiv ℝ ψ u).normDet *
          ENNReal.ofReal (approxTangentialCojacobian k f M (ψ u)) ≤
        c₁ * ENNReal.ofReal (fderiv ℝ Φ u).adjoint.normDet ∧
      ENNReal.ofReal (fderiv ℝ Φ u).adjoint.normDet ≤
        c₂ * (ENNReal.ofReal (fderiv ℝ ψ u).normDet *
          ENNReal.ofReal (approxTangentialCojacobian k f M (ψ u))) := by
    filter_upwards [hae_u, hd1_G] with u hu hd1 huG
    obtain ⟨hdψ, _, hinjT, hrange, _, _, hchain, _, _, _⟩ := hu huG
    have hup (v : EuclideanSpace ℝ (Fin k)) : ‖fderiv ℝ ψ u v‖ ≤ ((1 + ε : ℝ≥0) : ℝ) * ‖v‖ := by
      simpa using norm_fderivWithin_le_mul_of_density_one (hd1 huG) h1pε_pos.le
        (hasFDerivAt_id u).hasFDerivWithinAt hdψ.hasFDerivAt.hasFDerivWithinAt
        (fun w hw ↦ by simpa only [dist_eq_norm, id_eq] using hLip_on.dist_le_mul w hw u huG) v
    have hlow (v : EuclideanSpace ℝ (Fin k)) : ((1 - ε : ℝ≥0) : ℝ) * ‖v‖ ≤ ‖fderiv ℝ ψ u v‖ := by
      have h := norm_fderivWithin_le_mul_of_density_one (hd1 huG) (inv_nonneg.mpr h1mε_pos.le)
        hdψ.hasFDerivAt.hasFDerivWithinAt (hasFDerivAt_id u).hasFDerivWithinAt
        (fun w hw ↦ by
          simpa only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm, id_eq, NNReal.coe_inv]
            using hAnti.le_mul_dist ⟨w, hw⟩ ⟨u, huG⟩) v
      simp only [ContinuousLinearMap.id_apply] at h
      rwa [inv_mul_eq_div, le_div_iff₀' h1mε_pos] at h
    obtain ⟨hc_low, hc_high, hJ_low, hJ_high⟩ := cojacobian_and_jacobian_comp_bounds
      (approxTangentialFDeriv k f M (ψ u)) (fderiv ℝ ψ u) hinjT hrange
      h1mε_pos h1pε_pos.le hlow hup
    rw [← hchain, ← approxTangentialCojacobian_def] at hc_low hc_high
    have hcoj_le : approxTangentialCojacobian k f M (ψ u) ≤
        ((1 - ε : ℝ≥0) : ℝ)⁻¹ ^ m * (fderiv ℝ Φ u).adjoint.normDet := by
      rw [inv_pow]; exact (le_inv_mul_iff₀ (pow_pos h1mε_pos m)).mpr hc_low
    have h1 : (fderiv ℝ ψ u).normDet * approxTangentialCojacobian k f M (ψ u) ≤
        ((1 + ε : ℝ≥0) : ℝ) ^ k * (((1 - ε : ℝ≥0) : ℝ)⁻¹ ^ m * (fderiv ℝ Φ u).adjoint.normDet) :=
      mul_le_mul hJ_high hcoj_le (approxTangentialCojacobian_nonneg _ _ _ _) (by positivity)
    have h2 : (fderiv ℝ Φ u).adjoint.normDet ≤ ((1 + ε : ℝ≥0) : ℝ) ^ m *
        (((1 - ε : ℝ≥0) : ℝ)⁻¹ ^ k *
          ((fderiv ℝ ψ u).normDet * approxTangentialCojacobian k f M (ψ u))) := by
      have hJ_one : 1 ≤ ((1 - ε : ℝ≥0) : ℝ)⁻¹ ^ k * (fderiv ℝ ψ u).normDet := by
        rw [inv_pow]; exact (one_le_inv_mul₀ (pow_pos h1mε_pos k)).mpr hJ_low
      calc (fderiv ℝ Φ u).adjoint.normDet
          ≤ ((1 + ε : ℝ≥0) : ℝ) ^ m * (1 * approxTangentialCojacobian k f M (ψ u)) := by
            simpa only [one_mul] using hc_high
        _ ≤ ((1 + ε : ℝ≥0) : ℝ) ^ m * ((((1 - ε : ℝ≥0) : ℝ)⁻¹ ^ k * (fderiv ℝ ψ u).normDet) *
              approxTangentialCojacobian k f M (ψ u)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hJ_one (approxTangentialCojacobian_nonneg _ _ _ _))
              (by positivity)
        _ = _ := by ring
    refine ⟨?_, ?_⟩
    · have he1 := ENNReal.ofReal_le_ofReal h1
      rwa [ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
        ENNReal.ofReal_coe_nnreal, ← mul_assoc] at he1
    · have he2 := ENNReal.ofReal_le_ofReal h2
      rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
        ENNReal.ofReal_coe_nnreal, ← mul_assoc] at he2
  have hfib_bounds (y : F) := fiber_setLIntegral_distortion_bounds (d := d) hGm hLip_glob
    hLip_on hAnti hLipΦ hΦ_eq g y
  have hpow1 : c₁ * ((((1 - ε : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d) ≤ (r : ℝ≥0∞) ^ (2 * k) := by
    dsimp only [c₁]; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hdim, ← mul_pow]
    exact pow_le_pow_right hr_ge (by omega)
  have hpow2 : (((1 + ε : ℝ≥0) : ℝ≥0∞) ^ d) * c₂ ≤ (r : ℝ≥0∞) ^ (2 * k) := by
    dsimp only [c₂]; rw [← mul_assoc, ← pow_add, add_comm d m, Nat.add_sub_of_le hdim, ← mul_pow]
    exact pow_le_pow_right hr_ge (by omega)
  have hc1_fin : c₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hc2_fin : c₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  refine ⟨?_, ?_⟩
  · rw [harea_ψ]
    calc ∫⁻ u in G, ENNReal.ofReal (fderiv ℝ ψ u).normDet *
            (ENNReal.ofReal (approxTangentialCojacobian k f M (ψ u)) * g (ψ u))
        ≤ ∫⁻ u in G, c₁ * (ENNReal.ofReal (fderiv ℝ Φ u).adjoint.normDet * (g ∘ ψ) u) :=
          setLIntegral_mono_ae' hGm (hae_bounds.mono fun u hu huG ↦ by
            rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hu huG).1 zero_le)
      _ = c₁ * ∫⁻ y : F, ∫⁻ u in G ∩ Φ ⁻¹' {y}, (g ∘ ψ) u ∂μHE[d] := by
          rw [lintegral_const_mul' c₁ _ hc1_fin, hcoarea_Φ]
      _ ≤ c₁ * ((((1 - ε : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d *
            ∫⁻ y : F, ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[d]) := by
          gcongr; rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
          exact lintegral_mono fun y ↦ (hfib_bounds y).2
      _ ≤ (r : ℝ≥0∞) ^ (2 * k) * ∫⁻ y : F, ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[d] := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow1 zero_le
  · calc ∫⁻ y : F, ∫⁻ x in (ψ '' G) ∩ f ⁻¹' {y}, g x ∂μHE[d]
        ≤ (((1 + ε : ℝ≥0) : ℝ≥0∞) ^ d) * ∫⁻ y : F, ∫⁻ u in G ∩ Φ ⁻¹' {y}, (g ∘ ψ) u ∂μHE[d] := by
          rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
          exact lintegral_mono fun y ↦ (hfib_bounds y).1
      _ = (((1 + ε : ℝ≥0) : ℝ≥0∞) ^ d) *
            ∫⁻ u in G, ENNReal.ofReal (fderiv ℝ Φ u).adjoint.normDet * (g ∘ ψ) u := by
          rw [hcoarea_Φ]
      _ ≤ (((1 + ε : ℝ≥0) : ℝ≥0∞) ^ d) * (c₂ * ∫⁻ u in G, ENNReal.ofReal (fderiv ℝ ψ u).normDet *
            (ENNReal.ofReal (approxTangentialCojacobian k f M (ψ u)) * g (ψ u))) := by
          gcongr; rw [← lintegral_const_mul' c₂ _ hc2_fin]
          refine setLIntegral_mono_ae' hGm (hae_bounds.mono fun u hu huG ↦ ?_)
          simpa only [Function.comp_apply, mul_assoc] using
            mul_le_mul_of_nonneg_right (hu huG).2 (zero_le : 0 ≤ g (ψ u))
      _ ≤ (r : ℝ≥0∞) ^ (2 * k) *
            ∫⁻ x in ψ '' G, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] := by
          rw [← harea_ψ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow2 zero_le

private lemma coarea_distortion_bounds {k : ℕ} (hdim : finrank ℝ F ≤ k) {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {g : E → ℝ≥0∞} (hg : Measurable g) {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let τ : ℝ≥0∞ := (((1 + ε) * (1 - ε)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 * k)
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] ≤
        τ * ∫⁻ y : F, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F] ∧
      ∫⁻ y : F, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F] ≤
        τ * ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] := by
  classical
  set d := k - finrank ℝ F
  obtain ⟨G, ψ, hGm, hLip_ex, hLip_on, hAnti, hGM, hdisj, hSm, hcov⟩ :=
    hM.exists_disjoint_nearIsometric_cover hMm.nullMeasurableSet hε0 hε1
  choose Kψ hLip_glob using hLip_ex
  let S_all : Set E := ⋃ n, ψ n '' G n
  have hS_all_m : MeasurableSet S_all := MeasurableSet.iUnion hSm
  have hS_sub : S_all ⊆ M := iUnion_subset hGM
  have hN_fib : ∀ᵐ y : F, μHE[d] ((M \ S_all) ∩ f ⁻¹' {y}) = 0 :=
    (hf.mono sdiff_subset).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero volume
      (by rw [Nat.add_sub_of_le hdim]; exact hcov)
  have hlhs : ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] =
      ∑' n, ∫⁻ x in ψ n '' G n, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] :=
    by
    rw [← lintegral_inter_add_sdiff _ M hS_all_m, inter_eq_right.mpr hS_sub,
      setLIntegral_measure_zero _ _ hcov, add_zero, lintegral_iUnion hSm hdisj]
  have hrhs : (∫⁻ y : F, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[d]) =
      ∑' n, ∫⁻ y : F, ∫⁻ x in (ψ n '' G n) ∩ f ⁻¹' {y}, g x ∂μHE[d] := by
    rw [← lintegral_tsum fun n ↦
      aemeasurable_setLIntegral_fiber_on_patch hdim (hGm n) (hLip_glob n) (hf.mono (hGM n)) hg]
    refine lintegral_congr_ae (hN_fib.mono fun y hy ↦ ?_); dsimp only
    have hpart : M ∩ f ⁻¹' {y} = (S_all ∩ f ⁻¹' {y}) ∪ ((M \ S_all) ∩ f ⁻¹' {y}) := by
      ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hxM, hfx⟩ ↦
        if hxS : x ∈ S_all then Or.inl ⟨hxS, hfx⟩ else Or.inr ⟨⟨hxM, hxS⟩, hfx⟩,
        fun h ↦ h.elim (fun ⟨hxS, hfx⟩ ↦ ⟨hS_sub hxS, hfx⟩) fun ⟨⟨hxM, _⟩, hfx⟩ ↦ ⟨hxM, hfx⟩⟩
    rw [hpart, lintegral_union
      (measurableSet_subset_inter_preimage_singleton hMm (hMm.diff hS_all_m) sdiff_subset
        hf.continuousOn y)
      (by exact Set.disjoint_left.mpr fun _ hxS hxN ↦ hxN.1.2 hxS.1),
      setLIntegral_measure_zero _ _ hy, add_zero]
    dsimp only [S_all]; rw [iUnion_inter, lintegral_iUnion
      (fun n ↦ measurableSet_subset_inter_preimage_singleton hMm (hSm n) (hGM n)
        hf.continuousOn y)
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left]
  have hpiece (n : ℕ) := patch_coarea_distortion_bounds hdim hMm hM hf hg hε1 (hGm n)
    (hLip_glob n) (hLip_on n) (hAnti n) (hGM n)
  exact ⟨by rw [hlhs, hrhs, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun n ↦ (hpiece n).1,
    by rw [hrhs, hlhs, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun n ↦ (hpiece n).2⟩

/-- **Federer's rectifiable coarea formula.** Let `finrank ℝ F ≤ k`, let `M ⊆ E` be a Borel
measurable countably `k`-rectifiable set with locally finite `μHE[k].restrict M` measure, and let
`f : E → F` be `K`-Lipschitz on `M`. Then for every Borel measurable `g : E → ℝ≥0∞`,
`∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] =
∫⁻ y : F, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F]`. -/
theorem lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber
    {k : ℕ} (hdim : finrank ℝ F ≤ k) {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) * g x ∂μHE[k] =
      ∫⁻ y : F, ∫⁻ x in M ∩ f ⁻¹' {y}, g x ∂μHE[k - finrank ℝ F] := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹ / 2
  have hε0 (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n < 1 := (div_le_div_of_nonneg_right
    (inv_le_one_of_one_le₀ le_add_self) (by norm_num)).trans_lt (by norm_num)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).div_const 2
  let τ : ℕ → ℝ≥0∞ := fun n ↦ (((1 + ε n) * (1 - ε n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 * k)
  have hτ_lim : Tendsto τ atTop (𝓝 1) := by
    have hnn : Tendsto (fun n ↦ (1 + ε n) * (1 - ε n)⁻¹) atTop (𝓝 ((1 + 0) * (1 - 0)⁻¹)) :=
      (tendsto_const_nhds.add hε_lim).mul ((tendsto_const_nhds.sub hε_lim).inv₀ (by simp))
    simpa [τ, Function.comp_def] using ((ENNReal.continuous_pow (2 * k)).tendsto _).comp
      ((ENNReal.continuous_coe.tendsto _).comp hnn)
  have hbounds (n : ℕ) := coarea_distortion_bounds hdim hMm hM hf hg (hε0 n) (hε1 n)
  have hle_lim {A B : ℝ≥0∞} (hAB : ∀ n, A ≤ τ n * B) : A ≤ B := by
    rcases eq_or_ne B ⊤ with rfl | hB_top; · exact le_top
    have hlim := ENNReal.Tendsto.mul_const hτ_lim (Or.inr hB_top)
    rw [one_mul] at hlim; exact ge_of_tendsto' hlim hAB
  exact le_antisymm (hle_lim fun n ↦ (hbounds n).1) (hle_lim fun n ↦ (hbounds n).2)

/-- **Unweighted rectifiable coarea formula.** Integrating `approxTangentialCojacobian` over `M`
equals the Lebesgue integral over `F` of `μHE[k - finrank ℝ F] (M ∩ f ⁻¹' {y})`. -/
theorem lintegral_approxTangentialCojacobian_eq_lintegral_measure_fiber
    {k : ℕ} (hdim : finrank ℝ F ≤ k) {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) ∂μHE[k] =
      ∫⁻ y : F, μHE[k - finrank ℝ F] (M ∩ f ⁻¹' {y}) := by
  simpa using lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber
    hdim hMm hM hf (g := 1) measurable_one

end RectifiableCoareaFormula

/-! ### Part 3: Isometric Tangential Rigidity and Graphical Hypersurface Area -/

section IsometryMeasure
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Distance-preserving maps on any subset `M ⊆ X` preserve `μHE[k]` measure:
`μHE[k] (f '' M) = μHE[k] M`. -/
theorem euclideanHausdorffMeasure_image_eq_of_dist_eq {k : ℕ} {M : Set X} {f : X → Y}
    (hiso : ∀ x ∈ M, ∀ y ∈ M, dist (f x) (f y) = dist x y) :
    μHE[k] (f '' M) = μHE[k] M := by
  have hiso_sub : Isometry (M.domRestrict f) :=
      Isometry.of_dist_eq fun x y ↦ hiso x.val x.property y.val y.property
  have hiso_val : Isometry (Subtype.val : M → X) := fun _ _ ↦ rfl
  have himg : M.domRestrict f '' (univ : Set M) = f '' M := by ext y; simp [domRestrict]
  rw [← himg, hiso_sub.euclideanHausdorffMeasure_image, ← hiso_val.euclideanHausdorffMeasure_image,
    Subtype.coe_image_univ]

end IsometryMeasure

section IsometryAndGraphArea
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Isometric tangential rigidity.** If `M ⊆ E` is Borel measurable and countably `k`-rectifiable
with locally finite `μHE[k].restrict M` measure and `dist (f x) (f y) = dist x y` for all
`x, y ∈ M`, then `approxTangentialJacobian k f M x = 1` for `μHE[k]`-almost every `x ∈ M`. -/
theorem ae_approxTangentialJacobian_eq_one_of_dist_eq {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F}
    (hiso : ∀ x ∈ M, ∀ y ∈ M, dist (f x) (f y) = dist x y) :
    ∀ᵐ x ∂μHE[k], x ∈ M → approxTangentialJacobian k f M x = 1 := by
  have hlip : LipschitzOnWith 1 f M :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by rw [hiso x hx y hy, NNReal.coe_one, one_mul]
  have hinj : InjOn f M := fun x hx y hy hxy ↦
    dist_eq_zero.mp ((hiso x hx y hy).symm.trans (by simp [hxy]))
  have hjac_le_ae : ∀ᵐ x ∂μHE[k], x ∈ M → approxTangentialJacobian k f M x ≤ 1 := by
    filter_upwards [ae_isApproxTangentialFDerivAt_approxTangentialFDeriv hM hMm.nullMeasurableSet
      hlip] with x hx hxM using by simpa using (hx hxM).2.2.2
  have hball (N : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ M ∩ ball 0 N →
      approxTangentialJacobian k f M x = 1 := by
    let S := M ∩ ball (0 : E) N
    have hSm : MeasurableSet S := hMm.inter measurableSet_ball
    have hS_fin : μHE[k] S < ⊤ := by
      rw [show S = ball (0 : E) N ∩ M from inter_comm _ _,
        ← Measure.restrict_apply measurableSet_ball]; exact measure_ball_lt_top
    have himg_S_m : MeasurableSet (f '' S) := hSm.image_of_continuousOn_injOn
      (hlip.continuousOn.mono inter_subset_left) (hinj.mono inter_subset_left)
    have hS_area : μHE[k] (f '' S) =
        ∫⁻ x in S, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] := by
      have hw := lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber hMm hM hlip
        (measurable_one.indicator hSm)
      have hlhs : (∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) *
          S.indicator 1 x ∂μHE[k]) =
          ∫⁻ x in S, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] := by
        rw [show (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x) * S.indicator 1 x) =
            S.indicator (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x)) by
          ext x; by_cases hx : x ∈ S <;> simp [hx], lintegral_indicator hSm,
          Measure.restrict_restrict hSm, inter_eq_left.mpr inter_subset_left]
      rw [hlhs, lintegral_congr (tsum_indicator_fiber_of_injOn inter_subset_left hinj),
        lintegral_indicator_one himg_S_m] at hw
      exact hw.symm
    have hiso_S : μHE[k] (f '' S) = μHE[k] S :=
      euclideanHausdorffMeasure_image_eq_of_dist_eq fun x hx y hy ↦ hiso x hx.1 y hy.1
    have hJ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (approxTangentialJacobian k f M x))
        (μHE[k].restrict S) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aemeasurable_approxTangentialJacobian hM hMm.nullMeasurableSet hlip)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    have hJ_le : ∀ᵐ x ∂μHE[k].restrict S,
        ENNReal.ofReal (approxTangentialJacobian k f M x) ≤ 1 :=
      (ae_restrict_iff' hSm).mpr
        (hjac_le_ae.mono fun x hx hxS ↦ ENNReal.ofReal_le_one.mpr (hx hxS.1))
    have hdiff_zero : ∫⁻ x in S,
        (1 - ENNReal.ofReal (approxTangentialJacobian k f M x)) ∂μHE[k] = 0 := by
      rw [lintegral_sub' hJ_aem (by rw [← hS_area, hiso_S]; exact hS_fin.ne) hJ_le,
        setLIntegral_one, ← hS_area, hiso_S, tsub_self]
    have hae_S := (ae_restrict_iff' hSm).mp
      ((lintegral_eq_zero_iff' (aemeasurable_const.sub hJ_aem)).mp hdiff_zero)
    filter_upwards [hae_S, hjac_le_ae] with x hx0 hxle hxS
    refine le_antisymm (hxle hxS.1) ?_
    have hsub0 : (1 : ℝ≥0∞) - ENNReal.ofReal (approxTangentialJacobian k f M x) = 0 := hx0 hxS
    have h1_le := tsub_eq_zero_iff_le.mp hsub0
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff
      (approxTangentialJacobian_nonneg k f M x)] at h1_le
  filter_upwards [ae_all_iff.mpr hball] with x hx hxM
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖; exact hx N ⟨hxM, mem_ball_zero_iff.mpr hN⟩

/-- Combined isometric tangential rigidity and measure preservation on countably `k`-rectifiable
sets. -/
theorem ae_approxTangentialJacobian_eq_one_and_measure_image_of_dist_eq {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hMm : MeasurableSet M)
    (hM : TauCeti.CountablyRectifiable k M) {f : E → F}
    (hiso : ∀ x ∈ M, ∀ y ∈ M, dist (f x) (f y) = dist x y) :
    (∀ᵐ x ∂μHE[k], x ∈ M → approxTangentialJacobian k f M x = 1) ∧
      μHE[k] (f '' M) = μHE[k] M :=
  ⟨ae_approxTangentialJacobian_eq_one_of_dist_eq hMm hM hiso,
    euclideanHausdorffMeasure_image_eq_of_dist_eq hiso⟩

end IsometryAndGraphArea

section GraphArea
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Graphical hypersurface area formula.** For every Borel measurable set `B ⊆ E` and every
`K`-Lipschitz function `Φ : E → ℝ`, the `(finrank ℝ E)`-dimensional Euclidean Hausdorff measure of
`lipschitzGraph Φ B` equals `∫⁻ x in B, ENNReal.ofReal √(1 + ‖fderiv ℝ Φ x‖ ^ 2)`. -/
theorem euclideanHausdorffMeasure_lipschitzGraph_eq_lintegral {Φ : E → ℝ} {B : Set E} {K : ℝ≥0}
    (hB : MeasurableSet B) (hΦ : LipschitzWith K Φ) :
    μHE[finrank ℝ E] (lipschitzGraph Φ B) =
      ∫⁻ x in B, ENNReal.ofReal √(1 + ‖fderiv ℝ Φ x‖ ^ 2) := by
  let swap : WithLp 2 (ℝ × E) → WithLp 2 (E × ℝ) := fun p ↦ WithLp.toLp 2 (p.ofLp.2, p.ofLp.1)
  have hswap_iso : Isometry swap := Isometry.of_dist_eq fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; exact add_comm _ _
  have himg_swap : lipschitzGraph Φ B = swap '' (TauCeti.normalGraphEmbedding Φ '' B) := by
    rw [lipschitzGraph_def, ← image_comp]
    exact image_congr fun x _ ↦ (WithLp.ext_iff 2).mpr
      (Prod.ext (TauCeti.normalGraphEmbedding_snd Φ x).symm
        (TauCeti.normalGraphEmbedding_fst Φ x).symm)
  let D : Set E := {x | DifferentiableAt ℝ Φ x}
  have hDm : MeasurableSet D := measurableSet_of_differentiableAt ℝ Φ
  have hD_vol : volume (B \ D) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hΦ.ae_differentiableAt)
  have hD_graph : μHE[finrank ℝ E] (TauCeti.normalGraphEmbedding Φ '' (B \ D)) = 0 :=
    (hΦ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff (B \ D)).mpr hD_vol
  rw [himg_swap, hswap_iso.euclideanHausdorffMeasure_image,
    show μHE[finrank ℝ E] (TauCeti.normalGraphEmbedding Φ '' B) =
        μHE[finrank ℝ E] (TauCeti.normalGraphEmbedding Φ '' (B ∩ D)) from
      le_antisymm
        (by
          conv_lhs => rw [← inter_union_sdiff B D, image_union]
          exact (measure_union_le _ _).trans_eq (by rw [hD_graph, add_zero]))
        (measure_mono (image_mono inter_subset_left)),
    ← lintegral_inter_add_sdiff _ B hDm, setLIntegral_measure_zero _ _ hD_vol, add_zero]
  apply
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      (hB.inter hDm) fun _ hx ↦ hx.2

end GraphArea

end MeasureTheory

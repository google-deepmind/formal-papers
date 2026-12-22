module

public import PaperLib.Probability.BanachRegularVariation.RegularVariation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Measure and Polar Disintegration of Homogeneous Measures

This module defines normalized angular measures and polar tail measures on the unit sphere of an
arbitrary real normed space and proves the polar disintegration and change-of-variables moment
formulas for measures homogeneous away from zero, building on
`PaperLib.Probability.BanachRegularVariation.RegularVariation` and
`TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv`:

1. **Normalized angular measure and polar tail measures (`ProbabilityTheory.angularMeasure`,
   `ProbabilityTheory.polarTailMeasure`, `ProbabilityTheory.polarTailFiniteMeasure`)**:
   radial projection of `{x : E | 1 < ‖x‖}` onto `Metric.sphere (0 : E) 1`, finiteness and
   probability-measure criteria, and invariance under positive scalar rescaling.
2. **Polar disintegration and change-of-variables integrals
   (`MeasureTheory.IsHomogeneousAwayFromZero.polarDisintegration`,
   `MeasureTheory.IsHomogeneousAwayFromZero.setLIntegral_norm_gt`,
   `MeasureTheory.IsHomogeneousAwayFromZero.setIntegral_norm_gt`)**: product decomposition on
   `{x : E | 0 < ‖x‖} ≃ᵐ sphere 0 1 × Ioi 0` against `ProbabilityTheory.paretoTailMeasure α`,
   and exact radial-angular moment formulas for positively homogeneous functions of degree
   `p < α` (in particular `p = 2` for `2 < α`).

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

section AngularHelpers

private noncomputable def posNormProj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : {x : E | 0 < ‖x‖}) : Metric.sphere (0 : E) 1 :=
  (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1

private lemma measurable_posNormProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measurable (posNormProj E) :=
  (continuous_fst.comp (TauCeti.homeomorphUnitSphereProdOfNormPos E).continuous).measurable

private lemma measurable_polarPosEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) :=
  (continuous_subtypeVal.comp continuous_snd).measurable.smul
    (continuous_subtypeVal.comp continuous_fst).measurable

private lemma measurableSet_norm_gt (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) : MeasurableSet {x : E | r < ‖x‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

private lemma measurableSet_Ioi_gt (r : ℝ) : MeasurableSet {u : Set.Ioi (0 : ℝ) | r < u.val} :=
  (isOpen_lt continuous_const continuous_subtypeVal).measurableSet


private lemma measurableEmbedding_posNorm_val {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    MeasurableEmbedding (Subtype.val : {x : E | 0 < ‖x‖} → E) :=
  MeasurableEmbedding.subtypeVal (measurableSet_norm_gt E 0)

private lemma measurableEmbedding_sphere_val {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    MeasurableEmbedding (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
  MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet

private lemma measurableSet_norm_gt_and_dir_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (r : ℝ) {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A) :
    MeasurableSet {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} :=
  (measurableSet_norm_gt E r).inter ((continuous_norm.measurable.inv.smul measurable_id)
    (measurableEmbedding_sphere_val.measurableSet_image.mpr hA))

private lemma val_image_posNormProj_preimage_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 ≤ r) (A : Set (Metric.sphere (0 : E) 1)) :
    (Subtype.val : {x : E | 0 < ‖x‖} → E) ''
        ((posNormProj E) ⁻¹' A ∩ {x : {x : E | 0 < ‖x‖} | r < ‖x.val‖}) =
      {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
  ext y; simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine ⟨fun ⟨x, ⟨hxA, hxr⟩, hxy⟩ ↦ hxy ▸ ⟨hxr, ⟨posNormProj E x, hxA,
      TauCeti.homeomorphUnitSphereProdOfNormPos_apply_fst_coe E x⟩⟩,
    fun ⟨hyr, ⟨θ, hθA, hθ_eq⟩⟩ ↦ ⟨⟨y, hr.trans_lt hyr⟩, ⟨?_, hyr⟩, rfl⟩⟩
  have hcoe : ((posNormProj E ⟨y, hr.trans_lt hyr⟩ : Metric.sphere (0 : E) 1) : E) = (θ : E) := by
    change ((TauCeti.homeomorphUnitSphereProdOfNormPos E ⟨y, hr.trans_lt hyr⟩).1 : E) = (θ : E)
    rw [TauCeti.homeomorphUnitSphereProdOfNormPos_apply_fst_coe, hθ_eq]
  exact (Subtype.ext hcoe).symm ▸ hθA

private lemma sphere_univ_norm_gt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' (univ : Set (Metric.sphere (0 : E) 1)))} =
      {x : E | 1 < ‖x‖} := by
  ext x; simp only [mem_ofPred_eq, Subtype.coe_image_univ, mem_sphere_zero_iff_norm,
    and_iff_left_iff_imp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact fun hx ↦ inv_mul_cancel₀ (zero_lt_one.trans hx).ne'

private lemma smul_norm_gt_and_dir_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t r : ℝ} (ht : 0 < t) (A : Set (Metric.sphere (0 : E) 1)) :
    t • {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      {x : E | t * r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
  ext x; simp only [mem_smul_set, mem_ofPred_eq]
  refine ⟨?_, fun ⟨hxr, hxA⟩ ↦ ?_⟩
  · rintro ⟨y, ⟨hyr, hyA⟩, rfl⟩
    have hn : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨by rw [hn]; exact mul_lt_mul_of_pos_left hyr ht,
      by rwa [hn, mul_inv, smul_smul, show t⁻¹ * ‖y‖⁻¹ * t = ‖y‖⁻¹ by field_simp [ht.ne']]⟩
  · have hn : ‖t⁻¹ • x‖ = t⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact ⟨t⁻¹ • x, ⟨by rwa [hn, lt_inv_mul_iff₀ ht], by rwa [hn, mul_inv, inv_inv,
      smul_smul, show t * ‖x‖⁻¹ * t⁻¹ = ‖x‖⁻¹ by field_simp [ht.ne']]⟩, smul_inv_smul₀ ht.ne' x⟩

private lemma map_comap_val_eq_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    ((μ.comap (Subtype.val : s → α)).map Subtype.val) = μ.restrict s := by
  have he : MeasurableEmbedding (Subtype.val : s → α) := MeasurableEmbedding.subtypeVal hs
  ext A hA
  rw [Measure.map_apply he.measurable hA, he.comap_apply, Measure.restrict_apply hA]
  congr 1; ext x; simp [and_comm]

private lemma sigmaFinite_comap_paretoTailMeasure {α : ℝ} (hα : 0 < α) :
    SigmaFinite ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  have he : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  refine ⟨⟨⟨fun n ↦ {r : Set.Ioi (0 : ℝ) | 1 / ((n : ℝ) + 1) < r.val},
    fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [he.comap_apply]
    refine (measure_mono ?_).trans_lt ((isFiniteAwayFromZero_paretoTailMeasure hα).measure_gt_lt_top
      (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    rintro _ ⟨r, hr, rfl⟩; change 1 / ((n : ℝ) +
        1) < ‖r.val‖; rwa [Real.norm_of_nonneg r.property.le]
  · ext r; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_one_div_lt (show 0 < r.val from r.property)

private lemma comap_paretoTailMeasure_Ioi_gt {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
      {u : Set.Ioi (0 : ℝ) | t < u.val} = ENNReal.ofReal (t ^ (-α)) := by
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioi).comap_apply,
    show (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' {u : Set.Ioi (0 : ℝ) | t < u.val} = Ioi t by
      ext x; simp only [mem_image, mem_ofPred_eq, mem_Ioi, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, ht.trans hx, hx, rfl⟩⟩,
    paretoTailMeasure_Ioi hα ht]

private lemma map_polarPosEval_comap_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (h0 : ν {0} = 0) :
    ((ν.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).map
        (TauCeti.homeomorphUnitSphereProdOfNormPos E).toMeasurableEquiv).map
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) = ν := by
  let e := (TauCeti.homeomorphUnitSphereProdOfNormPos E).toMeasurableEquiv
  have hcomp : (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) =
      Subtype.val ∘ e.symm := by
    ext p; exact (TauCeti.homeomorphUnitSphereProdOfNormPos_symm_apply_coe E p).symm
  have hcompl : {x : E | 0 < ‖x‖} = ({0} : Set E)ᶜ := by ext x; simp [norm_pos_iff]
  rw [hcomp, ← Measure.map_map measurableEmbedding_posNorm_val.measurable e.symm.measurable,
    e.map_symm_map, map_comap_val_eq_restrict ν (measurableSet_norm_gt E 0), hcompl]
  ext A hA; rw [Measure.restrict_apply hA]
  have hsub : A ⊆ A ∩ ({0} : Set E)ᶜ ∪ {0} := fun x hx ↦ by
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · exact Or.inl ⟨hx, hx0⟩
  exact le_antisymm (measure_mono inter_subset_left)
    ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [h0, add_zero])))

end AngularHelpers

section AngularMeasure

/-- Normalized angular measure of a measure `μ` on the unit sphere `Metric.sphere (0 : E) 1`,
obtained by restricting `μ` to `{x : E | 1 < ‖x‖}`, projecting radially onto the unit sphere,
and normalizing by `(μ {x : E | 1 < ‖x‖})⁻¹`. -/
noncomputable def angularMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Measure (Metric.sphere (0 : E) 1) :=
  (μ {x : E | 1 < ‖x‖})⁻¹ •
    ((μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
      {x : {x : E | 0 < ‖x‖} | 1 < ‖x.val‖}).map
        fun x : {x : E | 0 < ‖x‖} ↦ (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1

/-- Definitional unfolding of `ProbabilityTheory.angularMeasure`. -/
theorem angularMeasure_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) :
    angularMeasure μ = (μ {x : E | 1 < ‖x‖})⁻¹ •
      ((μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
        {x : {x : E | 0 < ‖x‖} | 1 < ‖x.val‖}).map
          fun x : {x : E | 0 < ‖x‖} ↦ (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1 := by
  rfl

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Evaluation of `ProbabilityTheory.angularMeasure` on a measurable subset of the unit sphere. -/
theorem angularMeasure_apply (μ : Measure E) {A : Set (Metric.sphere (0 : E) 1)}
    (hA : MeasurableSet A) :
    angularMeasure μ A =
      (μ {x : E | 1 < ‖x‖})⁻¹ * μ {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
  rw [angularMeasure_def, smul_apply, smul_eq_mul]
  change (μ {x : E | 1 < ‖x‖})⁻¹ *
      (((μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
        {x : {x : E | 0 < ‖x‖} | 1 < ‖x.val‖}).map (posNormProj E)) A = _
  rw [Measure.map_apply measurable_posNormProj hA,
    Measure.restrict_apply (measurable_posNormProj hA),
    measurableEmbedding_posNorm_val.comap_apply,
    val_image_posNormProj_preimage_inter zero_le_one A]

/-- `ProbabilityTheory.angularMeasure μ` is a finite measure whenever `μ {x : E | 1 < ‖x‖} < ∞`. -/
theorem isFiniteMeasure_angularMeasure {μ : Measure E}
    (hfin : μ {x : E | 1 < ‖x‖} < ∞) : IsFiniteMeasure (angularMeasure μ) := by
  refine ⟨?_⟩
  rw [angularMeasure_apply μ MeasurableSet.univ, sphere_univ_norm_gt E]
  by_cases hm0 : μ {x : E | 1 < ‖x‖} = 0
  · simp [hm0]
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm0)) hfin

/-- `ProbabilityTheory.angularMeasure μ` is a probability measure whenever `μ {x : E | 1 < ‖x‖}`
lies in `(0, ∞)`. -/
theorem isProbabilityMeasure_angularMeasure {μ : Measure E}
    (hpos : 0 < μ {x : E | 1 < ‖x‖}) (hfin : μ {x : E | 1 < ‖x‖} < ∞) :
    IsProbabilityMeasure (angularMeasure μ) :=
  ⟨by rw [angularMeasure_apply μ MeasurableSet.univ, sphere_univ_norm_gt E,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩

/-- Positive finite scalar rescaling leaves `ProbabilityTheory.angularMeasure` invariant. -/
theorem angularMeasure_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (μ : Measure E) :
    angularMeasure (c • μ) = angularMeasure μ := by
  rw [angularMeasure_def, angularMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), Measure.comap_smul, Measure.restrict_smul]
  change (c⁻¹ * (μ {x : E | 1 < ‖x‖})⁻¹) •
      (c • ((μ.comap Subtype.val).restrict {x | 1 < ‖x.val‖})).map (posNormProj E) =
    (μ {x : E | 1 < ‖x‖})⁻¹ • (((μ.comap Subtype.val).restrict {x | 1 < ‖x.val‖}).map
        (posNormProj E))
  rw [Measure.map_smul c measurable_posNormProj.aemeasurable, smul_smul,
    mul_right_comm c⁻¹ (μ {x : E | 1 < ‖x‖})⁻¹ c, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Positive spatial dilation pushforward leaves `ProbabilityTheory.angularMeasure` invariant
when `μ` is homogeneous away from zero. -/
theorem angularMeasure_map_smul {μ : Measure E} {α : ℝ}
    (hμ : IsHomogeneousAwayFromZero μ α) {t : ℝ} (ht : 0 < t) :
    angularMeasure (μ.map (fun x : E ↦ t • x)) = angularMeasure μ := by
  have hm : Measurable (fun x : E ↦ t • x) := measurable_const_smul t
  have hpre (S : Set E) : (fun x : E ↦ t • x) ⁻¹' S = t⁻¹ • S := by
    ext x; refine ⟨fun hx ↦ ⟨t • x, hx, inv_smul_smul₀ ht.ne' x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; change t • (t⁻¹ • y) ∈ S; rwa [smul_inv_smul₀ ht.ne']
  ext A hA
  rw [angularMeasure_apply _ hA, angularMeasure_apply _ hA,
    Measure.map_apply hm (measurableSet_norm_gt E 1),
    Measure.map_apply hm (measurableSet_norm_gt_and_dir_mem 1 hA), hpre, hpre,
    hμ.measure_smul_set (inv_pos.mpr ht) (measurableSet_norm_gt E 1) (by simp),
    hμ.measure_smul_set (inv_pos.mpr ht) (measurableSet_norm_gt_and_dir_mem 1 hA) (by simp)]
  set w : ℝ≥0∞ := ENNReal.ofReal ((t⁻¹) ^ (-α))
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).ne'
  rw [ENNReal.mul_inv (Or.inl hw0) (Or.inl ENNReal.ofReal_ne_top)]
  calc w⁻¹ * (μ {x : E | 1 < ‖x‖})⁻¹ *
        (w * μ {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)})
      = (w⁻¹ * w) * ((μ {x : E | 1 < ‖x‖})⁻¹ *
          μ {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)}) := by ac_rfl
    _ = (μ {x : E | 1 < ‖x‖})⁻¹ * μ {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
        rw [ENNReal.inv_mul_cancel hw0 ENNReal.ofReal_ne_top, one_mul]

end Borel

/-- Scaled radial-angular tail measure of a random element `X : Ω → E` above threshold `r`
with weight `c`, supported on the unit sphere `Metric.sphere (0 : E) 1`. -/
noncomputable def polarTailMeasure {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (c : ℝ≥0∞)
    (r : ℝ) : Measure (Metric.sphere (0 : E) 1) :=
  c • (((P.map X).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
    {x : {x : E | 0 < ‖x‖} | r < ‖x.val‖}).map
      fun x : {x : E | 0 < ‖x‖} ↦ (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1

/-- Definitional unfolding of `ProbabilityTheory.polarTailMeasure`. -/
theorem polarTailMeasure_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P : Measure Ω) (X : Ω → E) (c : ℝ≥0∞) (r : ℝ) :
    polarTailMeasure P X c r = c • (((P.map X).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
      {x : {x : E | 0 < ‖x‖} | r < ‖x.val‖}).map
        fun x : {x : E | 0 < ‖x‖} ↦ (TauCeti.homeomorphUnitSphereProdOfNormPos E x).1 := by
  rfl

/-- For a finite measure `P` and finite weight `c ≠ ∞`, `ProbabilityTheory.polarTailMeasure` is
a finite measure. -/
theorem isFiniteMeasure_polarTailMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) {c : ℝ≥0∞} (hc : c ≠ ∞) (r : ℝ) :
    IsFiniteMeasure (polarTailMeasure P X c r) := by
  have _ : IsFiniteMeasure (((P.map X).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
      {x : {x : E | 0 < ‖x‖} | r < ‖x.val‖}) :=
    ⟨(Measure.restrict_apply_le _ _).trans_lt ((Measure.comap_apply_le _ _
      MeasurableSet.univ.nullMeasurableSet).trans_lt (measure_lt_top (P.map X) _))⟩
  refine ⟨?_⟩
  rw [polarTailMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

/-- Evaluation of `ProbabilityTheory.polarTailMeasure` on a measurable subset of the unit sphere. -/
theorem polarTailMeasure_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (c : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A) :
    polarTailMeasure P X c r A =
      c * P {ω : Ω | r < ‖X ω‖ ∧ ‖X ω‖⁻¹ • X ω ∈ (Subtype.val '' A)} := by
  rw [polarTailMeasure_def, smul_apply, smul_eq_mul]
  change c * ((((P.map X).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
      {x : {x : E | 0 < ‖x‖} | r < ‖x.val‖}).map (posNormProj E)) A = _
  rw [Measure.map_apply measurable_posNormProj hA,
    Measure.restrict_apply (measurable_posNormProj hA),
    measurableEmbedding_posNorm_val.comap_apply, val_image_posNormProj_preimage_inter hr A,
    Measure.map_apply_of_aemeasurable hX (measurableSet_norm_gt_and_dir_mem r hA)]
  rfl

/-- `FiniteMeasure`-valued version of `ProbabilityTheory.polarTailMeasure` for a finite
measure `P` and finite weight `c : ℝ≥0`. -/
noncomputable def polarTailFiniteMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) (c : ℝ≥0) (r : ℝ) :
    FiniteMeasure (Metric.sphere (0 : E) 1) :=
  ⟨polarTailMeasure P X c r, isFiniteMeasure_polarTailMeasure P X ENNReal.coe_ne_top r⟩

/-- Definitional unfolding of `ProbabilityTheory.polarTailFiniteMeasure`. -/
theorem polarTailFiniteMeasure_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) (c : ℝ≥0) (r : ℝ) :
    polarTailFiniteMeasure P X c r =
      ⟨polarTailMeasure P X c r, isFiniteMeasure_polarTailMeasure P X ENNReal.coe_ne_top r⟩ := by
  rfl

/-- Coercion of `ProbabilityTheory.polarTailFiniteMeasure` to `Measure`. -/
@[simp]
theorem toMeasure_polarTailFiniteMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → E) (c : ℝ≥0) (r : ℝ) :
    (polarTailFiniteMeasure P X c r : Measure (Metric.sphere (0 : E) 1)) =
      polarTailMeasure P X c r := by
  rfl

end AngularMeasure

end ProbabilityTheory

namespace MeasureTheory

section PolarDisintegrationHelpers

private lemma measure_ext_of_Ioi_of_isFiniteMeasure {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h_univ : μ univ = ν univ) (h_Ioi : ∀ t : ℝ, μ (Ioi t) = ν (Ioi t)) :
    μ = ν := by
  refine Measure.ext_of_Ioc_finite μ ν h_univ fun a b hab ↦ ?_
  rw [show Ioc a b = Ioi a \ Ioi b by ext x; simp,
    measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi (measure_ne_top μ _),
    measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi (measure_ne_top ν _),
    h_Ioi a, h_Ioi b]

private noncomputable def paretoDensityNNReal (α : ℝ) (hα : 0 < α) (x : ℝ) : ℝ≥0 :=
  ⟨if 0 < x then α * x ^ (-α - 1) else 0, by
    split_ifs with hx; · exact mul_nonneg hα.le (Real.rpow_nonneg hx.le _)
    · exact le_rfl⟩

private lemma measurable_paretoDensityNNReal {α : ℝ} (hα : 0 < α) :
    Measurable (paretoDensityNNReal α hα) :=
  (Measurable.ite measurableSet_Ioi
    (measurable_const.mul (measurable_id.pow_const (-α - 1))) measurable_const).nnreal_mk

private lemma paretoTailMeasure_eq_withDensity_nnreal {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.paretoTailMeasure α =
      volume.withDensity (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞)) := by
  rw [ProbabilityTheory.paretoTailMeasure_def]; congr 1; ext x
  by_cases hx : 0 < x
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), show -(α + 1) = -α - 1 by ring,
      ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hα.le (Real.rpow_nonneg hx.le _))]
    congr 1; exact NNReal.eq (ite_eq_left hx).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
      show paretoDensityNNReal α hα x = 0 from NNReal.eq (ite_eq_right hx),
      ENNReal.coe_zero]

private lemma map_val_restrict_comap_pareto {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) :
    (((ProbabilityTheory.paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).restrict
      {u : Set.Ioi (0 : ℝ) | r₀ < u.val}).map Subtype.val =
      (volume.restrict (Ioi r₀)).withDensity
        (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞)) := by
  have he : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  rw [← restrict_withDensity measurableSet_Ioi, ← paretoTailMeasure_eq_withDensity_nnreal hα]
  ext A hA
  rw [Measure.map_apply he.measurable hA, Measure.restrict_apply (he.measurable hA),
    he.comap_apply, Measure.restrict_apply hA]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨hxA, hxr⟩, rfl⟩ ↦ ⟨hxA, hxr⟩,
    fun ⟨hxA, hxr⟩ ↦ ⟨x, hr₀.trans hxr, ⟨hxA, hxr⟩, rfl⟩⟩

private lemma measurable_polarEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
  continuous_snd.measurable.smul (continuous_subtypeVal.comp continuous_fst).measurable

private lemma isFiniteMeasure_withDensity_paretoDensity {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) :
    IsFiniteMeasure ((volume.restrict (Ioi r₀)).withDensity
      (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞))) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← paretoTailMeasure_eq_withDensity_nnreal hα]
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ProbabilityTheory.paretoTailMeasure_Ioi hα hr₀]
  exact ENNReal.ofReal_lt_top

end PolarDisintegrationHelpers

section PolarDisintegration

/-- The restriction of a measure finite away from zero to `{x : E | 0 < ‖x‖}` is `σ`-finite. -/
theorem IsFiniteAwayFromZero.sigmaFinite_comap_posNorm
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} (hfin : IsFiniteAwayFromZero μ) :
    SigmaFinite (μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)) := by
  refine ⟨⟨⟨fun n ↦ {x : {x : E | 0 < ‖x‖} | 1 / ((n : ℝ) + 1) < ‖x.val‖},
    fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [ProbabilityTheory.measurableEmbedding_posNorm_val.comap_apply]
    have hsub : (Subtype.val : {x : E | 0 < ‖x‖} → E) ''
          {x : {x : E | 0 < ‖x‖} | 1 / ((n : ℝ) + 1) < ‖x.val‖} ⊆
        {x : E | 1 / ((n : ℝ) + 1) < ‖x‖} := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    exact (measure_mono hsub).trans_lt
      (hfin.measure_gt_lt_top (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  · ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_one_div_lt (show 0 < ‖x.val‖ from x.property)

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For any nonzero measure `μ` finite and homogeneous away from zero,
`ProbabilityTheory.angularMeasure μ` is a probability measure on the unit sphere. -/
theorem IsHomogeneousAwayFromZero.isProbabilityMeasure_angularMeasure
    {μ : Measure E} {α : ℝ}
    (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    IsProbabilityMeasure (ProbabilityTheory.angularMeasure μ) :=
  ProbabilityTheory.isProbabilityMeasure_angularMeasure
    (hμ.measure_gt_one_pos hne hfin) hfin.measure_gt_one_lt_top

/-- Radial-angular sector factorization for a measure finite and homogeneous away from zero:
for `r > 0` and measurable `A ⊆ sphere 0 1`, `μ {x | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ Subtype.val '' A}`
equals `ENNReal.ofReal (r ^ (-α)) * μ {x | 1 < ‖x‖} * angularMeasure μ A`. -/
theorem IsHomogeneousAwayFromZero.measure_norm_gt_and_dir_mem
    {μ : Measure E} {α : ℝ} (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {r : ℝ} (hr : 0 < r) {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A) :
    μ {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      ENNReal.ofReal (r ^ (-α)) * μ {x : E | 1 < ‖x‖} * ProbabilityTheory.angularMeasure μ A := by
  have hsmul : r • {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
    simpa only [mul_one] using ProbabilityTheory.smul_norm_gt_and_dir_mem (r := 1) hr A
  rw [← hsmul,
    hμ.measure_smul_set hr (ProbabilityTheory.measurableSet_norm_gt_and_dir_mem 1 hA) (by simp),
    ProbabilityTheory.angularMeasure_apply μ hA]
  by_cases hm0 : μ {x : E | 1 < ‖x‖} = 0
  · rw [measure_mono_null (s := {x : E | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)})
      (fun _ hx ↦ hx.1) hm0, hm0]; simp
  · rw [← mul_assoc, mul_assoc _ (μ {x : E | 1 < ‖x‖}),
      ENNReal.mul_inv_cancel hm0 hfin.measure_gt_one_lt_top.ne, mul_one]

/-- **Polar disintegration of homogeneous measures**: under the radial-spherical homeomorphism
`{x : E | 0 < ‖x‖} ≃ₜ sphere (0 : E) 1 × Ioi (0 : ℝ)`, any nonzero measure `μ` finite and
homogeneous away from zero of index `α > 0` pushes forward to
`μ {x : E | 1 < ‖x‖} • ((angularMeasure μ).prod ((paretoTailMeasure α).comap Subtype.val))`. -/
theorem IsHomogeneousAwayFromZero.polarDisintegration
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) :
    (μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).map
        (TauCeti.homeomorphUnitSphereProdOfNormPos E).toMeasurableEquiv =
      (μ {x : E | 1 < ‖x‖}) •
        ((ProbabilityTheory.angularMeasure μ).prod
          ((ProbabilityTheory.paretoTailMeasure α).comap
            (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))) := by
  let e := (TauCeti.homeomorphUnitSphereProdOfNormPos E).toMeasurableEquiv
  let Γ := ProbabilityTheory.angularMeasure μ
  let ν_rad := (ProbabilityTheory.paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  let LHS : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    (μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).map e
  let RHS : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    (μ {x : E | 1 < ‖x‖}) • (Γ.prod ν_rad)
  change LHS = RHS
  let _ : SigmaFinite ν_rad := ProbabilityTheory.sigmaFinite_comap_paretoTailMeasure hα
  let _ : IsProbabilityMeasure Γ := hμ.isProbabilityMeasure_angularMeasure hne hfin
  have h_emb_rad : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  have h_rhs_val {a : ℝ} (ha : 0 < a) (A : Set (Metric.sphere (0 : E) 1)) :
      RHS (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) =
        ENNReal.ofReal (a ^ (-α)) * μ {x : E | 1 < ‖x‖} * Γ A := by
    rw [smul_apply, smul_eq_mul, Measure.prod_prod,
      ProbabilityTheory.comap_paretoTailMeasure_Ioi_gt hα ha]; ac_rfl
  have h_ray_eq {a : ℝ} (ha : 0 < a) {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A) :
      LHS (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) =
          RHS (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) := by
    have hpre : e ⁻¹' (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) =
        (ProbabilityTheory.posNormProj E) ⁻¹' A ∩ {x : {x : E | 0 < ‖x‖} | a < ‖x.val‖} := by
      ext x
      change ((TauCeti.homeomorphUnitSphereProdOfNormPos E x).1 ∈ A ∧
        a < ((TauCeti.homeomorphUnitSphereProdOfNormPos E x).2 : ℝ)) ↔
        (ProbabilityTheory.posNormProj E x ∈ A ∧ a < ‖x.val‖)
      rw [TauCeti.homeomorphUnitSphereProdOfNormPos_apply_snd_coe]; rfl
    rw [Measure.map_apply e.measurable (hA.prod (ProbabilityTheory.measurableSet_Ioi_gt a)), hpre,
      ProbabilityTheory.measurableEmbedding_posNorm_val.comap_apply,
      ProbabilityTheory.val_image_posNormProj_preimage_inter ha.le A,
      hμ.measure_norm_gt_and_dir_mem hfin ha hA, h_rhs_val ha]
  have h_rest_eq {a : ℝ} (ha : 0 < a) :
      LHS.restrict (univ ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) =
        RHS.restrict (univ ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) := by
    have hfin_rhs (A : Set (Metric.sphere (0 : E) 1)) :
        RHS (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) < ∞ := by
      rw [h_rhs_val ha]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.measure_gt_one_lt_top)
        (measure_lt_top Γ A)
    let _ : IsFiniteMeasure (LHS.restrict (univ ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val})) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, h_ray_eq ha MeasurableSet.univ]
          exact hfin_rhs univ⟩
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB),
      prod_inter_prod, inter_univ]
    let pushRad (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) : Measure ℝ :=
      ((ρ.restrict (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val})).map Prod.snd).map
        (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
    have h_push_univ (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) :
        pushRad ρ univ = ρ (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) := by
      rw [Measure.map_apply h_emb_rad.measurable MeasurableSet.univ, preimage_univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have h_push_Ioi (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) (t : ℝ) :
        pushRad ρ (Ioi t) = ρ (A ×ˢ {r : Set.Ioi (0 : ℝ) | max a t < r.val}) := by
      rw [Measure.map_apply h_emb_rad.measurable measurableSet_Ioi,
        Measure.map_apply measurable_snd (h_emb_rad.measurable measurableSet_Ioi),
        Measure.restrict_apply (measurable_snd (h_emb_rad.measurable measurableSet_Ioi))]
      congr 1; ext ⟨θ, r⟩; simp [max_lt_iff]; tauto
    have _ : IsFiniteMeasure (pushRad LHS) :=
      ⟨by rw [h_push_univ, h_ray_eq ha hA]; exact hfin_rhs A⟩
    have _ : IsFiniteMeasure (pushRad RHS) := ⟨by rw [h_push_univ]; exact hfin_rhs A⟩
    have hm_eq : pushRad LHS = pushRad RHS :=
      measure_ext_of_Ioi_of_isFiniteMeasure
        (by rw [h_push_univ, h_push_univ, h_ray_eq ha hA])
        (fun t ↦ by rw [h_push_Ioi, h_push_Ioi, h_ray_eq (ha.trans_le (le_max_left a t)) hA])
    simpa only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
      show Prod.snd ⁻¹' B ∩ (A ×ˢ {r : Set.Ioi (0 : ℝ) | a < r.val}) =
        A ×ˢ (B ∩ {r : Set.Ioi (0 : ℝ) | a < r.val}) by ext ⟨θ, r⟩; simp; tauto] using
      congrArg (fun ρ : Measure (Set.Ioi (0 : ℝ)) ↦ ρ B) (h_emb_rad.map_injective hm_eq)
  let U : ℕ → Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    fun k ↦ univ ×ˢ {r : Set.Ioi (0 : ℝ) | 1 / ((k : ℝ) + 1) < r.val}
  have hU_mono : Monotone U := fun j k hjk p hp ↦
    ⟨trivial, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (j : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hjk 1)) hp.2⟩
  have hU_union : (⋃ k : ℕ, U k) = univ := by
    ext ⟨θ, r⟩; simp only [mem_iUnion, U, mem_prod, mem_univ, true_and, mem_ofPred_eq, iff_true]
    exact exists_nat_one_div_lt (show 0 < r.val from r.property)
  ext W hW
  have hWU : Monotone (fun k ↦ W ∩ U k) := fun _ _ hjk ↦ inter_subset_inter_right W (hU_mono hjk)
  rw [← (by rw [← inter_iUnion, hU_union, inter_univ] : (⋃ k : ℕ, W ∩ U k) = W),
    hWU.measure_iUnion, hWU.measure_iUnion]
  refine iSup_congr fun k ↦ ?_
  simpa only [Measure.restrict_apply hW] using
    congrArg (fun ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) ↦ ρ W)
      (h_rest_eq (by positivity : 0 < 1 / ((k : ℝ) + 1)))

private lemma restrict_norm_gt_eq_map_prod {μ : Measure E} {α r₀ : ℝ} (hα : 0 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) (hr₀ : 0 < r₀) :
    μ.restrict {x : E | r₀ < ‖x‖} =
      ((μ {x : E | 1 < ‖x‖}) •
        ((ProbabilityTheory.angularMeasure μ).prod
          ((volume.restrict (Ioi r₀)).withDensity
            (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞))))).map
        (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by
  let Γ := ProbabilityTheory.angularMeasure μ
  let ν_rad := (ProbabilityTheory.paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  let _ : SigmaFinite ν_rad := ProbabilityTheory.sigmaFinite_comap_paretoTailMeasure hα
  let _ : IsProbabilityMeasure Γ := hμ.isProbabilityMeasure_angularMeasure hne hfin
  have h_emb_rad : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  have h_mu : μ = ((μ {x : E | 1 < ‖x‖}) • (Γ.prod ν_rad)).map
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) := by
    rw [← hμ.polarDisintegration hα hne hfin,
      ProbabilityTheory.map_polarPosEval_comap_eq_self hfin.measure_singleton_zero]
  have hpre : (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) ⁻¹'
      {x : E | r₀ < ‖x‖} = univ ×ˢ {u : Set.Ioi (0 : ℝ) | r₀ < u.val} := by
    ext ⟨θ, u⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, true_and,
      norm_smul, Real.norm_of_nonneg u.property.le, norm_eq_of_mem_sphere θ, mul_one]
  conv_lhs => rw [h_mu]
  rw [Measure.restrict_map (ProbabilityTheory.measurable_polarPosEval E)
      (ProbabilityTheory.measurableSet_norm_gt E r₀),
    hpre, Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ,
    show (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) =
      (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) ∘
        Prod.map id (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) from rfl,
    ← Measure.map_map (measurable_polarEval E) (measurable_id.prodMap h_emb_rad.measurable),
    Measure.map_smul _ (measurable_id.prodMap h_emb_rad.measurable).aemeasurable,
    ← Measure.map_prod_map Γ _ measurable_id h_emb_rad.measurable, Measure.map_id,
    map_val_restrict_comap_pareto hα hr₀]

/-- **Lebesgue polar change-of-variables formula (`lintegral`)**: for a nonnegative measurable
function `f : E → ℝ≥0∞` and `r₀ > 0`,
`∫⁻ x in {r₀ < ‖x‖}, f x ∂μ` equals the iterated polar Lebesgue integral against
`paretoTailMeasure α` and `angularMeasure μ`. -/
theorem IsHomogeneousAwayFromZero.setLIntegral_norm_gt
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x : E | r₀ < ‖x‖}, f x ∂μ =
      (μ {x : E | 1 < ‖x‖}) *
        ∫⁻ r in Set.Ioi r₀, ENNReal.ofReal (α * r ^ (-α - 1)) *
          ∫⁻ θ : Metric.sphere (0 : E) 1, f (r • (θ : E)) ∂ProbabilityTheory.angularMeasure μ := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.angularMeasure μ) :=
    hμ.isProbabilityMeasure_angularMeasure hne hfin
  have _ := isFiniteMeasure_withDensity_paretoDensity hα hr₀
  rw [restrict_norm_gt_eq_map_prod hα hne hfin hμ hr₀, lintegral_map hf (measurable_polarEval E),
    lintegral_smul_measure, smul_eq_mul,
    lintegral_prod_symm (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
      (hf.comp (measurable_polarEval E)).aemeasurable]
  congr 1
  change ∫⁻ r, ∫⁻ θ, f (r • (θ : E)) ∂ProbabilityTheory.angularMeasure μ
      ∂((volume.restrict (Ioi r₀)).withDensity (ENNReal.ofNNReal ∘ paretoDensityNNReal α hα)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      (measurable_coe_nnreal_ennreal.comp (measurable_paretoDensityNNReal hα))
      (Measurable.lintegral_prod_left'
        (f := fun p : Metric.sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
        (hf.comp (measurable_polarEval E)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hd : paretoDensityNNReal α hα r =
      ⟨α * r ^ (-α - 1), mul_nonneg hα.le (Real.rpow_nonneg (hr₀.trans hr).le _)⟩ :=
    NNReal.eq (ite_eq_left (hr₀.trans (mem_Ioi.mp hr)))
  simp only [Pi.mul_apply, Function.comp_apply, hd,
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hα.le (Real.rpow_nonneg (hr₀.trans hr).le _))]
  rfl

/-- **Bochner polar change-of-variables formula (`setIntegral`)**: for `f : E → F` integrable on
`{x : E | r₀ < ‖x‖}` (`r₀ > 0`),
`∫ x in {r₀ < ‖x‖}, f x ∂μ` equals the iterated polar Bochner integral against
`paretoTailMeasure α` and `angularMeasure μ`. -/
theorem IsHomogeneousAwayFromZero.setIntegral_norm_gt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f : E → F} (hf : IntegrableOn f {x : E | r₀ < ‖x‖} μ) :
    ∫ x in {x : E | r₀ < ‖x‖}, f x ∂μ =
      (μ {x : E | 1 < ‖x‖}).toReal •
        ∫ r in Set.Ioi r₀, (α * r ^ (-α - 1)) •
          ∫ θ : Metric.sphere (0 : E) 1, f (r • (θ : E)) ∂ProbabilityTheory.angularMeasure μ := by
  let Γ := ProbabilityTheory.angularMeasure μ
  let ρ_rad := (volume.restrict (Ioi r₀)).withDensity
    (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞))
  let _ : IsProbabilityMeasure Γ := hμ.isProbabilityMeasure_angularMeasure hne hfin
  have _ : IsFiniteMeasure ρ_rad := isFiniteMeasure_withDensity_paretoDensity hα hr₀
  have h_rest := restrict_norm_gt_eq_map_prod hα hne hfin hμ hr₀
  have hf_map : Integrable f (((μ {x : E | 1 < ‖x‖}) • (Γ.prod ρ_rad)).map
      (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))) := by rwa [← h_rest]
  have hf_prod : Integrable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
      (Γ.prod ρ_rad) :=
    (integrable_smul_measure (hμ.measure_gt_one_pos hne hfin).ne'
      hfin.measure_gt_one_lt_top.ne).mp
      ((integrable_map_measure hf_map.aestronglyMeasurable
        (measurable_polarEval E).aemeasurable).mp hf_map)
  rw [h_rest, integral_map (measurable_polarEval E).aemeasurable hf_map.aestronglyMeasurable,
    integral_smul_measure, integral_prod_symm _ hf_prod]
  congr 1
  change ∫ r, ∫ θ, f (r • (θ : E)) ∂Γ
      ∂((volume.restrict (Ioi r₀)).withDensity
        (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞))) = _
  rw [← restrict_withDensity measurableSet_Ioi,
    setIntegral_withDensity_eq_setIntegral_smul (measurable_paretoDensityNNReal hα) _
      measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [NNReal.smul_def, show (paretoDensityNNReal α hα r : ℝ) = α * r ^ (-α - 1) by
    change (if 0 < r then α * r ^ (-α - 1) else 0) = α * r ^ (-α - 1)
    simp [hr₀.trans (mem_Ioi.mp hr)]]

/-- Real-valued specialization of `MeasureTheory.IsHomogeneousAwayFromZero.setIntegral_norm_gt`. -/
theorem IsHomogeneousAwayFromZero.setIntegral_norm_gt_real
    {μ : Measure E} {α : ℝ} (hα : 0 < α) (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f : E → ℝ} (hf : IntegrableOn f {x : E | r₀ < ‖x‖} μ) :
    ∫ x in {x : E | r₀ < ‖x‖}, f x ∂μ =
      (μ {x : E | 1 < ‖x‖}).toReal *
        ∫ r in Set.Ioi r₀, (α * r ^ (-α - 1)) *
          ∫ θ : Metric.sphere (0 : E) 1, f (r • (θ : E)) ∂ProbabilityTheory.angularMeasure μ := by
  simpa only [smul_eq_mul] using hμ.setIntegral_norm_gt hα hne hfin hr₀ hf

/-- Integrability on `{x : E | 1 < ‖x‖}` for functions dominated by `r ^ p * |f θ|` with `p < α`. -/
theorem IsHomogeneousAwayFromZero.integrableOn_norm_gt_one_of_homogeneous
    {μ : Measure E} {α p : ℝ} (hα : 0 < α) (hp : p < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ f (θ : E))
      (ProbabilityTheory.angularMeasure μ))
    (hf_hom : ∀ r : ℝ, 0 < r → ∀ θ : Metric.sphere (0 : E) 1,
      |f (r • (θ : E))| ≤ r ^ p * |f (θ : E)|) :
    IntegrableOn f {x : E | 1 < ‖x‖} μ := by
  let Γ := ProbabilityTheory.angularMeasure μ
  let ρ_rad := (volume.restrict (Ioi (1 : ℝ))).withDensity
    (fun x : ℝ ↦ (paretoDensityNNReal α hα x : ℝ≥0∞))
  let _ : IsProbabilityMeasure Γ := hμ.isProbabilityMeasure_angularMeasure hne hfin
  have _ : IsFiniteMeasure ρ_rad := isFiniteMeasure_withDensity_paretoDensity hα zero_lt_one
  have h_rest := restrict_norm_gt_eq_map_prod hα hne hfin hμ zero_lt_one
  have hf_ae : AEStronglyMeasurable f (((μ {x : E | 1 < ‖x‖}) • (Γ.prod ρ_rad)).map
      (fun q : Metric.sphere (0 : E) 1 × ℝ ↦ q.2 • (q.1 : E))) := h_rest ▸ hf_meas.restrict
  have h_rad_int : Integrable (fun r : ℝ ↦ r ^ p) ρ_rad := by
    change Integrable (fun r : ℝ ↦ r ^ p)
      ((volume.restrict (Ioi (1 : ℝ))).withDensity (ENNReal.ofNNReal ∘ paretoDensityNNReal α hα))
    rw [integrable_withDensity_iff
      (measurable_coe_nnreal_ennreal.comp (measurable_paretoDensityNNReal hα))
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
    have h_int_rpow : IntegrableOn (fun r : ℝ ↦ α * r ^ (p - α - 1)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := p - α - 1) (by linarith) zero_lt_one).const_mul α
    refine h_int_rpow.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
    have hd : ((ENNReal.ofNNReal ∘ paretoDensityNNReal α hα) r).toReal = α * r ^ (-α - 1) := by
      change (if 0 < r then α * r ^ (-α - 1) else 0) = α * r ^ (-α - 1)
      simp [hr0]
    rw [hd, ← mul_assoc, mul_comm (r ^ p) α, mul_assoc, ← Real.rpow_add hr0,
      show p + (-α - 1) = p - α - 1 by ring]
  have h_ioi : ∀ᵐ q ∂((μ {x : E | 1 < ‖x‖}) • (Γ.prod ρ_rad)), q.2 ∈ Ioi (1 : ℝ) := by
    have h1 : ∀ᵐ q ∂(Γ.prod ρ_rad), q.2 ∈ Ioi (1 : ℝ) := by
      rw [ae_iff, show {q : Metric.sphere (0 : E) 1 × ℝ | ¬ q.2 ∈ Ioi (1 : ℝ)} =
        univ ×ˢ (Ioi (1 : ℝ))ᶜ by ext ⟨θ, r⟩; simp, Measure.prod_prod]
      simp [ρ_rad, Iic_inter_Ioi]
    rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.mp h1, mul_zero]
  rw [IntegrableOn, h_rest]
  refine (integrable_map_measure hf_ae (measurable_polarEval E).aemeasurable).mpr
    (((integrable_smul_measure (hμ.measure_gt_one_pos hne hfin).ne'
      hfin.measure_gt_one_lt_top.ne).mpr (hf_int.norm.mul_prod h_rad_int)).mono'
      (hf_ae.comp_aemeasurable (measurable_polarEval E).aemeasurable) ?_)
  filter_upwards [h_ioi] with q hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact hf_hom q.2 (zero_lt_one.trans (mem_Ioi.mp hq)) q.1

/-- **Polar moment formula for positively `p`-homogeneous functions**: if `p < α` and
`f (r • θ) = r ^ p * f θ` for all `r > 0` and `θ ∈ sphere 0 1`, then
`∫ x in {1 < ‖x‖}, f x ∂μ = μ.real {1 < ‖x‖} * (α / (α - p)) * ∫ θ, f θ ∂angularMeasure μ`. -/
theorem IsHomogeneousAwayFromZero.setIntegral_norm_gt_one_of_homogeneous
    {μ : Measure E} {α p : ℝ} (hα : 0 < α) (hp : p < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ f (θ : E))
      (ProbabilityTheory.angularMeasure μ))
    (hf_hom : ∀ r : ℝ, 0 < r → ∀ θ : Metric.sphere (0 : E) 1,
      f (r • (θ : E)) = r ^ p * f (θ : E)) :
    ∫ x in {x : E | 1 < ‖x‖}, f x ∂μ =
      (μ {x : E | 1 < ‖x‖}).toReal * (α / (α - p)) *
        ∫ θ : Metric.sphere (0 : E) 1, f (θ : E) ∂ProbabilityTheory.angularMeasure μ := by
  have hint := hμ.integrableOn_norm_gt_one_of_homogeneous hα hp hne hfin hf_meas hf_int
    fun r hr θ ↦ by rw [hf_hom r hr θ, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr p)]
  rw [hμ.setIntegral_norm_gt_real hα hne hfin zero_lt_one hint]
  have hcongr : ∫ r in Ioi (1 : ℝ), (α * r ^ (-α - 1)) *
      ∫ θ : Metric.sphere (0 : E) 1, f (r • (θ : E)) ∂ProbabilityTheory.angularMeasure μ =
      (α * ∫ θ : Metric.sphere (0 : E) 1, f (θ : E) ∂ProbabilityTheory.angularMeasure μ) *
        ∫ r in Ioi (1 : ℝ), r ^ (p - α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
    simp_rw [hf_hom r hr0]
    rw [integral_const_mul, ← mul_assoc, mul_comm (α * r ^ (-α - 1)) (r ^ p),
      ← mul_assoc, mul_comm (r ^ p) α, mul_assoc α (r ^ p), ← Real.rpow_add hr0,
      show p + (-α - 1) = p - α - 1 by ring]
    ring
  rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show p - α - 1 + 1 = p - α by ring]
  have h1 : p - α ≠ 0 := by linarith
  have h2 : α - p ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- Integrability on `{x : E | 1 < ‖x‖}` for functions dominated by `r ^ 2 * |f θ|` when `2 < α`. -/
theorem IsHomogeneousAwayFromZero.integrableOn_norm_gt_one_of_sq_homogeneous
    {μ : Measure E} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ f (θ : E))
      (ProbabilityTheory.angularMeasure μ))
    (hf_hom : ∀ r : ℝ, 0 < r → ∀ θ : Metric.sphere (0 : E) 1,
      |f (r • (θ : E))| ≤ r ^ 2 * |f (θ : E)|) :
    IntegrableOn f {x : E | 1 < ‖x‖} μ :=
  hμ.integrableOn_norm_gt_one_of_homogeneous (by linarith) hα hne hfin hf_meas hf_int
    fun r hr θ ↦ by simpa only [Real.rpow_two] using hf_hom r hr θ

/-- **Polar second-moment formula**: if `2 < α` and `f (r • θ) = r ^ 2 * f θ` for all `r > 0`
and `θ ∈ sphere 0 1`, then
`∫ x in {1 < ‖x‖}, f x ∂μ = μ.real {1 < ‖x‖} * (α / (α - 2)) * ∫ θ, f θ ∂angularMeasure μ`. -/
theorem IsHomogeneousAwayFromZero.setIntegral_norm_gt_one_of_sq_homogeneous
    {μ : Measure E} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ f (θ : E))
      (ProbabilityTheory.angularMeasure μ))
    (hf_hom : ∀ r : ℝ, 0 < r → ∀ θ : Metric.sphere (0 : E) 1,
      f (r • (θ : E)) = r ^ 2 * f (θ : E)) :
    ∫ x in {x : E | 1 < ‖x‖}, f x ∂μ =
      (μ {x : E | 1 < ‖x‖}).toReal * (α / (α - 2)) *
        ∫ θ : Metric.sphere (0 : E) 1, f (θ : E) ∂ProbabilityTheory.angularMeasure μ :=
  hμ.setIntegral_norm_gt_one_of_homogeneous (by linarith) hα hne hfin hf_meas hf_int
    fun r hr θ ↦ by simpa only [Real.rpow_two] using hf_hom r hr θ

end Borel

end PolarDisintegration

end MeasureTheory

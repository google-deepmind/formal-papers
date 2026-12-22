module

public import PaperLib.Probability.BanachRegularVariation.PolarDisintegration

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Polar Representation of Regularly Varying Random Elements

This module develops the polar limit measure, the forward and converse weak-convergence
characterization of regular variation on separable Borel normed spaces via normalized angular
measures, and explicit Pareto witnesses, building on
`PaperLib.Probability.BanachRegularVariation.PolarDisintegration`:

1. **Polar limit measure (`ProbabilityTheory.polarLimitMeasure`)**: canonical homogeneous product
   reconstruction from tail index `α`, radial scale constant `c`, and angular probability measure
   `Γ` on `Metric.sphere (0 : E) 1`.
2. **Polar characterization of regular variation (`ProbabilityTheory.IsRegularlyVarying.polar_iff`,
   `ProbabilityTheory.IsRegularlyVarying.polar_iff_normalized`)**: forward weak convergence of
   `polarTailFiniteMeasure` in `FiniteMeasure (Metric.sphere (0 : E) 1)` on general Borel normed
   spaces, and the full equivalence with `IsRegularlyVarying` on separable Borel normed spaces.
3. **Non-vacuity and sharpness witnesses**: exact Dirac angular measure and second-moment
   evaluation for `paretoTailMeasure α` on `ℝ`, together with failure of square-integrability
   for `0 < α ≤ 2`.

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

private lemma measurableSet_Ioo_Ioi (a b : ℝ) :
    MeasurableSet {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b} :=
  (measurableSet_Ioi_gt a).inter (isOpen_lt continuous_subtypeVal continuous_const).measurableSet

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

private lemma paretoTailMeasure_Ioo {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) :
    paretoTailMeasure α (Ioo a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  have hset : Ioo a b ∪ Ici b = Ioi a := by
    ext x; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left (hab.trans_le),
      fun h ↦ (lt_or_ge x b).imp (fun hx ↦ ⟨h, hx⟩) id⟩
  have hdisj : Disjoint (Ioo a b) (Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2
  have hadd := congrArg (paretoTailMeasure α) hset
  rw [measure_union hdisj measurableSet_Ici,
    paretoTailMeasure_Ioi hα ha, paretoTailMeasure_Ici hα (ha.trans hab), add_comm] at hadd
  have hle : b ^ (-α) ≤ a ^ (-α) := by
    rw [Real.rpow_neg (ha.trans hab).le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha α) (Real.rpow_le_rpow ha.le hab.le hα.le)
  have hsum : ENNReal.ofReal (b ^ (-α)) + paretoTailMeasure α (Ioo a b) =
      ENNReal.ofReal (b ^ (-α)) + ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
    rw [hadd, ← ENNReal.ofReal_add (Real.rpow_nonneg (ha.trans hab).le _) (sub_nonneg.mpr hle),
      add_sub_cancel]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum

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

section PolarLimitMeasure

/-- Canonical homogeneous limit measure on `E` reconstructed from tail index `α`, scale factor
`c`, and angular measure `Γ` on `Metric.sphere (0 : E) 1`. -/
noncomputable def polarLimitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (α c : ℝ) (Γ : Measure (Metric.sphere (0 : E) 1)) : Measure E :=
  (ENNReal.ofReal c • (Γ.prod ((paretoTailMeasure α).comap
    (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)))).map
    (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E))

/-- Definitional unfolding of `ProbabilityTheory.polarLimitMeasure`. -/
theorem polarLimitMeasure_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (α c : ℝ) (Γ : Measure (Metric.sphere (0 : E) 1)) :
    polarLimitMeasure α c Γ =
      (ENNReal.ofReal c • (Γ.prod ((paretoTailMeasure α).comap
        (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)))).map
        (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) := by
  rfl

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `ProbabilityTheory.polarLimitMeasure` assigns zero mass to `{0}`. -/
@[simp, grind =]
theorem polarLimitMeasure_apply_singleton_zero (α c : ℝ) (Γ : Measure (Metric.sphere (0 : E) 1)) :
    polarLimitMeasure α c Γ {0} = 0 := by
  rw [polarLimitMeasure_def,
    Measure.map_apply (measurable_polarPosEval E) (measurableSet_singleton 0),
    show (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) ⁻¹' {0} = ∅ by
      ext ⟨θ, u⟩; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact smul_ne_zero u.property.ne'
        (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere θ]; exact one_ne_zero)),
    measure_empty]

/-- Sector evaluation of `ProbabilityTheory.polarLimitMeasure` on `{x : E | r < ‖x‖}` and
angular directions in `A ⊆ sphere (0 : E) 1`. -/
theorem polarLimitMeasure_norm_gt_and_dir_mem {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (Γ : Measure (Metric.sphere (0 : E) 1)) {r : ℝ} (hr : 0 < r)
    {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A) :
    polarLimitMeasure α c Γ {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      ENNReal.ofReal (c * r ^ (-α)) * Γ A := by
  let _ : SigmaFinite ((paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) :=
    sigmaFinite_comap_paretoTailMeasure hα
  have hpre : (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) ⁻¹'
      {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      A ×ˢ {u : Set.Ioi (0 : ℝ) | r < u.val} := by
    ext ⟨θ, u⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, norm_smul, Real.norm_of_nonneg u.property.le,
      norm_eq_of_mem_sphere θ, mul_one, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul,
      Subtype.val_injective.mem_set_image, and_comm]
  rw [polarLimitMeasure_def,
    Measure.map_apply (measurable_polarPosEval E) (measurableSet_norm_gt_and_dir_mem r hA),
    hpre, smul_apply, smul_eq_mul, Measure.prod_prod,
    comap_paretoTailMeasure_Ioi_gt hα hr, ENNReal.ofReal_mul hc]
  ac_rfl

/-- Unit-ball complement measure of `ProbabilityTheory.polarLimitMeasure`. -/
theorem polarLimitMeasure_norm_gt_one {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (Γ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure Γ] :
    polarLimitMeasure α c Γ {x : E | 1 < ‖x‖} = ENNReal.ofReal c := by
  rw [← sphere_univ_norm_gt E,
    polarLimitMeasure_norm_gt_and_dir_mem hα hc Γ zero_lt_one MeasurableSet.univ,
    Real.one_rpow, mul_one, measure_univ, mul_one]

/-- `ProbabilityTheory.polarLimitMeasure` is finite away from zero. -/
theorem isFiniteAwayFromZero_polarLimitMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (Γ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    IsFiniteAwayFromZero (polarLimitMeasure α c Γ) := by
  refine ⟨polarLimitMeasure_apply_singleton_zero α c Γ, fun r hr ↦ ?_⟩
  have hsub : {x : E | r ≤ ‖x‖} ⊆
      {x : E | r / 2 < ‖x‖ ∧
        ‖x‖⁻¹ • x ∈ (Subtype.val '' (univ : Set (Metric.sphere (0 : E) 1)))} := by
    intro x (hxr : r ≤ ‖x‖)
    have hx0 : 0 < ‖x‖ := hr.trans_le hxr
    refine ⟨by linarith, ?_⟩
    simp only [Subtype.coe_image_univ, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), inv_mul_cancel₀ hx0.ne']
  refine (measure_mono hsub).trans_lt ?_
  rw [polarLimitMeasure_norm_gt_and_dir_mem hα hc Γ (half_pos hr) MeasurableSet.univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Γ univ)

/-- For `c > 0` and a probability measure `Γ`, `ProbabilityTheory.polarLimitMeasure α c Γ` is
nonzero. -/
theorem polarLimitMeasure_ne_zero {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (Γ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure Γ] :
    polarLimitMeasure α c Γ ≠ 0 := by
  intro h0
  have h1 := polarLimitMeasure_norm_gt_one hα hc.le Γ
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at h1
  exact (ENNReal.ofReal_pos.mpr hc).ne' h1.symm

/-- The normalized angular measure of `ProbabilityTheory.polarLimitMeasure α c Γ` is `Γ`. -/
theorem angularMeasure_polarLimitMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (Γ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure Γ] :
    angularMeasure (polarLimitMeasure α c Γ) = Γ := by
  ext A hA
  rw [angularMeasure_apply _ hA, polarLimitMeasure_norm_gt_one hα hc.le Γ,
    polarLimitMeasure_norm_gt_and_dir_mem hα hc.le Γ zero_lt_one hA,
    Real.one_rpow, mul_one, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]

/-- `ProbabilityTheory.polarLimitMeasure` is homogeneous away from zero of index `α`. -/
theorem isHomogeneousAwayFromZero_polarLimitMeasure {α c : ℝ} (hα : 0 < α)
    (Γ : Measure (Metric.sphere (0 : E) 1)) :
    IsHomogeneousAwayFromZero (polarLimitMeasure α c Γ) α := by
  refine isHomogeneousAwayFromZero_iff.mpr fun t ht A hA _ ↦ ?_
  let ν_rad := (paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  let _ : SigmaFinite ν_rad := sigmaFinite_comap_paretoTailMeasure hα
  let φ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
      fun u ↦ ⟨t⁻¹ * u.val, mul_pos (inv_pos.mpr ht) u.property⟩
  have hφ : Measurable φ := (measurable_const.mul continuous_subtypeVal.measurable).subtype_mk
  have h_emb_rad : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  have h_rad_map : ν_rad.map φ = ENNReal.ofReal (t ^ (-α)) • ν_rad := by
    apply h_emb_rad.map_injective
    rw [Measure.map_map h_emb_rad.measurable hφ,
      show (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ∘ φ =
        (fun x : ℝ ↦ t⁻¹ * x) ∘ Subtype.val from rfl,
      ← Measure.map_map (measurable_const_mul t⁻¹) h_emb_rad.measurable,
      Measure.map_smul _ h_emb_rad.measurable.aemeasurable,
      map_comap_val_eq_restrict _ measurableSet_Ioi]
    ext S hS
    rw [Measure.map_apply (measurable_const_mul t⁻¹) hS,
      Measure.restrict_apply (measurable_const_mul t⁻¹ hS),
      smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    have hpre : (fun x : ℝ ↦ t⁻¹ * x) ⁻¹' S ∩ Ioi 0 = t • (S ∩ Ioi 0) := by
      ext x; refine ⟨fun ⟨hxS, hx0⟩ ↦
        ⟨t⁻¹ * x, ⟨hxS, mul_pos (inv_pos.mpr ht) hx0⟩, mul_inv_cancel_left₀ ht.ne' x⟩, ?_⟩
      rintro ⟨y, ⟨hyS, hy0⟩, rfl⟩; exact ⟨by simpa [ht.ne'] using hyS, mul_pos ht hy0⟩
    rw [hpre, (isHomogeneousAwayFromZero_paretoTailMeasure α).measure_smul_set ht
      (hS.inter measurableSet_Ioi) (fun h ↦ lt_irrefl 0 h.2)]
  have hpreA : (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) ⁻¹'
      (t • A) = Prod.map id φ ⁻¹'
        ((fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ p.2.val • (p.1 : E)) ⁻¹' A) := by
    ext ⟨θ, u⟩; simp only [mem_preimage, Prod.map_apply, id_eq, φ]
    refine ⟨?_, fun hm ↦
      ⟨(t⁻¹ * u.val) • (θ : E), hm, by dsimp only; rw [mul_smul, smul_inv_smul₀ ht.ne']⟩⟩
    rintro ⟨y, hyA, hy_eq⟩; dsimp only at hy_eq
    rwa [show (t⁻¹ * u.val) • (θ : E) = y by rw [← inv_smul_smul₀ ht.ne' y, hy_eq, mul_smul]]
  rw [polarLimitMeasure_def, Measure.map_apply (measurable_polarPosEval E)
      (hA.const_smul_of_ne_zero ht.ne'), Measure.map_apply (measurable_polarPosEval E) hA,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hpreA,
    ← Measure.map_apply (measurable_id.prodMap hφ) (measurable_polarPosEval E hA),
    ← Measure.map_prod_map Γ ν_rad measurable_id hφ, Measure.map_id, h_rad_map,
    Measure.prod_smul_right, smul_apply, smul_eq_mul]
  ac_rfl

end Borel

end PolarLimitMeasure

section PolarCharacterization

section Borel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized angular measure of a regularly varying limit measure `μ` packaged as a
`ProbabilityMeasure` on `Metric.sphere (0 : E) 1`. -/
noncomputable def IsRegularlyVaryingAlong.angularProbabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    ProbabilityMeasure (Metric.sphere (0 : E) 1) :=
  ⟨angularMeasure μ,
    h.isHomogeneousAwayFromZero_limit.isProbabilityMeasure_angularMeasure
      h.limit_ne_zero h.isFiniteAwayFromZero_limit⟩

/-- Definitional unfolding of `IsRegularlyVaryingAlong.angularProbabilityMeasure`. -/
theorem IsRegularlyVaryingAlong.angularProbabilityMeasure_def
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    h.angularProbabilityMeasure = ⟨angularMeasure μ,
      h.isHomogeneousAwayFromZero_limit.isProbabilityMeasure_angularMeasure
        h.limit_ne_zero h.isFiniteAwayFromZero_limit⟩ := by
  rfl

/-- Coercion of `IsRegularlyVaryingAlong.angularProbabilityMeasure` to `Measure`. -/
@[simp]
theorem IsRegularlyVaryingAlong.toMeasure_angularProbabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ) :
    (h.angularProbabilityMeasure : Measure (Metric.sphere (0 : E) 1)) = angularMeasure μ := by
  rfl

private noncomputable def radialIndicatorCut {z : ℝ} (hz : 0 < z)
    (g : Metric.sphere (0 : E) 1 →ᵇ ℝ) (x : E) : ℝ :=
  if hx : z < ‖x‖ then g ⟨‖x‖⁻¹ • x, by
    have hx0 : 0 < ‖x‖ := hz.trans hx
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), inv_mul_cancel₀ hx0.ne']⟩ else 0

private lemma measurable_radialIndicatorCut {z : ℝ} (hz : 0 < z)
    (g : Metric.sphere (0 : E) 1 →ᵇ ℝ) : Measurable (radialIndicatorCut hz g) := by
  have hcont : Continuous (fun x : {x : E | z < ‖x‖} ↦ (⟨‖x.val‖⁻¹ • x.val, by
      have hx0 : 0 < ‖x.val‖ := hz.trans x.property
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), inv_mul_cancel₀ hx0.ne']⟩ :
      Metric.sphere (0 : E) 1)) :=
    ((continuous_norm.comp continuous_subtypeVal).inv₀
      (fun x ↦ ne_of_gt (hz.trans x.property))).smul continuous_subtypeVal |>.subtype_mk _
  exact Measurable.dite (g.continuous.measurable.comp hcont.measurable) measurable_const
    (measurableSet_norm_gt E z)

private lemma integral_indicator_sphere_eq (ν : Measure E) {z : ℝ} (hz : 0 < z)
    (g : Metric.sphere (0 : E) 1 →ᵇ ℝ) :
    ∫ x, radialIndicatorCut hz g x ∂ν =
      ∫ θ : Metric.sphere (0 : E) 1, g θ ∂(((ν.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
        {y : {x : E | 0 < ‖x‖} | z < ‖y.val‖}).map (posNormProj E)) := by
  let ρ_z := (ν.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
    {y : {x : E | 0 < ‖x‖} | z < ‖y.val‖}
  have h_map_val : ρ_z.map (Subtype.val : {x : E | 0 < ‖x‖} → E) =
      ν.restrict {x : E | z < ‖x‖} := by
    ext A hA
    rw [Measure.map_apply measurableEmbedding_posNorm_val.measurable hA,
      Measure.restrict_apply (measurableEmbedding_posNorm_val.measurable hA),
      measurableEmbedding_posNorm_val.comap_apply, Measure.restrict_apply hA]
    congr 1; ext x
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨hxA, hxz⟩, rfl⟩ ↦ ⟨hxA, hxz⟩,
      fun ⟨hxA, hxz⟩ ↦ ⟨x, hz.trans hxz, ⟨hxA, hxz⟩, rfl⟩⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := {x : E | z < ‖x‖}) (f := radialIndicatorCut hz g) fun x (hx : ¬ z < ‖x‖) ↦
        dite_eq_right_iff.mpr fun h ↦ absurd h hx,
    ← h_map_val,
    integral_map measurableEmbedding_posNorm_val.measurable.aemeasurable
      (measurable_radialIndicatorCut hz g).aestronglyMeasurable]
  have hae : ∀ᵐ y ∂ρ_z, radialIndicatorCut hz g y.val = g (posNormProj E y) := by
    filter_upwards [ae_restrict_mem
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtypeVal)).measurableSet]
      with y hy
    rw [radialIndicatorCut, dite_eq_left_of_eq_true (eq_true (show z < ‖y.val‖ from hy))]
    exact congrArg g
      (Subtype.ext (TauCeti.homeomorphUnitSphereProdOfNormPos_apply_fst_coe E y).symm)
  rw [integral_congr_ae hae,
    integral_map measurable_posNormProj.aemeasurable g.continuous.measurable.aestronglyMeasurable]

private lemma polarTailMeasure_eq_map_scaledTailMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (c : ℝ≥0∞) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    polarTailMeasure P X c (b * t) =
      (((scaledTailMeasure P X c b).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
        {y : {x : E | 0 < ‖x‖} | t < ‖y.val‖}).map (posNormProj E) := by
  ext A hA
  rw [polarTailMeasure_apply hX c (mul_pos hb ht).le hA,
    Measure.map_apply measurable_posNormProj hA, Measure.restrict_apply (measurable_posNormProj hA),
    measurableEmbedding_posNorm_val.comap_apply, val_image_posNormProj_preimage_inter ht.le A,
    scaledTailMeasure_apply_of_notMem (hX.const_smul b⁻¹)
      (measurableSet_norm_gt_and_dir_mem t hA) (by simp [ht.not_gt])]
  congr 2; ext ω; simp only [mem_ofPred_eq, mem_preimage]
  have hn : ‖b⁻¹ • X ω‖ = b⁻¹ * ‖X ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [hn, inv_mul_eq_div, lt_div_iff₀ hb, mul_comm t b],
      by rwa [hn, mul_inv, inv_inv, smul_smul,
        show b * ‖X ω‖⁻¹ * b⁻¹ = ‖X ω‖⁻¹ by field_simp [hb.ne']]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rwa [hn, inv_mul_eq_div, lt_div_iff₀ hb, mul_comm t b] at h1,
      by rwa [hn, mul_inv, inv_inv, smul_smul,
        show b * ‖X ω‖⁻¹ * b⁻¹ = ‖X ω‖⁻¹ by field_simp [hb.ne']] at h2⟩⟩

/-- **Forward polar convergence**: if `X` is regularly varying of index `α` along `(b, μ)`
under a finite measure `P` on a Borel normed space `E`, then for every `z > 0`,
`polarTailFiniteMeasure P X n (b n * z)` converges weakly in
`FiniteMeasure (Metric.sphere (0 : E) 1)` to
`Real.toNNReal (μ.real {x : E | 1 < ‖x‖} * z ^ (-α)) • h.angularProbabilityMeasure.toFiniteMeasure`.
-/
theorem IsRegularlyVaryingAlong.tendsto_polarTailFiniteMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    {α : ℝ} {b : ℕ → ℝ} {μ : Measure E} (h : IsRegularlyVaryingAlong P X α b μ)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
      (𝓝 (Real.toNNReal (μ.real {x : E | 1 < ‖x‖} * z ^ (-α)) •
        h.angularProbabilityMeasure.toFiniteMeasure)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  let f := radialIndicatorCut hz g
  have hf_bd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖g‖, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp only [f, radialIndicatorCut]
    split_ifs; · exact g.norm_coe_le_norm _
    · rw [norm_zero]; exact norm_nonneg g
  have hf_cont : ∀ᵐ x ∂μ, ContinuousAt f x := by
    have hsub : {x : E | ¬ ContinuousAt f x} ⊆ Metric.sphere (0 : E) z := by
      intro x hx; by_contra hne_z; rw [mem_sphere_zero_iff_norm] at hne_z
      rcases lt_or_gt_of_ne hne_z with hlt | hgt
      · refine hx ((continuousAt_const (y := (0 : ℝ))).congr ?_)
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        exact (dite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h.le)).symm
      · have hcont_sub : Continuous (fun y : {y : E | z < ‖y‖} ↦ g ⟨‖y.val‖⁻¹ • y.val, by
            simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y.val)),
              inv_mul_cancel₀ (hz.trans y.property).ne']⟩) :=
          g.continuous.comp (((continuous_norm.comp continuous_subtypeVal).inv₀
            (fun y ↦ ne_of_gt (hz.trans y.property))).smul continuous_subtypeVal |>.subtype_mk _)
        exact hx ((continuousOn_iff_continuous_domRestrict.mpr
          (hcont_sub.congr fun y ↦
              (dite_eq_left_iff.mpr fun h ↦ absurd y.property h).symm)).continuousAt
            ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt))
    exact measure_mono_null hsub
      (h.isHomogeneousAwayFromZero_limit.sphere_measure_eq_zero h.isFiniteAwayFromZero_limit hz)
  have hint_tend := h.tendstoM0.tendsto_integral_of_ae_continuousAt_away
    (measurable_radialIndicatorCut hz g) hf_bd hz
    (fun x hx ↦ dite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h.le)) hf_cont
  have hlim_meas :
      (Real.toNNReal (μ.real {x : E | 1 < ‖x‖} * z ^ (-α)) •
        h.angularProbabilityMeasure.toFiniteMeasure : Measure (Metric.sphere (0 : E) 1)) =
      ((μ.comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
        {y : {x : E | 0 < ‖x‖} | z < ‖y.val‖}).map (posNormProj E) := by
    simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      h.toMeasure_angularProbabilityMeasure]
    ext A hA
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul]
    change ENNReal.ofReal (μ.real {x : E | 1 < ‖x‖} * z ^ (-α)) * angularMeasure μ A = _
    rw [Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal h.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne, mul_comm,
      Measure.map_apply measurable_posNormProj hA,
      Measure.restrict_apply (measurable_posNormProj hA),
      measurableEmbedding_posNorm_val.comap_apply, val_image_posNormProj_preimage_inter hz.le A,
      h.isHomogeneousAwayFromZero_limit.measure_norm_gt_and_dir_mem
        h.isFiniteAwayFromZero_limit hz hA]
    ac_rfl
  rw [integral_indicator_sphere_eq μ hz g, ← hlim_meas] at hint_tend
  refine hint_tend.congr' ?_
  filter_upwards [h.aemeasurable_inv_smul,
    h.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hn_inv hb_pos
  have hn_X : AEMeasurable X P := by
    rw [show X = fun ω ↦ b n • ((b n)⁻¹ • X ω) by
      ext ω; exact (smul_inv_smul₀ hb_pos.ne' (X ω)).symm]
    exact (measurable_const_smul (b n)).comp_aemeasurable hn_inv
  rw [toMeasure_polarTailFiniteMeasure,
    polarTailMeasure_eq_map_scaledTailMeasure hn_X ((n : ℝ≥0) : ℝ≥0∞) hb_pos hz,
    ENNReal.coe_natCast, ← integral_indicator_sphere_eq (scaledTailMeasure P X n (b n)) hz g]

private lemma aemeasurable_of_tendsto_polarTailFiniteMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    {α c : ℝ} {b : ℕ → ℝ} (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (hc : 0 < c) (hb : Tendsto b atTop atTop)
    (hpol : Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * 1)) atTop
      (𝓝 (Real.toNNReal (c * (1 : ℝ) ^ (-α)) • Γ.toFiniteMeasure))) :
    AEMeasurable X P := by
  by_cases hP0 : P = 0
  · rw [hP0]; exact aemeasurable_zero_measure
  · by_contra hX
    let x₀ : E := @Classical.ofNonempty E ⟨0⟩
    have hmap : P.map X = Measure.dirac x₀ := Measure.map_of_not_aemeasurable_of_ne_zero hX hP0
    have hlim_pos : 0 < ((Real.toNNReal (c * (1 : ℝ) ^ (-α)) • Γ.toFiniteMeasure).mass : ℝ) := by
      simp [FiniteMeasure.mass, hc]
    have hev_zero : ∀ᶠ n : ℕ in atTop,
        ((polarTailFiniteMeasure P X n (b n * 1)).mass : ℝ) = 0 := by
      filter_upwards [hb.eventually (eventually_gt_atTop ‖x₀‖)] with n hn
      have hsub : ((Measure.dirac x₀).comap (Subtype.val : {x : E | 0 < ‖x‖} → E)).restrict
          {x : {x : E | 0 < ‖x‖} | b n * 1 < ‖x.val‖} = 0 := by
        ext S hS
        have hnot : x₀ ∉ (Subtype.val : {x : E | 0 < ‖x‖} → E) ''
            (S ∩ {x : {x : E | 0 < ‖x‖} | b n * 1 < ‖x.val‖}) := by
          rintro ⟨y, ⟨_, hy⟩, hy_eq⟩; have hy1 : b n * 1 < ‖y.val‖ := hy; rw [hy_eq] at hy1
          linarith [show ‖x₀‖ < b n * 1 by simpa using hn]
        have hS' : MeasurableSet ((Subtype.val : {x : E | 0 < ‖x‖} → E) ''
            (S ∩ {x : {x : E | 0 < ‖x‖} | b n * 1 < ‖x.val‖})) :=
          measurableEmbedding_posNorm_val.measurableSet_image.mpr
            (hS.inter (isOpen_lt continuous_const
              (continuous_norm.comp continuous_subtypeVal)).measurableSet)
        rw [Measure.restrict_apply hS, measurableEmbedding_posNorm_val.comap_apply,
          Measure.dirac_apply' x₀ hS', Set.indicator_of_notMem hnot]
        rfl
      have h0 : polarTailMeasure P X (n : ℝ≥0) (b n * 1) = 0 := by
        rw [polarTailMeasure_def, hmap]; change ((n : ℝ≥0) : ℝ≥0∞) •
          ((((Measure.dirac x₀).comap _).restrict _).map (posNormProj E)) = 0
        rw [hsub, Measure.map_zero, smul_zero]
      have hmass0 : (polarTailFiniteMeasure P X n (b n * 1)).mass = 0 := by
        change ((polarTailFiniteMeasure P X n (b n * 1) :
          Measure (Metric.sphere (0 : E) 1)) univ).toNNReal = 0
        rw [toMeasure_polarTailFiniteMeasure, h0]; simp
      rw [hmass0, NNReal.coe_zero]
    exact hlim_pos.ne' (tendsto_nhds_unique ((NNReal.continuous_coe.tendsto _).comp hpol.mass)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)))

omit [NormedSpace ℝ E] in
private lemma isPiSystem_sphereProdIoo (Γ : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure Γ] :
    let S : Set (Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) :=
      {U | ∃ (A : Set (Metric.sphere (0 : E) 1)) (a b : ℝ),
        IsOpen A ∧ Γ (frontier A) = 0 ∧ 0 < a ∧ a < b ∧
          U = A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b}}
    IsPiSystem S ∧ (∀ U ∈ S, MeasurableSet U) ∧
      (∀ W : Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)), IsOpen W →
        ∀ p ∈ W, ∃ U ∈ S, U ∈ 𝓝 p ∧ U ⊆ W) := by
  refine ⟨?_, fun _ ⟨A, a, b, hA, _, _, _, hU⟩ ↦ hU ▸ hA.measurableSet.prod
    (measurableSet_Ioo_Ioi a b), ?_⟩
  · rintro _ ⟨A₁, a₁, b₁, hA₁, hf₁, ha₁, hab₁, rfl⟩ _ ⟨A₂, a₂, b₂, hA₂, hf₂, ha₂, hab₂, rfl⟩ _
    by_cases hlt : max a₁ a₂ < min b₁ b₂
    · refine ⟨A₁ ∩ A₂, max a₁ a₂, min b₁ b₂, hA₁.inter hA₂, ?_, lt_max_of_lt_left ha₁, hlt, ?_⟩
      · refine le_antisymm ((measure_mono (frontier_inter_subset A₁ A₂)).trans
          ((measure_union_le _ _).trans_eq ?_)) bot_le
        rw [measure_mono_null inter_subset_left hf₁, measure_mono_null inter_subset_right hf₂,
          add_zero]
      · ext ⟨θ, u⟩; simp [lt_min_iff, max_lt_iff]; tauto
    · refine ⟨∅, 1, 2, isOpen_empty, by simp, zero_lt_one, one_lt_two, ?_⟩
      ext ⟨θ, u⟩; simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_empty_iff_false,
        false_and, iff_false]
      rintro ⟨⟨_, ha₁', hb₁'⟩, ⟨_, ha₂', hb₂'⟩⟩
      exact hlt ((max_lt ha₁' ha₂').trans (lt_min hb₁' hb₂'))
  · intro W hW ⟨θ₀, u₀⟩ hpW
    obtain ⟨U₁, U₂, hU₁, hU₂, hθ₀, hu₀, hsub⟩ := isOpen_prod_iff.mp hW θ₀ u₀ hpW
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU₁ θ₀ hθ₀
    have hcount : {δ : ℝ | 0 < Γ (Metric.sphere θ₀ δ)}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_sphere.measurableSet)
        fun δ₁ δ₂ hne ↦ Set.disjoint_left.mpr fun θ h₁ h₂ ↦
          hne ((mem_sphere.mp h₁).symm.trans (mem_sphere.mp h₂))
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sph⟩ : ∃ δ ∈ Ioo 0 δ₀, Γ (Metric.sphere θ₀ δ) = 0 := by
      by_contra hnot; push Not at hnot
      exact (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono fun δ hδ ↦
        pos_iff_ne_zero.mpr (hnot δ hδ))).not_gt hδ₀
    obtain ⟨V', hV'_open, rfl⟩ := isOpen_induced_iff.mp hU₂
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.isOpen_iff.mp (hV'_open.inter isOpen_Ioi) u₀.val ⟨hu₀, u₀.property⟩
    refine ⟨Metric.ball θ₀ δ ×ˢ {u : Set.Ioi (0 : ℝ) | u₀.val - ε / 2 < u.val ∧
        u.val < u₀.val + ε / 2},
      ⟨Metric.ball θ₀ δ, u₀.val - ε / 2, u₀.val + ε / 2, Metric.isOpen_ball,
        le_antisymm ((measure_mono Metric.frontier_ball_subset_sphere).trans_eq hδ_sph) bot_le,
        (hε_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).2,
        by linarith, rfl⟩,
      (Metric.isOpen_ball.prod ((isOpen_lt continuous_const continuous_subtypeVal).inter
        (isOpen_lt continuous_subtypeVal continuous_const))).mem_nhds
        ⟨Metric.mem_ball_self hδ_pos, sub_lt_self u₀.val (half_pos hε_pos),
          lt_add_of_pos_right u₀.val (half_pos hε_pos)⟩, ?_⟩
    rintro ⟨θ, u⟩ ⟨hθ_mem, hu_lo, hu_hi⟩
    exact hsub ⟨hball (Metric.ball_subset_ball hδ_lt.le hθ_mem),
      (hε_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)).1⟩

omit [NormedSpace ℝ E] [BorelSpace E] in
private lemma tendsto_measure_prod_Ioo {α c s a' b : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hsa' : s ≤ a') (ha'b : a' < b) (Γ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure Γ]
    {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A)
    {ν_seq_m : ℕ → Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))}
    {ν_lim_m : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))}
    (h_seq_fin : ∀ n, IsFiniteMeasure (ν_seq_m n))
    (h_lim_Ioo : ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b}) =
      ENNReal.ofReal (c * (a' ^ (-α) - b ^ (-α)) * Γ.real A))
    (h_sector_lim : ∀ {t : ℝ}, s ≤ t →
      ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}) = ENNReal.ofReal (c * t ^ (-α)) * Γ A)
    (h_sector_tend : ∀ {t : ℝ}, s ≤ t →
      Tendsto (fun n ↦ ν_seq_m n (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val})) atTop
        (𝓝 (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val})))) :
    Tendsto (fun n ↦ ν_seq_m n (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b})) atTop
      (𝓝 (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b}))) := by
  let target : ℝ := c * (a' ^ (-α) - b ^ (-α)) * Γ.real A
  have h_diff_tend (t : ℝ) (ht : s ≤ t) :
      Tendsto (fun n ↦ (ν_seq_m n).real (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val}) -
        (ν_seq_m n).real (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}))
        atTop (𝓝 (c * (a' ^ (-α) - t ^ (-α)) * Γ.real A)) := by
    have hne1 : ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val}) ≠ ∞ := by
      rw [h_sector_lim hsa']; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hne2 : ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}) ≠ ∞ := by
      rw [h_sector_lim ht]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hlim_eq1 : (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val})).toReal -
        (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val})).toReal =
        c * (a' ^ (-α) - t ^ (-α)) * Γ.real A := by
      rw [h_sector_lim hsa', h_sector_lim ht, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg (hs.trans_le hsa').le _)),
        ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg (hs.trans_le ht).le _)),
        Measure.real]
      ring
    rw [← hlim_eq1]
    exact ((ENNReal.tendsto_toReal hne1).comp (h_sector_tend hsa')).sub
      ((ENNReal.tendsto_toReal hne2).comp (h_sector_tend ht))
  have h_real_tend :
      Tendsto (fun n ↦ (ν_seq_m n).real (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b}))
        atTop (𝓝 target) := by
    refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ ↦ c * (a' ^ (-α) - t ^ (-α)) * Γ.real A) b :=
        ((continuousAt_const.sub (Real.continuousAt_rpow_const _ _
          (Or.inl (hs.trans_le (hsa'.trans ha'b.le)).ne'))).const_mul c).mul continuousAt_const
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont (target - y) (sub_pos.mpr hy)
      let b' : ℝ := max (a' + (b - a') / 2) (b - δ / 2)
      have ha'b' : a' < b' := lt_max_of_lt_left (by linarith)
      have hb'b : b' < b := max_lt (by linarith) (by linarith)
      have hy_lt : y < c * (a' ^ (-α) - b' ^ (-α)) * Γ.real A := by
        have h1 := hδ_lt (show dist b' b < δ by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb'b)]
          linarith [le_max_right (a' + (b - a') / 2) (b - δ / 2)])
        dsimp only at h1; rw [Real.dist_eq, abs_lt] at h1; dsimp only [target] at h1; linarith
      filter_upwards [(tendsto_order.1 (h_diff_tend b' (hsa'.trans ha'b'.le))).1 y hy_lt] with n hn
      have _ := h_seq_fin n
      refine hn.trans_le ?_
      have hmono := measureReal_mono (μ := ν_seq_m n)
        (s₁ := A ×ˢ {u | a' < u.val} \ (A ×ˢ {u | b' < u.val}))
        (s₂ := A ×ˢ {u | a' < u.val ∧ u.val < b}) (by
          rintro ⟨θ, u⟩ ⟨⟨hθ, ha'u⟩, hnot⟩
          exact ⟨hθ, ha'u, (not_lt.mp fun hgt' ↦ hnot ⟨hθ, hgt'⟩).trans_lt hb'b⟩)
        (measure_ne_top _ _)
      rwa [measureReal_sdiff
        (Set.prod_mono_right (s := A) (t₁ := {u : Set.Ioi (0 : ℝ) | b' < u.val})
          (t₂ := {u : Set.Ioi (0 : ℝ) | a' < u.val}) fun _ h ↦ ha'b'.trans h)
        (hA.prod (measurableSet_Ioi_gt b')) (measure_ne_top _ _)] at hmono
    · filter_upwards [(tendsto_order.1 (h_diff_tend b (hsa'.trans ha'b.le))).2 y hy] with n hn
      have _ := h_seq_fin n
      refine lt_of_le_of_lt ?_ hn
      have hmono := measureReal_mono (μ := ν_seq_m n)
        (s₁ := A ×ˢ {u | a' < u.val ∧ u.val < b})
        (s₂ := A ×ˢ {u | a' < u.val} \ (A ×ˢ {u | b < u.val})) (by
          rintro ⟨θ, u⟩ ⟨hθ, ha'u, hub⟩
          exact ⟨⟨hθ, ha'u⟩, fun ⟨_, hbu⟩ ↦ lt_irrefl _ (hub.trans hbu)⟩) (measure_ne_top _ _)
      rwa [measureReal_sdiff
        (Set.prod_mono_right (s := A) (t₁ := {u : Set.Ioi (0 : ℝ) | b < u.val})
          (t₂ := {u : Set.Ioi (0 : ℝ) | a' < u.val}) fun _ h ↦ ha'b.trans h)
        (hA.prod (measurableSet_Ioi_gt b)) (measure_ne_top _ _)] at hmono
  dsimp only [target] at h_real_tend
  rw [h_lim_Ioo]
  have _ (n : ℕ) := h_seq_fin n
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.tendsto_ofReal h_real_tend

/-- **Reverse polar characterization**: if `0 < α`, `0 < c`, `b n → ∞`, and
`polarTailFiniteMeasure P X n (b n * z)` converges weakly in
`FiniteMeasure (Metric.sphere (0 : E) 1)` to `Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure`
for every `z > 0` on a separable Borel normed space `E`, then `X` is regularly varying of index
`α` along `(b, polarLimitMeasure α c Γ)`. -/
theorem isRegularlyVaryingAlong_polarLimitMeasure_of_tendsto_polarTailFiniteMeasure
    {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α c : ℝ} {b : ℕ → ℝ}
    (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1))
    (hα : 0 < α) (hc : 0 < c) (hb : Tendsto b atTop atTop)
    (hpol : ∀ z : ℝ, 0 < z →
      Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
        (𝓝 (Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure))) :
    IsRegularlyVaryingAlong P X α b
      (polarLimitMeasure α c (Γ : Measure (Metric.sphere (0 : E) 1))) := by
  have hX : AEMeasurable X P :=
    aemeasurable_of_tendsto_polarTailFiniteMeasure Γ hc hb (hpol 1 zero_lt_one)
  let μ := polarLimitMeasure α c (Γ : Measure (Metric.sphere (0 : E) 1))
  refine isRegularlyVaryingAlong_iff.mpr ⟨hα,
    polarLimitMeasure_ne_zero hα hc (Γ : Measure (Metric.sphere (0 : E) 1)),
    isFiniteAwayFromZero_polarLimitMeasure hα hc.le (Γ : Measure (Metric.sphere (0 : E) 1)),
    isHomogeneousAwayFromZero_polarLimitMeasure hα (Γ : Measure (Metric.sphere (0 : E) 1)), hb,
    isFiniteAwayFromZero_polarLimitMeasure hα hc.le (Γ : Measure (Metric.sphere (0 : E) 1)),
    Eventually.of_forall fun n ↦
      isFiniteAwayFromZero_scaledTailMeasure P X (ENNReal.natCast_ne_top n) (b n),
    fun f hf0 ↦ ?_⟩
  obtain ⟨r, hr, hzero⟩ := hf0
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  let e := (TauCeti.homeomorphUnitSphereProdOfNormPos E).toMeasurableEquiv
  let ν_rad := (paretoTailMeasure α).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  let _ : SigmaFinite ν_rad := sigmaFinite_comap_paretoTailMeasure hα
  let S_s : Set (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    univ ×ˢ {u : Set.Ioi (0 : ℝ) | s < u.val}
  have hSs : MeasurableSet S_s := MeasurableSet.univ.prod (measurableSet_Ioi_gt s)
  let ν_lim_m : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    (ENNReal.ofReal c • ((Γ : Measure _).prod ν_rad)).restrict S_s
  let ν_seq_m : ℕ → Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := fun n ↦
    (((scaledTailMeasure P X n (b n)).comap
      (Subtype.val : {x : E | 0 < ‖x‖} → E)).map e).restrict S_s
  have h_emb_rad : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  have h_lim_fin : IsFiniteMeasure ν_lim_m := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply, smul_eq_mul,
      Measure.prod_prod, comap_paretoTailMeasure_Ioi_gt hα hs, measure_univ, one_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have h_seq_fin (n : ℕ) : IsFiniteMeasure (ν_seq_m n) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.map_apply e.measurable hSs, measurableEmbedding_posNorm_val.comap_apply]
    refine (measure_mono ?_).trans_lt
      ((isFiniteAwayFromZero_scaledTailMeasure P X (ENNReal.natCast_ne_top n)
        (b n)).measure_gt_lt_top hs)
    rintro _ ⟨x, hx, rfl⟩; change s < ‖x.val‖
    have h2 : s < ((TauCeti.homeomorphUnitSphereProdOfNormPos E x).2 : ℝ) := hx.2
    rwa [TauCeti.homeomorphUnitSphereProdOfNormPos_apply_snd_coe] at h2⟩
  let ν_lim : FiniteMeasure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := ⟨ν_lim_m, h_lim_fin⟩
  let ν_seq : ℕ → FiniteMeasure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    fun n ↦ ⟨ν_seq_m n, h_seq_fin n⟩
  have hinter_sub {A : Set (Metric.sphere (0 : E) 1)} {t : ℝ} (ht : s ≤ t) :
      A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val} ∩ S_s = A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val} := by
    ext ⟨θ, u⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, S_s,
      and_iff_left_iff_imp]; exact fun h ↦ ht.trans_lt h.2
  have h_sector_lim {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A)
      {t : ℝ} (ht : s ≤ t) :
      ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}) =
        ENNReal.ofReal (c * t ^ (-α)) * (Γ : Measure _) A := by
    rw [Measure.restrict_apply (hA.prod (measurableSet_Ioi_gt t)), hinter_sub ht, smul_apply,
      smul_eq_mul, Measure.prod_prod, comap_paretoTailMeasure_Ioi_gt hα (hs.trans_le ht),
      ENNReal.ofReal_mul hc.le]
    ac_rfl
  have h_sector_seq {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A)
      {t : ℝ} (ht : s ≤ t) {n : ℕ} (hbn : 0 < b n) :
      ν_seq_m n (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}) = polarTailMeasure P X n (b n * t) A := by
    have hpre : e ⁻¹' (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}) =
        (posNormProj E) ⁻¹' A ∩ {x : {x : E | 0 < ‖x‖} | t < ‖x.val‖} := by
      ext x
      change ((TauCeti.homeomorphUnitSphereProdOfNormPos E x).1 ∈ A ∧
        t < ((TauCeti.homeomorphUnitSphereProdOfNormPos E x).2 : ℝ)) ↔
        (posNormProj E x ∈ A ∧ t < ‖x.val‖)
      rw [TauCeti.homeomorphUnitSphereProdOfNormPos_apply_snd_coe]; rfl
    rw [Measure.restrict_apply (hA.prod (measurableSet_Ioi_gt t)), hinter_sub ht,
      Measure.map_apply e.measurable (hA.prod (measurableSet_Ioi_gt t)), hpre,
      ← Measure.restrict_apply (measurable_posNormProj hA),
      ← Measure.map_apply measurable_posNormProj hA,
      ← polarTailMeasure_eq_map_scaledTailMeasure hX (n : ℝ≥0∞) hbn (hs.trans_le ht)]
  have h_sector_tend {A : Set (Metric.sphere (0 : E) 1)} (hA : MeasurableSet A)
      (hA_front : (Γ : Measure _) (frontier A) = 0) {t : ℝ} (ht : s ≤ t) :
      Tendsto (fun n ↦ ν_seq_m n (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val})) atTop
        (𝓝 (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | t < u.val}))) := by
    have hfront : ((Real.toNNReal (c * t ^ (-α)) • Γ.toFiniteMeasure : FiniteMeasure _) :
        Measure (Metric.sphere (0 : E) 1)) (frontier A) = 0 := by
      rw [FiniteMeasure.toMeasure_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _ hA_front
    have h_port := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (hpol t (hs.trans_le ht)) hfront
    simp only [toMeasure_polarTailFiniteMeasure, FiniteMeasure.toMeasure_smul,
      ← Measure.coe_nnreal_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      smul_apply, smul_eq_mul] at h_port
    rw [h_sector_lim hA ht]
    exact h_port.congr' (hb.eventually (eventually_gt_atTop 0) |>.mono fun n hbn ↦
      (h_sector_seq hA ht hbn).symm)
  have h_mass_tend : Tendsto (fun n ↦ (ν_seq n).mass) atTop (𝓝 ν_lim.mass) := by
    have h_univ := h_sector_tend MeasurableSet.univ (by simp) le_rfl
    have heq (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) :
        (ρ.restrict S_s) univ = (ρ.restrict S_s) (univ ×ˢ {u : Set.Ioi (0 : ℝ) | s < u.val}) := by
      change (ρ.restrict S_s) univ = (ρ.restrict S_s) S_s
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.restrict_apply hSs, inter_self]
    have h_univ' :
        Tendsto (fun n ↦ (ν_seq n : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) univ)
          atTop (𝓝 ((ν_lim : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) univ)) := by
      change Tendsto (fun n ↦ (ν_seq_m n) univ) atTop (𝓝 (ν_lim_m univ))
      simpa only [ν_seq_m, ν_lim_m, heq] using h_univ
    exact (ENNReal.tendsto_toNNReal
      (measure_ne_top (ν_lim : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) univ)).comp
        h_univ'
  have h_lim_ne : ν_lim ≠ 0 := by
    intro h0
    have h1 : ν_lim.val univ = 0 := by rw [h0]; simp
    have h2 : ν_lim.val univ = ENNReal.ofReal (c * s ^ (-α)) := by
      change ν_lim_m univ = _
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply, smul_eq_mul,
        Measure.prod_prod, comap_paretoTailMeasure_Ioi_gt hα hs, measure_univ, one_mul,
        ENNReal.ofReal_mul hc.le]
    rw [h1] at h2
    exact (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hs (-α)))).ne' h2.symm
  have h_sphere_ne : Nonempty (Metric.sphere (0 : E) 1) := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h1 : (Γ : Measure (Metric.sphere (0 : E) 1)) univ = 1 := measure_univ
    rw [eq_empty_of_isEmpty (univ : Set (Metric.sphere (0 : E) 1)), measure_empty] at h1
    exact zero_ne_one h1
  let _ : Nonempty (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    ⟨⟨Classical.arbitrary _, ⟨1, zero_lt_one⟩⟩⟩
  have h_finite_tend : Tendsto ν_seq atTop (𝓝 ν_lim) := by
    refine (FiniteMeasure.tendsto_normalize_iff_tendsto h_lim_ne).mp ⟨?_, h_mass_tend⟩
    obtain ⟨hS_pi, hS_meas, hS_nbhd⟩ :=
      isPiSystem_sphereProdIoo (Γ : Measure (Metric.sphere (0 : E) 1))
    refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hS_pi hS_meas hS_nbhd ?_
    rintro U ⟨A, a, b, hA, hA_front, ha, hab, rfl⟩
    have hU_tend :
        Tendsto (fun n ↦ (ν_seq n : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)))
          (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b}))
          atTop (𝓝 ((ν_lim : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)))
            (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b}))) := by
      have h_coe_seq (n : ℕ) : (ν_seq n : Measure _) = ν_seq_m n := rfl
      have h_coe_lim : (ν_lim : Measure _) = ν_lim_m := rfl
      by_cases hbs : b ≤ max a s
      · have hempty : A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b} ∩ S_s = ∅ := by
          ext ⟨θ, u⟩; simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_univ, true_and, S_s,
            mem_empty_iff_false, iff_false]; rintro ⟨⟨_, _, hub⟩, hus⟩
          rcases le_max_iff.mp hbs with hba | hbs' <;> linarith
        simp only [h_coe_seq, h_coe_lim, ν_seq_m, ν_lim_m,
          Measure.restrict_apply (hA.measurableSet.prod (measurableSet_Ioo_Ioi a b)),
          hempty, measure_empty]
        exact tendsto_const_nhds
      · push Not at hbs
        let a' : ℝ := max a s
        have hsa' : s ≤ a' := le_max_right a s
        have hcongr (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) :
            (ρ.restrict S_s) (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b}) =
              (ρ.restrict S_s) (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b}) := by
          rw [Measure.restrict_apply (hA.measurableSet.prod (measurableSet_Ioo_Ioi a b)),
            Measure.restrict_apply (hA.measurableSet.prod (measurableSet_Ioo_Ioi a' b))]
          congr 1; ext ⟨θ, u⟩; simp [S_s, a', max_lt_iff]; tauto
        change Tendsto (fun n ↦ (ν_seq_m n) (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b}))
          atTop (𝓝 (ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b})))
        dsimp only [ν_lim_m, ν_seq_m] at hcongr ⊢
        rw [hcongr _]; simp_rw [hcongr _]
        have h_lim_val : ν_lim_m (A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b}) =
            ENNReal.ofReal (c * (a' ^ (-α) - b ^ (-α)) * (Γ : Measure _).real A) := by
          have hinter : A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b} ∩ S_s =
              A ×ˢ {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b} := by
            ext ⟨θ, u⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_ofPred_eq, S_s,
              and_iff_left_iff_imp]; exact fun h ↦ hsa'.trans_lt h.2.1
          have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ''
              {u : Set.Ioi (0 : ℝ) | a' < u.val ∧ u.val < b} = Ioo a' b := by
            ext x; simp only [mem_image, mem_ofPred_eq, mem_Ioo, Subtype.exists]
            exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, (hs.trans_le hsa').trans hx.1, hx, rfl⟩⟩
          rw [Measure.restrict_apply (hA.measurableSet.prod (measurableSet_Ioo_Ioi a' b)),
            hinter, smul_apply, smul_eq_mul, Measure.prod_prod, h_emb_rad.comap_apply,
            himg, paretoTailMeasure_Ioo hα (hs.trans_le hsa') hbs,
            ← ENNReal.ofReal_toReal (measure_ne_top (Γ : Measure _) A),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hc.le]
          congr 1; rw [Measure.real]; ring
        exact tendsto_measure_prod_Ioo hc hs hsa' hbs (Γ : Measure (Metric.sphere (0 : E) 1))
          hA.measurableSet h_seq_fin h_lim_val (h_sector_lim hA.measurableSet)
          (h_sector_tend hA.measurableSet hA_front)
    have hmass_ne : ν_lim.mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff ν_lim).mpr h_lim_ne
    have hnorm_enn : Tendsto (fun n ↦ ((ν_seq n).normalize : Measure _)
        (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧ u.val < b})) atTop
        (𝓝 ((ν_lim.normalize : Measure _) (A ×ˢ {u : Set.Ioi (0 : ℝ) | a < u.val ∧
            u.val < b}))) := by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ν_lim h_lim_ne, smul_apply,
        ENNReal.smul_def, smul_eq_mul]
      refine (ENNReal.Tendsto.mul
        (ENNReal.tendsto_coe.mpr ((continuousAt_inv₀ hmass_ne).tendsto.comp h_mass_tend))
        (Or.inr (measure_ne_top _ _)) hU_tend (Or.inr ENNReal.coe_ne_top)).congr' ?_
      filter_upwards [h_mass_tend.eventually (isOpen_compl_singleton.mem_nhds hmass_ne)] with n hn
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (ν_seq n)
        ((FiniteMeasure.mass_ne_zero_iff (ν_seq n)).mp hn), smul_apply,
        ENNReal.smul_def, smul_eq_mul, Function.comp_apply]
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hnorm_enn
  let g : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ f (p.2.val • (p.1 : E)))
      (f.continuous.comp ((continuous_subtypeVal.comp continuous_snd).smul
        (continuous_subtypeVal.comp continuous_fst)))
      ‖f‖ (fun p ↦ f.norm_coe_le_norm _)
  have h_res_eq (ρ : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) :
      ∫ p, g p ∂(ρ.restrict S_s) = ∫ p, g p ∂ρ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    have hp_le : p.2.val ≤ s := not_lt.mp fun hgt ↦ hp ⟨trivial, hgt⟩
    exact hzero _ (by
      rw [norm_smul, Real.norm_of_nonneg p.2.property.le, norm_eq_of_mem_sphere p.1, mul_one]
      dsimp only [s] at hp_le; linarith)
  have h_lim_int :
      ∫ p, g p ∂(ν_lim : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) = ∫ x, f x ∂μ := by
    change ∫ p, g p ∂((ENNReal.ofReal c •
      ((Γ : Measure (Metric.sphere (0 : E) 1)).prod ν_rad)).restrict S_s) = _
    rw [h_res_eq]
    change ∫ p, f (p.2.val • (p.1 : E)) ∂(ENNReal.ofReal c •
        ((Γ : Measure (Metric.sphere (0 : E) 1)).prod ν_rad)) =
      ∫ x, f x ∂(polarLimitMeasure α c (Γ : Measure (Metric.sphere (0 : E) 1)))
    rw [polarLimitMeasure_def, integral_map (measurable_polarPosEval E).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  have h_seq_int (n : ℕ) :
      ∫ p, g p ∂(ν_seq n : Measure (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ))) =
        ∫ x, f x ∂(scaledTailMeasure P X n (b n)) := by
    let ρ_n := ((scaledTailMeasure P X n (b n)).comap
      (Subtype.val : {x : E | 0 < ‖x‖} → E)).map e
    change ∫ p, g p ∂(ρ_n.restrict S_s) = _
    rw [h_res_eq, ← map_polarPosEval_comap_eq_self
      (isFiniteAwayFromZero_scaledTailMeasure P X (ENNReal.natCast_ne_top n)
        (b n)).measure_singleton_zero]
    change ∫ p, f (p.2.val • (p.1 : E)) ∂ρ_n = ∫ x, f x ∂(ρ_n.map _)
    rw [integral_map (measurable_polarPosEval E).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  simpa only [h_lim_int, h_seq_int] using
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h_finite_tend) g

/-- **Polar characterization of regular variation**: on a separable Borel normed space `E`,
`X` is regularly varying of index `α` under a finite measure `P` if and only if `0 < α` and
there exist a scale sequence `b n → ∞`, a probability measure `Γ` on `Metric.sphere (0 : E) 1`,
and `c > 0` such that `polarTailFiniteMeasure P X n (b n * z)` converges weakly in
`FiniteMeasure (Metric.sphere (0 : E) 1)` to `Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure`
for every `z > 0`. -/
theorem IsRegularlyVarying.polar_iff
    {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α : ℝ} :
    IsRegularlyVarying P X α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1)) (c : ℝ),
        0 < c ∧ Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
              (𝓝 (Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure)) := by
  constructor
  · intro h
    obtain ⟨b, μ, hAlong⟩ := isRegularlyVarying_iff.mp h
    have hc_pos : 0 < μ.real {x : E | 1 < ‖x‖} := ENNReal.toReal_pos
      (hAlong.isHomogeneousAwayFromZero_limit.measure_gt_one_pos
        hAlong.limit_ne_zero hAlong.isFiniteAwayFromZero_limit).ne'
      hAlong.isFiniteAwayFromZero_limit.measure_gt_one_lt_top.ne
    exact ⟨hAlong.alpha_pos, b, hAlong.angularProbabilityMeasure, μ.real {x : E | 1 < ‖x‖},
      hc_pos, hAlong.tendsto_scale, fun z hz ↦ hAlong.tendsto_polarTailFiniteMeasure hz⟩
  · rintro ⟨hα, b, Γ, c, hc, hb, hpol⟩
    exact (isRegularlyVaryingAlong_polarLimitMeasure_of_tendsto_polarTailFiniteMeasure
      Γ hα hc hb hpol).isRegularlyVarying

/-- **Unit-ball normalized polar characterization of regular variation**: `IsRegularlyVarying P X α`
holds if and only if `0 < α` and there exist `b n → ∞` and a probability measure `Γ` on
`Metric.sphere (0 : E) 1` such that `polarTailFiniteMeasure P X n (b n * z)` converges weakly to
`Real.toNNReal (z ^ (-α)) • Γ.toFiniteMeasure` for every `z > 0`. -/
theorem IsRegularlyVarying.polar_iff_normalized
    {Ω : Type*} [MeasurableSpace Ω] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α : ℝ} :
    IsRegularlyVarying P X α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1)),
        Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
              (𝓝 (Real.toNNReal (z ^ (-α)) • Γ.toFiniteMeasure)) := by
  constructor
  · intro h
    obtain ⟨b, μ, hAlong, hμ1, _⟩ := h.exists_normalized
    have hμ1_real : μ.real {x : E | 1 < ‖x‖} = 1 := by rw [Measure.real, hμ1, ENNReal.toReal_one]
    exact ⟨hAlong.alpha_pos, b, hAlong.angularProbabilityMeasure, hAlong.tendsto_scale,
      fun z hz ↦ by simpa only [hμ1_real, one_mul] using hAlong.tendsto_polarTailFiniteMeasure hz⟩
  · rintro ⟨hα, b, Γ, hb, hpol⟩
    exact (isRegularlyVaryingAlong_polarLimitMeasure_of_tendsto_polarTailFiniteMeasure
      Γ hα zero_lt_one hb fun z hz ↦ by simpa only [one_mul] using hpol z hz).isRegularlyVarying

end Borel

end PolarCharacterization

section PolarWitnesses

private lemma restrict_paretoTailMeasure_norm_gt_one (α : ℝ) :
    (paretoTailMeasure α).restrict {x : ℝ | 1 < ‖x‖} = paretoMeasure 1 α := by
  have hgt : MeasurableSet {x : ℝ | 1 < ‖x‖} := measurableSet_norm_gt ℝ 1
  rw [paretoTailMeasure_def, restrict_withDensity hgt, ← withDensity_indicator hgt,
    TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with x hx1
  by_cases hx_gt : 1 < x
  · have hx0 : 0 < x := zero_lt_one.trans hx_gt
    rw [Set.indicator_of_mem (show x ∈ {x : ℝ | 1 < ‖x‖} by
        simp only [mem_ofPred_eq, Real.norm_of_nonneg hx0.le]; exact hx_gt),
      ite_eq_left_iff.mpr (fun h ↦ (h hx0).elim), paretoPDFReal]
    simp [hx_gt.le]
  · have hx_le : x < 1 := lt_of_le_of_ne (not_lt.mp hx_gt) hx1
    rw [paretoPDFReal]; simp only [not_le.mpr hx_le, ↓reduceIte, ENNReal.ofReal_zero]
    by_cases hnorm : 1 < ‖x‖
    · rw [Set.indicator_of_mem hnorm]
      exact ite_eq_right_iff.mpr fun hx0 ↦
        False.elim (not_lt.mpr hx_le.le (by rwa [Real.norm_of_nonneg hx0.le] at hnorm))
    · exact Set.indicator_of_notMem hnorm _

/-- **Angular measure of the canonical Pareto tail measure on `ℝ`**: for `α > 0`,
`angularMeasure (paretoTailMeasure α)` is the Dirac probability measure at `+1` on
`Metric.sphere (0 : ℝ) 1`. -/
theorem angularMeasure_paretoTailMeasure {α : ℝ} (hα : 0 < α) :
    angularMeasure (paretoTailMeasure α) = Measure.dirac ⟨1, by simp⟩ := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h1 : paretoTailMeasure α {x : ℝ | 1 < ‖x‖} = 1 := by
    rw [← Measure.restrict_apply_univ, restrict_paretoTailMeasure_norm_gt_one α]; exact measure_univ
  ext A hA
  have h_eq : paretoTailMeasure α {x : ℝ | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} =
      paretoMeasure 1 α {x : ℝ | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
    rw [← restrict_paretoTailMeasure_norm_gt_one α,
      Measure.restrict_apply (measurableSet_norm_gt_and_dir_mem 1 hA)]
    congr 1; ext x; exact (and_iff_left_of_imp fun hx ↦ hx.1).symm
  rw [angularMeasure_apply _ hA, h1, inv_one, one_mul, h_eq, Measure.dirac_apply' _ hA]
  by_cases hmem : (⟨1, by simp⟩ : Metric.sphere (0 : ℝ) 1) ∈ A
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hae : ∀ᵐ x : ℝ ∂paretoMeasure 1 α,
        x ∈ {x : ℝ | 1 < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ (Subtype.val '' A)} := by
      have hne1 : ∀ᵐ x : ℝ ∂paretoMeasure 1 α, x ≠ 1 := by
        rw [ae_iff, ← restrict_paretoTailMeasure_norm_gt_one α]
        have hdisj : ({1} : Set ℝ) ∩ {x : ℝ | 1 < ‖x‖} = ∅ := by ext x; simp
        rw [show {a : ℝ | ¬a ≠ 1} = {1} by ext x; simp,
          Measure.restrict_apply (measurableSet_singleton 1), hdisj, measure_empty]
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α, hne1] with x hx1 hne
      have hx1' : 1 < x := lt_of_le_of_ne hx1 hne.symm
      have hx0 : 0 < x := zero_lt_one.trans hx1'
      exact ⟨by rwa [Real.norm_of_nonneg hx0.le], ⟨1, by simp⟩, hmem,
        by simp [Real.norm_of_nonneg hx0.le, smul_eq_mul, inv_mul_cancel₀ hx0.ne']⟩
    exact (prob_compl_eq_zero_iff (measurableSet_norm_gt_and_dir_mem 1 hA)).mp
      (measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun _ h ↦ not_not.mpr h))
  · rw [Set.indicator_of_notMem hmem]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx1 hx_in
    obtain ⟨θ, hθA, hθ_eq⟩ := hx_in.2
    exact hmem ((Subtype.ext (by
      rw [hθ_eq, Real.norm_of_nonneg (zero_lt_one.trans_le hx1).le, smul_eq_mul,
        inv_mul_cancel₀ (zero_lt_one.trans_le hx1).ne']) : θ = ⟨1, by simp⟩) ▸ hθA)

/-- **Exact second moment on `{x : ℝ | 1 < ‖x‖}` for `2 < α`**:
`‖x‖ ^ 2` is integrable on `{1 < ‖x‖}` under `paretoTailMeasure α` with integral `α / (α - 2)`. -/
theorem setIntegral_sq_paretoTailMeasure_Ioi_one {α : ℝ} (hα : 2 < α) :
    IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ 2) {x : ℝ | 1 < ‖x‖} (paretoTailMeasure α) ∧
      ∫ x in {x : ℝ | 1 < ‖x‖}, ‖x‖ ^ 2 ∂(paretoTailMeasure α) = α / (α - 2) := by
  have hsq : (fun x : ℝ ↦ ‖x‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [IntegrableOn, hsq, restrict_paretoTailMeasure_norm_gt_one α]
  refine ⟨(TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one
    (by linarith)).mpr hα, ?_⟩
  rw [TauCeti.Probability.integral_pow_paretoMeasure zero_lt_one (n := 2) (by norm_num; exact hα)]
  norm_num

/-- **Sharpness counterexample for `0 < α ≤ 2`**: `‖x‖ ^ 2` fails to be integrable on
`{x : ℝ | 1 < ‖x‖}` under `paretoTailMeasure α`. -/
theorem not_integrableOn_sq_paretoTailMeasure_of_le_two {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    ¬ IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ 2) {x : ℝ | 1 < ‖x‖} (paretoTailMeasure α) := by
  have hsq : (fun x : ℝ ↦ ‖x‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [IntegrableOn, hsq, restrict_paretoTailMeasure_norm_gt_one α]
  exact TauCeti.Probability.not_integrable_sq_paretoMeasure zero_lt_one hα hα2

end PolarWitnesses

end ProbabilityTheory

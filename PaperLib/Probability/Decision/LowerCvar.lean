module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Quantile.Finite
import TauCeti.Probability.Quantile.Map

/-!
# Lower-Tail Value-at-Risk, Lower-Tail CVaR, Envelope Differentiability, and Tail Certificates

This module develops lower-tail Value-at-Risk (`lowerVaR`, `rvLowerVaR`) and CVaR (`lowerCVaR`,
`rvLowerCVaR`), the concave Rockafellar–Uryasev objective (`lowerRockafellarUryasevObj`), duality
with Expected Shortfall, endpoint limits (`0⁺`, `1⁻`), coherence, tail certificates, comonotonic
composition, the dual bound, and Fréchet envelope differentiability with a `Bool` witness.

## Main declarations

* `ProbabilityTheory.lowerVaR`, `ProbabilityTheory.lowerCVaR`,
  `ProbabilityTheory.lowerRockafellarUryasevObj`,
  `ProbabilityTheory.isGreatest_range_lowerRockafellarUryasevObj`,
  `ProbabilityTheory.lowerCVaR_eq_neg_expectedShortfall_map_neg`,
  `ProbabilityTheory.tendsto_lowerCVaR_nhdsLT_one`, `ProbabilityTheory.le_rvLowerCVaR_add`,
  `ProbabilityTheory.hasFDerivAt_rvLowerCVaR`,
  `ProbabilityTheory.exists_rvLowerCVaR_deriv_ne_tailConditional_fin2`.

## References

* Clinton Enwerem, John S. Baras, Calin Belta, *FIRMGrasp: A Friction-Informed Risk Margin for
  Robust Grasp Synthesis*, arXiv:2607.25049 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definitions and basic API -/

section Defs

/-- **Lower-tail Value-at-Risk** of `μ` at level `β`: `μ.quantile (1 - β)`. -/
noncomputable def lowerVaR (μ : Measure ℝ) (β : ℝ) : ℝ := μ.quantile (1 - β)

/-- Definitional equality for `ProbabilityTheory.lowerVaR`. -/
lemma lowerVaR_def (μ : Measure ℝ) : lowerVaR μ = fun β ↦ μ.quantile (1 - β) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lowerVaR`. -/
@[simp, grind =] lemma lowerVaR_apply (μ : Measure ℝ) (β : ℝ) :
    lowerVaR μ β = μ.quantile (1 - β) := by rfl

/-- **Lower-tail Conditional Value-at-Risk** (`lowerCVaR`) of `μ` at level `β`. -/
noncomputable def lowerCVaR (μ : Measure ℝ) (β : ℝ) : ℝ :=
  (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β), μ.quantile u

/-- Definitional equality for `ProbabilityTheory.lowerCVaR`. -/
lemma lowerCVaR_def (μ : Measure ℝ) :
    lowerCVaR μ = fun β ↦ (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β), μ.quantile u := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lowerCVaR`. -/
@[simp, grind =] lemma lowerCVaR_apply (μ : Measure ℝ) (β : ℝ) :
    lowerCVaR μ β = (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β), μ.quantile u := by rfl

/-- **Concave lower-tail Rockafellar–Uryasev objective**
`t - (1 - β)⁻¹ * ∫ x, max (t - x) 0 ∂μ`. -/
noncomputable def lowerRockafellarUryasevObj (μ : Measure ℝ) (β t : ℝ) : ℝ :=
  t - (1 - β)⁻¹ * ∫ x, max (t - x) 0 ∂μ

/-- Definitional equality for `ProbabilityTheory.lowerRockafellarUryasevObj`. -/
lemma lowerRockafellarUryasevObj_def (μ : Measure ℝ) (β : ℝ) :
    lowerRockafellarUryasevObj μ β = fun t ↦ t - (1 - β)⁻¹ * ∫ x, max (t - x) 0 ∂μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.lowerRockafellarUryasevObj`. -/
@[simp, grind =] lemma lowerRockafellarUryasevObj_apply (μ : Measure ℝ) (β t : ℝ) :
    lowerRockafellarUryasevObj μ β t = t - (1 - β)⁻¹ * ∫ x, max (t - x) 0 ∂μ := by rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random-variable lower-tail Value-at-Risk** `rvLowerVaR P β Z = lowerVaR (P.map Z) β`. -/
noncomputable def rvLowerVaR (P : Measure Ω) (β : ℝ) (Z : Ω → ℝ) : ℝ := lowerVaR (P.map Z) β

/-- Definitional equality for `ProbabilityTheory.rvLowerVaR`. -/
lemma rvLowerVaR_def (P : Measure Ω) (β : ℝ) :
    rvLowerVaR P β = fun Z ↦ lowerVaR (P.map Z) β := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvLowerVaR`. -/
@[simp, grind =] lemma rvLowerVaR_apply (P : Measure Ω) (β : ℝ) (Z : Ω → ℝ) :
    rvLowerVaR P β Z = lowerVaR (P.map Z) β := by rfl

/-- **Random-variable lower-tail CVaR** `rvLowerCVaR P β Z = lowerCVaR (P.map Z) β`. -/
noncomputable def rvLowerCVaR (P : Measure Ω) (β : ℝ) (Z : Ω → ℝ) : ℝ := lowerCVaR (P.map Z) β

/-- Definitional equality for `ProbabilityTheory.rvLowerCVaR`. -/
lemma rvLowerCVaR_def (P : Measure Ω) (β : ℝ) :
    rvLowerCVaR P β = fun Z ↦ lowerCVaR (P.map Z) β := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvLowerCVaR`. -/
@[simp, grind =] lemma rvLowerCVaR_apply (P : Measure Ω) (β : ℝ) (Z : Ω → ℝ) :
    rvLowerCVaR P β Z = lowerCVaR (P.map Z) β := by rfl

end Defs

private lemma rv_map_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›

private lemma rv_map_id_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : Integrable Z P) : Integrable id (P.map Z) :=
  (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ

/-! ### Rockafellar–Uryasev variational formula and upper-tail duality -/

section RockafellarUryasevAndDuality

private lemma isProbabilityMeasure_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (- ·)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›

private lemma integrable_id_map_neg {μ : Measure ℝ} (hμ : Integrable id μ) :
    Integrable id (μ.map (- ·)) :=
  (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hμ.neg

private lemma lowerRockafellarUryasevObj_eq_neg_rockafellarUryasevObj (μ : Measure ℝ)
    (β t : ℝ) :
    lowerRockafellarUryasevObj μ β t = -rockafellarUryasevObj (μ.map (- ·)) β (-t) := by
  rw [lowerRockafellarUryasevObj_apply, rockafellarUryasevObj_apply,
    integral_map measurable_neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    show (fun x : ℝ ↦ max (-x - -t) 0) = fun x ↦ max (t - x) 0 by ext x; congr 1; ring]; ring

private lemma integral_quantile_sub_Ioo_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (t : ℝ) :
    ∫ u in Ioo 0 (1 - β), (t - μ.quantile u) =
      (1 - β) * t - ∫ u in Ioo 0 (1 - β), μ.quantile u := by
  have hq := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
    (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le))
  rw [integral_sub (integrableOn_const (by simp)) hq, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (sub_pos.mpr hβ.2).le, smul_eq_mul]

private lemma integral_max_sub_eq_setIntegral_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : ∫ x, max (t - x) 0 ∂μ = ∫ u in Ioo 0 1, max (t - μ.quantile u) 0 := by
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  exact integral_map (Measure.measurable_quantile μ).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))

private lemma integrable_sub_pos_part {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) (v : ℝ) :
    Integrable (fun ω ↦ max (v - Z ω) 0) P :=
  ((integrable_const v).sub hZ).norm.mono'
    ((show Continuous (fun x : ℝ ↦ max (v - x) 0) by fun_prop).measurable.comp_aemeasurable
      hZ.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))

/-- `lowerRockafellarUryasevObj μ β` is concave on `Set.univ` when `β ∈ Set.Ioo 0 1`. -/
theorem concaveOn_lowerRockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ConcaveOn ℝ Set.univ (lowerRockafellarUryasevObj μ β) := by
  let _ := isProbabilityMeasure_map_neg (μ := μ)
  have hconv := (convexOn_rockafellarUryasevObj (integrable_id_map_neg hμ) hβ).comp_linearMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  exact (show (fun t ↦ -rockafellarUryasevObj (μ.map (- ·)) β ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) t)) =
    lowerRockafellarUryasevObj μ β by
      ext t; exact (lowerRockafellarUryasevObj_eq_neg_rockafellarUryasevObj μ β t).symm) ▸
    hconv.neg

/-- **Lower-tail Rockafellar–Uryasev upper bound**:
`lowerRockafellarUryasevObj μ β t ≤ lowerCVaR μ β`. -/
theorem lowerRockafellarUryasevObj_le_lowerCVaR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (t : ℝ) :
    lowerRockafellarUryasevObj μ β t ≤ lowerCVaR μ β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hs : Ioo 0 (1 - β) ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le)
  have hq := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set hs
  have hmax : IntegrableOn (fun u ↦ max (t - μ.quantile u) 0) (Ioo 0 1) :=
    (Measure.measurePreserving_quantile μ).integrable_comp_of_integrable
      (integrable_sub_pos_part hμ t)
  have hsub_le := (setIntegral_mono_on ((integrableOn_const (by simp)).sub hq)
    (hmax.mono_set hs) measurableSet_Ioo fun _ _ ↦ le_max_left _ _).trans
    (setIntegral_mono_set hmax (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ hs))
  rw [lowerRockafellarUryasevObj_apply, lowerCVaR_apply,
    integral_max_sub_eq_setIntegral_quantile]
  have hmul := mul_le_mul_of_nonneg_left
    ((integral_quantile_sub_Ioo_left hμ hβ t) ▸ hsub_le) (inv_nonneg.mpr h1β.le)
  rw [mul_sub, inv_mul_cancel_left₀ h1β.ne'] at hmul; linarith

/-- **Lower-tail Rockafellar–Uryasev attainment**:
`lowerRockafellarUryasevObj μ β (lowerVaR μ β) = lowerCVaR μ β`. -/
theorem lowerRockafellarUryasevObj_lowerVaR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    lowerRockafellarUryasevObj μ β (lowerVaR μ β) = lowerCVaR μ β := by
  set t := lowerVaR μ β
  have h1β_Ioo : 1 - β ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self _ hβ.1⟩
  have h_sdiff : ∫ u in Ioo 0 1, max (t - μ.quantile u) 0 =
      ∫ u in Ioo 0 (1 - β), max (t - μ.quantile u) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le)) fun u hu ↦ max_eq_right (sub_nonpos.mpr
        (Measure.monotoneOn_quantile μ h1β_Ioo hu.1 (not_lt.mp fun hlt ↦ hu.2 ⟨hu.1.1, hlt⟩)))
  have h_congr : ∫ u in Ioo 0 (1 - β), max (t - μ.quantile u) 0 =
      ∫ u in Ioo 0 (1 - β), (t - μ.quantile u) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left (sub_nonneg.mpr
      (Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans h1β_Ioo.2⟩ h1β_Ioo hu.2.le))
  rw [lowerRockafellarUryasevObj_apply, lowerCVaR_apply, integral_max_sub_eq_setIntegral_quantile,
    h_sdiff, h_congr, integral_quantile_sub_Ioo_left hμ hβ t, mul_sub,
    inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne']; ring

/-- **Lower-tail Rockafellar–Uryasev variational formula**: `lowerCVaR μ β` is the greatest
element of `Set.range (lowerRockafellarUryasevObj μ β)`. -/
theorem isGreatest_range_lowerRockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsGreatest (Set.range (lowerRockafellarUryasevObj μ β)) (lowerCVaR μ β) :=
  ⟨⟨lowerVaR μ β, lowerRockafellarUryasevObj_lowerVaR hμ hβ⟩,
    by rintro _ ⟨t, rfl⟩; exact lowerRockafellarUryasevObj_le_lowerCVaR hμ hβ t⟩

/-- `lowerVaR μ β` is a global maximizer of `lowerRockafellarUryasevObj μ β` on `Set.univ`. -/
theorem isMaxOn_lowerRockafellarUryasevObj_lowerVaR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsMaxOn (lowerRockafellarUryasevObj μ β) Set.univ (lowerVaR μ β) := fun t _ ↦
  (lowerRockafellarUryasevObj_le_lowerCVaR hμ hβ t).trans_eq
    (lowerRockafellarUryasevObj_lowerVaR hμ hβ).symm

/-- Quantile upper bound: `lowerCVaR μ β ≤ lowerVaR μ β` for `β ∈ Set.Ioo 0 1`. -/
theorem lowerCVaR_le_lowerVaR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    lowerCVaR μ β ≤ lowerVaR μ β := by
  rw [← lowerRockafellarUryasevObj_lowerVaR hμ hβ, lowerRockafellarUryasevObj_apply]
  exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hβ.2).le)
    (integral_nonneg fun _ ↦ le_max_right _ _))

/-- Random-variable quantile upper bound: `rvLowerCVaR P β Z ≤ rvLowerVaR P β Z`. -/
theorem rvLowerCVaR_le_rvLowerVaR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ}
    (hZ : Integrable Z P) : rvLowerCVaR P β Z ≤ rvLowerVaR P β Z := by
  have _ := rv_map_prob hZ.aemeasurable; exact lowerCVaR_le_lowerVaR (rv_map_id_integrable hZ) hβ

/-- **Duality between lower-tail CVaR and upper-tail Expected Shortfall**. -/
theorem lowerCVaR_eq_neg_expectedShortfall_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    lowerCVaR μ β = -expectedShortfall (μ.map (- ·)) β := by
  let _ := isProbabilityMeasure_map_neg (μ := μ); have hneg := integrable_id_map_neg hμ
  refine le_antisymm ?_ ?_
  · rw [← lowerRockafellarUryasevObj_lowerVaR hμ hβ,
      lowerRockafellarUryasevObj_eq_neg_rockafellarUryasevObj]
    exact neg_le_neg (expectedShortfall_le_rockafellarUryasevObj hneg hβ _)
  · rw [← rockafellarUryasevObj_valueAtRisk hneg hβ]
    have h := lowerRockafellarUryasevObj_le_lowerCVaR hμ hβ (-valueAtRisk (μ.map (- ·)) β)
    rwa [lowerRockafellarUryasevObj_eq_neg_rockafellarUryasevObj, neg_neg] at h

/-- **Random-variable duality between lower-tail CVaR and Expected Shortfall**. -/
theorem rvLowerCVaR_eq_neg_rvExpectedShortfall_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ}
    (hZ : Integrable Z P) : rvLowerCVaR P β Z = -rvExpectedShortfall P β (-Z) := by
  have _ := rv_map_prob hZ.aemeasurable
  rw [rvLowerCVaR_apply, rvExpectedShortfall_apply, show P.map (-Z) = (P.map Z).map (- ·) from
    (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hZ.aemeasurable).symm]
  exact lowerCVaR_eq_neg_expectedShortfall_map_neg (rv_map_id_integrable hZ) hβ

end RockafellarUryasevAndDuality

/-! ### Level monotonicity, endpoint limits, and coherence -/

section MonotonicityLimitsAndCoherence

/-- At confidence level `0`, lower-tail CVaR equals the mean `∫ x, x ∂μ`. -/
theorem lowerCVaR_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : lowerCVaR μ 0 = ∫ x, x ∂μ := by
  rw [lowerCVaR_apply, sub_zero, inv_one, one_mul, Measure.setIntegral_quantile_eq_integral]

private lemma lowerCVaR_eq_neg_expectedShortfall_map_neg_Ico {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    lowerCVaR μ β = -expectedShortfall (μ.map (- ·)) β := by
  rcases hβ.1.eq_or_lt with rfl | hpos
  · let _ := isProbabilityMeasure_map_neg (μ := μ)
    rw [lowerCVaR_zero, expectedShortfall_zero,
      integral_map (f := fun x : ℝ ↦ x) measurable_neg.aemeasurable aestronglyMeasurable_id,
      integral_neg, neg_neg]
  · exact lowerCVaR_eq_neg_expectedShortfall_map_neg hμ ⟨hpos, hβ.2⟩

/-- `β ↦ lowerCVaR μ β` is antitone (nonincreasing) on `Set.Ico 0 1`. -/
theorem antitoneOn_lowerCVaR {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    AntitoneOn (lowerCVaR μ) (Set.Ico 0 1) := fun β₁ hβ₁ β₂ hβ₂ hle ↦ by
  let _ := isProbabilityMeasure_map_neg (μ := μ)
  rw [lowerCVaR_eq_neg_expectedShortfall_map_neg_Ico hμ hβ₁,
    lowerCVaR_eq_neg_expectedShortfall_map_neg_Ico hμ hβ₂]
  exact neg_le_neg (monotoneOn_expectedShortfall (integrable_id_map_neg hμ) hβ₁ hβ₂ hle)

/-- Mean upper bound for lower-tail CVaR: `lowerCVaR μ β ≤ ∫ x, x ∂μ` on `Set.Ico 0 1`. -/
theorem lowerCVaR_le_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) : lowerCVaR μ β ≤ ∫ x, x ∂μ :=
  lowerCVaR_zero μ ▸ antitoneOn_lowerCVaR hμ ⟨le_rfl, zero_lt_one⟩ hβ hβ.1

/-- **Right endpoint limit at `0⁺`**: `lowerCVaR μ β → ∫ x, x ∂μ` as `β → 0⁺`. -/
theorem tendsto_lowerCVaR_nhdsGT_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Tendsto (lowerCVaR μ) (𝓝[>] 0) (𝓝 (∫ x, x ∂μ)) := by
  have hinv : Tendsto (fun β : ℝ ↦ (1 - β)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun β : ℝ ↦ (1 - β)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    simpa only [ContinuousWithinAt, sub_zero, inv_one] using hc.continuousWithinAt (s := Ioi 0)
  have hlim_int : Tendsto (fun β ↦ ∫ u in Ioo 0 1, (Ioo 0 (1 - β)).indicator μ.quantile u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioo 0 1, μ.quantile u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖μ.quantile u‖)
      (Filter.Eventually.of_forall fun _ ↦
        ((Measure.measurable_quantile μ).indicator measurableSet_Ioo).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦
        ae_of_all _ fun u ↦ norm_indicator_le_norm_self _ _)
      ((Measure.integrableOn_quantile_iff μ).mpr hμ).norm ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun u hu ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu.2)] with β hβ
    rw [indicator_of_mem (show u ∈ Ioo 0 (1 - β) from ⟨hu.1, by linarith [hβ.2]⟩)]
  simpa only [lowerCVaR_def, one_mul] using hinv.mul
    (Measure.setIntegral_quantile_eq_integral μ ▸ hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      symm; rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (sub_le_self _ hβ.1.le))]))

private lemma tendsto_one_sub_nhdsLT_one : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝[<] 1) (𝓝[>] 0) := by
  have hmap := (Filter.map_subLeft_nhdsLT (c := (1 : ℝ)) (a := 1)).le; rwa [sub_self] at hmap

/-- **Left endpoint limit at `1⁻` for laws bounded below**. -/
theorem tendsto_lowerCVaR_nhdsLT_one_of_ae_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hbound : ∀ᵐ x ∂μ, c ≤ x) (hpos : ∀ x, c < x → 0 < cdf μ x) :
    Tendsto (lowerCVaR μ) (𝓝[<] 1) (𝓝 c) := by
  have hq0 : Tendsto μ.quantile (𝓝[>] 0) (𝓝 c) :=
    EReal.tendsto_coe.1 (Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos μ hbound hpos)
  have hbounds : ∀ᶠ β in 𝓝[<] 1, c ≤ lowerCVaR μ β ∧ lowerCVaR μ β ≤ μ.quantile (1 - β) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    have hle : ∀ u ∈ Ioo 0 (1 - β), c ≤ μ.quantile u ∧ μ.quantile u ≤ μ.quantile (1 - β) :=
      fun u hu ↦ ⟨ordConnected_Ici.quantile_mem hbound hu.1 (hu.2.trans (sub_lt_self _ hβ.1)),
        Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans (sub_lt_self _ hβ.1)⟩
          ⟨h1β, sub_lt_self _ hβ.1⟩ hu.2.le⟩
    have hq_int : IntegrableOn μ.quantile (Ioo 0 (1 - β)) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (Measure.measurable_quantile μ).aestronglyMeasurable (max |c| |μ.quantile (1 - β)|) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun u hu ↦ ?_; rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hle u hu).1, neg_abs_le c, le_max_left |c| |μ.quantile (1 - β)|],
        (hle u hu).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hc_int := setIntegral_mono_on (integrableOn_const (by simp)) hq_int measurableSet_Ioo
      fun u hu ↦ (hle u hu).1
    have hq_le := setIntegral_mono_on hq_int (integrableOn_const (by simp)) measurableSet_Ioo
      fun u hu ↦ (hle u hu).2
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal h1β.le, smul_eq_mul] at hc_int hq_le; rw [lowerCVaR_apply]
    exact ⟨(inv_mul_cancel_left₀ h1β.ne' c).symm.trans_le
        (mul_le_mul_of_nonneg_left hc_int (inv_nonneg.mpr h1β.le)),
      (mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr h1β.le)).trans_eq
        (inv_mul_cancel_left₀ h1β.ne' _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hq0.comp tendsto_one_sub_nhdsLT_one)
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **General left endpoint limit at `1⁻`**: for any integrable probability law `μ` on `ℝ`,
`lowerCVaR μ β` converges in `EReal` as `β → 1⁻` to the infimum of `μ.support`. -/
theorem tendsto_lowerCVaR_nhdsLT_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto (fun β ↦ (lowerCVaR μ β : EReal)) (𝓝[<] 1)
      (𝓝 (⨅ x : μ.support, (x.val : EReal))) := by
  set a := ⨅ x : μ.support, (x.val : EReal)
  obtain ⟨x, hx⟩ := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have ha_top : a ≠ ⊤ :=
    ne_of_lt ((iInf_le (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩).trans_lt (EReal.coe_lt_top x))
  by_cases ha_bot : a = ⊥
  · rw [ha_bot]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by have hq := (Measure.tendsto_quantile_nhdsGT_zero μ).comp tendsto_one_sub_nhdsLT_one
          rwa [show (⨅ x : μ.support, (x.val : EReal)) = ⊥ from ha_bot] at hq)
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
    exact EReal.coe_le_coe_iff.mpr ((lowerCVaR_le_lowerVaR hμ hβ).trans_eq (lowerVaR_apply μ β))
  · have ha_coe : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
    rw [← ha_coe]; refine EReal.tendsto_coe.2 (tendsto_lowerCVaR_nhdsLT_one_of_ae_ge μ ?_ ?_)
    · filter_upwards [μ.support_mem_ae] with x hx
      have hle : a ≤ (x : EReal) := iInf_le (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩
      rw [← ha_coe] at hle; exact EReal.coe_le_coe_iff.mp hle
    · intro x hax
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp
        (show a < (x : EReal) by rw [← ha_coe, EReal.coe_lt_coe_iff]; exact hax)
      exact Measure.cdf_pos_of_mem_support_of_lt μ y.property (EReal.coe_lt_coe_iff.mp hy)

/-- Lower-tail CVaR of a Dirac measure `Measure.dirac a` equals `a` for `β ∈ Set.Ioo 0 1`. -/
theorem lowerCVaR_dirac (a : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    lowerCVaR (Measure.dirac a) β = a := by
  have hq : ∀ u ∈ Ioo (0 : ℝ) (1 - β), (Measure.dirac a).quantile u = a := fun u hu ↦ by
    have hu1 : u < 1 := hu.2.trans (sub_lt_self _ hβ.1)
    have hcdf (y : ℝ) : cdf (Measure.dirac a) y = if a ≤ y then 1 else 0 := by
      rw [cdf_eq_real, measureReal_def]
      by_cases h : a ≤ y <;> simp [Measure.dirac_apply' _ measurableSet_Iic, h]
    refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu1).mpr ?_) ?_
    · rw [hcdf, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hu1.le
    · have hle := Measure.le_cdf_quantile (Measure.dirac a) hu1; rw [hcdf] at hle
      by_contra hlt; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hle; exact hu.1.not_ge hle
  rw [lowerCVaR_apply, setIntegral_congr_fun measurableSet_Ioo hq, setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (sub_pos.mpr hβ.2).le,
    smul_eq_mul, inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne']

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower-tail CVaR of a deterministic constant `c` equals `c` for `β ∈ Set.Ioo 0 1`. -/
theorem rvLowerCVaR_const (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (c : ℝ) : rvLowerCVaR P β (fun _ ↦ c) = c := by
  rw [rvLowerCVaR_apply, Measure.map_const, measure_univ, one_smul]; exact lowerCVaR_dirac c hβ

/-- On a probability space, lower-tail CVaR of `0` vanishes for every `β ∈ Set.Ioo 0 1`. -/
theorem rvLowerCVaR_zero (P : Measure Ω) [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) : rvLowerCVaR P β 0 = 0 := rvLowerCVaR_const P hβ 0

/-- `rvLowerCVaR` is invariant under `P`-almost-everywhere equality. -/
theorem rvLowerCVaR_congr_ae {P : Measure Ω} {β : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvLowerCVaR P β X = rvLowerCVaR P β Y := by
  rw [rvLowerCVaR_apply, rvLowerCVaR_apply, Measure.map_congr hXY]

/-- **Almost-everywhere monotonicity of lower-tail CVaR** on `L¹(P)` for `β ∈ Set.Ioo 0 1`. -/
theorem rvLowerCVaR_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ᵐ[P] Y) : rvLowerCVaR P β X ≤ rvLowerCVaR P β Y := by
  rw [rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hX,
    rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hY]
  exact neg_le_neg
    (rvExpectedShortfall_mono_ae hβ hY.neg hX.neg (hXY.mono fun _ h ↦ neg_le_neg h))

/-- **Cash-translation equivariance of lower-tail CVaR** for `β ∈ Set.Ioo 0 1`. -/
theorem rvLowerCVaR_add_const {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvLowerCVaR P β (fun ω ↦ X ω + c) = rvLowerCVaR P β X + c := by
  have hXc : Integrable (fun ω ↦ X ω + c) P := hX.add (integrable_const c)
  rw [rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hXc,
    rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hX,
    show -(fun ω ↦ X ω + c) = fun ω ↦ (-X) ω + (-c) by ext ω; simp; ring,
    rvExpectedShortfall_add_const hβ hX.neg (-c)]; ring

/-- **Positive homogeneity of lower-tail CVaR** for `0 ≤ c` and `β ∈ Set.Ioo 0 1`. -/
theorem rvLowerCVaR_const_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvLowerCVaR P β (c • X) = c * rvLowerCVaR P β X := by
  rw [rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ (hX.smul c),
    rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hX,
    show -(c • X) = c • (-X) from (smul_neg c X).symm,
    rvExpectedShortfall_const_smul_of_nonneg hβ hX.neg hc]; ring

/-- Pointwise multiplication form of positive homogeneity for `rvLowerCVaR`. -/
theorem rvLowerCVaR_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvLowerCVaR P β (fun ω ↦ c * X ω) = c * rvLowerCVaR P β X :=
  rvLowerCVaR_const_smul_of_nonneg hβ hX hc

/-- **Superadditivity (concavity) of lower-tail CVaR** on `L¹(P)` for `β ∈ Set.Ioo 0 1`. -/
theorem le_rvLowerCVaR_add {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvLowerCVaR P β X + rvLowerCVaR P β Y ≤ rvLowerCVaR P β (X + Y) := by
  rw [rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hX,
    rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ hY,
    rvLowerCVaR_eq_neg_rvExpectedShortfall_neg hβ (hX.add hY), neg_add X Y, ← neg_add]
  exact neg_le_neg (rvExpectedShortfall_add_le hβ hX.neg hY.neg)

end MonotonicityLimitsAndCoherence

/-! ### Tail probability certificates and comonotonic composition -/

section TailCertificatesAndComposition
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **VaR tail probability certificate**: `β ≤ P.real {ω | rvLowerVaR P β Z ≤ Z ω}`. -/
theorem prob_le_of_rvLowerVaR {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    β ≤ P.real {ω | rvLowerVaR P β Z ≤ Z ω} := by
  have _ := rv_map_prob hZ; set v := rvLowerVaR P β Z
  have hle : P.real (Z ⁻¹' Iio v) ≤ 1 - β := by
    rw [← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iio]
    exact Measure.measureReal_Iio_quantile_le (P.map Z) (sub_pos.mpr hβ.2)
  rw [show {ω | v ≤ Z ω} = (Z ⁻¹' Iio v)ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ (hZ.nullMeasurable measurableSet_Iio)]; linarith

/-- **Strict positivity certificate**: `0 < rvLowerCVaR P β Z → β < P.real {ω | 0 < Z ω}`. -/
theorem prob_gt_zero_of_pos_rvLowerCVaR {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hpos : 0 < rvLowerCVaR P β Z) : β < P.real {ω | 0 < Z ω} := by
  have _ := rv_map_prob hZ.aemeasurable
  have hvar : 0 < (P.map Z).quantile (1 - β) := by
    simpa only [rvLowerVaR_apply, lowerVaR_apply] using
      hpos.trans_le (rvLowerCVaR_le_rvLowerVaR hβ hZ)
  have hcdf := (Measure.lt_quantile_iff (P.map Z) (sub_pos.mpr hβ.2) (sub_lt_self _ hβ.1)).mp hvar
  rw [Measure.cdf_map P Z hZ.aemeasurable 0] at hcdf
  rw [show {ω | 0 < Z ω} = (Z ⁻¹' Iic 0)ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub₀ (hZ.aemeasurable.nullMeasurable measurableSet_Iic)]; linarith

/-- Weak positivity certificate from positive lower-tail CVaR: `β ≤ P.real {ω | 0 < Z ω}`. -/
theorem prob_gt_zero_le_of_pos_rvLowerCVaR {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hpos : 0 < rvLowerCVaR P β Z) : β ≤ P.real {ω | 0 < Z ω} :=
  (prob_gt_zero_of_pos_rvLowerCVaR hβ hZ hpos).le

/-- **CVaR tail probability certificate**: `β ≤ P.real {ω | rvLowerCVaR P β Z ≤ Z ω}`. -/
theorem prob_ge_of_rvLowerCVaR {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    β ≤ P.real {ω | rvLowerCVaR P β Z ≤ Z ω} :=
  (prob_le_of_rvLowerVaR hβ hZ.aemeasurable).trans
    (measureReal_mono fun _ hω ↦ (rvLowerCVaR_le_rvLowerVaR hβ hZ).trans hω)

/-- **Quantile equivariance under monotone continuous composition**. -/
theorem quantile_map_comp_of_monotone_continuous {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf_cont : Continuous f) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (P.map (f ∘ Z)).quantile u = f ((P.map Z).quantile u) := by
  have _ := rv_map_prob hZ
  rw [← AEMeasurable.map_map_of_aemeasurable hf_cont.measurable.aemeasurable hZ]
  exact Measure.quantile_map_of_monotone hf_mono hf_cont hu.1 hu.2

/-- **Comonotonic invariance of lower-tail CVaR under monotone continuous transforms**. -/
theorem rvLowerCVaR_comp_of_monotone_continuous {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_cont : Continuous f) :
    rvLowerCVaR P β (f ∘ Z) = (1 - β)⁻¹ * ∫ u in Set.Ioo 0 (1 - β), f ((P.map Z).quantile u) := by
  rw [rvLowerCVaR_apply, lowerCVaR_apply]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
    quantile_map_comp_of_monotone_continuous hZ hf_mono hf_cont
      ⟨hu.1, hu.2.trans (sub_lt_self _ hβ.1)⟩

end TailCertificatesAndComposition

/-! ### Dual upper bound, envelope differentiability, and atom counterexample -/

section EnvelopeDifferentiability
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_bdd_mul {P : Measure Ω} {W f : Ω → ℝ} {C : ℝ}
    (hW_meas : Measurable W) (hW_bdd : ∀ ω, |W ω| ≤ C) (hf : Integrable f P) :
    Integrable (fun ω ↦ W ω * f ω) P :=
  (hf.norm.const_mul C).mono' (hW_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hW_bdd ω) (abs_nonneg _))

private lemma rvLowerCVaR_eq_ru {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    rvLowerCVaR P β Z =
      rvLowerVaR P β Z - (1 - β)⁻¹ * ∫ ω, max (rvLowerVaR P β Z - Z ω) 0 ∂P := by
  have _ := rv_map_prob hZ.aemeasurable
  rw [rvLowerCVaR_apply, ← lowerRockafellarUryasevObj_lowerVaR (rv_map_id_integrable hZ) hβ,
    lowerRockafellarUryasevObj_apply,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]; rfl

private lemma sub_integral_max_le_rvLowerCVaR {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (v : ℝ) :
    v - (1 - β)⁻¹ * ∫ ω, max (v - Z ω) 0 ∂P ≤ rvLowerCVaR P β Z := by
  have _ := rv_map_prob hZ.aemeasurable
  have h := lowerRockafellarUryasevObj_le_lowerCVaR (rv_map_id_integrable hZ) hβ v
  rwa [lowerRockafellarUryasevObj_apply,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at h

/-- **Dual Radon–Nikodym expectation bound for lower-tail CVaR**. -/
theorem rvLowerCVaR_le_integral_mul {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {W Z : Ω → ℝ} (hW0 : 0 ≤ W) (hW1 : ∀ ω, W ω ≤ (1 - β)⁻¹)
    (hW_int1 : ∫ ω, W ω ∂P = 1) (hZ : Integrable Z P) (hWZ : Integrable (fun ω ↦ W ω * Z ω) P) :
    rvLowerCVaR P β Z ≤ ∫ ω, W ω * Z ω ∂P := by
  have hW_int : Integrable W P := by
    by_contra hnot; rw [integral_undef hnot] at hW_int1; exact zero_ne_one hW_int1
  set v := rvLowerVaR P β Z
  have hru : rvLowerCVaR P β Z = v - (1 - β)⁻¹ * ∫ ω, max (v - Z ω) 0 ∂P :=
    rvLowerCVaR_eq_ru hβ hZ
  have hpt (ω) : -((1 - β)⁻¹ * max (v - Z ω) 0) ≤ W ω * Z ω - v * W ω := by
    linarith [mul_le_mul_of_nonneg_right (hW1 ω) (le_max_right (v - Z ω) 0),
      mul_nonneg (hW0 ω)
        (by linarith [le_max_left (v - Z ω) 0] : 0 ≤ Z ω - v + max (v - Z ω) 0)]
  have hint := integral_mono ((integrable_sub_pos_part hZ v).const_mul (1 - β)⁻¹).neg
    (hWZ.sub (hW_int.const_mul v)) hpt
  simp only [Pi.neg_apply, Pi.sub_apply, integral_neg, integral_const_mul,
    integral_sub hWZ (hW_int.const_mul v), hW_int1, mul_one] at hint; linarith

/-- **Exact tail probability at `rvLowerVaR` under a null-atom assumption**. -/
theorem measureReal_le_rvLowerVaR_eq_of_null_atom {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hatom : P {ω | Z ω = rvLowerVaR P β Z} = 0) :
    P.real {ω | Z ω ≤ rvLowerVaR P β Z} = 1 - β := by
  have _ := rv_map_prob hZ
  have hmap_atom : (P.map Z) {rvLowerVaR P β Z} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton _)]; exact hatom
  have hcdf := Measure.cdf_quantile' (P.map Z) (sub_pos.mpr hβ.2) (sub_lt_self _ hβ.1) hmap_atom
  rwa [Measure.cdf_map P Z hZ] at hcdf

/-- **Exact tail conditional expectation representation of lower-tail CVaR** under no-atom. -/
theorem rvLowerCVaR_eq_setIntegral_div_of_null_atom {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hatom : P {ω | Z ω = rvLowerVaR P β Z} = 0) :
    rvLowerCVaR P β Z = (1 - β)⁻¹ * ∫ ω in {ω | Z ω ≤ rvLowerVaR P β Z}, Z ω ∂P := by
  set v := rvLowerVaR P β Z; set Zm := hZ.aemeasurable.mk Z
  have hZ_ae : Z =ᵐ[P] Zm := hZ.aemeasurable.ae_eq_mk
  have hS_ae : ({ω | Z ω ≤ v} : Set Ω) =ᵐ[P] {ω | Zm ω ≤ v} :=
    hZ_ae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω]
  have hSm : MeasurableSet {ω | Zm ω ≤ v} :=
    measurableSet_le hZ.aemeasurable.measurable_mk measurable_const
  have hP_real : P.real {ω | Zm ω ≤ v} = 1 - β :=
    (measureReal_congr hS_ae).symm.trans
      (measureReal_le_rvLowerVaR_eq_of_null_atom hβ hZ.aemeasurable hatom)
  have hmax_ae : (fun ω ↦ max (v - Z ω) 0) =ᵐ[P] {ω | Zm ω ≤ v}.indicator (fun ω ↦ v - Zm ω) := by
    filter_upwards [hZ_ae] with ω hω
    rw [hω]; by_cases hle : Zm ω ≤ v
    · rw [indicator_of_mem hle, max_eq_left (sub_nonneg.mpr hle)]
    · rw [indicator_of_notMem hle, max_eq_right (sub_nonpos.mpr (not_le.mp hle).le)]
  have hset_eq : ∫ ω in {ω | Z ω ≤ v}, Z ω ∂P = ∫ ω in {ω | Zm ω ≤ v}, Zm ω ∂P := by
    rw [Measure.restrict_congr_set hS_ae]
    exact setIntegral_congr_ae hSm (hZ_ae.mono fun _ hω _ ↦ hω)
  have hint_max : ∫ ω, max (v - Z ω) 0 ∂P = (1 - β) * v - ∫ ω in {ω | Z ω ≤ v}, Z ω ∂P := by
    rw [integral_congr_ae hmax_ae, integral_indicator hSm,
      integral_sub (integrableOn_const (by simp)) (hZ.congr hZ_ae).integrableOn,
      setIntegral_const, hP_real, smul_eq_mul, mul_comm (1 - β) v, hset_eq]
  have hru : rvLowerCVaR P β Z = v - (1 - β)⁻¹ * ∫ ω, max (v - Z ω) 0 ∂P :=
    rvLowerCVaR_eq_ru hβ hZ
  rw [hru, hint_max, mul_sub, inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne']; ring

private lemma integrable_of_lip_ball {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {Z : E → Ω → ℝ} {θ₀ : E} {r : ℝ} {L : Ω → ℝ}
    (hL : Integrable L P) (hZ0 : Integrable (Z θ₀) P)
    (hZ_meas : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (Z θ) P)
    (hZ_lip : ∀ θ ∈ Metric.ball θ₀ r, ∀ᵐ ω ∂P, |Z θ ω - Z θ₀ ω| ≤ L ω * ‖θ - θ₀‖)
    {θ : E} (hθ : θ ∈ Metric.ball θ₀ r) : Integrable (Z θ) P := by
  refine integrable_of_norm_sub_le (hZ_meas θ hθ).aestronglyMeasurable hZ0
    (hL.norm.const_mul r) ?_
  filter_upwards [hZ_lip θ hθ] with ω hω
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine hω.trans ((mul_le_mul (Real.norm_eq_abs _ ▸ le_abs_self _)
    (dist_eq_norm θ θ₀ ▸ Metric.mem_ball.mp hθ).le (norm_nonneg _) (norm_nonneg _)).trans_eq
    (mul_comm _ _))

private lemma hasFDerivAt_integral_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {F : E → Ω → ℝ} {θ₀ : E} {r : ℝ} (hr : 0 < r)
    {LF : Ω → ℝ} (hLF : Integrable LF P) (hF_int : ∀ θ ∈ Metric.ball θ₀ r, Integrable (F θ) P)
    (hF_lip : ∀ θ ∈ Metric.ball θ₀ r, ∀ᵐ ω ∂P, |F θ ω - F θ₀ ω| ≤ LF ω * ‖θ - θ₀‖)
    (DF : Ω → E →L[ℝ] ℝ) (hDF : Integrable DF P)
    (hF_diff : ∀ᵐ ω ∂P, HasFDerivAt (fun θ ↦ F θ ω) (DF ω) θ₀)
    {D₀ : E →L[ℝ] ℝ} (hD₀ : ∀ u : E, D₀ u = ∫ ω, DF ω u ∂P) :
    HasFDerivAt (fun θ ↦ ∫ ω, F θ ω ∂P) D₀ θ₀ := by
  rw [hasFDerivAt_iff_tendsto]
  have hball : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  let Q : E → Ω → ℝ := fun θ ω ↦ ‖θ - θ₀‖⁻¹ * (F θ ω - F θ₀ ω - DF ω (θ - θ₀))
  have hQ_eq : ∀ θ ∈ Metric.ball θ₀ r,
      ‖θ - θ₀‖⁻¹ * ‖(∫ ω, F θ ω ∂P) - (∫ ω, F θ₀ ω ∂P) - D₀ (θ - θ₀)‖ =
        ‖∫ ω, Q θ ω ∂P‖ := fun θ hθ ↦ by
    have h1 : Integrable (fun ω ↦ F θ ω - F θ₀ ω) P :=
      (hF_int θ hθ).sub (hF_int θ₀ (Metric.mem_ball_self hr))
    have hid : ∫ ω, Q θ ω ∂P =
        ‖θ - θ₀‖⁻¹ * ((∫ ω, F θ ω ∂P) - (∫ ω, F θ₀ ω ∂P) - D₀ (θ - θ₀)) := by
      simp only [Q, integral_const_mul, integral_sub h1 (hDF.apply_continuousLinearMap (θ - θ₀)),
        integral_sub (hF_int θ hθ) (hF_int θ₀ (Metric.mem_ball_self hr)), ← hD₀ (θ - θ₀)]
    rw [hid, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have hQ_lim : Tendsto (fun θ ↦ ∫ ω, Q θ ω ∂P) (𝓝 θ₀) (𝓝 0) := by
    rw [← show (∫ _ : Ω, (0 : ℝ) ∂P) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖LF ω‖ + ‖DF ω‖) ?_ ?_
      (hLF.norm.add hDF.norm) ?_
    · filter_upwards [hball] with θ hθ
      exact (((hF_int θ hθ).aestronglyMeasurable.sub
        (hF_int θ₀ (Metric.mem_ball_self hr)).aestronglyMeasurable).sub
          (hDF.apply_continuousLinearMap (θ - θ₀)).aestronglyMeasurable).const_mul _
    · filter_upwards [hball] with θ hθ; filter_upwards [hF_lip θ hθ] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hsub : |F θ ω - F θ₀ ω - DF ω (θ - θ₀)| ≤ (‖LF ω‖ + ‖DF ω‖) * ‖θ - θ₀‖ := by
        have h1 := (abs_sub _ _).trans
          (add_le_add hω (Real.norm_eq_abs _ ▸ (DF ω).le_opNorm (θ - θ₀)))
        refine h1.trans ?_; rw [← add_mul]; gcongr; exact le_abs_self _
      refine le_trans (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (norm_nonneg _))) ?_
      rcases eq_or_ne ‖θ - θ₀‖ 0 with h0 | hne
      · rw [h0, mul_zero, mul_zero]; exact add_nonneg (norm_nonneg (LF ω)) (norm_nonneg (DF ω))
      · rw [← mul_assoc, mul_comm ‖θ - θ₀‖⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · filter_upwards [hF_diff] with ω hω
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Q, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using
        hasFDerivAt_iff_tendsto.mp hω
  simpa only [norm_zero] using hQ_lim.norm.congr'
    (by filter_upwards [hball] with θ hθ; exact (hQ_eq θ hθ).symm)

/-- **Rockafellar–Uryasev envelope differentiability theorem for lower-tail CVaR**: under
local integrable Lipschitz continuity, a.e. Fréchet differentiability with integrable derivative
`D`, and no atom at `rvLowerVaR P β (Z θ₀)`, `θ ↦ rvLowerCVaR P β (Z θ)` has Fréchet
derivative `(1 - β)⁻¹ • ∫ ω in {ω | Z θ₀ ω ≤ rvLowerVaR P β (Z θ₀)}, D ω ∂P` at `θ₀`. -/
theorem hasFDerivAt_rvLowerCVaR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {Z : E → Ω → ℝ} {θ₀ : E} {r : ℝ} (hr : 0 < r) {L : Ω → ℝ} (hL : Integrable L P)
    (hZ0 : Integrable (Z θ₀) P) (hZ_meas : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (Z θ) P)
    (hZ_lip : ∀ θ ∈ Metric.ball θ₀ r, ∀ᵐ ω ∂P, |Z θ ω - Z θ₀ ω| ≤ L ω * ‖θ - θ₀‖)
    {D : Ω → E →L[ℝ] ℝ} (hD : Integrable D P)
    (hZ_diff : ∀ᵐ ω ∂P, HasFDerivAt (fun θ ↦ Z θ ω) (D ω) θ₀)
    (hatom : P {ω | Z θ₀ ω = rvLowerVaR P β (Z θ₀)} = 0) :
    HasFDerivAt (fun θ ↦ rvLowerCVaR P β (Z θ))
      ((1 - β)⁻¹ • ∫ ω in {ω | Z θ₀ ω ≤ rvLowerVaR P β (Z θ₀)}, D ω ∂P) θ₀ := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  set v₀ := rvLowerVaR P β (Z θ₀); set Z₀m := hZ0.aemeasurable.mk (Z θ₀)
  have hZ₀_ae : Z θ₀ =ᵐ[P] Z₀m := hZ0.aemeasurable.ae_eq_mk
  set S₀ : Set Ω := {ω | Z θ₀ ω ≤ v₀}; set S₀m : Set Ω := {ω | Z₀m ω ≤ v₀}
  have hS_ae : S₀ =ᵐ[P] S₀m := hZ₀_ae.mono fun ω hω ↦ by simp only [S₀, S₀m, mem_ofPred_eq, hω]
  have hSm : MeasurableSet S₀m := measurableSet_le hZ0.aemeasurable.measurable_mk measurable_const
  set W₀ : Ω → ℝ := S₀m.indicator (fun _ ↦ (1 - β)⁻¹)
  have hW₀_meas : Measurable W₀ := measurable_const.indicator hSm
  have hW₀_nonneg : 0 ≤ W₀ := indicator_nonneg fun _ _ ↦ inv_nonneg.mpr h1β_pos.le
  have hW₀_le : ∀ ω, W₀ ω ≤ (1 - β)⁻¹ := fun ω ↦ by
    by_cases h : ω ∈ S₀m <;> simp [W₀, h, inv_nonneg.mpr h1β_pos.le]
  have hW₀_abs : ∀ ω, |W₀ ω| ≤ (1 - β)⁻¹ := fun ω ↦ (abs_of_nonneg (hW₀_nonneg ω)).symm ▸ hW₀_le ω
  have hW₀_int1 : ∫ ω, W₀ ω ∂P = 1 := by
    rw [integral_indicator hSm, setIntegral_const, ← measureReal_congr hS_ae,
      measureReal_le_rvLowerVaR_eq_of_null_atom hβ hZ0.aemeasurable hatom, smul_eq_mul,
      mul_inv_cancel₀ h1β_pos.ne']
  set D₀ : E →L[ℝ] ℝ := (1 - β)⁻¹ • ∫ ω in S₀, D ω ∂P
  have hD₀_apply (u : E) : D₀ u = (1 - β)⁻¹ * ∫ ω in S₀m, D ω u ∂P := by
    simp only [D₀, smul_apply, smul_eq_mul]
    rw [Measure.restrict_congr_set hS_ae, ContinuousLinearMap.integral_apply hD.restrict u]
  have hZ_int : ∀ θ ∈ Metric.ball θ₀ r, Integrable (Z θ) P := fun θ hθ ↦
    integrable_of_lip_ball hL hZ0 hZ_meas hZ_lip hθ
  let U : E → ℝ := fun θ ↦ ∫ ω, W₀ ω * Z θ ω ∂P
  have hU₀ : U θ₀ = rvLowerCVaR P β (Z θ₀) := by
    dsimp only [U]
    rw [show (fun ω ↦ W₀ ω * Z θ₀ ω) = S₀m.indicator (fun ω ↦ (1 - β)⁻¹ * Z θ₀ ω) by
        ext ω; by_cases h : ω ∈ S₀m <;> simp [W₀, h],
      integral_indicator hSm, integral_const_mul, ← Measure.restrict_congr_set hS_ae,
      rvLowerCVaR_eq_setIntegral_div_of_null_atom hβ hZ0 hatom]
  have hU_ge : ∀ θ ∈ Metric.ball θ₀ r, rvLowerCVaR P β (Z θ) ≤ U θ := fun θ hθ ↦
    rvLowerCVaR_le_integral_mul hβ hW₀_nonneg hW₀_le hW₀_int1 (hZ_int θ hθ)
      (integrable_bdd_mul hW₀_meas hW₀_abs (hZ_int θ hθ))
  have hU_diff : HasFDerivAt U D₀ θ₀ := by
    refine hasFDerivAt_integral_of_lip hr (hL.norm.const_mul (1 - β)⁻¹)
      (fun θ hθ ↦ integrable_bdd_mul hW₀_meas hW₀_abs (hZ_int θ hθ))
      (fun θ hθ ↦ (hZ_lip θ hθ).mono fun ω hω ↦ ?_) (fun ω ↦ W₀ ω • D ω) ?_
      (hZ_diff.mono fun ω hω ↦ hω.const_mul (W₀ ω)) (fun u ↦ ?_)
    · rw [← mul_sub, abs_mul]
      refine (mul_le_mul (hW₀_abs ω) hω (abs_nonneg _) (inv_nonneg.mpr h1β_pos.le)).trans ?_
      rw [← mul_assoc]; gcongr; rw [Real.norm_eq_abs]; exact le_abs_self _
    · refine (hD.norm.const_mul (1 - β)⁻¹).mono'
        (hW₀_meas.aestronglyMeasurable.smul hD.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hW₀_abs ω) (norm_nonneg _)
    · rw [hD₀_apply u, ← integral_const_mul, ← integral_indicator hSm]
      congr 1; ext ω; by_cases h : ω ∈ S₀m <;> simp [W₀, h]
  let G : E → ℝ := fun θ ↦ v₀ - (1 - β)⁻¹ * ∫ ω, max (v₀ - Z θ ω) 0 ∂P
  have hG₀ : G θ₀ = rvLowerCVaR P β (Z θ₀) := (rvLowerCVaR_eq_ru hβ hZ0).symm
  have hG_le : ∀ θ ∈ Metric.ball θ₀ r, G θ ≤ rvLowerCVaR P β (Z θ) := fun θ hθ ↦
    sub_integral_max_le_rvLowerCVaR hβ (hZ_int θ hθ) v₀
  have hmax_diff : HasFDerivAt (fun θ ↦ ∫ ω, max (v₀ - Z θ ω) 0 ∂P) (-((1 - β) • D₀)) θ₀ := by
    refine hasFDerivAt_integral_of_lip hr hL.norm
      (fun θ hθ ↦ integrable_sub_pos_part (hZ_int θ hθ) v₀)
      (fun θ hθ ↦ (hZ_lip θ hθ).mono fun ω hω ↦ ?_) (S₀m.indicator (-D))
      (hD.neg.indicator hSm) ?_ (fun u ↦ ?_)
    · have hlip : |max (v₀ - Z θ ω) 0 - max (v₀ - Z θ₀ ω) 0| ≤ |Z θ ω - Z θ₀ ω| := by
        simpa only [show (v₀ - Z θ ω) - (v₀ - Z θ₀ ω) = -(Z θ ω - Z θ₀ ω) by ring, abs_neg]
          using abs_max_sub_max_le_abs (v₀ - Z θ ω) (v₀ - Z θ₀ ω) 0
      exact hlip.trans (hω.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    · have hne_ae : ∀ᵐ ω ∂P, Z θ₀ ω ≠ v₀ := ae_iff.mpr (by simpa using hatom)
      have hmem_ae : ∀ᵐ ω ∂P, Z θ₀ ω ≤ v₀ ↔ ω ∈ S₀m := hS_ae.mono fun _ hω ↦ hω
      filter_upwards [hne_ae, hmem_ae, hZ_diff] with ω hne hmem_eq hdiff
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [indicator_of_mem (hmem_eq.mp hlt.le)]
        refine (hdiff.neg.const_add v₀).congr_of_eventuallyEq ?_
        filter_upwards [hdiff.continuousAt.eventually (eventually_lt_nhds hlt)] with θ hθ
        rw [max_eq_left (sub_nonneg.mpr hθ.le)]; simp only [Pi.neg_apply, sub_eq_add_neg]
      · rw [indicator_of_notMem (fun h ↦ hgt.not_ge (hmem_eq.mpr h))]
        refine (hasFDerivAt_const (0 : ℝ) θ₀).congr_of_eventuallyEq ?_
        filter_upwards [hdiff.continuousAt.eventually (eventually_gt_nhds hgt)] with θ hθ
        exact max_eq_right (sub_nonpos.mpr hθ.le)
    · rw [show (fun ω ↦ (S₀m.indicator (-D) ω) u) = S₀m.indicator (fun ω ↦ -(D ω u)) by
          ext ω; by_cases h : ω ∈ S₀m <;> simp [h], integral_indicator hSm, integral_neg]
      simp only [neg_apply, smul_apply, smul_eq_mul, hD₀_apply u]; field_simp [h1β_pos.ne']
  have hG_diff : HasFDerivAt G D₀ θ₀ := by
    have h0 := (hasFDerivAt_const v₀ θ₀).sub (hmax_diff.const_mul (1 - β)⁻¹)
    rwa [show (0 : E →L[ℝ] ℝ) - (1 - β)⁻¹ • -((1 - β) • D₀) = D₀ by
      ext u; simp only [smul_apply, neg_apply, smul_eq_mul, zero_sub, mul_neg, neg_neg]
      field_simp [h1β_pos.ne']] at h0
  rw [hasFDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      (hasFDerivAt_iff_tendsto.mp hG_diff).add (hasFDerivAt_iff_tendsto.mp hU_diff))
    (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [Metric.ball_mem_nhds θ₀ hr] with θ hθ
  have h1 := hG_le θ hθ; have h2 := hU_ge θ hθ
  have hnorm_le : |rvLowerCVaR P β (Z θ) - rvLowerCVaR P β (Z θ₀) - D₀ (θ - θ₀)| ≤
      |G θ - G θ₀ - D₀ (θ - θ₀)| + |U θ - U θ₀ - D₀ (θ - θ₀)| := abs_le.mpr
    ⟨by linarith [neg_abs_le (G θ - G θ₀ - D₀ (θ - θ₀)),
          abs_nonneg (U θ - U θ₀ - D₀ (θ - θ₀))],
      by linarith [le_abs_self (U θ - U θ₀ - D₀ (θ - θ₀)),
          abs_nonneg (G θ - G θ₀ - D₀ (θ - θ₀))]⟩
  simpa only [Real.norm_eq_abs, mul_add] using
    mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (norm_nonneg (θ - θ₀)))

/-- **Two-point `Bool` atom counterexample**: at `β = 1 / 4`, `Z θ b = if b then 1 + θ else 0`
has derivative `(1 / 3) • id` at `0`, while `Z 0` has an atom at `1` and both the envelope
integral (`2 / 3`) and naive tail conditional mean (`1 / 2`) differ from `1 / 3`. -/
theorem exists_rvLowerCVaR_deriv_ne_tailConditional_fin2 :
    ∃ (P : Measure Bool) (Z : ℝ → Bool → ℝ) (D : Bool → ℝ →L[ℝ] ℝ) (d : ℝ →L[ℝ] ℝ),
      IsProbabilityMeasure P ∧ (∀ θ b, HasFDerivAt (fun t ↦ Z t b) (D b) θ) ∧
      P {b | Z 0 b = rvLowerVaR P (1 / 4) (Z 0)} ≠ 0 ∧
      HasFDerivAt (fun θ ↦ rvLowerCVaR P (1 / 4) (Z θ)) d 0 ∧ d 1 = 1 / 3 ∧
      d ≠ (1 - (1 / 4 : ℝ))⁻¹ •
        ∫ b in {b | Z 0 b ≤ rvLowerVaR P (1 / 4) (Z 0)}, D b ∂P ∧
      d 1 ≠ (P.real {b | Z 0 b ≤ rvLowerVaR P (1 / 4) (Z 0)})⁻¹ *
        ∫ b in {b | Z 0 b ≤ rvLowerVaR P (1 / 4) (Z 0)}, (D b) 1 ∂P := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Z : ℝ → Bool → ℝ := fun θ b ↦ if b then 1 + θ else 0
  let D : Bool → ℝ →L[ℝ] ℝ := fun b ↦ if b then ContinuousLinearMap.id ℝ ℝ else 0
  let d : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hZ_diff : ∀ θ b, HasFDerivAt (fun t ↦ Z t b) (D b) θ := fun θ b ↦ by
    cases b <;> [simpa [Z, D] using hasFDerivAt_const (0 : ℝ) θ;
      simpa [Z, D] using (hasFDerivAt_id θ).const_add 1]
  have hvar0 : rvLowerVaR P (1 / 4) (Z 0) = 1 := by
    rw [rvLowerVaR_apply, lowerVaR_apply,
      TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ (by norm_num),
      show (Finset.univ.filter fun b : Bool ↦ Z 0 b < 1) = {false} by ext b; cases b <;> simp [Z],
      show (Finset.univ.filter fun b : Bool ↦ Z 0 b ≤ 1) = Finset.univ by
        ext b; cases b <;> simp [Z], Finset.card_univ, Fintype.card_bool]; norm_num
  have hatom : P {b | Z 0 b = rvLowerVaR P (1 / 4) (Z 0)} ≠ 0 := by
    rw [show {b | Z 0 b = rvLowerVaR P (1 / 4) (Z 0)} = {true} by
      rw [hvar0]; ext b; cases b <;> simp [Z]]
    dsimp only [P]; rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp
  have hcvar_eq : ∀ θ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      rvLowerCVaR P (1 / 4) (Z θ) = (1 + θ) / 3 := fun θ hθ ↦ by
    have hq1 : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), (P.map (Z θ)).quantile u = 0 := fun u hu ↦ by
      rw [TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _
          ⟨hu.1, hu.2.trans (by norm_num)⟩,
        show (Finset.univ.filter fun b : Bool ↦ Z θ b < 0) = ∅ by
          ext b; cases b <;> simp [Z]; linarith [hθ.1],
        show (Finset.univ.filter fun b : Bool ↦ Z θ b ≤ 0) = {false} by
          ext b; cases b <;> simp [Z]; linarith [hθ.1], Fintype.card_bool]
      exact ⟨by norm_num [hu.1], by norm_num [hu.2]⟩
    have hq2 : ∀ u ∈ Ioo (1 / 2 : ℝ) (3 / 4), (P.map (Z θ)).quantile u = 1 + θ := fun u hu ↦ by
      rw [TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _
          ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2.le.trans (by norm_num)⟩,
        show (Finset.univ.filter fun b : Bool ↦ Z θ b < 1 + θ) = {false} by
          ext b; cases b <;> simp [Z]; linarith [hθ.1],
        show (Finset.univ.filter fun b : Bool ↦ Z θ b ≤ 1 + θ) = Finset.univ by
          ext b; cases b <;> simp [Z]; linarith [hθ.1], Finset.card_univ, Fintype.card_bool]
      exact ⟨by norm_num [hu.1], by linarith [hu.2]⟩
    have hq_eq : ∫ u in Ioo 0 (3 / 4 : ℝ), (P.map (Z θ)).quantile u =
        ∫ _ in Ioo (1 / 2 : ℝ) (3 / 4 : ℝ), (1 + θ) := by
      rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 3 / 4),
        setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (0 : ℝ) (1 / 2))
          (h2 : _ ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ↦ h1.2.not_gt h2.1) measurableSet_Ioo
          ((integrableOn_const (by simp)).congr_fun (fun u hu ↦ (hq1 u hu).symm)
            measurableSet_Ioc)
          ((integrableOn_const (by simp)).congr_fun (fun u hu ↦ (hq2 u hu).symm)
            measurableSet_Ioo),
        setIntegral_congr_fun measurableSet_Ioc hq1, integral_zero, zero_add,
        setIntegral_congr_fun measurableSet_Ioo hq2]
    rw [rvLowerCVaR_apply, lowerCVaR_apply, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num,
      hq_eq, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  have hd_diff : HasFDerivAt (fun θ ↦ rvLowerCVaR P (1 / 4) (Z θ)) d 0 :=
    (((hasFDerivAt_id (0 : ℝ)).const_add 1).const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθ
          rw [hcvar_eq θ hθ]; dsimp; ring)
  have hS_univ : {b | Z 0 b ≤ rvLowerVaR P (1 / 4) (Z 0)} = Set.univ := by
    rw [hvar0]; ext b; cases b <;> simp [Z]
  have hint_D : ∫ b in {b | Z 0 b ≤ rvLowerVaR P (1 / 4) (Z 0)}, D b ∂P =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hS_univ, setIntegral_univ, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_bool, Fintype.sum_bool]; simp [D]
  refine ⟨P, Z, D, d, inferInstance, hZ_diff, hatom, hd_diff, by simp [d], fun heq ↦ ?_, ?_⟩
  · have h1 := DFunLike.congr_fun heq 1
    rw [smul_apply, hint_D] at h1; simp at h1; norm_num at h1
  · rw [hS_univ, setIntegral_univ, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_bool, Fintype.sum_bool, probReal_univ]; simp [D, d]

end EnvelopeDifferentiability

end ProbabilityTheory

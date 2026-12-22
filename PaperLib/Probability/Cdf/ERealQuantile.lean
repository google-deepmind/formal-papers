module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Probability.Cdf.LevyDistance
public import PaperLib.Probability.Decision.VaRDecomposition
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Cdf.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Extended-Real Quantiles, Random Quantile Intervals, and Weak Continuity

This module develops the extended-real lower quantile `ProbabilityTheory.erealLowerQuantile`
alongside `ProbabilityTheory.erealVaR`, establishes Giry measurability across all levels
`α ∈ ℝ`, proves Effros measurability and measurable selection for the quantile interval
`ProbabilityTheory.quantileInterval`, proves measurability of composed threshold evaluations
`P ↦ P(Ioi (T P))`, `P ↦ P(Iio (T P))`, and `P ↦ P({T P})`, and characterizes weak continuity
of interior quantiles on `ProbabilityMeasure ℝ` (van der Vaart Lemma 21.2).

## Main declarations

* `ProbabilityTheory.erealLowerQuantile`, `ProbabilityTheory.erealLowerQuantile_le_coe_iff`,
  `ProbabilityTheory.coe_lt_erealLowerQuantile_iff`,
  `ProbabilityTheory.erealLowerQuantile_eq_quantile`,
  `ProbabilityTheory.erealLowerQuantile_one_eq_essSup`,
  `ProbabilityTheory.erealLowerQuantile_le_erealVaR`,
  `ProbabilityTheory.continuousWithinAt_Iic_erealLowerQuantile`: extended-real lower quantile,
  Galois characterizations, `Measure.quantile` bridge, essential-supremum endpoint, and
  left-continuity.
* `ProbabilityTheory.measurable_erealLowerQuantile`, `ProbabilityTheory.measurable_erealVaR`:
  Giry measurability of extended-real lower and upper quantiles on `ProbabilityMeasure ℝ` for
  every level `α ∈ ℝ`.
* `ProbabilityTheory.quantileInterval`, `ProbabilityTheory.isEffrosMeasurable_quantileInterval`,
  `ProbabilityTheory.isEffrosMeasurable_quantileInterval_kernel`,
  `ProbabilityTheory.exists_everywhereMeasurableSelection_quantileInterval_kernel`: the closed
  quantile interval `[q_α⁻, q_α⁺]`, its Effros measurability, and measurable selection.
* `ProbabilityTheory.measurable_measureReal_Ioi_subtype`,
  `ProbabilityTheory.measurable_measureReal_Iio_subtype`,
  `ProbabilityTheory.measurable_measureReal_singleton_subtype`,
  `ProbabilityTheory.measurable_measureReal_Ici_subtype`,
  `ProbabilityTheory.measurable_measureReal_Iic_subtype`: measurability of composed threshold
  evaluations along measurable `ℝ`-valued threshold functionals on trace Giry spaces `𝒫` and
  general measurable families.
* `MeasureTheory.ProbabilityMeasure.continuousAt_quantile_iff_eq_upperQuantile`,
  `MeasureTheory.ProbabilityMeasure.continuousAt_upperQuantile_iff_eq_quantile`,
  `MeasureTheory.Measure.continuousAt_quantile_iff_eq_upperQuantile`,
  `MeasureTheory.ProbabilityMeasure.tfae_continuousAt_quantile`: weak continuity
  characterization for interior quantiles together with Gaussian, symmetric Bernoulli, and
  continuous-CDF plateau witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Extended-real lower quantile and endpoint theory -/

section ERealLowerQuantile

private lemma ereal_le_of_forall_le_coe {a b : EReal}
    (h : ∀ x : ℝ, b ≤ (x : EReal) → a ≤ (x : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | coe r => exact h r le_rfl
  | bot =>
    induction a using EReal.rec with
    | bot => exact le_rfl
    | coe s =>
      have hlt := EReal.coe_le_coe_iff.mp (h (s - 1) bot_le)
      linarith
    | top => exact absurd (h 0 bot_le) (by simp)

private lemma ereal_eq_of_le_coe_iff {a b : EReal}
    (h : ∀ x : ℝ, a ≤ (x : EReal) ↔ b ≤ (x : EReal)) : a = b :=
  le_antisymm (ereal_le_of_forall_le_coe fun x hx ↦ (h x).mpr hx)
    (ereal_le_of_forall_le_coe fun x hx ↦ (h x).mp hx)

/-- Extended-real lower quantile of a real measure `μ` at level `α`:
$$q_\alpha^-(\mu) := \inf \{ x \in \mathbb{R} : \alpha \le \mathrm{cdf}(\mu, x) \}
  \in \overline{\mathbb{R}}$$
for `0 < α`, and `⊥` for `α ≤ 0`. -/
noncomputable def erealLowerQuantile (μ : Measure ℝ) (α : ℝ) : EReal :=
  if α ≤ 0 then ⊥ else sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | α ≤ cdf μ x})

/-- Definitional unfolding of `ProbabilityTheory.erealLowerQuantile`. -/
theorem erealLowerQuantile_def (μ : Measure ℝ) (α : ℝ) :
    erealLowerQuantile μ α =
      if α ≤ 0 then ⊥ else sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | α ≤ cdf μ x}) :=
  rfl

/-- At nonpositive levels `α ≤ 0`, `ProbabilityTheory.erealLowerQuantile` equals `⊥`. -/
@[simp, grind =]
theorem erealLowerQuantile_of_nonpos (μ : Measure ℝ) {α : ℝ} (hα : α ≤ 0) :
    erealLowerQuantile μ α = ⊥ := by
  rw [erealLowerQuantile_def]
  split_ifs
  rfl

/-- At level `0`, `ProbabilityTheory.erealLowerQuantile` equals `⊥`. -/
theorem erealLowerQuantile_zero (μ : Measure ℝ) :
    erealLowerQuantile μ 0 = ⊥ :=
  erealLowerQuantile_of_nonpos μ le_rfl

/-- Above level `1`, `ProbabilityTheory.erealLowerQuantile` equals `⊤`. -/
@[simp, grind =]
theorem erealLowerQuantile_of_one_lt (μ : Measure ℝ) {α : ℝ} (hα : 1 < α) :
    erealLowerQuantile μ α = ⊤ := by
  rw [erealLowerQuantile_def]
  split_ifs with h
  · linarith
  have hempty : {x : ℝ | α ≤ cdf μ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (cdf_le_one μ x).trans_lt hα
  rw [hempty, Set.image_empty, sInf_empty]

/-- At positive levels `0 < α`, `erealLowerQuantile μ α` is the `EReal` infimum of
`{x : ℝ | α ≤ cdf μ x}`. -/
theorem erealLowerQuantile_of_pos (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    erealLowerQuantile μ α = sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | α ≤ cdf μ x}) := by
  rw [erealLowerQuantile_def]
  split_ifs with h
  · linarith
  rfl

/-- **Galois characterization of the extended-real lower quantile.** For every positive level
`0 < α` (including `α = 1`), `erealLowerQuantile μ α ≤ x ↔ α ≤ cdf μ x`. -/
theorem erealLowerQuantile_le_coe_iff (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) {x : ℝ} :
    erealLowerQuantile μ α ≤ (x : EReal) ↔ α ≤ cdf μ x := by
  rw [erealLowerQuantile_of_pos μ hα]
  refine ⟨fun hx ↦ ?_, fun hx ↦ sInf_le ⟨x, hx, rfl⟩⟩
  have hlim : Tendsto (fun n : ℕ ↦ cdf μ (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ x)) := by
    refine ((cdf μ).right_continuous x).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        le_add_of_nonneg_right (by positivity)⟩)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hlt : sInf ((fun y : ℝ ↦ (y : EReal)) '' {y : ℝ | α ≤ cdf μ y}) <
      ((x + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
    hx.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right x (by positivity)))
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := sInf_lt_iff.mp hlt
  exact hy.trans (monotone_cdf μ (EReal.coe_lt_coe_iff.mp hyx).le)

/-- Dual strict inequality characterization of `ProbabilityTheory.erealLowerQuantile` for
`0 < α`. -/
theorem coe_lt_erealLowerQuantile_iff (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) {x : ℝ} :
    (x : EReal) < erealLowerQuantile μ α ↔ cdf μ x < α := by
  simpa only [not_le] using (erealLowerQuantile_le_coe_iff μ hα (x := x)).not

/-- Probability-measure Galois characterization in terms of `μ.real (Set.Iic x)` for `0 < α`. -/
theorem erealLowerQuantile_le_coe_iff_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {x : ℝ} :
    erealLowerQuantile μ α ≤ (x : EReal) ↔ α ≤ μ.real (Set.Iic x) := by
  rw [erealLowerQuantile_le_coe_iff μ hα, cdf_eq_real]

/-- Dual strict probability-measure Galois characterization in terms of `μ.real (Set.Iic x)`
for `0 < α`. -/
theorem coe_lt_erealLowerQuantile_iff_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {x : ℝ} :
    (x : EReal) < erealLowerQuantile μ α ↔ μ.real (Set.Iic x) < α := by
  rw [coe_lt_erealLowerQuantile_iff μ hα, cdf_eq_real]

/-- For every positive level `0 < α`, `erealLowerQuantile μ α ≠ ⊥`. -/
theorem erealLowerQuantile_ne_bot_of_pos (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    erealLowerQuantile μ α ≠ ⊥ := by
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hα)).exists
  exact ne_of_gt ((EReal.bot_lt_coe b).trans ((coe_lt_erealLowerQuantile_iff μ hα).mpr hb))

/-- For every level `α < 1`, `erealLowerQuantile μ α ≠ ⊤`. -/
theorem erealLowerQuantile_ne_top_of_lt_one (μ : Measure ℝ) {α : ℝ} (hα : α < 1) :
    erealLowerQuantile μ α ≠ ⊤ := by
  rcases le_or_gt α 0 with h0 | h0
  · rw [erealLowerQuantile_of_nonpos μ h0]; exact bot_ne_top
  · obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (eventually_ge_nhds hα)).exists
    exact ne_of_lt (((erealLowerQuantile_le_coe_iff μ h0).mpr hb).trans_lt (EReal.coe_lt_top b))

/-- On `(0, 1)`, `ProbabilityTheory.erealLowerQuantile` coincides with the coercion of
`MeasureTheory.Measure.quantile`. -/
theorem erealLowerQuantile_eq_quantile (μ : Measure ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    erealLowerQuantile μ α = (μ.quantile α : EReal) :=
  ereal_eq_of_le_coe_iff fun _ ↦ by
    rw [erealLowerQuantile_le_coe_iff μ h0, EReal.coe_le_coe_iff, Measure.quantile_le_iff μ h0 h1]

/-- For a probability measure `μ`, `erealLowerQuantile μ 1` equals the essential supremum
`MeasureTheory.essSup` of the identity coercion `ℝ → EReal`. -/
theorem erealLowerQuantile_one_eq_essSup (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    erealLowerQuantile μ 1 = essSup (fun x : ℝ ↦ (x : EReal)) μ := by
  refine ereal_eq_of_le_coe_iff fun x ↦ ?_
  rw [erealLowerQuantile_le_coe_iff μ zero_lt_one]
  have h1 : 1 ≤ cdf μ x ↔ μ (Set.Iic x) = 1 := by
    rw [← ofReal_cdf μ x]
    constructor
    · intro h
      rw [le_antisymm (cdf_le_one μ x) h, ENNReal.ofReal_one]
    · intro h
      have hreal : ENNReal.ofReal (cdf μ x) = ENNReal.ofReal 1 := by
        simpa only [ENNReal.ofReal_one] using h
      exact ((ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg μ x) zero_le_one).mp hreal).ge
  have h2 : μ (Set.Iic x) = 1 ↔ μ (Set.Ioi x) = 0 := by
    rw [← Set.compl_Ioi, ← prob_compl_eq_zero_iff measurableSet_Ioi.compl, compl_compl]
  have h3 : μ (Set.Ioi x) = 0 ↔ ∀ᵐ y : ℝ ∂μ, (y : EReal) ≤ (x : EReal) := by
    rw [ae_iff]
    simp only [EReal.coe_le_coe_iff, not_le]
    rfl
  rw [h1, h2, h3]
  exact ⟨fun h ↦ essSup_le_of_ae_le (x : EReal) h,
    fun h ↦ (ae_le_essSup (f := fun y : ℝ ↦ (y : EReal)) (μ := μ)).mono fun _ hy ↦ hy.trans h⟩

/-- For a probability measure `μ`, `erealLowerQuantile μ 1` equals the supremum of the topological
support in `EReal`. -/
theorem erealLowerQuantile_one_eq_iSup_support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    erealLowerQuantile μ 1 = ⨆ x : μ.support, (x.val : EReal) := by
  rw [erealLowerQuantile_one_eq_essSup]
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [μ.support_mem_ae] with x hx
    exact le_iSup (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩
  · refine iSup_le fun y ↦ ?_
    by_contra! hlt
    obtain ⟨r, hsup_r, hry⟩ := EReal.exists_between_coe_real hlt
    have hae : ∀ᵐ x : ℝ ∂μ, x ≤ r :=
      (ae_le_essSup (f := fun z : ℝ ↦ (z : EReal)) (μ := μ)).mono fun _ hx ↦
        EReal.coe_le_coe_iff.mp (hx.trans hsup_r.le)
    have hnull : μ (Set.Ioi r) = 0 := by
      simpa only [ae_iff, not_le, Set.Ioi_def] using hae
    have hpos : 0 < μ (Set.Ioi r) :=
      (Measure.mem_support_iff_forall y.val).mp y.property (Set.Ioi r)
        (isOpen_Ioi.mem_nhds (EReal.coe_lt_coe_iff.mp hry))
    exact hpos.ne' hnull

/-- For a probability measure `μ`, `erealVaR μ 0` equals the infimum of the topological support in
`EReal`. -/
theorem erealVaR_zero_eq_iInf_support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    erealVaR μ 0 = ⨅ x : μ.support, (x.val : EReal) := by
  rw [erealVaR_zero]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    by_contra! hlt
    obtain ⟨r, hyr, hr_inf⟩ := EReal.exists_between_coe_real hlt
    have hae : ∀ᵐ x : ℝ ∂μ, r ≤ x :=
      (ae_essInf_le (f := fun z : ℝ ↦ (z : EReal)) (μ := μ)).mono fun _ hx ↦
        EReal.coe_le_coe_iff.mp (hr_inf.le.trans hx)
    have hnull : μ (Set.Iio r) = 0 := by
      simpa only [ae_iff, not_le, Set.Iio_def] using hae
    have hpos : 0 < μ (Set.Iio r) :=
      (Measure.mem_support_iff_forall y.val).mp y.property (Set.Iio r)
        (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mp hyr))
    exact hpos.ne' hnull
  · refine le_essInf_of_ae_le _ ?_
    filter_upwards [μ.support_mem_ae] with x hx
    exact iInf_le (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩

/-- `ProbabilityTheory.erealLowerQuantile` is monotone in the level `α`. -/
theorem monotone_erealLowerQuantile (μ : Measure ℝ) : Monotone (erealLowerQuantile μ) := by
  intro α₁ α₂ hα
  rcases le_or_gt α₁ 0 with h1 | h1
  · rw [erealLowerQuantile_of_nonpos μ h1]; exact bot_le
  · rw [erealLowerQuantile_of_pos μ h1, erealLowerQuantile_of_pos μ (h1.trans_le hα)]
    exact sInf_le_sInf (Set.image_mono fun _ hx ↦ hα.trans hx)

/-- For every real probability measure `μ` and level `α : ℝ`,
`erealLowerQuantile μ α ≤ erealVaR μ α`. -/
theorem erealLowerQuantile_le_erealVaR (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) :
    erealLowerQuantile μ α ≤ erealVaR μ α := by
  rcases le_or_gt α 0 with h0 | h0
  · rw [erealLowerQuantile_of_nonpos μ h0]; exact bot_le
  · rcases lt_or_ge α 1 with h1 | h1
    · rw [erealLowerQuantile_eq_quantile μ h0 h1, erealVaR_eq_upperQuantile μ h0 h1,
        EReal.coe_le_coe_iff]
      exact Measure.quantile_le_upperQuantile μ h0 h1
    · rw [erealVaR_of_one_le μ h1]; exact le_top

/-- Interleaving of extended-real upper and lower quantiles: if `α < β`, then
`erealVaR μ α ≤ erealLowerQuantile μ β`. -/
theorem erealVaR_le_erealLowerQuantile_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α β : ℝ} (h : α < β) : erealVaR μ α ≤ erealLowerQuantile μ β := by
  rcases lt_or_ge α 0 with hα0 | hα0
  · rw [erealVaR_of_neg μ hα0]; exact bot_le
  · rcases lt_or_ge 1 β with hβ1 | hβ1
    · rw [erealLowerQuantile_of_one_lt μ hβ1]; exact le_top
    · refine ereal_le_of_forall_le_coe fun x hx ↦ ?_
      have hα1 : α < 1 := h.trans_le hβ1
      have hβ0 : 0 < β := hα0.trans_lt h
      have hcdf : β ≤ cdf μ x := (erealLowerQuantile_le_coe_iff μ hβ0).mp hx
      by_contra! hlt
      obtain ⟨y, hxy, hy_var⟩ := EReal.exists_between_coe_real hlt
      have hy_lt : erealVaR μ α < (y : EReal) := by
        rw [erealVaR_lt_coe_iff μ hα1]
        have hsub : μ.real (Set.Iic x) ≤ μ.real (Set.Iio y) :=
          measureReal_mono fun z hz ↦ hz.trans_lt (EReal.coe_lt_coe_iff.mp hxy)
        rw [cdf_eq_real] at hcdf
        exact h.trans_le (hcdf.trans hsub)
      exact hy_lt.not_ge hy_var.le

/-- Left-continuity of `α ↦ erealLowerQuantile μ α` everywhere on `ℝ` in `EReal`. -/
theorem continuousWithinAt_Iic_erealLowerQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : ℝ) : ContinuousWithinAt (erealLowerQuantile μ) (Set.Iic α) α := by
  rw [← continuousWithinAt_Iio_iff_Iic]
  rcases lt_trichotomy α 0 with h0 | rfl | h0
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (erealLowerQuantile_of_nonpos μ h0.le)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h0)] with t ht
    exact erealLowerQuantile_of_nonpos μ ht.le
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (erealLowerQuantile_zero μ)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact erealLowerQuantile_of_nonpos μ (le_of_lt ht)
  · rcases lt_trichotomy α 1 with h1 | rfl | h1
    · refine ((continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
          (μ.continuousWithinAt_Iio_quantile h1)).congr_of_eventuallyEq ?_
          (erealLowerQuantile_eq_quantile μ h0 h1))
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds h0 h1)) self_mem_nhdsWithin]
        with t ht
      exact erealLowerQuantile_eq_quantile μ ht.1.1 ht.1.2
    · have h_tend : Tendsto (fun t : ℝ ↦ (μ.quantile t : EReal)) (𝓝[<] 1)
          (𝓝 (erealLowerQuantile μ 1)) := by
        rw [erealLowerQuantile_one_eq_iSup_support]
        exact μ.tendsto_quantile_nhdsLT_one
      refine h_tend.congr' ?_
      filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
        self_mem_nhdsWithin] with t ht
      exact (erealLowerQuantile_eq_quantile μ ht.1 ht.2).symm
    · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
        (erealLowerQuantile_of_one_lt μ h1)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h1)] with t ht
      exact erealLowerQuantile_of_one_lt μ ht

/-- Right-continuity of `α ↦ erealVaR μ α` everywhere on `ℝ` in `EReal`. -/
theorem continuousWithinAt_Ici_erealVaR (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) :
    ContinuousWithinAt (erealVaR μ) (Set.Ici α) α := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  rcases lt_trichotomy α 0 with h0 | rfl | h0
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (erealVaR_of_neg μ h0)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h0)] with t ht
    exact erealVaR_of_neg μ ht
  · have h_tend : Tendsto (fun t : ℝ ↦ (μ.upperQuantile t : EReal)) (𝓝[>] 0)
        (𝓝 (erealVaR μ 0)) := by
      rw [erealVaR_zero_eq_iInf_support]
      exact μ.tendsto_upperQuantile_nhdsGT_zero
    refine h_tend.congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with t ht
    exact (erealVaR_eq_upperQuantile μ ht.2 ht.1).symm
  · rcases lt_or_ge α 1 with h1 | h1
    · refine ((continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
          (μ.continuousWithinAt_Ioi_upperQuantile h0)).congr_of_eventuallyEq ?_
          (erealVaR_eq_upperQuantile μ h0 h1))
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds h0 h1)) self_mem_nhdsWithin]
        with t ht
      exact erealVaR_eq_upperQuantile μ ht.1.1 ht.1.2
    · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
        (erealVaR_of_one_le μ h1)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact erealVaR_of_one_le μ (h1.trans (le_of_lt ht))

end ERealLowerQuantile

/-! ### Giry measurability and Effros measurability of the quantile interval -/

section GiryAndEffrosMeasurability

/-- For every level `α : ℝ`, the extended-real lower quantile
`P ↦ erealLowerQuantile (P : Measure ℝ) α`
is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_erealLowerQuantile (α : ℝ) :
    Measurable fun P : ProbabilityMeasure ℝ ↦ erealLowerQuantile (P : Measure ℝ) α := by
  rcases le_or_gt α 0 with h0 | h0
  · simp_rw [erealLowerQuantile_of_nonpos _ h0]
    exact measurable_const
  · refine measurable_of_Iic fun c ↦ ?_
    induction c using EReal.rec with
    | bot =>
      have hempty :
          (fun P : ProbabilityMeasure ℝ ↦ erealLowerQuantile (P : Measure ℝ) α) ⁻¹' Set.Iic ⊥ =
            ∅ := by
        ext P
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        exact erealLowerQuantile_ne_bot_of_pos (P : Measure ℝ) h0
      rw [hempty]
      exact MeasurableSet.empty
    | top =>
      simp
    | coe x =>
      have hset :
          (fun P : ProbabilityMeasure ℝ ↦ erealLowerQuantile (P : Measure ℝ) α) ⁻¹'
              Set.Iic (x : EReal) =
            {P : ProbabilityMeasure ℝ | α ≤ (P : Measure ℝ).real (Set.Iic x)} := by
        ext P
        exact erealLowerQuantile_le_coe_iff_measureReal (P : Measure ℝ) h0
      rw [hset]
      have hreal : Measurable fun P : ProbabilityMeasure ℝ ↦
          (P : Measure ℝ).real (Set.Iic x) :=
        ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtypeVal).ennreal_toReal
      exact measurableSet_le measurable_const hreal

/-- For every level `α : ℝ`, the extended-real upper quantile `P ↦ erealVaR (P : Measure ℝ) α`
is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure ℝ`. -/
@[fun_prop]
theorem measurable_erealVaR (α : ℝ) :
    Measurable fun P : ProbabilityMeasure ℝ ↦ erealVaR (P : Measure ℝ) α := by
  rcases le_or_gt 1 α with h1 | h1
  · simp_rw [erealVaR_of_one_le _ h1]
    exact measurable_const
  · refine measurable_of_Ici fun c ↦ ?_
    induction c using EReal.rec with
    | bot =>
      simp
    | top =>
      have hempty :
          (fun P : ProbabilityMeasure ℝ ↦ erealVaR (P : Measure ℝ) α) ⁻¹' Set.Ici ⊤ = ∅ := by
        ext P
        simp only [Set.mem_preimage, Set.mem_Ici, top_le_iff, Set.mem_empty_iff_false, iff_false]
        exact erealVaR_ne_top_of_lt_one (P : Measure ℝ) h1
      rw [hempty]
      exact MeasurableSet.empty
    | coe z =>
      have hset :
          (fun P : ProbabilityMeasure ℝ ↦ erealVaR (P : Measure ℝ) α) ⁻¹' Set.Ici (z : EReal) =
            {P : ProbabilityMeasure ℝ | (P : Measure ℝ).real (Set.Iio z) ≤ α} := by
        ext P
        exact coe_le_erealVaR_iff (P : Measure ℝ) h1
      rw [hset]
      have hreal : Measurable fun P : ProbabilityMeasure ℝ ↦
          (P : Measure ℝ).real (Set.Iio z) :=
        ((Measure.measurable_coe measurableSet_Iio).comp measurable_subtypeVal).ennreal_toReal
      exact measurableSet_le hreal measurable_const

/-- The closed `α`-quantile interval `Set.Icc (μ.quantile α) (μ.upperQuantile α)` of a real
measure `μ`. -/
noncomputable def quantileInterval (μ : Measure ℝ) (α : ℝ) : Set ℝ :=
  Set.Icc (μ.quantile α) (μ.upperQuantile α)

/-- Definitional unfolding of `ProbabilityTheory.quantileInterval`. -/
theorem quantileInterval_def (μ : Measure ℝ) (α : ℝ) :
    quantileInterval μ α = Set.Icc (μ.quantile α) (μ.upperQuantile α) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.quantileInterval`. -/
@[simp, grind =]
theorem mem_quantileInterval_iff {μ : Measure ℝ} {α x : ℝ} :
    x ∈ quantileInterval μ α ↔ μ.quantile α ≤ x ∧ x ≤ μ.upperQuantile α :=
  Iff.rfl

/-- For a probability measure `μ` and interior level `α ∈ (0, 1)`, `x ∈ quantileInterval μ α`
holds if and only if `μ.real (Set.Iio x) ≤ α ≤ μ.real (Set.Iic x)`. -/
theorem mem_quantileInterval_iff_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α x : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    x ∈ quantileInterval μ α ↔ μ.real (Set.Iio x) ≤ α ∧ α ≤ μ.real (Set.Iic x) := by
  rw [mem_quantileInterval_iff, Measure.quantile_le_iff μ h0 h1,
    Measure.le_upperQuantile_iff μ h0 h1, cdf_eq_real, and_comm]

/-- For every measure `μ` and level `α`, `quantileInterval μ α` is a closed subset of `ℝ`. -/
theorem isClosed_quantileInterval (μ : Measure ℝ) (α : ℝ) : IsClosed (quantileInterval μ α) :=
  isClosed_Icc

/-- For every measure `μ` and interior level `α ∈ (0, 1)`, `quantileInterval μ α` is nonempty. -/
theorem nonempty_quantileInterval (μ : Measure ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (quantileInterval μ α).Nonempty :=
  Set.nonempty_Icc.mpr (Measure.quantile_le_upperQuantile μ h0 h1)

private lemma icc_inter_Ioo_nonempty_iff {q₁ q₂ a b : ℝ} (hq : q₁ ≤ q₂) (hab : a < b) :
    (Set.Icc q₁ q₂ ∩ Set.Ioo a b).Nonempty ↔ q₁ < b ∧ a < q₂ := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, ⟨hxa, hxb⟩⟩
    exact ⟨hx1.trans_lt hxb, hxa.trans_le hx2⟩
  · rintro ⟨hqb, haq⟩
    by_cases h1 : a < q₁
    · exact ⟨q₁, ⟨le_rfl, hq⟩, ⟨h1, hqb⟩⟩
    · by_cases h2 : q₂ < b
      · exact ⟨q₂, ⟨hq, le_rfl⟩, ⟨haq, h2⟩⟩
      · push Not at h1 h2
        exact ⟨(a + b) / 2, ⟨h1.trans (by linarith), (by linarith : (a + b) / 2 ≤ b).trans h2⟩,
          ⟨by linarith, by linarith⟩⟩

private lemma isOpen_eq_iUnion_rat_Ioo (U : Set ℝ) (hU : IsOpen U) :
    U = ⋃ p : {p : ℚ × ℚ // p.1 < p.2 ∧ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U},
      Set.Ioo (p.val.1 : ℝ) (p.val.2 : ℝ) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun p ↦ p.property.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨a, hxa, ha⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨b, hb, hxb⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have hab : a < b := Rat.cast_lt.mp (ha.trans hb)
  have hsub : Set.Ioo (a : ℝ) (b : ℝ) ⊆ U := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact Set.mem_iUnion.mpr ⟨⟨(a, b), hab, hsub⟩, ⟨ha, hb⟩⟩

/-- For every interior level `α ∈ (0, 1)`, the quantile interval multifunction
`P ↦ quantileInterval (P : Measure ℝ) α` is Effros measurable on `ProbabilityMeasure ℝ`. -/
theorem isEffrosMeasurable_quantileInterval {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    MeasureTheory.IsEffrosMeasurable
      (fun P : ProbabilityMeasure ℝ ↦ quantileInterval (P : Measure ℝ) α) := by
  rw [isEffrosMeasurable_iff]
  intro U hU
  rw [isOpen_eq_iUnion_rat_Ioo U hU, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun p ↦ ?_
  have hmeas_q : Measurable fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α :=
    Measure.measurable_uncurry_quantile_probabilityMeasure.comp
      (measurable_id.prodMk measurable_const)
  have hmeas_u : Measurable fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).upperQuantile α :=
    Measure.measurable_upperQuantile_probabilityMeasure.comp
      (measurable_id.prodMk (measurable_const (a := (⟨α, h0, h1⟩ : Ioo (0 : ℝ) 1))))
  have heq : SetValuedMap.preimage
      (fun P : ProbabilityMeasure ℝ ↦ quantileInterval (P : Measure ℝ) α)
      (Set.Ioo (p.val.1 : ℝ) (p.val.2 : ℝ)) =
        {P : ProbabilityMeasure ℝ | (P : Measure ℝ).quantile α < (p.val.2 : ℝ)} ∩
          {P : ProbabilityMeasure ℝ | (p.val.1 : ℝ) < (P : Measure ℝ).upperQuantile α} := by
    ext P
    simp only [SetValuedMap.mem_preimage_iff, quantileInterval_def, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact icc_inter_Ioo_nonempty_iff
      (Measure.quantile_le_upperQuantile (P : Measure ℝ) h0 h1) (Rat.cast_lt.mpr p.property.1)
  rw [heq]
  exact (hmeas_q measurableSet_Iio).inter (hmeas_u measurableSet_Ioi)

/-- For any measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and interior
level `α ∈ (0, 1)`, `ω ↦ quantileInterval (P ω : Measure ℝ) α` is Effros measurable. -/
theorem isEffrosMeasurable_quantileInterval_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    MeasureTheory.IsEffrosMeasurable (fun ω ↦ quantileInterval (P ω : Measure ℝ) α) := by
  intro U hU
  have heq : SetValuedMap.preimage (fun ω ↦ quantileInterval (P ω : Measure ℝ) α) U =
      P ⁻¹' SetValuedMap.preimage
        (fun Q : ProbabilityMeasure ℝ ↦ quantileInterval (Q : Measure ℝ) α) U := by
    ext ω
    simp [SetValuedMap.mem_preimage_iff]
  rw [heq]
  exact hP (isEffrosMeasurable_quantileInterval h0 h1 U hU)

/-- Kuratowski–Ryll-Nardzewski measurable selection for `quantileInterval` on
`ProbabilityMeasure ℝ` at an interior level `α ∈ (0, 1)`. -/
theorem exists_everywhereMeasurableSelection_quantileInterval {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ φ : ProbabilityMeasure ℝ → ℝ, MeasureTheory.IsEverywhereMeasurableSelection
      (fun P : ProbabilityMeasure ℝ ↦ quantileInterval (P : Measure ℝ) α) φ :=
  MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (fun P ↦ nonempty_quantileInterval (P : Measure ℝ) h0 h1)
    (fun P ↦ isClosed_quantileInterval (P : Measure ℝ) α)
    (isEffrosMeasurable_quantileInterval h0 h1)

/-- For any Markov kernel `κ : Kernel Ω ℝ` and interior level `α ∈ (0, 1)`, the quantile interval
multifunction `ω ↦ quantileInterval (κ ω) α` is Effros measurable. -/
theorem isEffrosMeasurable_quantileInterval_kernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsMarkovKernel κ] {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    MeasureTheory.IsEffrosMeasurable (fun ω ↦ quantileInterval (κ ω) α) :=
  isEffrosMeasurable_quantileInterval_of_measurable
    (P := fun ω ↦ (⟨κ ω, inferInstance⟩ : ProbabilityMeasure ℝ))
    (κ.measurable.subtype_mk) h0 h1

/-- Kuratowski–Ryll-Nardzewski measurable selection for the quantile interval of any Markov
kernel `κ : Kernel Ω ℝ` at an interior level `α ∈ (0, 1)`. -/
theorem exists_everywhereMeasurableSelection_quantileInterval_kernel {Ω : Type*}
    [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsMarkovKernel κ] {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ φ : Ω → ℝ, MeasureTheory.IsEverywhereMeasurableSelection
      (fun ω ↦ quantileInterval (κ ω) α) φ :=
  MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (fun ω ↦ nonempty_quantileInterval (κ ω) h0 h1)
    (fun ω ↦ isClosed_quantileInterval (κ ω) α)
    (isEffrosMeasurable_quantileInterval_kernel κ h0 h1)

end GiryAndEffrosMeasurability

/-! ### Composed threshold evaluation measurability (`lem:technical`) -/

section ComposedThresholdMeasurability

/-- For a measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and measurable
threshold `T : Ω → ℝ`, the upper-tail evaluation `ω ↦ (P ω : Measure ℝ).real (Set.Ioi (T ω))`
is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Ioi_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ (P ω : Measure ℝ).real (Set.Ioi (T ω)) := by
  refine measurable_of_Iic fun p ↦ ?_
  have heq : (fun ω ↦ (P ω : Measure ℝ).real (Set.Ioi (T ω))) ⁻¹' Set.Iic p =
      {ω : Ω | erealLowerQuantile (P ω : Measure ℝ) (1 - p) ≤ (T ω : EReal)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    rcases le_or_gt (1 - p) 0 with hnp | hp
    · rw [erealLowerQuantile_of_nonpos _ hnp]
      exact iff_of_true (by linarith [cdf_nonneg (P ω : Measure ℝ) (T ω)]) bot_le
    · rw [erealLowerQuantile_le_coe_iff _ hp]
      constructor <;> intro h <;> linarith
  rw [heq]
  exact measurableSet_le ((measurable_erealLowerQuantile (1 - p)).comp hP)
    (measurable_coe_real_ereal.comp hT)

/-- For a measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and measurable
threshold `T : Ω → ℝ`, the strict lower-tail evaluation
`ω ↦ (P ω : Measure ℝ).real (Set.Iio (T ω))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Iio_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ (P ω : Measure ℝ).real (Set.Iio (T ω)) := by
  refine measurable_of_Iic fun p ↦ ?_
  have heq : (fun ω ↦ (P ω : Measure ℝ).real (Set.Iio (T ω))) ⁻¹' Set.Iic p =
      {ω : Ω | (T ω : EReal) ≤ erealVaR (P ω : Measure ℝ) p} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    rcases le_or_gt 1 p with hp1 | hp1
    · rw [erealVaR_of_one_le _ hp1]
      exact iff_of_true (measureReal_le_one.trans hp1) le_top
    · exact (coe_le_erealVaR_iff (P ω : Measure ℝ) hp1).symm
  rw [heq]
  exact measurableSet_le (measurable_coe_real_ereal.comp hT)
    ((measurable_erealVaR p).comp hP)

/-- For a measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and measurable
threshold `T : Ω → ℝ`, the point-mass evaluation `ω ↦ (P ω : Measure ℝ).real {T ω}` is
measurable. -/
@[fun_prop]
theorem measurable_measureReal_singleton_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ (P ω : Measure ℝ).real {T ω} := by
  have heq : (fun ω ↦ (P ω : Measure ℝ).real {T ω}) =
      fun ω ↦ 1 - (P ω : Measure ℝ).real (Set.Ioi (T ω)) -
        (P ω : Measure ℝ).real (Set.Iio (T ω)) := by
    ext ω
    have hdisj1 : Disjoint (Set.Iio (T ω)) {T ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_singleton_iff.mp h2 ▸ h1).ne rfl
    have hdisj2 : Disjoint (Set.Iio (T ω) ∪ {T ω}) (Set.Ioi (T ω)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with hlt | rfl
        · exact (hlt.trans h2).ne rfl
        · exact h2.ne rfl
    have hunion : (Set.Iio (T ω) ∪ {T ω}) ∪ Set.Ioi (T ω) = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      rcases lt_trichotomy y (T ω) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hsum : (P ω : Measure ℝ).real (Set.Iio (T ω)) + (P ω : Measure ℝ).real {T ω} +
        (P ω : Measure ℝ).real (Set.Ioi (T ω)) = 1 := by
      rw [← measureReal_union hdisj1 (measurableSet_singleton _),
        ← measureReal_union hdisj2 measurableSet_Ioi, hunion, probReal_univ]
    linarith
  rw [heq]
  exact ((measurable_const.sub (measurable_measureReal_Ioi_of_measurable hP hT)).sub
    (measurable_measureReal_Iio_of_measurable hP hT))

/-- For a measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and measurable
threshold `T : Ω → ℝ`, the closed upper-tail evaluation
`ω ↦ (P ω : Measure ℝ).real (Set.Ici (T ω))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Ici_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ (P ω : Measure ℝ).real (Set.Ici (T ω)) := by
  have heq : (fun ω ↦ (P ω : Measure ℝ).real (Set.Ici (T ω))) =
      fun ω ↦ 1 - (P ω : Measure ℝ).real (Set.Iio (T ω)) := by
    ext ω
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  rw [heq]
  exact measurable_const.sub (measurable_measureReal_Iio_of_measurable hP hT)

/-- For a measurable family of probability measures `P : Ω → ProbabilityMeasure ℝ` and measurable
threshold `T : Ω → ℝ`, the closed lower-tail evaluation
`ω ↦ (P ω : Measure ℝ).real (Set.Iic (T ω))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Iic_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ProbabilityMeasure ℝ} (hP : Measurable P) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ (P ω : Measure ℝ).real (Set.Iic (T ω)) := by
  have heq : (fun ω ↦ (P ω : Measure ℝ).real (Set.Iic (T ω))) =
      fun ω ↦ 1 - (P ω : Measure ℝ).real (Set.Ioi (T ω)) := by
    ext ω
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [heq]
  exact measurable_const.sub (measurable_measureReal_Ioi_of_measurable hP hT)

/-- On any subset `S : Set (ProbabilityMeasure ℝ)` equipped with the trace Giry σ-algebra, if
`T : S → ℝ` is measurable, then `P ↦ (P.1 : Measure ℝ).real (Set.Ioi (T P))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Ioi_subtype {S : Set (ProbabilityMeasure ℝ)} {T : S → ℝ}
    (hT : Measurable T) : Measurable fun P : S ↦ (P.val : Measure ℝ).real (Set.Ioi (T P)) :=
  measurable_measureReal_Ioi_of_measurable measurable_subtypeVal hT

/-- On any subset `S : Set (ProbabilityMeasure ℝ)` equipped with the trace Giry σ-algebra, if
`T : S → ℝ` is measurable, then `P ↦ (P.1 : Measure ℝ).real (Set.Iio (T P))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Iio_subtype {S : Set (ProbabilityMeasure ℝ)} {T : S → ℝ}
    (hT : Measurable T) : Measurable fun P : S ↦ (P.val : Measure ℝ).real (Set.Iio (T P)) :=
  measurable_measureReal_Iio_of_measurable measurable_subtypeVal hT

/-- On any subset `S : Set (ProbabilityMeasure ℝ)` equipped with the trace Giry σ-algebra, if
`T : S → ℝ` is measurable, then `P ↦ (P.1 : Measure ℝ).real {T P}` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_singleton_subtype {S : Set (ProbabilityMeasure ℝ)} {T : S → ℝ}
    (hT : Measurable T) : Measurable fun P : S ↦ (P.val : Measure ℝ).real {T P} :=
  measurable_measureReal_singleton_of_measurable measurable_subtypeVal hT

/-- On any subset `S : Set (ProbabilityMeasure ℝ)` equipped with the trace Giry σ-algebra, if
`T : S → ℝ` is measurable, then `P ↦ (P.1 : Measure ℝ).real (Set.Ici (T P))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Ici_subtype {S : Set (ProbabilityMeasure ℝ)} {T : S → ℝ}
    (hT : Measurable T) : Measurable fun P : S ↦ (P.val : Measure ℝ).real (Set.Ici (T P)) :=
  measurable_measureReal_Ici_of_measurable measurable_subtypeVal hT

/-- On any subset `S : Set (ProbabilityMeasure ℝ)` equipped with the trace Giry σ-algebra, if
`T : S → ℝ` is measurable, then `P ↦ (P.1 : Measure ℝ).real (Set.Iic (T P))` is measurable. -/
@[fun_prop]
theorem measurable_measureReal_Iic_subtype {S : Set (ProbabilityMeasure ℝ)} {T : S → ℝ}
    (hT : Measurable T) : Measurable fun P : S ↦ (P.val : Measure ℝ).real (Set.Iic (T P)) :=
  measurable_measureReal_Iic_of_measurable measurable_subtypeVal hT

end ComposedThresholdMeasurability

end ProbabilityTheory

/-! ### Weak continuity of interior quantiles (Van der Vaart Lemma 21.2) -/

open ProbabilityTheory

namespace MeasureTheory

namespace Measure

/-- At any interior level `α ∈ (0, 1)`, `μ.quantile` is continuous at `α` as a function of the
level if and only if `μ.quantile α = μ.upperQuantile α`. -/
theorem continuousAt_quantile_iff_eq_upperQuantile (μ : Measure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt μ.quantile α ↔ μ.quantile α = μ.upperQuantile α := by
  constructor
  · intro hcont
    exact (μ.upperQuantile_eq_quantile_of_continuousWithinAt hcont.continuousWithinAt).symm
  · intro heq
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨(continuousWithinAt_Iio_iff_Iic).mp (μ.continuousWithinAt_Iio_quantile h1), ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h_upper : Tendsto μ.upperQuantile (𝓝[>] α) (𝓝 (μ.quantile α)) := by
      rw [heq]
      exact μ.continuousWithinAt_Ioi_upperQuantile h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1))
        self_mem_nhdsWithin] with t ht
      exact μ.monotoneOn_quantile ⟨h0, h1⟩ ⟨h0.trans ht.2, ht.1⟩ (le_of_lt ht.2)
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1))
        self_mem_nhdsWithin] with t ht
      exact μ.quantile_le_upperQuantile (h0.trans ht.2) ht.1

/-- At any interior level `α ∈ (0, 1)`, `μ.upperQuantile` is continuous at `α` as a function of
the level if and only if `μ.quantile α = μ.upperQuantile α`. -/
theorem continuousAt_upperQuantile_iff_eq_quantile (μ : Measure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt μ.upperQuantile α ↔ μ.quantile α = μ.upperQuantile α := by
  constructor
  · intro hcont
    refine le_antisymm (μ.quantile_le_upperQuantile h0 h1) ?_
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio α))) ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with t ht
    exact μ.upperQuantile_le_quantile ht.1 ht.2 h1
  · intro heq
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, (continuousWithinAt_Ioi_iff_Ici).mp (μ.continuousWithinAt_Ioi_upperQuantile h0)⟩
    rw [← continuousWithinAt_Iio_iff_Iic]
    have h_lower : Tendsto μ.quantile (𝓝[<] α) (𝓝 (μ.upperQuantile α)) := by
      rw [← heq]
      exact μ.continuousWithinAt_Iio_quantile h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h0))
        self_mem_nhdsWithin] with t ht
      exact μ.quantile_le_upperQuantile ht.1 (ht.2.trans h1)
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h0))
        self_mem_nhdsWithin] with t ht
      rw [← heq]
      exact μ.upperQuantile_le_quantile ht.1 ht.2 h1

end Measure

namespace ProbabilityMeasure

private lemma tendsto_convexMix_dirac (P₀ : ProbabilityMeasure ℝ) (c : ℝ) :
    let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
    let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
      ⟨ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
          ENNReal.ofReal (ε n) • Measure.dirac c,
        ⟨by
          have hε0 : 0 ≤ ε n := by positivity
          have hε1 : ε n ≤ 1 := by
            dsimp [ε]
            rw [div_le_one (by positivity)]
            linarith
          simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
            smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
    Tendsto μs atTop (𝓝 P₀) := by
  intro ε μs
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_mix : ∀ n : ℕ, ∫ x, f x ∂(μs n : Measure ℝ) =
      (1 - ε n) * (∫ x, f x ∂(P₀ : Measure ℝ)) + ε n * f c := fun n ↦ by
    have hε0 : 0 ≤ ε n := by positivity
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]
      rw [div_le_one (by positivity)]
      linarith
    have h1 : Integrable (f : ℝ → ℝ) (ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ)) :=
      (f.integrable (P₀ : Measure ℝ)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (f : ℝ → ℝ) (ENNReal.ofReal (ε n) • Measure.dirac c) :=
      (integrable_dirac (by simp : ‖f c‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
    change ∫ x, f x ∂(ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
      ENNReal.ofReal (ε n) • Measure.dirac c) = _
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0,
      smul_eq_mul, smul_eq_mul]
  simp_rw [hint_mix]
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun n ↦ ?_
    dsimp [ε]
    push_cast
    ring
  have h_lim : Tendsto (fun n : ℕ ↦ (1 - ε n) * (∫ x, f x ∂(P₀ : Measure ℝ)) + ε n * f c)
      atTop (𝓝 ((1 - 0) * (∫ x, f x ∂(P₀ : Measure ℝ)) + 0 * f c)) :=
    ((tendsto_const_nhds.sub hε_tend).mul tendsto_const_nhds).add
      (hε_tend.mul tendsto_const_nhds)
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using h_lim

/-- If `(P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α` at an interior level
`α ∈ (0, 1)`, then `P ↦ (P : Measure ℝ).quantile α` and `P ↦ (P : Measure ℝ).upperQuantile α`
are both weakly continuous at `P₀`. -/
private theorem continuousAt_quantile_and_upperQuantile_of_eq (P₀ : ProbabilityMeasure ℝ)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (heq : (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α) :
    ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α) P₀ ∧
      ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).upperQuantile α) P₀ := by
  have hdense : Dense {x : ℝ | ContinuousAt (cdf (P₀ : Measure ℝ)) x} := by
    simpa only [Set.compl_ofPred, not_not] using
      ((cdf (P₀ : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
  have h_low (a : ℝ) (ha : a < (P₀ : Measure ℝ).quantile α) :
      ∀ᶠ P : ProbabilityMeasure ℝ in 𝓝 P₀, a < (P : Measure ℝ).quantile α := by
    obtain ⟨x, ⟨hax, hxq⟩, hx_cont⟩ :=
      hdense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr ha)
    have hcdf : cdf (P₀ : Measure ℝ) x < α :=
      (Measure.lt_quantile_iff (P₀ : Measure ℝ) h0 h1).mp hxq
    have ht : Tendsto (fun P : ProbabilityMeasure ℝ ↦ cdf (P : Measure ℝ) x) (𝓝 P₀)
        (𝓝 (cdf (P₀ : Measure ℝ) x)) :=
      tendsto_cdf_of_tendsto_of_continuousAt tendsto_id hx_cont
    filter_upwards [ht.eventually (gt_mem_nhds hcdf)] with P hP
    exact hax.trans ((Measure.lt_quantile_iff (P : Measure ℝ) h0 h1).mpr hP)
  have h_high (b : ℝ) (hb : (P₀ : Measure ℝ).upperQuantile α < b) :
      ∀ᶠ P : ProbabilityMeasure ℝ in 𝓝 P₀, (P : Measure ℝ).upperQuantile α < b := by
    obtain ⟨y, ⟨hqy, hyb⟩, hy_cont⟩ :=
      hdense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hb)
    have hcdf : α < cdf (P₀ : Measure ℝ) y :=
      Measure.lt_cdf_of_upperQuantile_lt (P₀ : Measure ℝ) h1 hqy
    have ht : Tendsto (fun P : ProbabilityMeasure ℝ ↦ cdf (P : Measure ℝ) y) (𝓝 P₀)
        (𝓝 (cdf (P₀ : Measure ℝ) y)) :=
      tendsto_cdf_of_tendsto_of_continuousAt tendsto_id hy_cont
    filter_upwards [ht.eventually (lt_mem_nhds hcdf)] with P hP
    exact (Measure.upperQuantile_le_of_lt_cdf (P : Measure ℝ) h0 hP).trans_lt hyb
  refine ⟨tendsto_order.mpr ⟨h_low, fun b hb ↦ ?_⟩, tendsto_order.mpr ⟨fun a ha ↦ ?_, h_high⟩⟩
  · filter_upwards [h_high b (heq ▸ hb)] with P hP
    exact (Measure.quantile_le_upperQuantile (P : Measure ℝ) h0 h1).trans_lt hP
  · filter_upwards [h_low a (heq.symm ▸ ha)] with P hP
    exact hP.trans_le (Measure.quantile_le_upperQuantile (P : Measure ℝ) h0 h1)

/-- **Van der Vaart Lemma 21.2 (weak continuity of lower quantiles).** For an interior level
`α ∈ (0, 1)` and a real probability law `P₀ : ProbabilityMeasure ℝ`, the lower quantile
`P ↦ (P : Measure ℝ).quantile α` is weakly continuous at `P₀` if and only if
`(P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α`. -/
theorem continuousAt_quantile_iff_eq_upperQuantile (P₀ : ProbabilityMeasure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α) P₀ ↔
      (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α := by
  refine ⟨fun hcont ↦ le_antisymm (Measure.quantile_le_upperQuantile _ h0 h1) ?_,
    fun heq ↦ (continuousAt_quantile_and_upperQuantile_of_eq P₀ h0 h1 heq).1⟩
  by_contra! hlt
  set qm := (P₀ : Measure ℝ).quantile α
  set qp := (P₀ : Measure ℝ).upperQuantile α
  set x := (qm + qp) / 2
  have hqm_lt_x : qm < x := by dsimp [x]; linarith
  have hx_lt_qp : x < qp := by dsimp [x]; linarith
  set ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
        ENNReal.ofReal (ε n) • Measure.dirac (qp + 1),
      ⟨by
        have hε0 : 0 ≤ ε n := by positivity
        have hε1 : ε n ≤ 1 := by
          dsimp [ε]; rw [div_le_one (by positivity)]; linarith
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  have hP_tend : Tendsto μs atTop (𝓝 P₀) := tendsto_convexMix_dirac P₀ (qp + 1)
  have h_dirac_zero : (Measure.dirac (qp + 1)).real (Set.Iic x) = 0 := by
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; linarith)]
    simp
  have hcdf0 : cdf (P₀ : Measure ℝ) x ≤ α := by
    by_contra! hgt
    exact hx_lt_qp.not_ge (Measure.upperQuantile_le_of_lt_cdf (P₀ : Measure ℝ) h0 hgt)
  have h_gt : ∀ n : ℕ, x < (μs n : Measure ℝ).quantile α := fun n ↦ by
    rw [Measure.lt_quantile_iff (μs n : Measure ℝ) h0 h1, cdf_eq_real]
    have hε_pos : 0 < ε n := by positivity
    have hε_lt : ε n < 1 := by
      dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
    have hmix_cdf : (μs n : Measure ℝ).real (Set.Iic x) = (1 - ε n) * cdf (P₀ : Measure ℝ) x := by
      change (ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
          ENNReal.ofReal (ε n) • Measure.dirac (qp + 1)).real (Set.Iic x) = _
      simp only [Measure.real_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε_lt.le),
        ENNReal.toReal_ofReal hε_pos.le]
      rw [← Measure.real_def, ← Measure.real_def, h_dirac_zero, mul_zero, add_zero, cdf_eq_real]
    rw [hmix_cdf]
    nlinarith
  have hle : x ≤ qm := ge_of_tendsto (hcont.tendsto.comp hP_tend)
    (Eventually.of_forall fun n ↦ (h_gt n).le)
  exact hqm_lt_x.not_ge hle

/-- **Weak continuity of upper quantiles.** For an interior level `α ∈ (0, 1)` and a real
probability law `P₀ : ProbabilityMeasure ℝ`, the upper quantile
`P ↦ (P : Measure ℝ).upperQuantile α` is weakly continuous at `P₀` if and only if
`(P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α`. -/
theorem continuousAt_upperQuantile_iff_eq_quantile (P₀ : ProbabilityMeasure ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).upperQuantile α) P₀ ↔
      (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α := by
  refine ⟨fun hcont ↦ le_antisymm (Measure.quantile_le_upperQuantile _ h0 h1) ?_,
    fun heq ↦ (continuousAt_quantile_and_upperQuantile_of_eq P₀ h0 h1 heq).2⟩
  by_contra! hlt
  set qm := (P₀ : Measure ℝ).quantile α
  set qp := (P₀ : Measure ℝ).upperQuantile α
  set x := (qm + qp) / 2
  set y := (qm + x) / 2
  have hqm_lt_y : qm < y := by dsimp [x, y]; linarith
  have hy_lt_x : y < x := by dsimp [x, y]; linarith
  have hx_lt_qp : x < qp := by dsimp [x]; linarith
  set ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
        ENNReal.ofReal (ε n) • Measure.dirac (qm - 1),
      ⟨by
        have hε0 : 0 ≤ ε n := by positivity
        have hε1 : ε n ≤ 1 := by
          dsimp [ε]; rw [div_le_one (by positivity)]; linarith
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  have hP_tend : Tendsto μs atTop (𝓝 P₀) := tendsto_convexMix_dirac P₀ (qm - 1)
  have h_dirac_one : (Measure.dirac (qm - 1)).real (Set.Iio x) = 1 := by
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_mem (by simp only [Set.mem_Iio]; linarith)]
    simp
  have hleft0 : α ≤ (P₀ : Measure ℝ).real (Set.Iio x) := by
    have h1y : α ≤ cdf (P₀ : Measure ℝ) y :=
      (Measure.quantile_le_iff (P₀ : Measure ℝ) h0 h1).mp hqm_lt_y.le
    rw [cdf_eq_real] at h1y
    exact h1y.trans (measureReal_mono fun _ hz ↦ hz.trans_lt hy_lt_x)
  have h_lt : ∀ n : ℕ, (μs n : Measure ℝ).upperQuantile α < x := fun n ↦ by
    rw [Measure.upperQuantile_lt_iff (μs n : Measure ℝ) h0 h1]
    have hε_pos : 0 < ε n := by positivity
    have hε_lt : ε n < 1 := by
      dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
    have hmix_left : (μs n : Measure ℝ).real (Set.Iio x) =
        (1 - ε n) * (P₀ : Measure ℝ).real (Set.Iio x) + ε n := by
      change (ENNReal.ofReal (1 - ε n) • (P₀ : Measure ℝ) +
          ENNReal.ofReal (ε n) • Measure.dirac (qm - 1)).real (Set.Iio x) = _
      simp only [Measure.real_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε_lt.le),
        ENNReal.toReal_ofReal hε_pos.le]
      rw [← Measure.real_def, ← Measure.real_def, h_dirac_one, mul_one]
    rw [hmix_left]
    nlinarith
  have hge : qp ≤ x := le_of_tendsto (hcont.tendsto.comp hP_tend)
    (Eventually.of_forall fun n ↦ (h_lt n).le)
  exact hx_lt_qp.not_ge hge

/-- Five-way equivalence for weak and level continuity of interior quantiles at `(P₀, α)`
(van der Vaart Lemma 21.2). -/
theorem tfae_continuousAt_quantile (P₀ : ProbabilityMeasure ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    List.TFAE [
      ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α) P₀,
      ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).upperQuantile α) P₀,
      ContinuousAt (P₀ : Measure ℝ).quantile α,
      ContinuousAt (P₀ : Measure ℝ).upperQuantile α,
      (P₀ : Measure ℝ).quantile α = (P₀ : Measure ℝ).upperQuantile α
    ] := by
  tfae_have 1 ↔ 5 := P₀.continuousAt_quantile_iff_eq_upperQuantile h0 h1
  tfae_have 2 ↔ 5 := P₀.continuousAt_upperQuantile_iff_eq_quantile h0 h1
  tfae_have 3 ↔ 5 := (P₀ : Measure ℝ).continuousAt_quantile_iff_eq_upperQuantile h0 h1
  tfae_have 4 ↔ 5 := (P₀ : Measure ℝ).continuousAt_upperQuantile_iff_eq_quantile h0 h1
  tfae_finish

/-- Positive intended-domain witness: for every interior level `α ∈ (0, 1)` (in particular
`α = 1 / 2`), the lower quantile functional is weakly continuous at `gaussianReal 0 1`. -/
theorem continuousAt_quantile_gaussianReal_zero_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α)
      (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  let P₀ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  change ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile α) P₀
  rw [continuousAt_quantile_iff_eq_upperQuantile P₀ h0 h1]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hstrict : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
  exact (Measure.upperQuantile_eq_of_cdf_eq (gaussianReal 0 1) (hstrict.strictMonoOn _)
    (Measure.cdf_quantile _ hcont h0 h1) ⟨h0, h1⟩).symm

/-- Specialized positive witness at the median `α = 1 / 2` for `gaussianReal 0 1`. -/
theorem continuousAt_quantile_gaussianReal_zero_one_half :
    ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile (1 / 2))
      (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) :=
  continuousAt_quantile_gaussianReal_zero_one (by norm_num) (by norm_num)

/-- At `α = 1 / 2`, the symmetric Bernoulli law `symBernoulli` has lower quantile `-1`. -/
theorem quantile_symBernoulli_one_half : symBernoulli.quantile (1 / 2) = -1 := by
  have hset : {x : ℝ | 1 / 2 ≤ cdf symBernoulli x} = Set.Ici (-1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, cdf_symBernoulli]
    split_ifs with h1 h2
    · exact iff_of_false (by norm_num) (not_le.mpr h1)
    · exact iff_of_true le_rfl (not_lt.mp h1)
    · exact iff_of_true (by norm_num) (by linarith)
  rw [Measure.quantile_def, hset, csInf_Ici]

/-- At `α = 1 / 2`, the symmetric Bernoulli law `symBernoulli` has upper quantile `1`. -/
theorem upperQuantile_symBernoulli_one_half : symBernoulli.upperQuantile (1 / 2) = 1 := by
  have hset : {x : ℝ | 1 / 2 < cdf symBernoulli x} = Set.Ici 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, cdf_symBernoulli]
    split_ifs with h1 h2
    · exact iff_of_false (by norm_num) (by linarith)
    · exact iff_of_false (lt_irrefl _) (not_le.mpr h2)
    · exact iff_of_true (by norm_num) (not_lt.mp h2)
  rw [Measure.upperQuantile_def, hset, csInf_Ici]

/-- Discontinuity witness: at `α = 1 / 2`, `symBernoulli` has `quantile = -1 < 1 = upperQuantile`,
so `P ↦ (P : Measure ℝ).quantile (1 / 2)` is not weakly continuous at `symBernoulli`. -/
theorem not_continuousAt_quantile_symBernoulli :
    ¬ ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile (1 / 2))
      (⟨symBernoulli, isProbabilityMeasure_symBernoulli⟩ : ProbabilityMeasure ℝ) := by
  let P₀ : ProbabilityMeasure ℝ := ⟨symBernoulli, isProbabilityMeasure_symBernoulli⟩
  change ¬ ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile (1 / 2)) P₀
  rw [continuousAt_quantile_iff_eq_upperQuantile P₀ (by norm_num) (by norm_num)]
  change symBernoulli.quantile (1 / 2) ≠ symBernoulli.upperQuantile (1 / 2)
  rw [quantile_symBernoulli_one_half, upperQuantile_symBernoulli_one_half]
  norm_num

/-- Atomless discontinuity witness: the continuous-CDF Gaussian plateau law
`plateauCdf (cdf (gaussianReal 0 1)) 0 1` yields a probability measure with continuous cumulative
distribution function whose median fails weak continuity. -/
theorem exists_continuous_cdf_not_continuousAt_quantile :
    ∃ P₀ : ProbabilityMeasure ℝ,
      Continuous (cdf (P₀ : Measure ℝ)) ∧
        ¬ ContinuousAt (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile (1 / 2)) P₀ := by
  have hΦ : IsCdf (cdf (gaussianReal 0 1)) := isCdf_cdf (gaussianReal 0 1)
  have hplat : IsCdf (plateauCdf (cdf (gaussianReal 0 1)) 0 1) := hΦ.plateauCdf 0 1
  have hprob : IsProbabilityMeasure hplat.toStieltjesFunction.measure :=
    hplat.isProbabilityMeasure_measure
  let P₀ : ProbabilityMeasure ℝ := ⟨hplat.toStieltjesFunction.measure, hprob⟩
  refine ⟨P₀, ?_, ?_⟩
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
    change Continuous (cdf hplat.toStieltjesFunction.measure)
    rw [hplat.cdf_measure]
    exact continuous_plateauCdf hΦ_cont 0 1
  · rw [continuousAt_quantile_iff_eq_upperQuantile P₀ (by norm_num) (by norm_num)]
    change hplat.toStieltjesFunction.measure.quantile (1 / 2) ≠
      hplat.toStieltjesFunction.measure.upperQuantile (1 / 2)
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
    have hq : hplat.toStieltjesFunction.measure.quantile (1 / 2) = 0 := by
      rw [hplat.quantile_measure (1 / 2), ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact genInvCdf_plateauCdf_of_strictMono hΦ hΦ_cont
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) zero_le_one
    have hu : hplat.toStieltjesFunction.measure.upperQuantile (1 / 2) = 1 := by
      rw [hplat.upperQuantile_measure (by norm_num) (by norm_num),
        ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact upperInvCdf_plateauCdf_of_strictMono hΦ hΦ_cont
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) zero_le_one
    rw [hq, hu]
    norm_num

end ProbabilityMeasure

end MeasureTheory

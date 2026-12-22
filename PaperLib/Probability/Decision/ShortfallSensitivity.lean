module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Decision.BoundedRiskMeasure
import PaperLib.Probability.Decision.ShortfallStability

/-!
# Upper-Tail Conditional Value-at-Risk: Sensitivity, Stability, and Regularity

This module develops the upper-tail Conditional Value-at-Risk (`tailCVaR`, `rvTailCVaR`),
tail Value-at-Risk (`tailVaR`), and Rockafellar–Uryasev objective (`tailRUObj`) parameterized by
the tail probability level `α ∈ Set.Ioc 0 1` (including the mean boundary `α = 1`), extending
`ProbabilityTheory.expectedShortfall`, `ProbabilityTheory.valueAtRisk`, and
`ProbabilityTheory.rockafellarUryasevObj` from `PaperLib.Probability.Decision.RiskMeasure`.

## Main declarations

* `ProbabilityTheory.tailCVaR`, `ProbabilityTheory.rvTailCVaR`, `ProbabilityTheory.tailRUObj`,
  `ProbabilityTheory.tailVaR`: upper-tail CVaR, random-variable tail CVaR, tail
  Rockafellar–Uryasev objective, and tail VaR.
* `ProbabilityTheory.tailRUObj_eq_rockafellarUryasevObj`, `ProbabilityTheory.tailCVaR_one`,
  `ProbabilityTheory.tailCVaR_le_tailRUObj`, `ProbabilityTheory.tailRUObj_tailVaR_eq`,
  `ProbabilityTheory.tailRUObj_eq_tailCVaR_one_of_ae_le`,
  `ProbabilityTheory.tailRUObj_neg_bound_eq_tailCVaR_one`,
  `ProbabilityTheory.exists_tailRUObj_eq_tailCVaR_of_ae_mem_Icc`,
  `ProbabilityTheory.abs_tailCVaR_le_of_ae_abs_le`: Rockafellar–Uryasev bridge across
  `α ∈ Set.Ioc 0 1`, bounded-support attainment, and uniform boundedness.
* `ProbabilityTheory.rvTailCVaR_congr_ae`, `ProbabilityTheory.rvTailCVaR_mono_ae`,
  `ProbabilityTheory.rvTailCVaR_add_const`, `ProbabilityTheory.rvTailCVaR_const_mul_of_nonneg`,
  `ProbabilityTheory.rvTailCVaR_add_le`: coherent risk calculus for `rvTailCVaR` across
  `α ∈ Set.Ioc 0 1`.
* `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc`,
  `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_two_mul`,
  `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_of_nonneg`,
  `ProbabilityTheory.exists_tailCVaR_risk_variation_gt_one_mul`: sharp `(b - a) * |α₁⁻¹ - α₂⁻¹|`
  risk-level sensitivity bounds and a two-point counterexample refuting the `1 * |α₁⁻¹ - α₂⁻¹|`
  bound under `|x| ≤ 1`.
* `ProbabilityTheory.abs_rvTailCVaR_sub_rvTailCVaR_le`: `L¹` function-perturbation bound
  `|rvTailCVaR P α X - rvTailCVaR P α Y| ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂P`.
* `ProbabilityTheory.tailCVaR_eq_sub_integral_cdf`,
  `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_ks_of_Icc`,
  `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_two_mul_ks`,
  `ProbabilityTheory.abs_tailCVaR_sub_tailCVaR_le_ks_of_nonneg`,
  `ProbabilityTheory.tailCVaR_dirac_neg_one_sub_dirac_one_gt`: CDF tail integral representation
  via Fubini, sharp Kolmogorov–Smirnov stability bounds, and Dirac sharpness counterexample.
* `ProbabilityTheory.convexOn_rvTailCVaR`, `ProbabilityTheory.abs_rvTailCVaR_sub_le_of_lipschitz`,
  `ProbabilityTheory.lipschitzWith_rvTailCVaR`: parametric convexity and Lipschitz regularity of
  `rvTailCVaR`.

## References

* Siyi Wang, Zifan Wang, Karl H. Johansson, *Risk-Averse Learning with Varying Risk Levels*,
  arXiv:2512.22986 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Upper-Tail CVaR Definitions, Rockafellar–Uryasev Bridge, and Coherence -/

section TailCVaRDefs

/-- Upper-tail **Conditional Value-at-Risk** (`CVaR_α(μ) = expectedShortfall μ (1 - α)`). -/
noncomputable def tailCVaR (μ : Measure ℝ) (α : ℝ) : ℝ := expectedShortfall μ (1 - α)

/-- Definitional equality for `ProbabilityTheory.tailCVaR`. -/
lemma tailCVaR_def (μ : Measure ℝ) :
    tailCVaR μ = fun α ↦ expectedShortfall μ (1 - α) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.tailCVaR`. -/
@[simp, grind =] lemma tailCVaR_apply (μ : Measure ℝ) (α : ℝ) :
    tailCVaR μ α = expectedShortfall μ (1 - α) := by rfl

/-- Upper-tail **random-variable CVaR** (`rvTailCVaR P α X = rvExpectedShortfall P (1 - α) X`). -/
noncomputable def rvTailCVaR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : Ω → ℝ) : ℝ := rvExpectedShortfall P (1 - α) X

/-- Definitional equality for `ProbabilityTheory.rvTailCVaR`. -/
lemma rvTailCVaR_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) :
    rvTailCVaR P α = fun X ↦ tailCVaR (P.map X) α := by
  ext X
  rw [rvTailCVaR, rvExpectedShortfall_apply, tailCVaR_apply]

/-- Pointwise evaluation of `ProbabilityTheory.rvTailCVaR`. -/
@[simp, grind =] lemma rvTailCVaR_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : Ω → ℝ) : rvTailCVaR P α X = tailCVaR (P.map X) α := by
  rw [rvTailCVaR, rvExpectedShortfall_apply, tailCVaR_apply]

/-- Upper-tail **Rockafellar–Uryasev objective**
(`tailRUObj μ α v = rockafellarUryasevObj μ (1 - α) v`). -/
noncomputable def tailRUObj (μ : Measure ℝ) (α v : ℝ) : ℝ :=
  rockafellarUryasevObj μ (1 - α) v

/-- Definitional equality for `ProbabilityTheory.tailRUObj`. -/
lemma tailRUObj_def (μ : Measure ℝ) (α : ℝ) :
    tailRUObj μ α = fun v ↦ v + α⁻¹ * ∫ x, max (x - v) 0 ∂μ := by
  ext v
  rw [tailRUObj, rockafellarUryasevObj_apply, sub_sub_cancel]

/-- Pointwise evaluation of `ProbabilityTheory.tailRUObj`. -/
@[simp, grind =] lemma tailRUObj_apply (μ : Measure ℝ) (α v : ℝ) :
    tailRUObj μ α v = v + α⁻¹ * ∫ x, max (x - v) 0 ∂μ := by
  rw [tailRUObj, rockafellarUryasevObj_apply, sub_sub_cancel]

/-- Upper-tail **Value-at-Risk** (`tailVaR μ α = valueAtRisk μ (1 - α)`). -/
noncomputable def tailVaR (μ : Measure ℝ) (α : ℝ) : ℝ := valueAtRisk μ (1 - α)

/-- Definitional equality for `ProbabilityTheory.tailVaR`. -/
lemma tailVaR_def (μ : Measure ℝ) :
    tailVaR μ = fun α ↦ valueAtRisk μ (1 - α) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.tailVaR`. -/
@[simp, grind =] lemma tailVaR_apply (μ : Measure ℝ) (α : ℝ) :
    tailVaR μ α = valueAtRisk μ (1 - α) := by rfl

end TailCVaRDefs

section TailRUBridge

private lemma integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) : Integrable id μ := by
  refine Integrable.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [hmem] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have ha : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le a, hx.1]
  · have hb : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [le_abs_self b, hx.2]

/-- Bridge identifying `tailRUObj μ α v` with `rockafellarUryasevObj μ (1 - α) v`. -/
theorem tailRUObj_eq_rockafellarUryasevObj (μ : Measure ℝ) (α v : ℝ) :
    tailRUObj μ α v = rockafellarUryasevObj μ (1 - α) v := by rfl

/-- At tail probability `α = 1`, `tailCVaR μ 1` equals the mean `∫ x, x ∂μ`. -/
theorem tailCVaR_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    tailCVaR μ 1 = ∫ x, x ∂μ := by
  rw [tailCVaR_apply, sub_self, expectedShortfall_zero]

/-- **Rockafellar–Uryasev upper bound across `α ∈ Set.Ioc 0 1`**: `tailCVaR μ α ≤ tailRUObj μ α v`
for every threshold `v : ℝ` (including the mean boundary `α = 1`). -/
theorem tailCVaR_le_tailRUObj {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (v : ℝ) :
    tailCVaR μ α ≤ tailRUObj μ α v := by
  have h1α : 1 - α ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hle := rvExpectedShortfall_le_rockafellarUryasev h1α hμ v
  simpa only [rvExpectedShortfall_apply, Measure.map_id, id_eq, sub_sub_cancel,
    ← tailCVaR_apply, ← tailRUObj_apply] using hle

/-- **Rockafellar–Uryasev attainment for `α ∈ Set.Ioo 0 1`**:
`tailRUObj μ α (tailVaR μ α) = tailCVaR μ α`. -/
theorem tailRUObj_tailVaR_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tailRUObj μ α (tailVaR μ α) = tailCVaR μ α := by
  rw [tailRUObj_eq_rockafellarUryasevObj, tailVaR_apply, tailCVaR_apply]
  exact rockafellarUryasevObj_valueAtRisk hμ ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- **Boundary attainment at `α = 1`**: if `a ≤ x` holds `μ`-almost everywhere and `id` is
`μ`-integrable, then `tailRUObj μ 1 a = tailCVaR μ 1`. -/
theorem tailRUObj_eq_tailCVaR_one_of_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) :
    tailRUObj μ 1 a = tailCVaR μ 1 := by
  have hae : (fun x : ℝ ↦ max (x - a) 0) =ᵐ[μ] fun x ↦ x - a :=
    ha.mono fun x hx ↦ max_eq_left (sub_nonneg.mpr hx)
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ
  rw [tailRUObj_apply, tailCVaR_one, inv_one, one_mul, integral_congr_ae hae,
    integral_sub hμ' (integrable_const a), integral_const, probReal_univ, one_smul]
  ring

/-- Compatibility alias for `ProbabilityTheory.tailRUObj_eq_tailCVaR_one_of_ae_le`. -/
theorem tailRUObj_neg_bound_eq_tailCVaR_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) :
    tailRUObj μ 1 a = tailCVaR μ 1 :=
  tailRUObj_eq_tailCVaR_one_of_ae_le hμ ha

/-- **Bounded-support attainment across `α ∈ Set.Ioc 0 1`**: if `a ≤ b` and `x ∈ Set.Icc a b`
holds `μ`-almost everywhere, then `tailRUObj μ α v = tailCVaR μ α` for some `v ∈ Set.Icc a b`. -/
theorem exists_tailRUObj_eq_tailCVaR_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {a b : ℝ} (hab : a ≤ b) (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ∃ v ∈ Set.Icc a b, tailRUObj μ α v = tailCVaR μ α := by
  have hμ : Integrable id μ := integrable_id_of_ae_mem_Icc hmem
  rcases hα.2.eq_or_lt with rfl | hlt
  · exact ⟨a, ⟨le_rfl, hab⟩,
      tailRUObj_eq_tailCVaR_one_of_ae_le hμ (hmem.mono fun _ hx ↦ hx.1)⟩
  · have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩
    refine ⟨tailVaR μ α, ?_, tailRUObj_tailVaR_eq hμ ⟨hα.1, hlt⟩⟩
    rw [tailVaR_apply, valueAtRisk_apply]
    exact Set.ordConnected_Icc.quantile_mem hmem h1α.1 h1α.2

/-- **Uniform boundedness of `tailCVaR`**: if `0 ≤ U` and `|x| ≤ U` holds `μ`-almost everywhere,
then `|tailCVaR μ α| ≤ U` for every `α ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_le_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {U : ℝ} (hU : 0 ≤ U) (hbound : ∀ᵐ x ∂μ, |x| ≤ U) :
    |tailCVaR μ α| ≤ U :=
  abs_expectedShortfall_le_of_ae_abs_le hU hbound ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

end TailRUBridge

section TailCVaRCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `rvTailCVaR` is invariant under `P`-almost-everywhere equality. -/
theorem rvTailCVaR_congr_ae {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvTailCVaR P α X = rvTailCVaR P α Y :=
  rvExpectedShortfall_congr_ae hXY

/-- **Almost-everywhere monotonicity of `rvTailCVaR`** across `α ∈ Set.Ioc 0 1`. -/
theorem rvTailCVaR_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ᵐ[P] Y) : rvTailCVaR P α X ≤ rvTailCVaR P α Y :=
  rvExpectedShortfall_mono_ae_Ico ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩ hX hY hXY

/-- **Cash-translation equivariance of `rvTailCVaR`** across `α ∈ Set.Ioc 0 1`. -/
theorem rvTailCVaR_add_const {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvTailCVaR P α (fun ω ↦ X ω + c) = rvTailCVaR P α X + c :=
  rvExpectedShortfall_add_const_Ico ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩ hX c

/-- **Positive homogeneity of `rvTailCVaR`** for `0 ≤ c` across `α ∈ Set.Ioc 0 1`. -/
theorem rvTailCVaR_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvTailCVaR P α (fun ω ↦ c * X ω) = c * rvTailCVaR P α X :=
  rvExpectedShortfall_const_mul_of_nonneg_Ico ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩ hX hc

/-- **Subadditivity of `rvTailCVaR`** across `α ∈ Set.Ioc 0 1`. -/
theorem rvTailCVaR_add_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvTailCVaR P α (X + Y) ≤ rvTailCVaR P α X + rvTailCVaR P α Y :=
  rvExpectedShortfall_add_le_Ico ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩ hX hY

end TailCVaRCoherence

/-! ### 2. Risk-Level Perturbation Bounds and Sharpness Counterexample -/

section RiskLevelPerturbation

private lemma tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1)
    {a b : ℝ} (hab : a ≤ b) (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    tailCVaR μ α₁ - tailCVaR μ α₂ ≤ (b - a) * |α₁⁻¹ - α₂⁻¹| := by
  have hμ : Integrable id μ := integrable_id_of_ae_mem_Icc hmem
  obtain ⟨v₂, hv₂, hv₂_eq⟩ := exists_tailRUObj_eq_tailCVaR_of_ae_mem_Icc hα₂ hab hmem
  have hle₁ := tailCVaR_le_tailRUObj hμ hα₁ v₂
  have hdiff : tailCVaR μ α₁ - tailCVaR μ α₂ ≤ (α₁⁻¹ - α₂⁻¹) * ∫ x, max (x - v₂) 0 ∂μ := by
    rw [← hv₂_eq, tailRUObj_apply]
    have h1 := hle₁
    rw [tailRUObj_apply] at h1
    linarith
  have hint_nonneg : 0 ≤ ∫ x, max (x - v₂) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  have hint_le : ∫ x, max (x - v₂) 0 ∂μ ≤ b - a := by
    have hcall : Integrable (fun x ↦ max (x - v₂) 0) μ := by
      simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ v₂
    have hae_le : (fun x ↦ max (x - v₂) 0) ≤ᵐ[μ] fun _ ↦ b - a :=
      hmem.mono fun x hx ↦ max_le (sub_le_sub hx.2 hv₂.1) (sub_nonneg.mpr hab)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hcall (integrable_const (b - a)) hae_le
  calc tailCVaR μ α₁ - tailCVaR μ α₂
      ≤ (α₁⁻¹ - α₂⁻¹) * ∫ x, max (x - v₂) 0 ∂μ := hdiff
    _ ≤ |α₁⁻¹ - α₂⁻¹| * ∫ x, max (x - v₂) 0 ∂μ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hint_nonneg
    _ ≤ |α₁⁻¹ - α₂⁻¹| * (b - a) := mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
    _ = (b - a) * |α₁⁻¹ - α₂⁻¹| := mul_comm _ _

/-- **Risk-level perturbation bound on `[a, b]`**: for `α₁, α₂ ∈ Set.Ioc 0 1` and a probability law
supported almost everywhere in `Set.Icc a b`,
`|tailCVaR μ α₁ - tailCVaR μ α₂| ≤ (b - a) * |α₁⁻¹ - α₂⁻¹|`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1)
    {a b : ℝ} (hab : a ≤ b) (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    |tailCVaR μ α₁ - tailCVaR μ α₂| ≤ (b - a) * |α₁⁻¹ - α₂⁻¹| := by
  refine abs_sub_le_iff.mpr ⟨tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc hα₁ hα₂ hab hmem, ?_⟩
  rw [abs_sub_comm α₁⁻¹ α₂⁻¹]
  exact tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc hα₂ hα₁ hab hmem

/-- **Symmetric bounded-support risk-level perturbation bound**: if `0 ≤ U` and `|x| ≤ U` holds
`μ`-almost everywhere, then `|tailCVaR μ α₁ - tailCVaR μ α₂| ≤ 2 * U * |α₁⁻¹ - α₂⁻¹|` for all
`α₁, α₂ ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_two_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1)
    {U : ℝ} (hU : 0 ≤ U) (hbound : ∀ᵐ x ∂μ, |x| ≤ U) :
    |tailCVaR μ α₁ - tailCVaR μ α₂| ≤ 2 * U * |α₁⁻¹ - α₂⁻¹| := by
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (-U) U := hbound.mono fun _ hx ↦ abs_le.mp hx
  have hle := abs_tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc hα₁ hα₂ (neg_le_self hU) hmem
  linarith

/-- **Nonnegative bounded-support risk-level perturbation bound**: if `0 ≤ U` and `x ∈ Set.Icc 0 U`
holds `μ`-almost everywhere, then `|tailCVaR μ α₁ - tailCVaR μ α₂| ≤ U * |α₁⁻¹ - α₂⁻¹|` for all
`α₁, α₂ ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc 0 1) (hα₂ : α₂ ∈ Set.Ioc 0 1)
    {U : ℝ} (hU : 0 ≤ U) (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 U) :
    |tailCVaR μ α₁ - tailCVaR μ α₂| ≤ U * |α₁⁻¹ - α₂⁻¹| := by
  simpa only [sub_zero] using abs_tailCVaR_sub_tailCVaR_le_of_ae_mem_Icc hα₁ hα₂ hU hmem

/-- **Sharpness counterexample for risk-level perturbation**: under
`μ = (1/4) • δ_{-1} + (3/4) • δ_1`, `|x| ≤ 1` holds almost everywhere, yet
`|tailCVaR μ (3 / 4) - tailCVaR μ 1| = 1 / 2 > 1 / 3 = 1 * |(3 / 4)⁻¹ - 1⁻¹|`, showing that the
factor `2` in `abs_tailCVaR_sub_tailCVaR_le_two_mul` cannot be lowered to `1`. -/
theorem exists_tailCVaR_risk_variation_gt_one_mul :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, |x| ≤ 1) ∧
      (1 : ℝ) * |(3 / 4 : ℝ)⁻¹ - (1 : ℝ)⁻¹| < |tailCVaR μ (3 / 4) - tailCVaR μ 1| := by
  let μ : Measure ℝ :=
    ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (3 / 4) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hae : ∀ᵐ x ∂μ, |x| ≤ 1 := by
    rw [ae_iff]
    simp [μ]
  have hcdf_le : ∀ x : ℝ, x < 1 → cdf μ x ≤ 1 / 4 := by
    intro x hx
    rw [cdf_eq_real, Measure.real, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    have h1not : (1 : ℝ) ∉ Set.Iic x := by simp [hx]
    simp only [Set.indicator_of_notMem h1not, mul_zero, add_zero, Set.indicator_apply,
      Set.mem_Iic, Pi.one_apply]
    split_ifs <;> simp
  have hcdf_one : cdf μ 1 = 1 :=
    Measure.cdf_eq_one_of_ae_le μ (hae.mono fun _ hx ↦ (abs_le.mp hx).2)
  have hq : ∀ u ∈ Set.Ioo (1 / 4 : ℝ) 1, μ.quantile u = 1 := by
    intro u hu
    have hu0 : 0 < u := lt_trans (by norm_num) hu.1
    refine le_antisymm ((Measure.quantile_le_iff μ hu0 hu.2).mpr ?_) (le_of_not_gt fun hlt ↦ ?_)
    · rw [hcdf_one]; exact hu.2.le
    · have hle := Measure.le_cdf_quantile μ hu.2
      linarith [hcdf_le (μ.quantile u) hlt, hu.1]
  have hcvar34 : tailCVaR μ (3 / 4) = 1 := by
    rw [tailCVaR_apply, expectedShortfall_apply, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ hq u (by simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using hu)),
      setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul, mul_one]
    norm_num [ENNReal.toReal_ofReal]
  have hcvar1 : tailCVaR μ 1 = 1 / 2 := by
    rw [tailCVaR_one]
    have hi1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (3 / 4) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [μ, integral_add_measure hi1 hi2, integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  refine ⟨μ, hprob, hae, ?_⟩
  rw [hcvar34, hcvar1]
  norm_num

end RiskLevelPerturbation

/-! ### 3. `L¹` Function-Perturbation Bound -/

section FunctionPerturbation

private lemma rvTailCVaR_sub_rvTailCVaR_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvTailCVaR P α X - rvTailCVaR P α Y ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂P := by
  let Z : Ω → ℝ := fun ω ↦ |X ω - Y ω|
  have hZ : Integrable Z P := (hX.sub hY).abs
  have hle_pt : X ≤ᵐ[P] Y + Z := Eventually.of_forall fun ω ↦ by
    simp only [Pi.add_apply, Z]
    linarith [le_abs_self (X ω - Y ω)]
  have hmono := rvTailCVaR_mono_ae hα hX (hY.add hZ) hle_pt
  have hadd := rvTailCVaR_add_le hα hY hZ
  have hru := rvExpectedShortfall_le_rockafellarUryasev
    ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩ hZ 0
  simp only [zero_add, sub_sub_cancel, sub_zero] at hru
  have hmax : (fun ω ↦ max (Z ω) 0) = fun ω ↦ |X ω - Y ω| := by
    ext ω; exact max_eq_left (abs_nonneg _)
  rw [hmax] at hru
  have hru' : rvTailCVaR P α Z ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂P := hru
  linarith

/-- **General `L¹` function-perturbation bound for `rvTailCVaR`**: without convexity or boundedness
assumptions, for `α ∈ Set.Ioc 0 1` and `P`-integrable `X, Y : Ω → ℝ`,
`|rvTailCVaR P α X - rvTailCVaR P α Y| ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂P`. -/
theorem abs_rvTailCVaR_sub_rvTailCVaR_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    |rvTailCVaR P α X - rvTailCVaR P α Y| ≤ α⁻¹ * ∫ ω, |X ω - Y ω| ∂P := by
  refine abs_sub_le_iff.mpr ⟨rvTailCVaR_sub_rvTailCVaR_le hα hX hY, ?_⟩
  have heq : (fun ω ↦ |Y ω - X ω|) = fun ω ↦ |X ω - Y ω| := by ext ω; exact abs_sub_comm _ _
  simpa only [heq] using rvTailCVaR_sub_rvTailCVaR_le hα hY hX

end FunctionPerturbation

/-! ### 4. Kolmogorov–Smirnov Stability of CVaR and Sharpness Counterexample -/

section KolmogorovSmirnovStability

private lemma eq_sub_setIntegral_Ioo_indicator_Iic {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    x = b - ∫ t in Set.Ioo a b, (Set.Iic t).indicator (1 : ℝ → ℝ) x := by
  have hind : (fun t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) x) =
      (Set.Ici x).indicator (1 : ℝ → ℝ) := by
    ext t; simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, Pi.one_apply]
  have hsdiff : (Set.Ioo a b ∩ Set.Ici x) \ {x} = Set.Ioo x b := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨_, htb⟩, hxt⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hxt (Ne.symm hne), htb⟩, ?_⟩
    rintro ⟨hxt, htb⟩
    exact ⟨⟨⟨lt_of_le_of_lt hx.1 hxt, htb⟩, hxt.le⟩, hxt.ne'⟩
  rw [hind, integral_indicator_one measurableSet_Ici,
    measureReal_restrict_apply measurableSet_Ici, Set.inter_comm,
    ← measureReal_sdiff_null (s₂ := {x}) (by simp [measureReal_def]) (by simp), hsdiff,
    Real.volume_real_Ioo_of_le hx.2]
  ring

private lemma setIntegral_Ioo_indicator_Iic_quantile (μ : Measure ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (t : ℝ) :
    ∫ u in Set.Ioo (1 - α) 1, (Set.Iic t).indicator (1 : ℝ → ℝ) (μ.quantile u) =
      max (cdf μ t - (1 - α)) 0 := by
  have hcongr : Set.EqOn (fun u ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (μ.quantile u))
      ((Set.Iic (cdf μ t)).indicator (1 : ℝ → ℝ)) (Set.Ioo (1 - α) 1) := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt (sub_nonneg.mpr hα.2) hu.1
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, Measure.quantile_le_iff μ hu0 hu.2]
  have hset : Set.Ioo (1 - α) 1 ∩ Set.Iic (cdf μ t) = Set.Ioc (1 - α) (cdf μ t) \ {(1 : ℝ)} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_sdiff, Set.mem_Ioc,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2.ne⟩, fun ⟨⟨h1, h3⟩, hne⟩ ↦ ?_⟩
    exact ⟨⟨h1, lt_of_le_of_ne (h3.trans (cdf_le_one μ t)) hne⟩, h3⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_indicator_one measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iic, Set.inter_comm, hset,
    measureReal_sdiff_null (s₂ := {(1 : ℝ)}) (by simp [measureReal_def]) (by simp),
    Real.volume_real_Ioc]

/-- **CDF tail integral representation of `tailCVaR`**: if `a ≤ b`, `x ∈ Set.Icc a b` holds
`μ`-almost everywhere, and `α ∈ Set.Ioc 0 1`, then
`tailCVaR μ α = b - α⁻¹ * ∫ t in Set.Ioo a b, max (cdf μ t - (1 - α)) 0`. -/
theorem tailCVaR_eq_sub_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a ≤ b) (hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    tailCVaR μ α = b - α⁻¹ * ∫ t in Set.Ioo a b, max (cdf μ t - (1 - α)) 0 := by
  have hq_mem : ∀ u ∈ Set.Ioo (1 - α) 1, μ.quantile u ∈ Set.Icc a b := fun u hu ↦
    Set.ordConnected_Icc.quantile_mem hmem (lt_of_le_of_lt (sub_nonneg.mpr hα.2) hu.1) hu.2
  rcases hab.eq_or_lt with rfl | _
  · have hq_eq : Set.EqOn μ.quantile (fun _ ↦ a) (Set.Ioo (1 - α) 1) := fun u hu ↦
      le_antisymm (hq_mem u hu).2 (hq_mem u hu).1
    rw [tailCVaR_apply, expectedShortfall_apply, sub_sub_cancel,
      setIntegral_congr_fun measurableSet_Ioo hq_eq, setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hα.1.le, smul_eq_mul,
      inv_mul_cancel_left₀ hα.1.ne', Set.Ioo_self, setIntegral_empty, mul_zero, sub_zero]
  · let ν₁ : Measure ℝ := volume.restrict (Set.Ioo (1 - α) 1)
    let ν₂ : Measure ℝ := volume.restrict (Set.Ioo a b)
    have hfin₁ : IsFiniteMeasure ν₁ := isFiniteMeasure_restrict.mpr (by simp)
    have hfin₂ : IsFiniteMeasure ν₂ := isFiniteMeasure_restrict.mpr (by simp)
    let F : ℝ → ℝ → ℝ := fun u t ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (μ.quantile u)
    have hF_eq : Function.uncurry F =
        {p : ℝ × ℝ | μ.quantile p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨u, t⟩
      simp only [Function.uncurry_apply_pair, F, Set.indicator_apply, Set.mem_Iic,
        Set.mem_ofPred_eq, Pi.one_apply]
    have hF_meas : Measurable (Function.uncurry F) := by
      rw [hF_eq]
      exact measurable_const.indicator
        (measurableSet_le ((Measure.measurable_quantile μ).comp measurable_fst) measurable_snd)
    have hF_int : Integrable (Function.uncurry F) (ν₁.prod ν₂) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
      rw [hF_eq, Real.norm_eq_abs]
      by_cases hp : μ.quantile p.1 ≤ p.2 <;> simp [hp]
    have hswap := integral_integral_swap hF_int
    have hcongr : Set.EqOn μ.quantile (fun u ↦ b - ∫ t in Set.Ioo a b, F u t)
        (Set.Ioo (1 - α) 1) := fun u hu ↦ eq_sub_setIntegral_Ioo_indicator_Iic (hq_mem u hu)
    have hsub : ∫ u, (b - ∫ t, F u t ∂ν₂) ∂ν₁ =
        (∫ _ : ℝ, b ∂ν₁) - ∫ u, ∫ t, F u t ∂ν₂ ∂ν₁ :=
      integral_sub (integrable_const b) hF_int.integral_prod_left
    have hinner : (fun t ↦ ∫ u, F u t ∂ν₁) = fun t ↦ max (cdf μ t - (1 - α)) 0 := by
      ext t; exact setIntegral_Ioo_indicator_Iic_quantile μ hα t
    rw [tailCVaR_apply, expectedShortfall_apply, sub_sub_cancel,
      setIntegral_congr_fun measurableSet_Ioo hcongr]
    change α⁻¹ * ∫ u, (b - ∫ t, F u t ∂ν₂) ∂ν₁ =
      b - α⁻¹ * ∫ t in Set.Ioo a b, max (cdf μ t - (1 - α)) 0
    rw [hsub, hswap, hinner, integral_const, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_real_Ioo_of_le (by linarith [hα.1] : 1 - α ≤ 1),
      sub_sub_cancel, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hα.1.ne']

/-- **Kolmogorov–Smirnov stability of `tailCVaR` on `[a, b]`**: if `a ≤ b` and both `μ` and `ν`
are supported almost everywhere in `Set.Icc a b`, then
`|tailCVaR μ α - tailCVaR ν α| ≤ ((b - a) / α) * kolmogorovSmirnovDist μ ν`
for every `α ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_ks_of_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    |tailCVaR μ α - tailCVaR ν α| ≤ ((b - a) / α) * kolmogorovSmirnovDist μ ν := by
  have h1α : 1 - α ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  simpa only [tailCVaR_apply, sub_sub_cancel] using
    abs_expectedShortfall_sub_le_kolmogorovSmirnovDist hab hμ hν h1α

/-- **Kolmogorov–Smirnov stability of `tailCVaR` under `|x| ≤ U`**: if `0 ≤ U` and `|x| ≤ U`
holds almost everywhere under both `μ` and `ν`, then
`|tailCVaR μ α - tailCVaR ν α| ≤ (2 * U / α) * kolmogorovSmirnovDist μ ν`
for every `α ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_two_mul_ks {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : ℝ} (hU : 0 ≤ U) (hμ : ∀ᵐ x ∂μ, |x| ≤ U) (hν : ∀ᵐ x ∂ν, |x| ≤ U)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    |tailCVaR μ α - tailCVaR ν α| ≤ (2 * U / α) * kolmogorovSmirnovDist μ ν := by
  have h1α : 1 - α ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  simpa only [tailCVaR_apply, sub_sub_cancel] using
    abs_expectedShortfall_sub_le_of_abs_le hU hμ hν h1α

/-- **Kolmogorov–Smirnov stability of `tailCVaR` on `[0, U]`**: if `0 ≤ U` and `x ∈ Set.Icc 0 U`
holds almost everywhere under both `μ` and `ν`, then
`|tailCVaR μ α - tailCVaR ν α| ≤ (U / α) * kolmogorovSmirnovDist μ ν`
for every `α ∈ Set.Ioc 0 1`. -/
theorem abs_tailCVaR_sub_tailCVaR_le_ks_of_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : ℝ} (hU : 0 ≤ U) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 U) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    |tailCVaR μ α - tailCVaR ν α| ≤ (U / α) * kolmogorovSmirnovDist μ ν := by
  have h1α : 1 - α ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  simpa only [tailCVaR_apply, sub_sub_cancel] using
    abs_expectedShortfall_sub_le_of_Icc_zero hU hμ hν h1α

/-- Point-mass evaluation: `tailCVaR (Measure.dirac c) α = c` for every `α ∈ Set.Ioc 0 1`. -/
theorem tailCVaR_dirac (c : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    tailCVaR (Measure.dirac c) α = c :=
  expectedShortfall_dirac c ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- **Sharpness counterexample for Kolmogorov–Smirnov stability**: for `μ = Measure.dirac (-1)`
and `ν = Measure.dirac 1` (both supported in `[-1, 1]`) and any `α ∈ Set.Ioc (1 / 2) 1`,
`(1 / α) * kolmogorovSmirnovDist μ ν < |tailCVaR μ α - tailCVaR ν α|`, showing that the factor
`2` in `abs_tailCVaR_sub_tailCVaR_le_two_mul_ks` cannot be lowered to `1`. -/
theorem tailCVaR_dirac_neg_one_sub_dirac_one_gt {α : ℝ} (hα : α ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    (1 / α) * kolmogorovSmirnovDist (Measure.dirac (-1 : ℝ)) (Measure.dirac (1 : ℝ)) <
      |tailCVaR (Measure.dirac (-1 : ℝ)) α - tailCVaR (Measure.dirac (1 : ℝ)) α| := by
  have hα_ioc : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hα.1, hα.2⟩
  have hks : kolmogorovSmirnovDist (Measure.dirac (-1 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    refine le_antisymm (kolmogorovSmirnovDist_le_one _ _) ?_
    have h0 : cdf (Measure.dirac (-1 : ℝ)) 0 = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [show (-1 : ℝ) ≤ 0 by norm_num]
    have h1 : cdf (Measure.dirac (1 : ℝ)) 0 = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [show ¬((1 : ℝ) ≤ 0) by norm_num]
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (Measure.dirac (-1 : ℝ)) (Measure.dirac (1 : ℝ)) 0
    rwa [h0, h1, sub_zero, abs_one] at hle
  rw [hks, tailCVaR_dirac (-1) hα_ioc, tailCVaR_dirac 1 hα_ioc]
  have hinv : 1 / α < 2 := by
    rw [div_lt_iff₀ hα_ioc.1]
    linarith [hα.1]
  norm_num
  simpa only [one_div] using hinv

end KolmogorovSmirnovStability

/-! ### 5. Parametric Convexity and Lipschitz Regularity of CVaR -/

section ParametricRegularity

/-- **Parametric convexity of `rvTailCVaR`**: if `S` is convex and `x ↦ J x ω` is `P`-integrable
on `S` and convex on `S` for each `ω`, then `x ↦ rvTailCVaR P α (J x)` is convex on `S` for every
`α ∈ Set.Ioc 0 1`. -/
theorem convexOn_rvTailCVaR {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω]
    {S : Set E} (hS : Convex ℝ S) {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {J : E → Ω → ℝ}
    (hJ_int : ∀ x ∈ S, Integrable (J x) P)
    (hJ_conv : ∀ ω, ConvexOn ℝ S (fun x ↦ J x ω)) :
    ConvexOn ℝ S (fun x ↦ rvTailCVaR P α (J x)) :=
  convexOn_rvExpectedShortfall_of_convexOn hS hJ_int (ae_of_all _ hJ_conv)
    ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- **Parametric Lipschitz regularity of `rvTailCVaR` on a set `S`**: if `J x` is `P`-integrable
for all `x ∈ S` and `|J x ω - J y ω| ≤ L₀ * dist x y` uniformly in `ω`, then
`|rvTailCVaR P α (J x) - rvTailCVaR P α (J y)| ≤ L₀ * dist x y` for all `x, y ∈ S` and
`α ∈ Set.Ioc 0 1`. -/
theorem abs_rvTailCVaR_sub_le_of_lipschitz {E Ω : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Ω] {S : Set E} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {L₀ : ℝ} {J : E → Ω → ℝ}
    (hJ_int : ∀ x ∈ S, Integrable (J x) P)
    (hJ_lip : ∀ ω, ∀ x ∈ S, ∀ y ∈ S, |J x ω - J y ω| ≤ L₀ * dist x y) :
    ∀ x ∈ S, ∀ y ∈ S, |rvTailCVaR P α (J x) - rvTailCVaR P α (J y)| ≤ L₀ * dist x y := by
  have hdir : ∀ x ∈ S, ∀ y ∈ S,
      rvTailCVaR P α (J x) - rvTailCVaR P α (J y) ≤ L₀ * dist x y := by
    intro x hx y hy
    have hle_pt : J x ≤ᵐ[P] fun ω ↦ J y ω + L₀ * dist x y := Eventually.of_forall fun ω ↦ by
      linarith [(abs_sub_le_iff.mp (hJ_lip ω x hx y hy)).1]
    have hmono := rvTailCVaR_mono_ae hα (hJ_int x hx)
      ((hJ_int y hy).add (integrable_const (L₀ * dist x y))) hle_pt
    rw [show J y + (fun _ ↦ L₀ * dist x y) = fun ω ↦ J y ω + L₀ * dist x y from rfl,
      rvTailCVaR_add_const hα (hJ_int y hy) (L₀ * dist x y)] at hmono
    linarith
  intro x hx y hy
  refine abs_sub_le_iff.mpr ⟨hdir x hx y hy, ?_⟩
  rw [dist_comm]
  exact hdir y hy x hx

/-- **Global `LipschitzWith` regularity of `rvTailCVaR`**: if `J x` is `P`-integrable for every
`x : E` and `x ↦ J x ω` is `L₀`-Lipschitz for every `ω`, then `x ↦ rvTailCVaR P α (J x)` is
`L₀`-Lipschitz for every `α ∈ Set.Ioc 0 1`. -/
theorem lipschitzWith_rvTailCVaR {E Ω : Type*} [PseudoMetricSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {L₀ : ℝ≥0} {J : E → Ω → ℝ} (hJ_int : ∀ x, Integrable (J x) P)
    (hJ_lip : ∀ ω, LipschitzWith L₀ (fun x ↦ J x ω)) :
    LipschitzWith L₀ (fun x ↦ rvTailCVaR P α (J x)) :=
  lipschitzWith_rvExpectedShortfall_of_lipschitzWith hJ_int (ae_of_all _ hJ_lip)
    ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

end ParametricRegularity

end ProbabilityTheory

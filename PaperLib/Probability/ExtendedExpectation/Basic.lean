module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.IdentDistrib

import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Extended Expectations, Symmetrized Truncations, and Simons's Marginal Theorem

This module develops extended-real (`EReal`-valued) expectations for real-valued random variables on
arbitrary measure spaces together with Simons's (1977) two-variable marginal expectation theorem and
its sharpness witness via the standard Cauchy law.

A real random variable `W : Ω → ℝ` has a well-defined extended expectation under `P : Measure Ω`
(`ProbabilityTheory.HasDefinedExtendedExpectation P W`) when at least one of its positive or
negative part integrals `∫⁻ ω, ENNReal.ofReal (W ω) ∂P` and `∫⁻ ω, ENNReal.ofReal (-W ω) ∂P` is
finite, avoiding the indeterminate form `∞ - ∞`. In that case `extendedExpectation` equals
`(∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) - (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P : EReal)` in
`[-∞, +∞]`.

To prove Simons's theorem (`ProbabilityTheory.extendedExpectation_add_eq_of_identDistrib`), we
introduce the symmetrized truncation `ProbabilityTheory.symmetrizedTrunc c w = max (-c) (min w c)`.
For every `x, y : ℝ`, both `(symmetrizedTrunc c x + symmetrizedTrunc c y)⁺` and
`(symmetrizedTrunc c x + symmetrizedTrunc c y)⁻` are monotone nondecreasing in `c ≥ 0` and
eventually equal to `(x + y)⁺` and `(x + y)⁻`. On finite measure spaces, matching marginals
`X ~ X'` and `Y ~ Y'` equate the Bochner integrals of `symmetrizedTrunc n X + symmetrizedTrunc n Y`
and `symmetrizedTrunc n X' + symmetrizedTrunc n Y'`, and passing to the limit via monotone
convergence yields equality of the extended expectations whenever both are defined. Finally,
`ProbabilityTheory.exists_identDistrib_extendedExpectation_add_defined_and_not_defined` uses
`TauCeti.Probability.not_integrable_id_cauchyMeasure` on the symmetric standard Cauchy law
`cauchyMeasure 0 1` to show that definedness of both sums cannot be omitted.

## Main declarations

- `ProbabilityTheory.HasDefinedExtendedExpectation`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_def`, `ProbabilityTheory.extendedExpectation`,
  `ProbabilityTheory.extendedExpectation_def`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_iff_posPart_negPart`,
  `ProbabilityTheory.extendedExpectation_eq_posPart_sub_negPart`,
  `ProbabilityTheory.HasDefinedExtendedExpectation.of_integrable`,
  `ProbabilityTheory.extendedExpectation_of_integrable`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_const`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_zero`,
  `ProbabilityTheory.extendedExpectation_const`, `ProbabilityTheory.extendedExpectation_zero`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_neg_iff`,
  `ProbabilityTheory.extendedExpectation_neg`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_congr_ae`,
  `ProbabilityTheory.extendedExpectation_congr_ae`,
  `ProbabilityTheory.IdentDistrib.hasDefinedExtendedExpectation_iff`,
  `ProbabilityTheory.IdentDistrib.extendedExpectation_eq`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_dirac`,
  `ProbabilityTheory.extendedExpectation_dirac`,
  `ProbabilityTheory.extendedExpectation_dirac_of_measurable`,
  `ProbabilityTheory.hasDefinedExtendedExpectation_of_nonneg_ae`,
  `ProbabilityTheory.extendedExpectation_eq_lintegral_of_nonneg_ae`,
  `ProbabilityTheory.extendedExpectation_nonneg_of_ae`,
  `ProbabilityTheory.extendedExpectation_mono_ae`,
  `ProbabilityTheory.lintegral_ofReal_lt_top_of_integrable_posPart`,
  `ProbabilityTheory.lintegral_ofReal_neg_lt_top_of_integrable_negPart`,
  `ProbabilityTheory.lintegral_ofReal_add_neg_eq_lintegral_eNorm`,
  `ProbabilityTheory.integrable_iff_lintegral_ofReal_lt_top`,
  `ProbabilityTheory.integrable_of_aemeasurable_posPart_and_lintegral_negPart`,
  `ProbabilityTheory.extendedExpectation_eq_top_of_pos_eq_top`,
  `ProbabilityTheory.extendedExpectation_eq_bot_of_neg_eq_top`,
  `ProbabilityTheory.extendedExpectation_ne_bot_of_negPart_lt_top`,
  `ProbabilityTheory.extendedExpectation_ne_top_of_posPart_lt_top`,
  `ProbabilityTheory.extendedExpectation_lt_top_iff_posPart_lt_top`,
  `ProbabilityTheory.extendedExpectation_lt_top_iff_integrable`,
  `ProbabilityTheory.bot_lt_extendedExpectation_iff_integrable`,
  `ProbabilityTheory.lintegral_ofReal_neg_add_lt_top`,
  `ProbabilityTheory.lintegral_ofReal_add_lt_top`,
  `ProbabilityTheory.extendedExpectation_add_of_negPart_lt_top`,
  `ProbabilityTheory.extendedExpectation_add_of_posPart_lt_top`,
  `ProbabilityTheory.extendedExpectation_add_le`,
  `ProbabilityTheory.extendedExpectation_le_add`.
- `ProbabilityTheory.symmetrizedTrunc`, `ProbabilityTheory.symmetrizedTrunc_def`,
  `ProbabilityTheory.symmetrizedTrunc_zero`, `ProbabilityTheory.symmetrizedTrunc_neg_of_nonneg`,
  `ProbabilityTheory.continuous_symmetrizedTrunc`, `ProbabilityTheory.measurable_symmetrizedTrunc`,
  `ProbabilityTheory.abs_symmetrizedTrunc_le`, `ProbabilityTheory.symmetrizedTrunc_eq_self`,
  `ProbabilityTheory.integrable_symmetrizedTrunc_comp`,
  `ProbabilityTheory.IdentDistrib.integral_symmetrizedTrunc_eq`,
  `ProbabilityTheory.posPart_symmetrizedTrunc_add_mono`,
  `ProbabilityTheory.negPart_symmetrizedTrunc_add_mono`,
  `ProbabilityTheory.posPart_symmetrizedTrunc_add_eq_of_max_abs_le`,
  `ProbabilityTheory.negPart_symmetrizedTrunc_add_eq_of_max_abs_le`,
  `ProbabilityTheory.tendsto_posPart_symmetrizedTrunc_add`,
  `ProbabilityTheory.tendsto_negPart_symmetrizedTrunc_add`.
- `ProbabilityTheory.extendedExpectation_add_eq_of_identDistrib`: Simons's two-variable marginal
  expectation theorem on finite measure spaces.
- `ProbabilityTheory.exists_identDistrib_extendedExpectation_add_defined_and_not_defined`: standard
  Cauchy sharpness witness showing that the definedness hypotheses cannot be dropped.

## References

* Mark Whitmeyer, *What to Expect When You're Expecting*, arXiv:2606.30400 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Extended expectation: definition and calculus -/

/-- A real-valued random variable `W` has a well-defined extended expectation under `P` if at least
one of the Lebesgue integrals of its positive and negative parts is finite, avoiding `∞ - ∞`. -/
def HasDefinedExtendedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≠ ⊤) ∨ (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P ≠ ⊤)

/-- The extended expectation of `W : Ω → ℝ` under `P : Measure Ω` in `EReal`, defined as the
difference between the Lebesgue integrals of the positive and negative parts of `W`. When
`HasDefinedExtendedExpectation P W` fails, `EReal` subtraction yields `⊤ - ⊤ = ⊥`. -/
noncomputable def extendedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) : EReal :=
  (∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) - (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P : EReal)

/-- Definitional characterization of `HasDefinedExtendedExpectation`. -/
theorem hasDefinedExtendedExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) :
    HasDefinedExtendedExpectation P W ↔
      (∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≠ ⊤) ∨ (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P ≠ ⊤) := by
  rw [HasDefinedExtendedExpectation.eq_def]

/-- Definitional formula for `extendedExpectation`. -/
theorem extendedExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) :
    extendedExpectation P W =
      (∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) -
        (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P : EReal) :=
  extendedExpectation.eq_def P W

private lemma ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, ENNReal.ofReal_eq_zero.mpr hx, ENNReal.ofReal_zero]
  · rw [max_eq_left hx]

/-- `HasDefinedExtendedExpectation P W` expressed explicitly in terms of the positive part
`max (W ω) 0` and negative part `max (-W ω) 0`. -/
theorem hasDefinedExtendedExpectation_iff_posPart_negPart {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) :
    HasDefinedExtendedExpectation P W ↔
      (∫⁻ ω, ENNReal.ofReal (max (W ω) 0) ∂P ≠ ⊤) ∨
        (∫⁻ ω, ENNReal.ofReal (max (-W ω) 0) ∂P ≠ ⊤) := by
  simp_rw [hasDefinedExtendedExpectation_def, ofReal_max_zero]

/-- `extendedExpectation P W` expressed explicitly in terms of the positive part `max (W ω) 0`
and negative part `max (-W ω) 0`. -/
theorem extendedExpectation_eq_posPart_sub_negPart {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) :
    extendedExpectation P W =
      (∫⁻ ω, ENNReal.ofReal (max (W ω) 0) ∂P : EReal) -
        (∫⁻ ω, ENNReal.ofReal (max (-W ω) 0) ∂P : EReal) := by
  simp_rw [extendedExpectation_def, ofReal_max_zero]

/-- Every Bochner integrable random variable has a well-defined extended expectation. -/
theorem HasDefinedExtendedExpectation.of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : Integrable W P) :
    HasDefinedExtendedExpectation P W := by
  rw [hasDefinedExtendedExpectation_def]
  refine Or.inl ?_
  have hle : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≤ ∫⁻ ω, ‖W ω‖ₑ ∂P :=
    lintegral_ofReal_le_lintegral_eNorm W
  exact (hle.trans_lt (hasFiniteIntegral_iff_eNorm.mp hW.hasFiniteIntegral)).ne

/-- For a Bochner integrable function `W : Ω → ℝ`, the extended expectation coincides with the
coercion of the Bochner integral `∫ ω, W ω ∂P` to `EReal`. -/
theorem extendedExpectation_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : Integrable W P) :
    extendedExpectation P W = ((∫ ω, W ω ∂P : ℝ) : EReal) := by
  have hpos : Integrable (fun ω ↦ max (W ω) 0) P := hW.pos_part
  have hneg : Integrable (fun ω ↦ max (-W ω) 0) P := hW.neg_part
  have hpos_int :
      ∫⁻ ω, ENNReal.ofReal (max (W ω) 0) ∂P = ENNReal.ofReal (∫ ω, max (W ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have hneg_int :
      ∫⁻ ω, ENNReal.ofReal (max (-W ω) 0) ∂P = ENNReal.ofReal (∫ ω, max (-W ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hneg (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have hpos_nonneg : 0 ≤ ∫ ω, max (W ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
  have hneg_nonneg : 0 ≤ ∫ ω, max (-W ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
  have hsplit : (fun ω ↦ max (W ω) 0 - max (-W ω) 0) = W := by
    ext ω
    rcases le_total 0 (W ω) with hω | hω <;> simp [hω]
  rw [extendedExpectation_eq_posPart_sub_negPart, hpos_int, hneg_int,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hpos_nonneg,
    max_eq_left hneg_nonneg, ← EReal.coe_sub, ← integral_sub hpos hneg, hsplit]

/-- Every constant function has a well-defined extended expectation on any measure space. -/
@[simp]
theorem hasDefinedExtendedExpectation_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) :
    HasDefinedExtendedExpectation P (fun _ ↦ c) := by
  rw [hasDefinedExtendedExpectation_def]
  rcases le_total c 0 with hc | hc
  · left
    simp [ENNReal.ofReal_eq_zero.mpr hc]
  · right
    simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc)]

/-- The zero function has a well-defined extended expectation on any measure space. -/
@[simp]
theorem hasDefinedExtendedExpectation_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    HasDefinedExtendedExpectation P 0 :=
  hasDefinedExtendedExpectation_const P 0

/-- Extended expectation of a constant function is the constant scaled by the total measure. -/
@[simp]
theorem extendedExpectation_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) :
    extendedExpectation P (fun _ ↦ c) = (c : EReal) * (P Set.univ : EReal) := by
  rw [extendedExpectation_def, lintegral_const, lintegral_const]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.mpr hc.le
    rw [h1, zero_mul, EReal.coe_ennreal_zero, zero_sub, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hc.le), EReal.coe_neg,
      ← EReal.neg_mul, neg_neg]
  · simp
  · have h2 : ENNReal.ofReal (-c) = 0 := ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc.le)
    rw [h2, zero_mul, EReal.coe_ennreal_zero, sub_zero, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_ofReal, max_eq_left hc.le]

/-- The extended expectation of the zero function is `0`. -/
@[simp, grind =]
theorem extendedExpectation_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    extendedExpectation P 0 = 0 := by
  change extendedExpectation P (fun _ ↦ 0) = 0
  simp

/-- Negation preserves well-definedness of extended expectation. -/
@[simp, grind =]
theorem hasDefinedExtendedExpectation_neg_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) :
    HasDefinedExtendedExpectation P (-W) ↔ HasDefinedExtendedExpectation P W := by
  simp [hasDefinedExtendedExpectation_def, or_comm]

/-- Negation pulls out of `extendedExpectation` when the extended expectation is defined. -/
@[simp]
theorem extendedExpectation_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : HasDefinedExtendedExpectation P W) :
    extendedExpectation P (-W) = -extendedExpectation P W := by
  rw [hasDefinedExtendedExpectation_def] at hW
  rw [extendedExpectation_def, extendedExpectation_def]
  simp only [Pi.neg_apply, neg_neg]
  have h1 : (∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) ≠ ⊥ ∨
      (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P : EReal) ≠ ⊥ :=
    Or.inl (EReal.coe_ennreal_ne_bot _)
  have h2 : (∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) ≠ ⊤ ∨
      (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P : EReal) ≠ ⊤ := by
    simpa [EReal.coe_ennreal_eq_top_iff] using hW
  rw [EReal.neg_sub h1 h2, add_comm, sub_eq_add_neg]

/-- Congruence of `HasDefinedExtendedExpectation` under almost-everywhere equality. -/
theorem hasDefinedExtendedExpectation_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (h : W₁ =ᵐ[P] W₂) :
    HasDefinedExtendedExpectation P W₁ ↔ HasDefinedExtendedExpectation P W₂ := by
  have hpos : (fun ω ↦ ENNReal.ofReal (W₁ ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (W₂ ω) :=
    h.mono fun ω hω ↦ by simp [hω]
  have hneg : (fun ω ↦ ENNReal.ofReal (-W₁ ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (-W₂ ω) :=
    h.mono fun ω hω ↦ by simp [hω]
  rw [hasDefinedExtendedExpectation_def, hasDefinedExtendedExpectation_def,
    lintegral_congr_ae hpos, lintegral_congr_ae hneg]

/-- Congruence of `extendedExpectation` under almost-everywhere equality. -/
theorem extendedExpectation_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (h : W₁ =ᵐ[P] W₂) :
    extendedExpectation P W₁ = extendedExpectation P W₂ := by
  have hpos : (fun ω ↦ ENNReal.ofReal (W₁ ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (W₂ ω) :=
    h.mono fun ω hω ↦ by simp [hω]
  have hneg : (fun ω ↦ ENNReal.ofReal (-W₁ ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (-W₂ ω) :=
    h.mono fun ω hω ↦ by simp [hω]
  rw [extendedExpectation_def, extendedExpectation_def, lintegral_congr_ae hpos,
    lintegral_congr_ae hneg]

/-- Identically distributed random variables agree on `HasDefinedExtendedExpectation`. -/
theorem IdentDistrib.hasDefinedExtendedExpectation_iff {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Ω₁ → ℝ} {W₂ : Ω₂ → ℝ} (h : IdentDistrib W₁ W₂ P₁ P₂) :
    HasDefinedExtendedExpectation P₁ W₁ ↔ HasDefinedExtendedExpectation P₂ W₂ := by
  have hpos := (h.comp ENNReal.measurable_ofReal).lintegral_eq
  have hneg := (h.neg.comp ENNReal.measurable_ofReal).lintegral_eq
  simp only [Function.comp_def, Pi.neg_apply] at hpos hneg
  rw [hasDefinedExtendedExpectation_def, hasDefinedExtendedExpectation_def, hpos, hneg]

/-- Identically distributed random variables have equal extended expectations. -/
theorem IdentDistrib.extendedExpectation_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Ω₁ → ℝ} {W₂ : Ω₂ → ℝ} (h : IdentDistrib W₁ W₂ P₁ P₂) :
    extendedExpectation P₁ W₁ = extendedExpectation P₂ W₂ := by
  have hpos := (h.comp ENNReal.measurable_ofReal).lintegral_eq
  have hneg := (h.neg.comp ENNReal.measurable_ofReal).lintegral_eq
  simp only [Function.comp_def, Pi.neg_apply] at hpos hneg
  rw [extendedExpectation_def, extendedExpectation_def, hpos, hneg]

/-- Every real-valued function has a well-defined extended expectation under a Dirac measure. -/
@[simp]
theorem hasDefinedExtendedExpectation_dirac {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω) (W : Ω → ℝ) :
    HasDefinedExtendedExpectation (Measure.dirac a) W := by
  rw [hasDefinedExtendedExpectation_def]
  refine Or.inl ?_
  have hle : ∫⁻ ω, ENNReal.ofReal (W ω) ∂Measure.dirac a ≤ ENNReal.ofReal (W a) := by
    rw [← iSup_lintegral_measurable_le_eq_lintegral]
    refine iSup₂_le fun g hg ↦ iSup_le fun hgle ↦ ?_
    rw [lintegral_dirac' a hg]
    exact hgle a
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Evaluation of `extendedExpectation` under a Dirac measure when singletons are measurable. -/
@[simp]
theorem extendedExpectation_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (a : Ω) (W : Ω → ℝ) :
    extendedExpectation (Measure.dirac a) W = (W a : EReal) := by
  rw [extendedExpectation_def, lintegral_dirac, lintegral_dirac, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal]
  rcases le_total 0 (W a) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), EReal.coe_zero, sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), EReal.coe_zero, zero_sub,
      ← EReal.coe_neg, neg_neg]

/-- Evaluation of `extendedExpectation` under a Dirac measure for a measurable function without
assuming `MeasurableSingletonClass`. -/
theorem extendedExpectation_dirac_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω) {W : Ω → ℝ} (hW : Measurable W) :
    extendedExpectation (Measure.dirac a) W = (W a : EReal) := by
  rw [extendedExpectation_def, lintegral_dirac' a hW.ennreal_ofReal,
    lintegral_dirac' a (by simpa [Pi.neg_def] using hW.neg.ennreal_ofReal),
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
  rcases le_total 0 (W a) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), EReal.coe_zero, sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), EReal.coe_zero, zero_sub,
      ← EReal.coe_neg, neg_neg]

/-- Any almost-everywhere nonnegative function has a well-defined extended expectation. -/
theorem hasDefinedExtendedExpectation_of_nonneg_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : 0 ≤ᵐ[P] W) :
    HasDefinedExtendedExpectation P W := by
  rw [hasDefinedExtendedExpectation_def]
  refine Or.inr ?_
  have hneg : (fun ω ↦ ENNReal.ofReal (-W ω)) =ᵐ[P] 0 :=
    hW.mono fun ω hω ↦ by simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hω)]
  simp [lintegral_congr_ae hneg]

/-- For an almost-everywhere nonnegative function `W`, `extendedExpectation P W` equals the
coercion of `∫⁻ ω, ENNReal.ofReal (W ω) ∂P` to `EReal`. -/
theorem extendedExpectation_eq_lintegral_of_nonneg_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : 0 ≤ᵐ[P] W) :
    extendedExpectation P W = (∫⁻ ω, ENNReal.ofReal (W ω) ∂P : EReal) := by
  have hneg : (fun ω ↦ ENNReal.ofReal (-W ω)) =ᵐ[P] fun _ ↦ 0 :=
    hW.mono fun ω hω ↦ ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hω)
  rw [extendedExpectation_def, lintegral_congr_ae hneg, lintegral_zero, EReal.coe_ennreal_zero,
    sub_zero]

/-- An almost-everywhere nonnegative function has nonnegative extended expectation. -/
theorem extendedExpectation_nonneg_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : 0 ≤ᵐ[P] W) :
    0 ≤ extendedExpectation P W := by
  rw [extendedExpectation_eq_lintegral_of_nonneg_ae hW]
  exact EReal.coe_ennreal_nonneg _

/-- Monotonicity of `extendedExpectation` under almost-everywhere inequalities. -/
theorem extendedExpectation_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (h : W₁ ≤ᵐ[P] W₂) :
    extendedExpectation P W₁ ≤ extendedExpectation P W₂ := by
  have hpos : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (W₂ ω) ∂P :=
    lintegral_mono_ae (h.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
  have hneg : ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (-W₁ ω) ∂P :=
    lintegral_mono_ae (h.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hω))
  rw [extendedExpectation_def, extendedExpectation_def]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

/-- Finiteness of the positive-part Lebesgue integral from integrability of `max (W ω) 0`. -/
theorem lintegral_ofReal_lt_top_of_integrable_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (h : Integrable (fun ω ↦ max (W ω) 0) P) :
    ∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤ := by
  rw [show (fun ω ↦ ENNReal.ofReal (W ω)) = fun ω ↦ ENNReal.ofReal (max (W ω) 0) from
    funext fun ω ↦ (ofReal_max_zero _).symm]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
    h.hasFiniteIntegral

/-- Finiteness of the negative-part Lebesgue integral from integrability of `max (-W ω) 0`. -/
theorem lintegral_ofReal_neg_lt_top_of_integrable_negPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (h : Integrable (fun ω ↦ max (-W ω) 0) P) :
    ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤ :=
  lintegral_ofReal_lt_top_of_integrable_posPart (W := -W) h

private lemma enorm_eq_ofReal_add_ofReal_neg (y : ℝ) :
    ‖y‖ₑ = ENNReal.ofReal y + ENNReal.ofReal (-y) := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy), add_zero]
  · rw [abs_of_nonpos hy, ENNReal.ofReal_of_nonpos hy, zero_add]

/-- For `AEMeasurable W P`, the sum of positive- and negative-part Lebesgue integrals equals
`∫⁻ ω, ‖W ω‖ₑ ∂P`. -/
theorem lintegral_ofReal_add_neg_eq_lintegral_eNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P) :
    ∫⁻ ω, ENNReal.ofReal (W ω) ∂P + ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P =
      ∫⁻ ω, ‖W ω‖ₑ ∂P := by
  rw [← lintegral_add_left' hW.ennreal_ofReal]
  exact lintegral_congr fun ω ↦ (enorm_eq_ofReal_add_ofReal_neg (W ω)).symm

/-- Characterization of Bochner integrability via finiteness of both positive- and negative-part
Lebesgue integrals. -/
theorem integrable_iff_lintegral_ofReal_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P) :
    Integrable W P ↔
      (∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤) ∧ (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤) :=
  ⟨fun h ↦ ⟨(lintegral_ofReal_le_lintegral_eNorm W).trans_lt h.hasFiniteIntegral,
      (lintegral_ofReal_le_lintegral_eNorm (-W)).trans_lt h.neg.hasFiniteIntegral⟩,
    fun ⟨hp, hn⟩ ↦ ⟨hW.aestronglyMeasurable, by
      rw [HasFiniteIntegral, ← lintegral_ofReal_add_neg_eq_lintegral_eNorm hW]
      exact ENNReal.add_lt_top.mpr ⟨hp, hn⟩⟩⟩

/-- Bochner integrability from `AEMeasurable`, integrable positive part, and finite negative-part
Lebesgue integral. -/
theorem integrable_of_aemeasurable_posPart_and_lintegral_negPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hpos : Integrable (fun ω ↦ max (W ω) 0) P)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P ≠ ⊤) :
    Integrable W P :=
  (integrable_iff_lintegral_ofReal_lt_top hW).mpr
    ⟨lintegral_ofReal_lt_top_of_integrable_posPart hpos, hneg.lt_top⟩

private lemma extendedExpectation_eq_coe_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ}
    (hp : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≠ ⊤)
    (hn : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P ≠ ⊤) :
    extendedExpectation P W =
      (((∫⁻ ω, ENNReal.ofReal (W ω) ∂P).toReal -
        (∫⁻ ω, ENNReal.ofReal (-W ω) ∂P).toReal : ℝ) : EReal) := by
  rw [extendedExpectation_def, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, EReal.coe_sub]

/-- When the positive-part integral is `⊤` and the negative-part integral is finite,
`extendedExpectation P W = ⊤`. -/
theorem extendedExpectation_eq_top_of_pos_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ}
    (hpos : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P = ⊤)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤) :
    extendedExpectation P W = ⊤ := by
  rw [extendedExpectation_def, hpos, EReal.coe_ennreal_top]
  exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg.ne)

/-- When the positive-part integral is finite and the negative-part integral is `⊤`,
`extendedExpectation P W = ⊥`. -/
theorem extendedExpectation_eq_bot_of_neg_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ}
    (hpos : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P = ⊤) :
    extendedExpectation P W = ⊥ := by
  rw [extendedExpectation_def, hneg, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hpos.ne]
  exact EReal.sub_top _

/-- When the negative-part integral is finite, `extendedExpectation P W ≠ ⊥`. -/
theorem extendedExpectation_ne_bot_of_negPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤) :
    extendedExpectation P W ≠ ⊥ := by
  rcases eq_or_ne (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) ⊤ with hpos | hpos
  · rw [extendedExpectation_eq_top_of_pos_eq_top hpos hneg]; exact top_ne_bot
  · rw [extendedExpectation_eq_coe_sub hpos hneg.ne]; exact EReal.coe_ne_bot _

/-- When the positive-part integral is finite, `extendedExpectation P W ≠ ⊤`. -/
theorem extendedExpectation_ne_top_of_posPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hpos : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤) :
    extendedExpectation P W ≠ ⊤ := by
  have hdef : HasDefinedExtendedExpectation P W := by
    rw [hasDefinedExtendedExpectation_def]; exact Or.inl hpos.ne
  intro htop
  have hneg := extendedExpectation_ne_bot_of_negPart_lt_top (W := -W)
    (by simpa only [Pi.neg_apply, neg_neg] using hpos)
  rw [extendedExpectation_neg hdef, htop, EReal.neg_top] at hneg
  exact hneg rfl

/-- When the negative-part integral is finite, `extendedExpectation P W < ⊤` if and only if
the positive-part integral is finite. -/
theorem extendedExpectation_lt_top_iff_posPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤) :
    extendedExpectation P W < ⊤ ↔ ∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤ := by
  rcases eq_or_ne (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) ⊤ with hpos | hpos
  · simp [extendedExpectation_eq_top_of_pos_eq_top hpos hneg, hpos]
  · rw [extendedExpectation_eq_coe_sub hpos hneg.ne]
    exact ⟨fun _ ↦ hpos.lt_top, fun _ ↦ EReal.coe_lt_top _⟩

/-- Under `AEMeasurable W P` and finite negative-part integral,
`extendedExpectation P W < ⊤ ↔ Integrable W P`. -/
theorem extendedExpectation_lt_top_iff_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P < ⊤) :
    extendedExpectation P W < ⊤ ↔ Integrable W P := by
  rw [extendedExpectation_lt_top_iff_posPart_lt_top hneg, integrable_iff_lintegral_ofReal_lt_top hW]
  exact ⟨(⟨·, hneg⟩), (·.1)⟩

/-- Under `AEMeasurable W P` and finite positive-part integral,
`⊥ < extendedExpectation P W ↔ Integrable W P`. -/
theorem bot_lt_extendedExpectation_iff_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P < ⊤) :
    ⊥ < extendedExpectation P W ↔ Integrable W P := by
  have hdef : HasDefinedExtendedExpectation P W := by
    rw [hasDefinedExtendedExpectation_def]; exact Or.inl hpos.ne
  have h := extendedExpectation_lt_top_iff_integrable hW.neg
    (by simpa only [Pi.neg_apply, neg_neg] using hpos)
  rw [extendedExpectation_neg hdef, ← EReal.neg_bot, EReal.neg_lt_neg_iff, integrable_neg_iff] at h
  exact h

/-- Finiteness of the negative-part integral of `W₁ + W₂` when `W₁` is `AEMeasurable` and both
summands have finite negative-part integrals. -/
theorem lintegral_ofReal_neg_add_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P)
    (hneg₁ : ∫⁻ ω, ENNReal.ofReal (-W₁ ω) ∂P < ⊤)
    (hneg₂ : ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (-(W₁ + W₂) ω) ∂P < ⊤ :=
  ((lintegral_mono fun ω ↦ by
    rw [show -(W₁ + W₂) ω = -W₁ ω + -W₂ ω by simp only [Pi.add_apply]; ring]
    exact ENNReal.ofReal_add_le).trans_eq (lintegral_add_left' hW₁.neg.ennreal_ofReal _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hneg₁, hneg₂⟩)

/-- Finiteness of the positive-part integral of `W₁ + W₂` when `W₁` is `AEMeasurable` and both
summands have finite positive-part integrals. -/
theorem lintegral_ofReal_add_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P)
    (hpos₁ : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P < ⊤)
    (hpos₂ : ∫⁻ ω, ENNReal.ofReal (W₂ ω) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal ((W₁ + W₂) ω) ∂P < ⊤ := by
  have h := lintegral_ofReal_neg_add_lt_top hW₁.neg (W₂ := -W₂)
    (by simpa only [Pi.neg_apply, neg_neg] using hpos₁)
    (by simpa only [Pi.neg_apply, neg_neg] using hpos₂)
  simpa only [show (-W₁) + (-W₂) = -(W₁ + W₂) by ext ω; simp [add_comm], Pi.neg_apply,
    neg_neg] using h

private lemma lintegral_ofReal_add_eq_top_of_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (hW₂ : AEMeasurable W₂ P)
    (hpos₁ : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P = ⊤)
    (hneg₂ : ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal ((W₁ + W₂) ω) ∂P = ⊤ := by
  have hle : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((W₁ + W₂) ω) ∂P + ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P :=
    (lintegral_mono fun ω ↦ by
      rw [show W₁ ω = (W₁ + W₂) ω + (-W₂ ω) by simp [Pi.add_apply]]
      exact ENNReal.ofReal_add_le).trans_eq (lintegral_add_right' _ hW₂.neg.ennreal_ofReal)
  by_contra h_ne
  rw [hpos₁, top_le_iff] at hle
  exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h_ne, hneg₂⟩).ne hle

private lemma ereal_neg_add_of_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    -(a + b) = -a + -b := by
  induction a with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot]
    exact (EReal.top_add_of_ne_bot fun h ↦ hb (EReal.neg_eq_bot_iff.mp h)).symm
  | coe r =>
    induction b with
    | bot =>
      rw [EReal.add_bot, EReal.neg_bot, ← EReal.coe_neg]
      exact (EReal.add_top_of_ne_bot (EReal.coe_ne_bot (-r))).symm
    | coe s => simp [← EReal.coe_add, ← EReal.coe_neg, neg_add_rev, add_comm]
    | top => exact (hb rfl).elim
  | top => exact (ha rfl).elim

/-- Additivity of `extendedExpectation` for `AEMeasurable` summands with finite negative-part
integrals. -/
theorem extendedExpectation_add_of_negPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P) (hW₂ : AEMeasurable W₂ P)
    (hneg₁ : ∫⁻ ω, ENNReal.ofReal (-W₁ ω) ∂P < ⊤)
    (hneg₂ : ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P < ⊤) :
    extendedExpectation P (W₁ + W₂) = extendedExpectation P W₁ + extendedExpectation P W₂ := by
  have hneg_add := lintegral_ofReal_neg_add_lt_top hW₁ hneg₁ hneg₂
  rcases eq_or_ne (∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P) ⊤ with hpos₁ | hpos₁
  · rw [extendedExpectation_eq_top_of_pos_eq_top
        (lintegral_ofReal_add_eq_top_of_left hW₂ hpos₁ hneg₂) hneg_add,
      extendedExpectation_eq_top_of_pos_eq_top hpos₁ hneg₁,
      EReal.top_add_of_ne_bot (extendedExpectation_ne_bot_of_negPart_lt_top hneg₂)]
  · rcases eq_or_ne (∫⁻ ω, ENNReal.ofReal (W₂ ω) ∂P) ⊤ with hpos₂ | hpos₂
    · have hc : W₁ + W₂ = W₂ + W₁ := add_comm W₁ W₂
      rw [hc, extendedExpectation_eq_top_of_pos_eq_top
          (lintegral_ofReal_add_eq_top_of_left hW₁ hpos₂ hneg₁) (hc ▸ hneg_add),
        extendedExpectation_eq_top_of_pos_eq_top hpos₂ hneg₂,
        EReal.add_top_of_ne_bot (extendedExpectation_ne_bot_of_negPart_lt_top hneg₁)]
    · have hi₁ := (integrable_iff_lintegral_ofReal_lt_top hW₁).mpr ⟨hpos₁.lt_top, hneg₁⟩
      have hi₂ := (integrable_iff_lintegral_ofReal_lt_top hW₂).mpr ⟨hpos₂.lt_top, hneg₂⟩
      rw [extendedExpectation_of_integrable (hi₁.add hi₂),
        extendedExpectation_of_integrable hi₁, extendedExpectation_of_integrable hi₂,
        ← EReal.coe_add, Pi.add_def, integral_add hi₁ hi₂]

/-- Additivity of `extendedExpectation` for `AEMeasurable` summands with finite positive-part
integrals. -/
theorem extendedExpectation_add_of_posPart_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P) (hW₂ : AEMeasurable W₂ P)
    (hpos₁ : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P < ⊤)
    (hpos₂ : ∫⁻ ω, ENNReal.ofReal (W₂ ω) ∂P < ⊤) :
    extendedExpectation P (W₁ + W₂) = extendedExpectation P W₁ + extendedExpectation P W₂ := by
  have hpos_add := lintegral_ofReal_add_lt_top hW₁ hpos₁ hpos₂
  have h := extendedExpectation_add_of_negPart_lt_top hW₁.neg hW₂.neg
    (by simpa only [Pi.neg_apply, neg_neg] using hpos₁)
    (by simpa only [Pi.neg_apply, neg_neg] using hpos₂)
  have hdef_add : HasDefinedExtendedExpectation P (W₁ + W₂) := by
    rw [hasDefinedExtendedExpectation_def]; exact Or.inl hpos_add.ne
  have hdef₁ : HasDefinedExtendedExpectation P W₁ := by
    rw [hasDefinedExtendedExpectation_def]; exact Or.inl hpos₁.ne
  have hdef₂ : HasDefinedExtendedExpectation P W₂ := by
    rw [hasDefinedExtendedExpectation_def]; exact Or.inl hpos₂.ne
  rw [show (-W₁) + (-W₂) = -(W₁ + W₂) by ext ω; simp [add_comm],
    extendedExpectation_neg hdef_add, extendedExpectation_neg hdef₁,
    extendedExpectation_neg hdef₂,
    ← ereal_neg_add_of_ne_top (extendedExpectation_ne_top_of_posPart_lt_top hpos₁)
      (extendedExpectation_ne_top_of_posPart_lt_top hpos₂),
    neg_inj] at h
  exact h

/-- Superadditivity of `extendedExpectation` under `W₁ + W₂ ≤ᵐ[P] W₃` when `W₁` and `W₂` are
`AEMeasurable` with finite negative-part integrals. -/
theorem extendedExpectation_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ W₃ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P) (hW₂ : AEMeasurable W₂ P)
    (hneg₁ : ∫⁻ ω, ENNReal.ofReal (-W₁ ω) ∂P < ⊤)
    (hneg₂ : ∫⁻ ω, ENNReal.ofReal (-W₂ ω) ∂P < ⊤)
    (hle : W₁ + W₂ ≤ᵐ[P] W₃) :
    extendedExpectation P W₁ + extendedExpectation P W₂ ≤ extendedExpectation P W₃ :=
  (extendedExpectation_add_of_negPart_lt_top hW₁ hW₂ hneg₁ hneg₂) ▸
    extendedExpectation_mono_ae hle

/-- Subadditivity of `extendedExpectation` under `W₃ ≤ᵐ[P] W₁ + W₂` when `W₁` and `W₂` are
`AEMeasurable` with finite positive-part integrals. -/
theorem extendedExpectation_le_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ W₃ : Ω → ℝ} (hW₁ : AEMeasurable W₁ P) (hW₂ : AEMeasurable W₂ P)
    (hpos₁ : ∫⁻ ω, ENNReal.ofReal (W₁ ω) ∂P < ⊤)
    (hpos₂ : ∫⁻ ω, ENNReal.ofReal (W₂ ω) ∂P < ⊤)
    (hle : W₃ ≤ᵐ[P] W₁ + W₂) :
    extendedExpectation P W₃ ≤ extendedExpectation P W₁ + extendedExpectation P W₂ :=
  (extendedExpectation_add_of_posPart_lt_top hW₁ hW₂ hpos₁ hpos₂) ▸
    extendedExpectation_mono_ae hle

/-! ### Symmetrized truncation and Simons's monotonicity lemmas -/

/-- Symmetrized two-sided truncation of a real number `w` at level `c`, defined as
`max (-c) (min w c)`. When `0 ≤ c`, this clamps `w` to the interval `[-c, c]`. -/
noncomputable def symmetrizedTrunc (c w : ℝ) : ℝ := max (-c) (min w c)

/-- Definitional formula for `symmetrizedTrunc`. -/
theorem symmetrizedTrunc_def (c w : ℝ) : symmetrizedTrunc c w = max (-c) (min w c) :=
  symmetrizedTrunc.eq_def c w

/-- Truncating any real number at level `0` yields `0`. -/
@[simp, grind =]
theorem symmetrizedTrunc_zero (w : ℝ) : symmetrizedTrunc 0 w = 0 := by
  rw [symmetrizedTrunc_def, neg_zero, max_eq_left (min_le_right w 0)]

/-- Oddness of symmetrized truncation at nonnegative levels `c ≥ 0`. -/
theorem symmetrizedTrunc_neg_of_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℝ) :
    symmetrizedTrunc c (-w) = -symmetrizedTrunc c w := by
  rw [symmetrizedTrunc_def, symmetrizedTrunc_def]
  rcases le_total w (-c) with h1 | h1
  · have h2 : c ≤ -w := by linarith
    have h3 : w ≤ c := by linarith
    rw [min_eq_left h3, max_eq_left h1, min_eq_right h2, max_eq_right (by linarith), neg_neg]
  · rcases le_total w c with h2 | h2
    · have h3 : -c ≤ -w := by linarith
      have h4 : -w ≤ c := by linarith
      rw [min_eq_left h2, max_eq_right h1, min_eq_left h4, max_eq_right h3]
    · have h3 : -w ≤ -c := by linarith
      have h4 : -c ≤ c := by linarith
      rw [min_eq_right h2, max_eq_right h4, min_eq_left (by linarith), max_eq_left h3]

/-- Continuity of `symmetrizedTrunc c` on `ℝ`. -/
@[fun_prop]
theorem continuous_symmetrizedTrunc (c : ℝ) : Continuous (symmetrizedTrunc c) := by
  rw [show symmetrizedTrunc c = fun w ↦ max (-c) (min w c) from funext (symmetrizedTrunc_def c)]
  fun_prop

/-- Measurability of `symmetrizedTrunc c` on `ℝ`. -/
@[fun_prop]
theorem measurable_symmetrizedTrunc (c : ℝ) : Measurable (symmetrizedTrunc c) :=
  (continuous_symmetrizedTrunc c).measurable

/-- At a nonnegative truncation level `0 ≤ c`, `|symmetrizedTrunc c w| ≤ c` for every `w : ℝ`. -/
theorem abs_symmetrizedTrunc_le {c : ℝ} (hc : 0 ≤ c) (w : ℝ) : |symmetrizedTrunc c w| ≤ c := by
  rw [symmetrizedTrunc_def]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_right _ _)⟩

/-- Inside the interval `[-c, c]` (i.e., `|w| ≤ c`), truncation fixes `w`. -/
theorem symmetrizedTrunc_eq_self {c w : ℝ} (hw : |w| ≤ c) : symmetrizedTrunc c w = w := by
  rw [symmetrizedTrunc_def]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hw
  rw [min_eq_left hhi, max_eq_right hlo]

/-- On a finite measure space, `symmetrizedTrunc c ∘ X` is Bochner integrable for every
a.e. measurable `X : Ω → ℝ` and every truncation level `c : ℝ`. -/
theorem integrable_symmetrizedTrunc_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    Integrable (fun ω ↦ symmetrizedTrunc c (X ω)) P := by
  refine Integrable.of_bound
    ((measurable_symmetrizedTrunc c).comp_aemeasurable hX).aestronglyMeasurable |c|
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_total 0 c with hc | hc
  · exact (abs_symmetrizedTrunc_le hc (X ω)).trans (le_abs_self c)
  · have hval : symmetrizedTrunc c (X ω) = -c := by
      rw [symmetrizedTrunc_def, max_eq_left ((min_le_right _ _).trans (by linarith))]
    rw [hval, abs_neg]

/-- Identically distributed real random variables have equal truncated Bochner integrals at every
truncation level `c : ℝ`. -/
theorem IdentDistrib.integral_symmetrizedTrunc_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → ℝ} {X' : Ω₂ → ℝ} (hX : IdentDistrib X X' P₁ P₂) (c : ℝ) :
    ∫ ω, symmetrizedTrunc c (X ω) ∂P₁ = ∫ ω, symmetrizedTrunc c (X' ω) ∂P₂ :=
  (hX.comp (measurable_symmetrizedTrunc c)).integral_eq

private lemma posPart_symmetrizedTrunc_add_mono_of_nonneg_nonpos {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    max (symmetrizedTrunc c₁ x + symmetrizedTrunc c₁ y) 0 ≤
      max (symmetrizedTrunc c₂ x + symmetrizedTrunc c₂ y) 0 := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  have htx₁ : symmetrizedTrunc c₁ x = min x c₁ := by
    rw [symmetrizedTrunc_def, max_eq_right ((neg_nonpos.mpr hc₁).trans (le_min hx hc₁))]
  have htx₂ : symmetrizedTrunc c₂ x = min x c₂ := by
    rw [symmetrizedTrunc_def, max_eq_right ((neg_nonpos.mpr hc₂).trans (le_min hx hc₂))]
  have hty₁ : symmetrizedTrunc c₁ y = -min (-y) c₁ := by
    rw [← neg_neg y, symmetrizedTrunc_neg_of_nonneg hc₁, neg_neg, symmetrizedTrunc_def,
      max_eq_right ((neg_nonpos.mpr hc₁).trans (le_min (neg_nonneg.mpr hy) hc₁))]
  have hty₂ : symmetrizedTrunc c₂ y = -min (-y) c₂ := by
    rw [← neg_neg y, symmetrizedTrunc_neg_of_nonneg hc₂, neg_neg, symmetrizedTrunc_def,
      max_eq_right ((neg_nonpos.mpr hc₂).trans (le_min (neg_nonneg.mpr hy) hc₂))]
  rw [htx₁, htx₂, hty₁, hty₂]
  rcases le_total x (-y) with hxy | hxy
  · have hle : min x c₁ + -min (-y) c₁ ≤ 0 := by
      linarith [min_le_min_right c₁ hxy]
    rw [max_eq_right hle]
    exact le_max_right _ _
  · rcases le_total c₁ (-y) with hc1y | hc1y
    · have h1 : min x c₁ = c₁ := min_eq_right (hc1y.trans hxy)
      have h2 : min (-y) c₁ = c₁ := min_eq_right hc1y
      rw [h1, h2, add_neg_cancel, max_self]
      exact le_max_right _ _
    · have hc2y : -y ≤ c₂ := hc1y.trans hc
      rw [min_eq_left hc1y, min_eq_left hc2y]
      gcongr

/-- **Simons's positive-part truncation monotonicity.** For all `x, y : ℝ`, the map
`c ↦ max (symmetrizedTrunc c x + symmetrizedTrunc c y) 0` is nondecreasing on `[0, ∞)`. -/
theorem posPart_symmetrizedTrunc_add_mono {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (x y : ℝ) :
    max (symmetrizedTrunc c₁ x + symmetrizedTrunc c₁ y) 0 ≤
      max (symmetrizedTrunc c₂ x + symmetrizedTrunc c₂ y) 0 := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have htx : symmetrizedTrunc c₁ x ≤ symmetrizedTrunc c₂ x := by
      rw [symmetrizedTrunc_def, symmetrizedTrunc_def,
        max_eq_right ((neg_nonpos.mpr hc₁).trans (le_min hx hc₁)),
        max_eq_right ((neg_nonpos.mpr hc₂).trans (le_min hx hc₂))]
      exact min_le_min_left x hc
    have hty : symmetrizedTrunc c₁ y ≤ symmetrizedTrunc c₂ y := by
      rw [symmetrizedTrunc_def, symmetrizedTrunc_def,
        max_eq_right ((neg_nonpos.mpr hc₁).trans (le_min hy hc₁)),
        max_eq_right ((neg_nonpos.mpr hc₂).trans (le_min hy hc₂))]
      exact min_le_min_left y hc
    exact max_le_max_right 0 (add_le_add htx hty)
  · exact posPart_symmetrizedTrunc_add_mono_of_nonneg_nonpos hc₁ hc hx hy
  · simpa only [add_comm] using posPart_symmetrizedTrunc_add_mono_of_nonneg_nonpos hc₁ hc hy hx
  · have h1 : symmetrizedTrunc c₁ x ≤ 0 := by
      rw [symmetrizedTrunc_def, min_eq_left (hx.trans hc₁)]
      exact max_le (neg_nonpos.mpr hc₁) hx
    have h2 : symmetrizedTrunc c₁ y ≤ 0 := by
      rw [symmetrizedTrunc_def, min_eq_left (hy.trans hc₁)]
      exact max_le (neg_nonpos.mpr hc₁) hy
    rw [max_eq_right (add_nonpos h1 h2)]
    exact le_max_right _ _

/-- **Simons's negative-part truncation monotonicity.** For all `x, y : ℝ`, the map
`c ↦ max (-(symmetrizedTrunc c x + symmetrizedTrunc c y)) 0` is nondecreasing on `[0, ∞)`. -/
theorem negPart_symmetrizedTrunc_add_mono {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (x y : ℝ) :
    max (-(symmetrizedTrunc c₁ x + symmetrizedTrunc c₁ y)) 0 ≤
      max (-(symmetrizedTrunc c₂ x + symmetrizedTrunc c₂ y)) 0 := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  have h1 : -(symmetrizedTrunc c₁ x + symmetrizedTrunc c₁ y) =
      symmetrizedTrunc c₁ (-x) + symmetrizedTrunc c₁ (-y) := by
    rw [symmetrizedTrunc_neg_of_nonneg hc₁, symmetrizedTrunc_neg_of_nonneg hc₁]
    ring
  have h2 : -(symmetrizedTrunc c₂ x + symmetrizedTrunc c₂ y) =
      symmetrizedTrunc c₂ (-x) + symmetrizedTrunc c₂ (-y) := by
    rw [symmetrizedTrunc_neg_of_nonneg hc₂, symmetrizedTrunc_neg_of_nonneg hc₂]
    ring
  rw [h1, h2]
  exact posPart_symmetrizedTrunc_add_mono hc₁ hc (-x) (-y)

/-- For `max |x| |y| ≤ c`, the positive part of `symmetrizedTrunc c x + symmetrizedTrunc c y` equals
`max (x + y) 0`. -/
theorem posPart_symmetrizedTrunc_add_eq_of_max_abs_le {c x y : ℝ} (hc : max |x| |y| ≤ c) :
    max (symmetrizedTrunc c x + symmetrizedTrunc c y) 0 = max (x + y) 0 := by
  rw [symmetrizedTrunc_eq_self (le_trans (le_max_left _ _) hc),
    symmetrizedTrunc_eq_self (le_trans (le_max_right _ _) hc)]

/-- For `max |x| |y| ≤ c`, the negative part of `symmetrizedTrunc c x + symmetrizedTrunc c y` equals
`max (-(x + y)) 0`. -/
theorem negPart_symmetrizedTrunc_add_eq_of_max_abs_le {c x y : ℝ} (hc : max |x| |y| ≤ c) :
    max (-(symmetrizedTrunc c x + symmetrizedTrunc c y)) 0 = max (-(x + y)) 0 := by
  rw [symmetrizedTrunc_eq_self (le_trans (le_max_left _ _) hc),
    symmetrizedTrunc_eq_self (le_trans (le_max_right _ _) hc)]

/-- Pointwise convergence of the positive part of the truncated sum as `c → ∞`. -/
theorem tendsto_posPart_symmetrizedTrunc_add (x y : ℝ) :
    Tendsto (fun c : ℝ ↦ max (symmetrizedTrunc c x + symmetrizedTrunc c y) 0) atTop
      (𝓝 (max (x + y) 0)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max |x| |y|,
    fun _ hc ↦ (posPart_symmetrizedTrunc_add_eq_of_max_abs_le hc).symm⟩)

/-- Pointwise convergence of the negative part of the truncated sum as `c → ∞`. -/
theorem tendsto_negPart_symmetrizedTrunc_add (x y : ℝ) :
    Tendsto (fun c : ℝ ↦ max (-(symmetrizedTrunc c x + symmetrizedTrunc c y)) 0) atTop
      (𝓝 (max (-(x + y)) 0)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max |x| |y|,
    fun _ hc ↦ (negPart_symmetrizedTrunc_add_eq_of_max_abs_le hc).symm⟩)

/-! ### Simons's marginal expectation theorem and Cauchy sharpness witness -/

private lemma lintegral_posPart_add_eq_of_integral_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf : Integrable f P₁) (hg : Integrable g P₂)
    (heq : ∫ ω, f ω ∂P₁ = ∫ ω, g ω ∂P₂) :
    ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P₁ + ∫⁻ ω, ENNReal.ofReal (max (-g ω) 0) ∂P₂ =
      ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P₂ + ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P₁ := by
  have hf_pos : Integrable (fun ω ↦ max (f ω) 0) P₁ := hf.pos_part
  have hf_neg : Integrable (fun ω ↦ max (-f ω) 0) P₁ := hf.neg_part
  have hg_pos : Integrable (fun ω ↦ max (g ω) 0) P₂ := hg.pos_part
  have hg_neg : Integrable (fun ω ↦ max (-g ω) 0) P₂ := hg.neg_part
  have hf_split : (fun ω ↦ max (f ω) 0 - max (-f ω) 0) = f := by
    ext ω
    rcases le_total 0 (f ω) with hω | hω <;> simp [hω]
  have hg_split : (fun ω ↦ max (g ω) 0 - max (-g ω) 0) = g := by
    ext ω
    rcases le_total 0 (g ω) with hω | hω <;> simp [hω]
  have hreal :
      ∫ ω, max (f ω) 0 ∂P₁ + ∫ ω, max (-g ω) 0 ∂P₂ =
        ∫ ω, max (g ω) 0 ∂P₂ + ∫ ω, max (-f ω) 0 ∂P₁ := by
    have hf_eq : ∫ ω, f ω ∂P₁ = ∫ ω, max (f ω) 0 ∂P₁ - ∫ ω, max (-f ω) 0 ∂P₁ := by
      rw [← integral_sub hf_pos hf_neg, hf_split]
    have hg_eq : ∫ ω, g ω ∂P₂ = ∫ ω, max (g ω) 0 ∂P₂ - ∫ ω, max (-g ω) 0 ∂P₂ := by
      rw [← integral_sub hg_pos hg_neg, hg_split]
    linarith
  have h1 : ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P₁ = ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P₁) :=
    (ofReal_integral_eq_lintegral_ofReal hf_pos (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have h2 : ∫⁻ ω, ENNReal.ofReal (max (-g ω) 0) ∂P₂ = ENNReal.ofReal (∫ ω, max (-g ω) 0 ∂P₂) :=
    (ofReal_integral_eq_lintegral_ofReal hg_neg (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have h3 : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂P₂ = ENNReal.ofReal (∫ ω, max (g ω) 0 ∂P₂) :=
    (ofReal_integral_eq_lintegral_ofReal hg_pos (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have h4 : ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P₁ = ENNReal.ofReal (∫ ω, max (-f ω) 0 ∂P₁) :=
    (ofReal_integral_eq_lintegral_ofReal hf_neg (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
  have hL : ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P₁ + ∫ ω, max (-g ω) 0 ∂P₂) =
      ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P₁) + ENNReal.ofReal (∫ ω, max (-g ω) 0 ∂P₂) :=
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)
  have hR : ENNReal.ofReal (∫ ω, max (g ω) 0 ∂P₂ + ∫ ω, max (-f ω) 0 ∂P₁) =
      ENNReal.ofReal (∫ ω, max (g ω) 0 ∂P₂) + ENNReal.ofReal (∫ ω, max (-f ω) 0 ∂P₁) :=
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)
  rw [h1, h2, h3, h4, ← hL, ← hR, hreal]

private lemma tendsto_lintegral_ofReal_posPart_symmetrizedTrunc_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ} (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    Tendsto
      (fun n : ℕ ↦
        ∫⁻ ω, ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω)) 0) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal ((A + B) ω) ∂P)) := by
  have hmeas : ∀ n : ℕ,
      AEMeasurable
        (fun ω ↦ ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω)) 0)) P :=
    fun n ↦
      ((((measurable_symmetrizedTrunc (n : ℝ)).comp_aemeasurable hA).add
        ((measurable_symmetrizedTrunc (n : ℝ)).comp_aemeasurable hB)).max
        aemeasurable_const).ennreal_ofReal
  have hmono : ∀ᵐ ω ∂P,
      Monotone fun n : ℕ ↦
        ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω)) 0) :=
    ae_of_all _ fun ω m n hmn ↦
      ENNReal.ofReal_le_ofReal
        (posPart_symmetrizedTrunc_add_mono (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) (A ω) (B ω))
  have hlim : ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω)) 0))
        atTop (𝓝 (ENNReal.ofReal ((A + B) ω))) := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [← ofReal_max_zero ((A + B) ω)]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_posPart_symmetrizedTrunc_add (A ω) (B ω)).comp tendsto_natCast_atTop_atTop)
  exact lintegral_tendsto_of_tendsto_of_monotone hmeas hmono hlim

private lemma tendsto_lintegral_ofReal_negPart_symmetrizedTrunc_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ} (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    Tendsto
      (fun n : ℕ ↦
        ∫⁻ ω, ENNReal.ofReal
          (max (-(symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω))) 0) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (-(A + B) ω) ∂P)) := by
  have hfun1 :
      (fun n : ℕ ↦
        ∫⁻ ω, ENNReal.ofReal
          (max (-(symmetrizedTrunc (n : ℝ) (A ω) + symmetrizedTrunc (n : ℝ) (B ω))) 0) ∂P) =
      (fun n : ℕ ↦
        ∫⁻ ω, ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) ((-A) ω) + symmetrizedTrunc (n : ℝ) ((-B) ω)) 0)
          ∂P) := by
    funext n
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, symmetrizedTrunc_neg_of_nonneg (Nat.cast_nonneg n)]
    ring_nf
  have hfun2 :
      (fun ω ↦ ENNReal.ofReal (-(A + B) ω)) = (fun ω ↦ ENNReal.ofReal (((-A) + (-B)) ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.neg_apply]
    ring_nf
  rw [hfun1, hfun2]
  exact tendsto_lintegral_ofReal_posPart_symmetrizedTrunc_add hA.neg hB.neg

private lemma ereal_sub_eq_of_ennreal_add_eq {a₁ b₁ a₂ b₂ : ℝ≥0∞}
    (h_eq : a₁ + b₂ = a₂ + b₁) (h₁ : a₁ ≠ ⊤ ∨ b₁ ≠ ⊤) (h₂ : a₂ ≠ ⊤ ∨ b₂ ≠ ⊤) :
    (a₁ : EReal) - (b₁ : EReal) = (a₂ : EReal) - (b₂ : EReal) := by
  rcases eq_or_ne a₁ ⊤ with rfl | ha₁
  · have hb₁ : b₁ ≠ ⊤ := h₁.resolve_left (by simp)
    have hsum : a₂ + b₁ = ⊤ := by simpa using h_eq.symm
    have ha₂ : a₂ = ⊤ := (ENNReal.add_eq_top.mp hsum).resolve_right hb₁
    subst ha₂
    have hb₂ : b₂ ≠ ⊤ := h₂.resolve_left (by simp)
    rw [EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hb₁),
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hb₂)]
  · rcases eq_or_ne b₁ ⊤ with rfl | hb₁
    · have hsum : a₁ + b₂ = ⊤ := by simpa using h_eq
      have hb₂ : b₂ = ⊤ := (ENNReal.add_eq_top.mp hsum).resolve_left ha₁
      subst hb₂
      rw [EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
    · have ha₂ : a₂ ≠ ⊤ := by
        intro ha₂
        have hsum : a₁ + b₂ = ⊤ := by rw [h_eq, ha₂, top_add]
        have hb₂ : b₂ = ⊤ := (ENNReal.add_eq_top.mp hsum).resolve_left ha₁
        exact h₂.elim (fun h ↦ h ha₂) (fun h ↦ h hb₂)
      have hb₂ : b₂ ≠ ⊤ := by
        intro hb₂
        have hsum : a₂ + b₁ = ⊤ := by rw [← h_eq, hb₂, add_top]
        exact (ENNReal.add_eq_top.mp hsum).elim ha₂ hb₁
      rw [← EReal.coe_ennreal_toReal ha₁, ← EReal.coe_ennreal_toReal hb₁,
        ← EReal.coe_ennreal_toReal ha₂, ← EReal.coe_ennreal_toReal hb₂]
      have hnn : a₁.toReal + b₂.toReal = a₂.toReal + b₁.toReal := by
        rw [← ENNReal.toReal_add ha₁ hb₂, ← ENNReal.toReal_add ha₂ hb₁, h_eq]
      have hreal : a₁.toReal - b₁.toReal = a₂.toReal - b₂.toReal := by linarith
      exact_mod_cast hreal

universe u v

/-- **Simons's two-variable marginal expectation theorem (1977).** Suppose `(X, Y)` on a finite
measure space `(Ω₁, P₁)` and `(X', Y')` on `(Ω₂, P₂)` have matching marginal distributions
(`IdentDistrib X X' P₁ P₂` and `IdentDistrib Y Y' P₁ P₂`, with no joint-distribution or independence
assumptions). If both sums `X + Y` and `X' + Y'` have well-defined extended expectations, then
their extended expectations are equal. -/
theorem extendedExpectation_add_eq_of_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsFiniteMeasure P₁] {X Y : Ω₁ → ℝ} {X' Y' : Ω₂ → ℝ}
    (hX : IdentDistrib X X' P₁ P₂) (hY : IdentDistrib Y Y' P₁ P₂)
    (hdef₁ : HasDefinedExtendedExpectation P₁ (X + Y))
    (hdef₂ : HasDefinedExtendedExpectation P₂ (X' + Y')) :
    extendedExpectation P₁ (X + Y) = extendedExpectation P₂ (X' + Y') := by
  have hP₂_univ : P₂ Set.univ = P₁ Set.univ := by
    have h₁ : (Measure.map X P₁) Set.univ = P₁ Set.univ := by
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_fst MeasurableSet.univ,
        Set.preimage_univ]
    have h₂ : (Measure.map X' P₂) Set.univ = P₂ Set.univ := by
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_snd MeasurableSet.univ,
        Set.preimage_univ]
    rw [← h₂, ← hX.map_eq, h₁]
  have hP₂ : IsFiniteMeasure P₂ := ⟨by rw [hP₂_univ]; exact measure_lt_top P₁ Set.univ⟩
  have h_id_n : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (X ω) + symmetrizedTrunc (n : ℝ) (Y ω)) 0) ∂P₁ +
        ∫⁻ ω, ENNReal.ofReal
          (max (-(symmetrizedTrunc (n : ℝ) (X' ω) + symmetrizedTrunc (n : ℝ) (Y' ω))) 0) ∂P₂ =
      ∫⁻ ω, ENNReal.ofReal
          (max (symmetrizedTrunc (n : ℝ) (X' ω) + symmetrizedTrunc (n : ℝ) (Y' ω)) 0) ∂P₂ +
        ∫⁻ ω, ENNReal.ofReal
          (max (-(symmetrizedTrunc (n : ℝ) (X ω) + symmetrizedTrunc (n : ℝ) (Y ω))) 0) ∂P₁ := by
    intro n
    have hX₁ : Integrable (fun ω ↦ symmetrizedTrunc (n : ℝ) (X ω)) P₁ :=
      integrable_symmetrizedTrunc_comp (n : ℝ) hX.aemeasurable_fst
    have hY₁ : Integrable (fun ω ↦ symmetrizedTrunc (n : ℝ) (Y ω)) P₁ :=
      integrable_symmetrizedTrunc_comp (n : ℝ) hY.aemeasurable_fst
    have hX₂ : Integrable (fun ω ↦ symmetrizedTrunc (n : ℝ) (X' ω)) P₂ :=
      integrable_symmetrizedTrunc_comp (n : ℝ) hX.aemeasurable_snd
    have hY₂ : Integrable (fun ω ↦ symmetrizedTrunc (n : ℝ) (Y' ω)) P₂ :=
      integrable_symmetrizedTrunc_comp (n : ℝ) hY.aemeasurable_snd
    refine lintegral_posPart_add_eq_of_integral_eq (hX₁.add hY₁) (hX₂.add hY₂) ?_
    rw [integral_add hX₁ hY₁, integral_add hX₂ hY₂, hX.integral_symmetrizedTrunc_eq (n : ℝ),
      hY.integral_symmetrizedTrunc_eq (n : ℝ)]
  have hlhs_tendsto :
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω, ENNReal.ofReal
              (max (symmetrizedTrunc (n : ℝ) (X ω) + symmetrizedTrunc (n : ℝ) (Y ω)) 0) ∂P₁ +
            ∫⁻ ω, ENNReal.ofReal
              (max (-(symmetrizedTrunc (n : ℝ) (X' ω) + symmetrizedTrunc (n : ℝ) (Y' ω))) 0)
              ∂P₂)
        atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((X + Y) ω) ∂P₁ + ∫⁻ ω, ENNReal.ofReal (-(X' + Y') ω) ∂P₂)) :=
    (tendsto_lintegral_ofReal_posPart_symmetrizedTrunc_add
      hX.aemeasurable_fst hY.aemeasurable_fst).add
      (tendsto_lintegral_ofReal_negPart_symmetrizedTrunc_add
        hX.aemeasurable_snd hY.aemeasurable_snd)
  have hrhs_tendsto :
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω, ENNReal.ofReal
              (max (symmetrizedTrunc (n : ℝ) (X' ω) + symmetrizedTrunc (n : ℝ) (Y' ω)) 0) ∂P₂ +
            ∫⁻ ω, ENNReal.ofReal
              (max (-(symmetrizedTrunc (n : ℝ) (X ω) + symmetrizedTrunc (n : ℝ) (Y ω))) 0)
              ∂P₁)
        atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((X' + Y') ω) ∂P₂ + ∫⁻ ω, ENNReal.ofReal (-(X + Y) ω) ∂P₁)) :=
    (tendsto_lintegral_ofReal_posPart_symmetrizedTrunc_add
      hX.aemeasurable_snd hY.aemeasurable_snd).add
      (tendsto_lintegral_ofReal_negPart_symmetrizedTrunc_add
        hX.aemeasurable_fst hY.aemeasurable_fst)
  have hlim_eq :
      ∫⁻ ω, ENNReal.ofReal ((X + Y) ω) ∂P₁ + ∫⁻ ω, ENNReal.ofReal (-(X' + Y') ω) ∂P₂ =
        ∫⁻ ω, ENNReal.ofReal ((X' + Y') ω) ∂P₂ + ∫⁻ ω, ENNReal.ofReal (-(X + Y) ω) ∂P₁ :=
    tendsto_nhds_unique (hlhs_tendsto.congr h_id_n) hrhs_tendsto
  rw [extendedExpectation_def, extendedExpectation_def]
  rw [hasDefinedExtendedExpectation_def] at hdef₁ hdef₂
  exact ereal_sub_eq_of_ennreal_add_eq hlim_eq hdef₁ hdef₂

/-- **Sharpness of the definedness hypotheses in Simons's theorem.** On the standard Cauchy
probability space `(ℝ, cauchyMeasure 0 1)`, there exist pairs `(X, Y)` and `(X', Y')` with
identically distributed marginals (`IdentDistrib X X' P P` and `IdentDistrib Y Y' P P`, in fact
`IdentDistrib X Y P P`) such that `X' + Y' = 0` has well-defined extended expectation `0` while
`X + Y = 2 • id` fails `HasDefinedExtendedExpectation` and yields distinct extended expectation. -/
theorem exists_identDistrib_extendedExpectation_add_defined_and_not_defined :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X Y X' Y' : ℝ → ℝ),
      IdentDistrib X X' P P ∧ IdentDistrib Y Y' P P ∧ IdentDistrib X Y P P ∧
      HasDefinedExtendedExpectation P (X' + Y') ∧
      ¬ HasDefinedExtendedExpectation P (X + Y) ∧
      extendedExpectation P (X + Y) ≠ extendedExpectation P (X' + Y') := by
  let P : Measure ℝ := cauchyMeasure 0 1
  have hP : IsProbabilityMeasure P := inferInstance
  let X : ℝ → ℝ := id
  let Y : ℝ → ℝ := id
  let X' : ℝ → ℝ := id
  let Y' : ℝ → ℝ := fun x ↦ -x
  have hneg_map : P.map Y' = P := by
    have h := TauCeti.Probability.cauchyMeasure_map_affine 0 1 0 (-1)
    simpa [P, Y'] using h
  have hY_ident : IdentDistrib Y Y' P P :=
    ⟨aemeasurable_id, measurable_neg.aemeasurable, by simp [Y, hneg_map]⟩
  have hpos_eq_neg :
      ∫⁻ x : ℝ, ENNReal.ofReal x ∂P = ∫⁻ x : ℝ, ENNReal.ofReal (-x) ∂P := by
    have hcomp := (hY_ident.comp ENNReal.measurable_ofReal).lintegral_eq
    simpa [Function.comp_def, Y, Y'] using hcomp
  have hpos_top : ∫⁻ x : ℝ, ENNReal.ofReal x ∂P = ⊤ := by
    by_contra hne
    have hsum_ne : ∫⁻ x : ℝ, (ENNReal.ofReal x + ENNReal.ofReal (-x)) ∂P ≠ ⊤ := by
      rw [lintegral_add_left ENNReal.measurable_ofReal, ← hpos_eq_neg]
      exact ENNReal.add_ne_top.mpr ⟨hne, hne⟩
    have henorm_eq : (fun x : ℝ ↦ ‖x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal x + ENNReal.ofReal (-x) := by
      ext x
      rcases le_total 0 x with hx | hx
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx,
          ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx), add_zero]
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos hx, ENNReal.ofReal_eq_zero.mpr hx, zero_add]
    have hint : Integrable id P :=
      ⟨aestronglyMeasurable_id,
        hasFiniteIntegral_iff_eNorm.mpr
          (by simp only [id_eq]; rw [henorm_eq]; exact hsum_ne.lt_top)⟩
    exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero hint
  have hneg_top : ∫⁻ x : ℝ, ENNReal.ofReal (-x) ∂P = ⊤ := by
    rw [← hpos_eq_neg, hpos_top]
  have hsum_pos_top : ∫⁻ x : ℝ, ENNReal.ofReal ((X + Y) x) ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hpos_top]
    refine lintegral_mono fun x ↦ ?_
    rcases le_total x 0 with hx | hx
    · rw [ENNReal.ofReal_eq_zero.mpr hx]
      exact zero_le
    · exact ENNReal.ofReal_le_ofReal (by dsimp [X, Y]; linarith)
  have hsum_neg_top : ∫⁻ x : ℝ, ENNReal.ofReal (-(X + Y) x) ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hneg_top]
    refine lintegral_mono fun x ↦ ?_
    rcases le_total 0 x with hx | hx
    · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
      exact zero_le
    · exact ENNReal.ofReal_le_ofReal (by dsimp [X, Y]; linarith)
  have hdef' : HasDefinedExtendedExpectation P (X' + Y') := by
    have hzero : X' + Y' = 0 := by ext x; simp [X', Y']
    rw [hzero]
    exact hasDefinedExtendedExpectation_zero P
  have hndef : ¬ HasDefinedExtendedExpectation P (X + Y) := by
    rw [hasDefinedExtendedExpectation_def, not_or, not_ne_iff, not_ne_iff]
    exact ⟨hsum_pos_top, hsum_neg_top⟩
  have hne : extendedExpectation P (X + Y) ≠ extendedExpectation P (X' + Y') := by
    have hzero : X' + Y' = 0 := by ext x; simp [X', Y']
    rw [hzero, extendedExpectation_zero, extendedExpectation_def, hsum_pos_top, hsum_neg_top,
      EReal.coe_ennreal_top, EReal.sub_top]
    simp
  exact ⟨P, hP, X, Y, X', Y', IdentDistrib.refl aemeasurable_id, hY_ident,
    IdentDistrib.refl aemeasurable_id, hdef', hndef, hne⟩

end ProbabilityTheory

module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Notation

import PaperLib.Probability.Copula.Measure

/-!
# Weighted Risk Capital Allocation and the Weighted Insurance Pricing Model

This module develops weighted risk capital allocation rules and the Furman–Zitikis Weighted
Insurance Pricing Model ($\mathrm{WIPM}$) identity under standard Lean axioms. Given a weight
function $w : \mathbb{R} \to \mathbb{R}$ and an aggregate portfolio risk $S$, the weighted
allocation of an individual risk $X$ is $\Pi_w(X, S) = \mathbb{E}[X w(S)] / \mathbb{E}[w(S)]$,
and the associated weighted aggregate risk measure is $\pi_w(S) = \Pi_w(S, S)$.

When $\mathbb{E}[X \mid S] = \alpha + \beta S$ almost surely, the pull-out property of
conditional expectation yields
$\Pi_w(X, S) = \mathbb{E}[X] + \beta \bigl(\pi_w(S) - \mathbb{E}[S]\bigr)$, specializing to
upper-tail indicators $w = \mathbf{1}_{(t, \infty)}$ for marginal expected shortfall without
separate product-integrability hypotheses.

## Main declarations

* `ProbabilityTheory.weightedAllocation`, `ProbabilityTheory.weightedAggregateRisk`: weighted risk
  capital allocation $\Pi_w(X, S)$ and weighted aggregate risk measure $\pi_w(S)$.
* `ProbabilityTheory.weightedAllocation_self`, `ProbabilityTheory.weightedAllocation_add`,
  `ProbabilityTheory.weightedAllocation_const_mul`, `ProbabilityTheory.weightedAllocation_smul`,
  `ProbabilityTheory.weightedAllocation_const`, `ProbabilityTheory.weightedAllocation_add_const`,
  `ProbabilityTheory.weightedAllocation_indicator_Ioi`: algebraic calculus and conditional
  tail-expectation reduction for upper-tail indicator weights.
* `ProbabilityTheory.integral_mul_comp_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.integral_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.weightedAllocation_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.weightedAllocation_eq_of_condExp_eq_affine_of_monotone`,
  `ProbabilityTheory.weightedAllocation_eq_of_condExp_eq_affine_of_bdd`,
  `ProbabilityTheory.integral_indicator_Ioi_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.setIntegral_Ioi_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.weightedAllocation_indicator_Ioi_eq_of_condExp_eq_affine`,
  `ProbabilityTheory.integral_cond_Ioi_eq_of_condExp_eq_affine`: Furman–Zitikis $\mathrm{WIPM}$
  identities for general, monotone, bounded, and upper-tail indicator weights.
* `ProbabilityTheory.exists_wipm_affine_witness`,
  `ProbabilityTheory.exists_not_condExp_eq_affine_and_wipm_ne`,
  `ProbabilityTheory.exists_wipm_ne_of_integral_weight_eq_zero`: positive non-vacuity and
  negative/sharpness witnesses on $(\mathbb{R}, \mathrm{Unif}(0, 1))$.

## References

* Jinghui Chen, Edward Furman, X. Sheldon Lin, *Static marginal expected shortfall: Systemic
  risk measurement under dependence uncertainty*, arXiv:2504.19953 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### Weighted risk capital allocation and algebraic properties -/

section WeightedAllocationDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Weighted risk capital allocation** `\Pi_w(X, S) = \mathbb{E}[X w(S)] / \mathbb{E}[w(S)]`
of an individual risk `X` with respect to an aggregate risk `S` and weight function `w`. -/
noncomputable def weightedAllocation (P : Measure Ω) (w : ℝ → ℝ) (X S : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * w (S ω) ∂P) / ∫ ω, w (S ω) ∂P

/-- Definitional equality for `ProbabilityTheory.weightedAllocation`. -/
lemma weightedAllocation_def (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → ℝ) :
    weightedAllocation P w X = fun S ↦ (∫ ω, X ω * w (S ω) ∂P) / ∫ ω, w (S ω) ∂P := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedAllocation`. -/
@[simp, grind =]
lemma weightedAllocation_apply (P : Measure Ω) (w : ℝ → ℝ) (X S : Ω → ℝ) :
    weightedAllocation P w X S = (∫ ω, X ω * w (S ω) ∂P) / ∫ ω, w (S ω) ∂P := by rfl

/-- **Weighted aggregate risk measure** `\pi_w(S) = \Pi_w(S, S)` associated with weight `w`. -/
noncomputable def weightedAggregateRisk (P : Measure Ω) (w : ℝ → ℝ) (S : Ω → ℝ) : ℝ :=
  weightedAllocation P w S S

/-- Definitional equality for `ProbabilityTheory.weightedAggregateRisk`. -/
lemma weightedAggregateRisk_def (P : Measure Ω) (w : ℝ → ℝ) :
    weightedAggregateRisk P w = fun S ↦ weightedAllocation P w S S := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedAggregateRisk`. -/
@[simp, grind =]
lemma weightedAggregateRisk_apply (P : Measure Ω) (w : ℝ → ℝ) (S : Ω → ℝ) :
    weightedAggregateRisk P w S = weightedAllocation P w S S := by rfl

/-- Self-allocation of the aggregate risk `S` equals `weightedAggregateRisk P w S`. -/
lemma weightedAllocation_self (P : Measure Ω) (w : ℝ → ℝ) (S : Ω → ℝ) :
    weightedAllocation P w S S = weightedAggregateRisk P w S := by rfl

/-- Additivity of `weightedAllocation` in the individual risk `X`. -/
theorem weightedAllocation_add (P : Measure Ω) (w : ℝ → ℝ) {X Y : Ω → ℝ} (S : Ω → ℝ)
    (hX : Integrable (fun ω ↦ X ω * w (S ω)) P)
    (hY : Integrable (fun ω ↦ Y ω * w (S ω)) P) :
    weightedAllocation P w (X + Y) S =
      weightedAllocation P w X S + weightedAllocation P w Y S := by
  rw [weightedAllocation_apply, weightedAllocation_apply, weightedAllocation_apply]
  have hadd : (fun ω ↦ (X + Y) ω * w (S ω)) =
      fun ω ↦ X ω * w (S ω) + Y ω * w (S ω) := by
    ext ω; simp only [Pi.add_apply, add_mul]
  rw [hadd, integral_add hX hY, add_div]

/-- Scalar linearity of `weightedAllocation` in `X`. -/
theorem weightedAllocation_const_mul (P : Measure Ω) (w : ℝ → ℝ) (c : ℝ) (X S : Ω → ℝ) :
    weightedAllocation P w (fun ω ↦ c * X ω) S = c * weightedAllocation P w X S := by
  rw [weightedAllocation_apply, weightedAllocation_apply]
  have hmul : (fun ω ↦ c * X ω * w (S ω)) = fun ω ↦ c * (X ω * w (S ω)) := by
    ext ω; ring
  rw [hmul, integral_const_mul, mul_div_assoc]

/-- Scalar multiplication compatibility of `weightedAllocation` in `X`. -/
theorem weightedAllocation_smul (P : Measure Ω) (w : ℝ → ℝ) (c : ℝ) (X S : Ω → ℝ) :
    weightedAllocation P w (c • X) S = c * weightedAllocation P w X S :=
  weightedAllocation_const_mul P w c X S

/-- When `∫ ω, w (S ω) ∂P ≠ 0`, the weighted allocation of a deterministic risk `c` is `c`. -/
theorem weightedAllocation_const (P : Measure Ω) (w : ℝ → ℝ) (c : ℝ) (S : Ω → ℝ)
    (hw : ∫ ω, w (S ω) ∂P ≠ 0) :
    weightedAllocation P w (fun _ ↦ c) S = c := by
  rw [weightedAllocation_apply, integral_const_mul, mul_div_cancel_right₀ c hw]

/-- Cash-translation equivariance of `weightedAllocation` when `∫ ω, w (S ω) ∂P ≠ 0`. -/
theorem weightedAllocation_add_const (P : Measure Ω) (w : ℝ → ℝ) {X : Ω → ℝ} (S : Ω → ℝ)
    (hX : Integrable (fun ω ↦ X ω * w (S ω)) P)
    (hw_int : Integrable (fun ω ↦ w (S ω)) P)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0) (c : ℝ) :
    weightedAllocation P w (fun ω ↦ X ω + c) S = weightedAllocation P w X S + c := by
  have h : (fun ω ↦ X ω + c) = X + fun _ ↦ c := rfl
  rw [h, weightedAllocation_add P w S hX (hw_int.const_mul c),
    weightedAllocation_const P w c S hw_ne]

private lemma integral_indicator_Ioi_comp_eq_toReal (P : Measure Ω)
    {S : Ω → ℝ} (hS : Measurable S) (t : ℝ) :
    ∫ ω, Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω) ∂P = (P (S ⁻¹' Set.Ioi t)).toReal := by
  have hs : MeasurableSet (S ⁻¹' Set.Ioi t) := measurableSet_Ioi.preimage hS
  have h1 : (fun ω ↦ Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω)) =
      Set.indicator (S ⁻¹' Set.Ioi t) 1 := by
    ext ω; simp [Set.indicator]
  rw [h1, integral_indicator hs]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- For an upper-tail indicator weight `w = Set.indicator (Set.Ioi t) 1` on a tail event of
positive probability, `weightedAllocation` coincides with the conditional expectation given
`S ⁻¹' Set.Ioi t`. -/
theorem weightedAllocation_indicator_Ioi {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (t : ℝ) (hP : P (S ⁻¹' Set.Ioi t) ≠ 0) {X : Ω → ℝ} :
    weightedAllocation P (Set.indicator (Set.Ioi t) 1) X S =
      ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi t]) := by
  have hs : MeasurableSet (S ⁻¹' Set.Ioi t) := measurableSet_Ioi.preimage hS
  have hpos : 0 < (P (S ⁻¹' Set.Ioi t)).toReal := ENNReal.toReal_pos hP (measure_ne_top P _)
  have h2 : (fun ω ↦ X ω * Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω)) =
      Set.indicator (S ⁻¹' Set.Ioi t) X := by
    ext ω; simp [Set.indicator]
  rw [weightedAllocation_apply, integral_indicator_Ioi_comp_eq_toReal P hS t, h2,
    integral_indicator hs, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv]
  field_simp

/-- For an upper-tail indicator weight `w = Set.indicator (Set.Ioi t) 1` on a tail event of
positive probability, `weightedAggregateRisk` equals `∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi t])`. -/
theorem weightedAggregateRisk_indicator_Ioi {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (t : ℝ) (hP : P (S ⁻¹' Set.Ioi t) ≠ 0) :
    weightedAggregateRisk P (Set.indicator (Set.Ioi t) 1) S =
      ∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi t]) :=
  weightedAllocation_indicator_Ioi hS t hP

end WeightedAllocationDefs

/-! ### Furman–Zitikis Weighted Insurance Pricing Model identities -/

section WIPMIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Weighted product expectation identity under affine conditional expectation**:
if `P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω`, then
`∫ ω, X ω * w (S ω) ∂P = α * ∫ ω, w (S ω) ∂P + β * ∫ ω, S ω * w (S ω) ∂P`. -/
theorem integral_mul_comp_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S)
    {w : ℝ → ℝ} (hw : Measurable w)
    (hwS : Integrable (fun ω ↦ w (S ω)) P)
    (hSwS : Integrable (fun ω ↦ S ω * w (S ω)) P)
    (hXwS : Integrable (fun ω ↦ X ω * w (S ω)) P)
    {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    ∫ ω, X ω * w (S ω) ∂P =
      α * ∫ ω, w (S ω) ∂P + β * ∫ ω, S ω * w (S ω) ∂P := by
  have hm := hS.comap_le
  set m : MeasurableSpace Ω := MeasurableSpace.comap S inferInstance
  have hS_m : Measurable[m] S := measurable_iff_comap_le.mpr le_rfl
  have hwS_sm : StronglyMeasurable[m] (fun ω ↦ w (S ω)) := (hw.comp hS_m).stronglyMeasurable
  have hpull : P[fun ω ↦ X ω * w (S ω) | m] =ᵐ[P] fun ω ↦ P[X | m] ω * w (S ω) :=
    condExp_mul_of_stronglyMeasurable_right hwS_sm hXwS hX
  have hae : P[fun ω ↦ X ω * w (S ω) | m] =ᵐ[P]
      fun ω ↦ α * w (S ω) + β * (S ω * w (S ω)) := by
    filter_upwards [hpull, hcond] with ω h1 h2
    change P[fun ω ↦ X ω * w (S ω) | m] ω = _ at h1
    rw [h1, h2]
    ring
  rw [← integral_condExp hm (f := fun ω ↦ X ω * w (S ω)), integral_congr_ae hae,
    integral_add (hwS.const_mul α) (hSwS.const_mul β),
    integral_const_mul, integral_const_mul]

/-- **Mean identity under affine conditional expectation**: specializing `w = 1` gives
`∫ ω, X ω ∂P = α + β * ∫ ω, S ω ∂P`. -/
theorem integral_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    ∫ ω, X ω ∂P = α + β * ∫ ω, S ω ∂P := by
  by_cases hβ : β = 0
  · subst hβ
    have hae : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun _ ↦ α :=
      hcond.mono fun ω hω ↦ by dsimp only at hω; rw [hω, zero_mul, add_zero]
    rw [← integral_condExp hS.comap_le (f := X), integral_congr_ae hae, integral_const,
      probReal_univ, smul_eq_mul]
    ring
  · have haff_int : Integrable (fun ω ↦ α + β * S ω) P :=
      integrable_condExp.congr hcond
    have hβS_int : Integrable (fun ω ↦ β * S ω) P :=
      (haff_int.sub (integrable_const α)).congr
        (ae_of_all P fun ω ↦ add_sub_cancel_left α (β * S ω))
    have hS_int : Integrable S P :=
      (hβS_int.const_mul β⁻¹).congr (ae_of_all P fun ω ↦ inv_mul_cancel_left₀ hβ (S ω))
    have h1 := integral_mul_comp_eq_of_condExp_eq_affine hX hS (w := fun _ ↦ 1)
      measurable_const (integrable_const 1) (by simpa using hS_int) (by simpa using hX) hcond
    simpa using h1

/-- **Furman–Zitikis Weighted Insurance Pricing Model ($\mathrm{WIPM}$) identity**:
under affine conditional expectation `P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] α + β S`
and nonzero expected weight `∫ ω, w (S ω) ∂P ≠ 0`,
`weightedAllocation P w X S = (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P)`. -/
theorem weightedAllocation_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S)
    {w : ℝ → ℝ} (hw : Measurable w)
    (hwS : Integrable (fun ω ↦ w (S ω)) P)
    (hSwS : Integrable (fun ω ↦ S ω * w (S ω)) P)
    (hXwS : Integrable (fun ω ↦ X ω * w (S ω)) P)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0)
    {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P w X S =
      (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) := by
  have hnum := integral_mul_comp_eq_of_condExp_eq_affine hX hS hw hwS hSwS hXwS hcond
  have hmean := integral_eq_of_condExp_eq_affine hX hS hcond
  rw [weightedAllocation_apply, weightedAggregateRisk_apply, weightedAllocation_apply, hnum, hmean]
  field_simp
  ring

/-- **Furman–Zitikis $\mathrm{WIPM}$ identity for monotone weights**: derives measurability of `w`
automatically from `hw_mono : Monotone w`. -/
theorem weightedAllocation_eq_of_condExp_eq_affine_of_monotone
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S)
    {w : ℝ → ℝ} (hw_mono : Monotone w)
    (hwS : Integrable (fun ω ↦ w (S ω)) P)
    (hSwS : Integrable (fun ω ↦ S ω * w (S ω)) P)
    (hXwS : Integrable (fun ω ↦ X ω * w (S ω)) P)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0)
    {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P w X S =
      (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) :=
  weightedAllocation_eq_of_condExp_eq_affine hX hS hw_mono.measurable hwS hSwS hXwS hw_ne hcond

/-- **Furman–Zitikis $\mathrm{WIPM}$ identity for bounded measurable weights**: discharges
product integrability automatically from `Integrable X P` and `Integrable S P`. -/
theorem weightedAllocation_eq_of_condExp_eq_affine_of_bdd
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ C, ∀ x, |w x| ≤ C)
    (hw_ne : ∫ ω, w (S ω) ∂P ≠ 0)
    {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P w X S =
      (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) := by
  obtain ⟨C, hC⟩ := hw_bdd
  have hwS_aesm : AEStronglyMeasurable (fun ω ↦ w (S ω)) P :=
    (hw_meas.comp hS_meas).aestronglyMeasurable
  have hbdd : ∀ᵐ ω ∂P, ‖w (S ω)‖ ≤ C :=
    ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hC (S ω)
  exact weightedAllocation_eq_of_condExp_eq_affine hX hS_meas hw_meas
    (Integrable.of_bound hwS_aesm C hbdd) (hS_int.mul_bdd hwS_aesm hbdd)
    (hX.mul_bdd hwS_aesm hbdd) hw_ne hcond

private lemma monotone_indicator_Ioi (t : ℝ) :
    Monotone (Set.indicator (Set.Ioi t) (1 : ℝ → ℝ)) := by
  intro x y hxy
  by_cases hx : t < x
  · simp [Set.indicator_of_mem, hx, hx.trans_le hxy]
  · by_cases hy : t < y
    · simp [Set.indicator_of_notMem, hx, Set.indicator_of_mem, hy]
    · simp [Set.indicator_of_notMem, hx, hy]

private lemma integrable_mul_indicator_Ioi {P : Measure Ω}
    {X S : Ω → ℝ} (hX : Integrable X P) (hS : Measurable S) (t : ℝ) :
    Integrable (fun ω ↦ X ω * Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω)) P :=
  hX.mul_bdd (c := 1) ((monotone_indicator_Ioi t).measurable.comp hS).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      by_cases h : t < S ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])

/-- **Upper-tail indicator $\mathrm{WIPM}$ product integral identity**: specializes
`integral_mul_comp_eq_of_condExp_eq_affine` to `w = Set.indicator (Set.Ioi t) 1`, deriving
all indicator-product integrability conditions automatically from `Integrable X P` and
`Integrable S P`. -/
theorem integral_indicator_Ioi_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    (t : ℝ) {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    ∫ ω, X ω * Set.indicator (Set.Ioi t) 1 (S ω) ∂P =
      α * ∫ ω, Set.indicator (Set.Ioi t) 1 (S ω) ∂P +
        β * ∫ ω, S ω * Set.indicator (Set.Ioi t) 1 (S ω) ∂P :=
  integral_mul_comp_eq_of_condExp_eq_affine hX hS_meas (monotone_indicator_Ioi t).measurable
    (by simpa using integrable_mul_indicator_Ioi (integrable_const (1 : ℝ)) hS_meas t)
    (integrable_mul_indicator_Ioi hS_int hS_meas t)
    (integrable_mul_indicator_Ioi hX hS_meas t) hcond

/-- **Upper-tail set-integral $\mathrm{WIPM}$ identity** on `S ⁻¹' Set.Ioi t`. -/
theorem setIntegral_Ioi_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    (t : ℝ) {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    ∫ ω in S ⁻¹' Set.Ioi t, X ω ∂P =
      α * (P (S ⁻¹' Set.Ioi t)).toReal + β * ∫ ω in S ⁻¹' Set.Ioi t, S ω ∂P := by
  have hs : MeasurableSet (S ⁻¹' Set.Ioi t) := measurableSet_Ioi.preimage hS_meas
  have hX_ind : (fun ω ↦ X ω * Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω)) =
      Set.indicator (S ⁻¹' Set.Ioi t) X := by
    ext ω; simp [Set.indicator]
  have hS_ind : (fun ω ↦ S ω * Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω)) =
      Set.indicator (S ⁻¹' Set.Ioi t) S := by
    ext ω; simp [Set.indicator]
  have h := integral_indicator_Ioi_eq_of_condExp_eq_affine hX hS_meas hS_int t hcond
  rwa [integral_indicator_Ioi_comp_eq_toReal P hS_meas t, hX_ind, hS_ind,
    integral_indicator hs, integral_indicator hs] at h

/-- **Upper-tail indicator $\mathrm{WIPM}$ allocation identity** for
`w = Set.indicator (Set.Ioi t) 1` when `P (S ⁻¹' Set.Ioi t) ≠ 0`. -/
theorem weightedAllocation_indicator_Ioi_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    (t : ℝ) (hP : P (S ⁻¹' Set.Ioi t) ≠ 0) {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    weightedAllocation P (Set.indicator (Set.Ioi t) 1) X S =
      (∫ ω, X ω ∂P) +
        β * (weightedAggregateRisk P (Set.indicator (Set.Ioi t) 1) S - ∫ ω, S ω ∂P) := by
  have hw_ne : ∫ ω, Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) (S ω) ∂P ≠ 0 := by
    rw [integral_indicator_Ioi_comp_eq_toReal P hS_meas t]
    exact (ENNReal.toReal_pos hP (measure_ne_top P _)).ne'
  exact weightedAllocation_eq_of_condExp_eq_affine_of_monotone hX hS_meas
    (monotone_indicator_Ioi t)
    (by simpa using integrable_mul_indicator_Ioi (integrable_const (1 : ℝ)) hS_meas t)
    (integrable_mul_indicator_Ioi hS_int hS_meas t)
    (integrable_mul_indicator_Ioi hX hS_meas t) hw_ne hcond

/-- **Marginal expected shortfall ($\mathrm{MES}$) $\mathrm{WIPM}$ identity**: when
`P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] α + β S` and `P (S ⁻¹' Set.Ioi t) ≠ 0`,
`∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi t])` equals
`(∫ ω, X ω ∂P) + β * ((∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi t])) - ∫ ω, S ω ∂P)`. -/
theorem integral_cond_Ioi_eq_of_condExp_eq_affine
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS_meas : Measurable S) (hS_int : Integrable S P)
    (t : ℝ) (hP : P (S ⁻¹' Set.Ioi t) ≠ 0) {α β : ℝ}
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) :
    ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi t]) =
      (∫ ω, X ω ∂P) + β * ((∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi t])) - ∫ ω, S ω ∂P) := by
  rw [← weightedAllocation_indicator_Ioi hS_meas t hP (X := X),
    ← weightedAggregateRisk_indicator_Ioi hS_meas t hP]
  exact weightedAllocation_indicator_Ioi_eq_of_condExp_eq_affine
    hX hS_meas hS_int t hP hcond

end WIPMIdentities

/-! ### Non-vacuity and negative / sharpness witnesses on `unitUniformMeasure` -/

section Witnesses

private lemma integrable_poly_unitUniform {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f unitUniformMeasure :=
  unitUniformMeasure_def ▸ hf.continuousOn.integrableOn_Icc

private lemma inter_Ioi_Icc_zero_one {t : ℝ} (ht0 : 0 ≤ t) :
    Set.Ioi t ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc t 1 := by
  ext u; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht0.trans h1.le, h2⟩⟩

private lemma unitUniform_Ioi_mem_Iic {t : ℝ} (ht0 : 0 ≤ t) :
    unitUniformMeasure (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioi,
    inter_Ioi_Icc_zero_one ht0, Real.volume_Ioc]

private lemma weightedAllocation_indicator_Ioi_unitUniform {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (f : ℝ → ℝ) :
    weightedAllocation unitUniformMeasure (Set.indicator (Set.Ioi t) 1) f id =
      (1 - t)⁻¹ * ∫ u in t..1, f u := by
  have hP : unitUniformMeasure (id ⁻¹' Set.Ioi t) ≠ 0 := by
    rw [Set.preimage_id, unitUniform_Ioi_mem_Iic ht0]; simp; linarith
  rw [weightedAllocation_indicator_Ioi measurable_id t hP, Set.preimage_id,
    ProbabilityTheory.cond, unitUniform_Ioi_mem_Iic ht0, integral_smul_measure,
    unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    inter_Ioi_Icc_zero_one ht0, intervalIntegral.integral_of_le ht1.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), smul_eq_mul]

private lemma intervalIntegral_two_mul_add_one (a : ℝ) :
    ∫ u in a..1, (2 * u + 1) = 2 - (a ^ 2 + a) := by
  have hd : ∀ u ∈ Set.uIcc a 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 + x) (2 * u + 1) u := by
    intro u _
    convert (hasDerivAt_pow 2 u).add (hasDerivAt_id u) using 1
    · ext x; simp
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x + 1).intervalIntegrable a 1)]
  ring

private lemma condExp_id_unitUniform (X : ℝ → ℝ) (hX_cont : Continuous X) :
    unitUniformMeasure[X | MeasurableSpace.comap id inferInstance] =ᵐ[unitUniformMeasure] X := by
  have hm : MeasurableSpace.comap (id : ℝ → ℝ) inferInstance =
      (inferInstance : MeasurableSpace ℝ) :=
    MeasurableSpace.comap_id
  rw [hm, condExp_of_stronglyMeasurable le_rfl hX_cont.stronglyMeasurable
    (integrable_poly_unitUniform hX_cont)]

/-- **Positive non-vacuity witness** on `(ℝ, unitUniformMeasure)`: with `S = id`,
`X u = 2 * u + 1`, and upper-tail indicator weight `w = Set.indicator (Set.Ioi (1 / 2)) 1`, all
$\mathrm{WIPM}$ hypotheses are jointly inhabited, `weightedAggregateRisk = 3 / 4`,
`weightedAllocation = 5 / 2`, and `weightedAllocation = ∫ X + 2 * (weightedAggregateRisk - ∫ S)`. -/
theorem exists_wipm_affine_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X S : ℝ → ℝ) (w : ℝ → ℝ) (α β : ℝ),
      Integrable X P ∧ Measurable S ∧ Integrable S P ∧ Monotone w ∧
      (∫ ω, w (S ω) ∂P ≠ 0) ∧
      (P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) ∧
      weightedAggregateRisk P w S = 3 / 4 ∧
      weightedAllocation P w X S = 5 / 2 ∧
      weightedAllocation P w X S =
        (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) := by
  let S : ℝ → ℝ := id
  let X : ℝ → ℝ := fun u ↦ 2 * u + 1
  let w : ℝ → ℝ := Set.indicator (Set.Ioi (1 / 2 : ℝ)) 1
  have hX_int : Integrable X unitUniformMeasure := integrable_poly_unitUniform (by fun_prop)
  have hS_meas : Measurable S := measurable_id
  have hS_int : Integrable S unitUniformMeasure := integrable_poly_unitUniform continuous_id
  have hw_mono : Monotone w := monotone_indicator_Ioi (1 / 2)
  have hP_tail : unitUniformMeasure (S ⁻¹' Set.Ioi (1 / 2 : ℝ)) ≠ 0 := by
    rw [Set.preimage_id, unitUniform_Ioi_mem_Iic (by norm_num)]; simp; norm_num
  have hw_ne : ∫ ω, w (S ω) ∂unitUniformMeasure ≠ 0 := by
    rw [integral_indicator_Ioi_comp_eq_toReal unitUniformMeasure hS_meas (1 / 2),
      Set.preimage_id, unitUniform_Ioi_mem_Iic (by norm_num)]; norm_num
  have hcond : unitUniformMeasure[X | MeasurableSpace.comap S inferInstance] =ᵐ[
      unitUniformMeasure] fun ω ↦ 1 + 2 * S ω :=
    (condExp_id_unitUniform X (by fun_prop)).mono fun u hu ↦ by rw [hu]; simp [X, S]; ring
  have hwipm := weightedAllocation_indicator_Ioi_eq_of_condExp_eq_affine
    hX_int hS_meas hS_int (1 / 2) hP_tail hcond
  have hagg : weightedAggregateRisk unitUniformMeasure w S = 3 / 4 := by
    rw [weightedAggregateRisk_apply,
      weightedAllocation_indicator_Ioi_unitUniform (by norm_num) (by norm_num)]
    simp [S]; norm_num
  have halloc : weightedAllocation unitUniformMeasure w X S = 5 / 2 := by
    rw [weightedAllocation_indicator_Ioi_unitUniform (by norm_num) (by norm_num)]
    simp only [X, intervalIntegral_two_mul_add_one]; norm_num
  exact ⟨unitUniformMeasure, inferInstance, X, S, w, 1, 2,
    hX_int, hS_meas, hS_int, hw_mono, hw_ne, hcond, hagg, halloc, hwipm⟩

/-- **Negative witness (failure of affine conditional expectation)**: on
`(ℝ, unitUniformMeasure)` with `S = id` and nonlinear risk `X u = u ^ 2`, `X` has no almost-sure
affine conditional expectation `α + β S`, and for `w = Set.indicator (Set.Ioi (1 / 3)) 1` and
OLS regression slope `β = 1`, `weightedAllocation = 13 / 27 ≠ 1 / 2 = ∫ X + β * (π_w(S) - ∫ S)`. -/
theorem exists_not_condExp_eq_affine_and_wipm_ne :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X S : ℝ → ℝ) (w : ℝ → ℝ),
      Integrable X P ∧ Measurable S ∧ Integrable S P ∧ Monotone w ∧
      (∫ ω, w (S ω) ∂P ≠ 0) ∧
      (¬ ∃ α β : ℝ, P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) ∧
      weightedAllocation P w X S ≠
        (∫ ω, X ω ∂P) + 1 * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) := by
  let S : ℝ → ℝ := id
  let X : ℝ → ℝ := fun u ↦ u ^ 2
  let w : ℝ → ℝ := Set.indicator (Set.Ioi (1 / 3 : ℝ)) 1
  have hX_int : Integrable X unitUniformMeasure := integrable_poly_unitUniform (by fun_prop)
  have hS_meas : Measurable S := measurable_id
  have hS_int : Integrable S unitUniformMeasure := integrable_poly_unitUniform continuous_id
  have hw_mono : Monotone w := monotone_indicator_Ioi (1 / 3)
  have hw_ne : ∫ ω, w (S ω) ∂unitUniformMeasure ≠ 0 := by
    rw [integral_indicator_Ioi_comp_eq_toReal unitUniformMeasure hS_meas (1 / 3),
      Set.preimage_id, unitUniform_Ioi_mem_Iic (by norm_num)]; norm_num
  have hnot_aff : ¬ ∃ α β : ℝ,
      unitUniformMeasure[X | MeasurableSpace.comap S inferInstance] =ᵐ[
        unitUniformMeasure] fun ω ↦ α + β * S ω := by
    rintro ⟨α, β, hae⟩
    have hae' : X =ᵐ[unitUniformMeasure] fun ω ↦ α + β * S ω :=
      (condExp_id_unitUniform X (by fun_prop)).symm.trans hae
    have hsq_zero : ∫ u, (u ^ 2 - (α + β * u)) ^ 2 ∂unitUniformMeasure = 0 := by
      refine integral_eq_zero_of_ae (hae'.mono fun u hu ↦ ?_)
      simp only [X, S, id_eq] at hu; simp [hu]
    have hsq_pos : 0 < ∫ u, (u ^ 2 - (α + β * u)) ^ 2 ∂unitUniformMeasure := by
      rw [integral_unitUniformMeasure]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5 - β * x ^ 4 / 2 + (β ^ 2 - 2 * α) * x ^ 3 / 3 +
            α * β * x ^ 2 + α ^ 2 * x) ((u ^ 2 - (α + β * u)) ^ 2) u := by
        intro u _
        have h1 := (hasDerivAt_pow 5 u).div_const 5
        have h2 := ((hasDerivAt_pow 4 u).const_mul β).div_const 2
        have h3 := ((hasDerivAt_pow 3 u).const_mul (β ^ 2 - 2 * α)).div_const 3
        have h4 := (hasDerivAt_pow 2 u).const_mul (α * β)
        have h5 := (hasDerivAt_id u).const_mul (α ^ 2)
        convert (((h1.sub h2).add h3).add h4).add h5 using 1
        · ext x; simp
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - (α + β * x)) ^ 2).intervalIntegrable
          0 1)]
      have hid : (1 : ℝ) ^ 5 / 5 - β * 1 ^ 4 / 2 + (β ^ 2 - 2 * α) * 1 ^ 3 / 3 +
          α * β * 1 ^ 2 + α ^ 2 * 1 -
          (0 ^ 5 / 5 - β * 0 ^ 4 / 2 + (β ^ 2 - 2 * α) * 0 ^ 3 / 3 +
            α * β * 0 ^ 2 + α ^ 2 * 0) =
          (α + β / 2 - 1 / 3) ^ 2 + (β - 1) ^ 2 / 12 + 1 / 180 := by ring
      rw [hid]; positivity
    linarith
  have hne_wipm : weightedAllocation unitUniformMeasure w X S ≠
      (∫ ω, X ω ∂unitUniformMeasure) +
        1 * (weightedAggregateRisk unitUniformMeasure w S - ∫ ω, S ω ∂unitUniformMeasure) := by
    rw [weightedAggregateRisk_apply,
      weightedAllocation_indicator_Ioi_unitUniform (by norm_num) (by norm_num),
      weightedAllocation_indicator_Ioi_unitUniform (by norm_num) (by norm_num),
      integral_unitUniformMeasure, integral_unitUniformMeasure]
    simp [X, S]; norm_num
  exact ⟨unitUniformMeasure, inferInstance, X, S, w,
    hX_int, hS_meas, hS_int, hw_mono, hw_ne, hnot_aff, hne_wipm⟩

/-- **Sharpness witness (zero expected weight)**: when `∫ ω, w (S ω) ∂P = 0` (here
`w = Set.indicator (Set.Ioi 1) 1` on `unitUniformMeasure` with `S = id`, `X u = 2 * u + 1`),
all affine conditional expectation hypotheses hold with `α = 1, β = 2`, yet the $\mathrm{WIPM}$
identity fails (`weightedAllocation = 0 ≠ 1`). -/
theorem exists_wipm_ne_of_integral_weight_eq_zero :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X S : ℝ → ℝ) (w : ℝ → ℝ) (α β : ℝ),
      Integrable X P ∧ Measurable S ∧ Monotone w ∧
      (∫ ω, w (S ω) ∂P = 0) ∧
      (P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P] fun ω ↦ α + β * S ω) ∧
      weightedAllocation P w X S ≠
        (∫ ω, X ω ∂P) + β * (weightedAggregateRisk P w S - ∫ ω, S ω ∂P) := by
  let S : ℝ → ℝ := id
  let X : ℝ → ℝ := fun u ↦ 2 * u + 1
  let w : ℝ → ℝ := Set.indicator (Set.Ioi (1 : ℝ)) 1
  have hX_int : Integrable X unitUniformMeasure := integrable_poly_unitUniform (by fun_prop)
  have hS_meas : Measurable S := measurable_id
  have hw_mono : Monotone w := monotone_indicator_Ioi 1
  have hw_zero : ∫ ω, w (S ω) ∂unitUniformMeasure = 0 := by
    rw [integral_indicator_Ioi_comp_eq_toReal unitUniformMeasure hS_meas 1,
      Set.preimage_id, unitUniform_Ioi_mem_Iic zero_le_one]; simp
  have hcond : unitUniformMeasure[X | MeasurableSpace.comap S inferInstance] =ᵐ[
      unitUniformMeasure] fun ω ↦ 1 + 2 * S ω :=
    (condExp_id_unitUniform X (by fun_prop)).mono fun u hu ↦ by rw [hu]; simp [X, S]; ring
  have hne : weightedAllocation unitUniformMeasure w X S ≠
      (∫ ω, X ω ∂unitUniformMeasure) +
        2 * (weightedAggregateRisk unitUniformMeasure w S - ∫ ω, S ω ∂unitUniformMeasure) := by
    rw [weightedAggregateRisk_apply, weightedAllocation_apply, weightedAllocation_apply,
      hw_zero, div_zero]
    simp_rw [integral_unitUniformMeasure]
    simp only [X, intervalIntegral_two_mul_add_one, S, id_eq]
    simp; norm_num
  exact ⟨unitUniformMeasure, inferInstance, X, S, w, 1, 2,
    hX_int, hS_meas, hw_mono, hw_zero, hcond, hne⟩

end Witnesses

end ProbabilityTheory

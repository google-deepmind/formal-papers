module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multi-Decision Hypothesis Testing, Directional Procedures, and Pivotal Confidence Intervals

Frequentist theory of multi-decision hypothesis testing procedures, directional monotonicity bounds
for real-valued test statistics, symmetric quantile reflection and two-sided `p`-values, classical
one-sided and two-sided tests, the three-decision directional procedures of Kaiser (1960) and
Jones and Tukey (2000), and equitailed pivotal confidence intervals with test–interval duality.

## Main declarations

- **Multi-decision testing, wrong rejections, validity, and power**:
  `Statistics.impliesRejection`, `Statistics.acceptedSet`, `Statistics.wrongRejectionEvent`,
  `Statistics.wrongRejectionProb`, `Statistics.IsLevelValidOn`, `Statistics.IsLevelValid`,
  `Statistics.rejectionPower`, `Statistics.isSignificant`,
  `Statistics.wrongRejectionProb_mono_of_subset`, `Statistics.rejectionPower_anti_hyp`,
  `Statistics.rejectionPower_mono_rejected`.
- **Atomless real laws, symmetric quantiles, and two-sided `p`-values**:
  `Statistics.measureReal_Iio_eq_cdf_iff_nullSingletonClass`,
  `Statistics.measureReal_lt_eq_le_iff_nullSingletonClass_map`,
  `Statistics.measureReal_Iio_eq_cdf`, `Statistics.cdf_neg_of_isNegInvariant`,
  `Statistics.cdf_zero_of_isNegInvariant`, `Statistics.quantile_one_sub_of_isNegInvariant`,
  `Statistics.quantile_half_of_isNegInvariant`, `Statistics.quantile_neg_of_lt_half`,
  `Statistics.quantile_nonpos_of_le_half`, `Statistics.quantile_pos_of_half_lt`,
  `Statistics.quantile_nonneg_of_half_le`, `Statistics.twoSidedPValue`,
  `Statistics.twoSidedPValue_eq_measureReal_abs_ge`.
- **Classical directional tests, Kaiser (1960), and Jones–Tukey (2000)**:
  `Statistics.oneSidedLeftReject`, `Statistics.oneSidedRightReject`, `Statistics.twoSidedReject`,
  `Statistics.twoSidedReject_iff_abs_gt`, `Statistics.twoSidedReject_iff_twoSidedPValue_lt`,
  `Statistics.ThreeDecision`, `Statistics.threeDecisionRejected`, `Statistics.kaiserRule`,
  `Statistics.kaiserProc`, `Statistics.wrongRejectionProb_kaiserProc_eq_null`,
  `Statistics.wrongRejectionProb_kaiserProc_le_half_of_lt`,
  `Statistics.wrongRejectionProb_kaiserProc_le_half_of_gt`, `Statistics.isLevelValid_kaiserProc`,
  `Statistics.jonesTukeyRule`, `Statistics.jonesTukeyProc`,
  `Statistics.wrongRejectionProb_jonesTukeyProc_le_of_lt`,
  `Statistics.wrongRejectionProb_jonesTukeyProc_le_of_gt`,
  `Statistics.isLevelValidOn_compl_singleton_jonesTukeyProc`,
  `Statistics.wrongRejectionProb_jonesTukeyProc_eq_two_mul_null`,
  `Statistics.not_isLevelValid_jonesTukeyProc`.
- **Equitailed pivotal confidence intervals and test–interval duality**:
  `Statistics.pivotalConfLower`, `Statistics.pivotalConfUpper`, `Statistics.pivotalConfInterval`,
  `Statistics.pivotalConfUpper_of_isNegInvariant`,
  `Statistics.pivotalConfLower_le_pivotalConfUpper`,
  `Statistics.pivotalConfInterval_nonempty`, `Statistics.pivotalConfInterval_subset_of_le`,
  `Statistics.measureReal_mem_pivotalConfInterval`,
  `Statistics.notMem_pivotalConfInterval_iff_twoSidedReject`,
  `Statistics.pivotalConfUpper_lt_iff_kaiserRule_eq_rejectUpper`,
  `Statistics.lt_pivotalConfLower_iff_kaiserRule_eq_rejectLower`,
  `Statistics.mem_pivotalConfInterval_iff_kaiserRule_eq_noReject`,
  `Statistics.pivotalConfUpper_two_mul_lt_iff_oneSidedLeftReject`,
  `Statistics.lt_pivotalConfLower_two_mul_iff_oneSidedRightReject`.
- **Gaussian location sanity witnesses**:
  `Statistics.wrongRejectionProb_kaiserProc_gaussianReal_eq`,
  `Statistics.isLevelValid_kaiserProc_gaussianReal`,
  `Statistics.isLevelValidOn_compl_singleton_jonesTukeyProc_gaussianReal`,
  `Statistics.not_isLevelValid_jonesTukeyProc_gaussianReal`,
  `Statistics.measureReal_mem_pivotalConfInterval_gaussianReal`.

## References

* Aaron McDaid, Zoltán Kutalik, Valentin Rousson, *A five-decision testing procedure to infer on
  unidimensional parameter*, arXiv:1710.06676 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Statistics

/-! ### 1. Multi-decision testing procedures, wrong rejections, implied rejections, and power -/

section SetOperations

variable {Θ : Type*}

/-- Rejecting a parameter subset `R : Set Θ` implies rejecting a hypothesis `H : Set Θ` when `H` is
nonempty and contained in `R`. Requiring `H.Nonempty` ensures that a non-rejection decision `R = ∅`
implies rejection of no hypothesis. -/
def impliesRejection (R H : Set Θ) : Prop :=
  H.Nonempty ∧ H ⊆ R

/-- Definitional unfolding of `impliesRejection`. -/
theorem impliesRejection_def (R H : Set Θ) :
    impliesRejection R H = (H.Nonempty ∧ H ⊆ R) :=
  rfl

@[simp, grind =]
theorem impliesRejection_iff {R H : Set Θ} :
    impliesRejection R H ↔ H.Nonempty ∧ H ⊆ R :=
  Iff.rfl

/-- An empty rejected set implies rejection of no hypothesis. -/
theorem not_impliesRejection_empty_left (H : Set Θ) :
    ¬impliesRejection (∅ : Set Θ) H := by
  rintro ⟨⟨θ, hθ⟩, hsub⟩
  exact hsub hθ

/-- For a nonempty hypothesis `H`, `impliesRejection R H` reduces to set inclusion `H ⊆ R`. -/
theorem impliesRejection_iff_subset_of_nonempty {R H : Set Θ} (hH : H.Nonempty) :
    impliesRejection R H ↔ H ⊆ R :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hH, h⟩⟩

/-- Enlarging the rejected set preserves all implied rejections. -/
theorem impliesRejection_mono_left {R₁ R₂ H : Set Θ} (h : R₁ ⊆ R₂) :
    impliesRejection R₁ H → impliesRejection R₂ H :=
  fun ⟨hH, hsub⟩ ↦ ⟨hH, hsub.trans h⟩

/-- A nonempty sub-hypothesis of a rejected hypothesis is also rejected. -/
theorem impliesRejection_anti_right {R H₁ H₂ : Set Θ} (hH₁ : H₁.Nonempty) (h : H₁ ⊆ H₂) :
    impliesRejection R H₂ → impliesRejection R H₁ :=
  fun ⟨_, hsub⟩ ↦ ⟨hH₁, h.trans hsub⟩

/-- The parameter subset `Rᶜ` implicitly accepted when `R : Set Θ` is rejected. -/
def acceptedSet (R : Set Θ) : Set Θ :=
  Rᶜ

/-- Definitional unfolding of `acceptedSet`. -/
theorem acceptedSet_def (R : Set Θ) : acceptedSet R = Rᶜ :=
  rfl

@[simp, grind =]
theorem mem_acceptedSet_iff {R : Set Θ} {θ : Θ} :
    θ ∈ acceptedSet R ↔ θ ∉ R :=
  Iff.rfl

@[simp]
theorem acceptedSet_empty : acceptedSet (∅ : Set Θ) = univ :=
  compl_empty

@[simp]
theorem acceptedSet_compl (R : Set Θ) : acceptedSet Rᶜ = R :=
  compl_compl R

/-- A decision rejecting `R : Set Θ` yields a statistically significant result when `R` is
nonempty. -/
def isSignificant (R : Set Θ) : Prop :=
  R.Nonempty

/-- Definitional unfolding of `isSignificant`. -/
theorem isSignificant_def (R : Set Θ) : isSignificant R = R.Nonempty :=
  rfl

@[simp, grind =]
theorem isSignificant_iff {R : Set Θ} : isSignificant R ↔ R.Nonempty :=
  Iff.rfl

end SetOperations

section WrongRejectionEvent

variable {Ω Θ D : Type*}

/-- The sample-space event `{ω | θ ∈ rejectedHyp (δ ω)}` on which a decision procedure `δ : Ω → D`
wrongly rejects a hypothesis containing the true parameter value `θ`. -/
def wrongRejectionEvent (rejectedHyp : D → Set Θ) (δ : Ω → D) (θ : Θ) : Set Ω :=
  {ω | θ ∈ rejectedHyp (δ ω)}

/-- Definitional unfolding of `wrongRejectionEvent`. -/
theorem wrongRejectionEvent_def (rejectedHyp : D → Set Θ) (δ : Ω → D) (θ : Θ) :
    wrongRejectionEvent rejectedHyp δ θ = {ω | θ ∈ rejectedHyp (δ ω)} :=
  rfl

@[simp, grind =]
theorem mem_wrongRejectionEvent_iff {rejectedHyp : D → Set Θ} {δ : Ω → D} {θ : Θ} {ω : Ω} :
    ω ∈ wrongRejectionEvent rejectedHyp δ θ ↔ θ ∈ rejectedHyp (δ ω) :=
  Iff.rfl

/-- If no decision rejects any parameter value, every wrong-rejection event is empty. -/
theorem wrongRejectionEvent_eq_empty_of_forall_empty {rejectedHyp : D → Set Θ}
    (h : ∀ d, rejectedHyp d = ∅) (δ : Ω → D) (θ : Θ) :
    wrongRejectionEvent rejectedHyp δ θ = ∅ := by
  ext ω
  simp [h (δ ω)]

end WrongRejectionEvent

section MultiDecisionMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {Θ D : Type*}

/-- The probability `(P θ).real (wrongRejectionEvent rejectedHyp δ θ)` of making a wrong rejection
when `θ` is the true parameter value. -/
noncomputable def wrongRejectionProb (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (θ : Θ) : ℝ :=
  (P θ).real (wrongRejectionEvent rejectedHyp δ θ)

/-- Definitional unfolding of `wrongRejectionProb`. -/
theorem wrongRejectionProb_def (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (θ : Θ) :
    wrongRejectionProb P rejectedHyp δ θ = (P θ).real (wrongRejectionEvent rejectedHyp δ θ) :=
  rfl

/-- Wrong-rejection probabilities are nonnegative. -/
theorem wrongRejectionProb_nonneg (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (θ : Θ) :
    0 ≤ wrongRejectionProb P rejectedHyp δ θ :=
  measureReal_nonneg

/-- Under a probability measure `P θ`, the wrong-rejection probability is at most `1`. -/
theorem wrongRejectionProb_le_one (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (θ : Θ) [IsProbabilityMeasure (P θ)] :
    wrongRejectionProb P rejectedHyp δ θ ≤ 1 :=
  measureReal_le_one

/-- Pointwise inclusion of rejected sets bounds wrong-rejection probabilities monotonically. -/
theorem wrongRejectionProb_mono_of_subset {D₁ D₂ : Type*} (P : Θ → Measure Ω)
    {rejectedHyp₁ : D₁ → Set Θ} {rejectedHyp₂ : D₂ → Set Θ} {δ₁ : Ω → D₁} {δ₂ : Ω → D₂}
    (θ : Θ) (hsub : ∀ ω, rejectedHyp₁ (δ₁ ω) ⊆ rejectedHyp₂ (δ₂ ω))
    (hfin : P θ (wrongRejectionEvent rejectedHyp₂ δ₂ θ) ≠ ∞ := by finiteness) :
    wrongRejectionProb P rejectedHyp₁ δ₁ θ ≤ wrongRejectionProb P rejectedHyp₂ δ₂ θ :=
  measureReal_mono (fun ω hω ↦ hsub ω hω) hfin

/-- A multi-decision testing procedure `δ` is valid at significance level `α` on a parameter subset
`S ⊆ Θ` if its wrong-rejection probability never exceeds `α` for any `θ ∈ S`. -/
def IsLevelValidOn (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ) (δ : Ω → D)
    (S : Set Θ) (α : ℝ) : Prop :=
  ∀ θ ∈ S, wrongRejectionProb P rejectedHyp δ θ ≤ α

/-- Definitional unfolding of `IsLevelValidOn`. -/
theorem isLevelValidOn_def (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ) (δ : Ω → D)
    (S : Set Θ) (α : ℝ) :
    IsLevelValidOn P rejectedHyp δ S α = ∀ θ ∈ S, wrongRejectionProb P rejectedHyp δ θ ≤ α :=
  rfl

@[simp, grind =]
theorem isLevelValidOn_iff {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D}
    {S : Set Θ} {α : ℝ} :
    IsLevelValidOn P rejectedHyp δ S α ↔ ∀ θ ∈ S, wrongRejectionProb P rejectedHyp δ θ ≤ α :=
  Iff.rfl

/-- Validity on a parameter set `S₂` restricts to validity on any subset `S₁ ⊆ S₂`. -/
theorem IsLevelValidOn.mono_set {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D}
    {S₁ S₂ : Set Θ} {α : ℝ} (hS : S₁ ⊆ S₂) (h : IsLevelValidOn P rejectedHyp δ S₂ α) :
    IsLevelValidOn P rejectedHyp δ S₁ α :=
  fun θ hθ ↦ h θ (hS hθ)

/-- Validity on `S` at level `α₁` implies validity on `S` at any larger level `α₂ ≥ α₁`. -/
theorem IsLevelValidOn.mono_level {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D}
    {S : Set Θ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (h : IsLevelValidOn P rejectedHyp δ S α₁) :
    IsLevelValidOn P rejectedHyp δ S α₂ :=
  fun θ hθ ↦ (h θ hθ).trans hα

/-- A multi-decision testing procedure `δ` is globally valid at significance level `α` if its
wrong-rejection probability never exceeds `α` for any true parameter value `θ : Θ`. -/
def IsLevelValid (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ) (δ : Ω → D) (α : ℝ) : Prop :=
  ∀ θ, wrongRejectionProb P rejectedHyp δ θ ≤ α

/-- Definitional unfolding of `IsLevelValid`. -/
theorem isLevelValid_def (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ) (δ : Ω → D) (α : ℝ) :
    IsLevelValid P rejectedHyp δ α = ∀ θ, wrongRejectionProb P rejectedHyp δ θ ≤ α :=
  rfl

@[simp, grind =]
theorem isLevelValid_iff {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D} {α : ℝ} :
    IsLevelValid P rejectedHyp δ α ↔ ∀ θ, wrongRejectionProb P rejectedHyp δ θ ≤ α :=
  Iff.rfl

/-- Global level-`α` validity coincides with level-`α` validity on `Set.univ`. -/
theorem isLevelValid_iff_isLevelValidOn_univ {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ}
    {δ : Ω → D} {α : ℝ} :
    IsLevelValid P rejectedHyp δ α ↔ IsLevelValidOn P rejectedHyp δ univ α := by
  simp

/-- Global level-`α` validity implies level-`α` validity on every subset `S ⊆ Θ`. -/
theorem IsLevelValid.isLevelValidOn {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D}
    {α : ℝ} (h : IsLevelValid P rejectedHyp δ α) (S : Set Θ) :
    IsLevelValidOn P rejectedHyp δ S α :=
  fun θ _ ↦ h θ

/-- Global validity at level `α₁` implies global validity at any larger level `α₂ ≥ α₁`. -/
theorem IsLevelValid.mono_level {P : Θ → Measure Ω} {rejectedHyp : D → Set Θ} {δ : Ω → D}
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (h : IsLevelValid P rejectedHyp δ α₁) :
    IsLevelValid P rejectedHyp δ α₂ :=
  fun θ ↦ (h θ).trans hα

/-- The statistical power of a decision procedure `δ` to reject a hypothesis `H : Set Θ` at true
parameter value `θ : Θ`, defined as `(P θ).real {ω | impliesRejection (rejectedHyp (δ ω)) H}`. -/
noncomputable def rejectionPower (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (H : Set Θ) (θ : Θ) : ℝ :=
  (P θ).real {ω | impliesRejection (rejectedHyp (δ ω)) H}

/-- Definitional unfolding of `rejectionPower`. -/
theorem rejectionPower_def (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (H : Set Θ) (θ : Θ) :
    rejectionPower P rejectedHyp δ H θ =
      (P θ).real {ω | impliesRejection (rejectedHyp (δ ω)) H} :=
  rfl

/-- For a nonempty hypothesis `H`, `rejectionPower` is the probability that `H` is contained in the
rejected set `rejectedHyp (δ ω)`. -/
theorem rejectionPower_of_nonempty (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) {H : Set Θ} (hH : H.Nonempty) (θ : Θ) :
    rejectionPower P rejectedHyp δ H θ = (P θ).real {ω | H ⊆ rejectedHyp (δ ω)} := by
  simp_rw [rejectionPower_def, impliesRejection_iff_subset_of_nonempty hH]

@[simp]
theorem rejectionPower_empty (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (θ : Θ) :
    rejectionPower P rejectedHyp δ ∅ θ = 0 := by
  simp [rejectionPower_def]

/-- Statistical power to reject any hypothesis is nonnegative. -/
theorem rejectionPower_nonneg (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (H : Set Θ) (θ : Θ) :
    0 ≤ rejectionPower P rejectedHyp δ H θ :=
  measureReal_nonneg

/-- Under a probability measure `P θ`, the statistical power to reject `H` is at most `1`. -/
theorem rejectionPower_le_one (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) (H : Set Θ) (θ : Θ) [IsProbabilityMeasure (P θ)] :
    rejectionPower P rejectedHyp δ H θ ≤ 1 :=
  measureReal_le_one

/-- Power is antitone in nonempty hypotheses: rejecting a larger hypothesis `H₂` implies rejecting
any nonempty sub-hypothesis `H₁ ⊆ H₂`, so the power to reject `H₂` never exceeds the power to
reject `H₁`. -/
theorem rejectionPower_anti_hyp (P : Θ → Measure Ω) (rejectedHyp : D → Set Θ)
    (δ : Ω → D) {H₁ H₂ : Set Θ} (θ : Θ) (hH₁ : H₁.Nonempty) (hsub : H₁ ⊆ H₂)
    (hfin : P θ {ω | impliesRejection (rejectedHyp (δ ω)) H₁} ≠ ∞ := by finiteness) :
    rejectionPower P rejectedHyp δ H₂ θ ≤ rejectionPower P rejectedHyp δ H₁ θ :=
  measureReal_mono (fun _ hω ↦ impliesRejection_anti_right hH₁ hsub hω) hfin

/-- Pointwise enlargement of rejected sets increases statistical power to reject every hypothesis
`H`. -/
theorem rejectionPower_mono_rejected {D₁ D₂ : Type*} (P : Θ → Measure Ω)
    {rejectedHyp₁ : D₁ → Set Θ} {rejectedHyp₂ : D₂ → Set Θ} {δ₁ : Ω → D₁} {δ₂ : Ω → D₂}
    (H : Set Θ) (θ : Θ) (hsub : ∀ ω, rejectedHyp₁ (δ₁ ω) ⊆ rejectedHyp₂ (δ₂ ω))
    (hfin : P θ {ω | impliesRejection (rejectedHyp₂ (δ₂ ω)) H} ≠ ∞ := by finiteness) :
    rejectionPower P rejectedHyp₁ δ₁ H θ ≤ rejectionPower P rejectedHyp₂ δ₂ H θ :=
  measureReal_mono (fun ω hω ↦ impliesRejection_mono_left (hsub ω) hω) hfin

end MultiDecisionMeasure

/-! ### 2. Atomless real laws, symmetric quantiles, and two-sided `p`-values -/

section AtomlessAndSymmetricQuantiles

/-- For a real probability measure `μ`, the strict lower tail `μ.real (Iio t)` agrees with the
cumulative distribution function `cdf μ t` at every point `t` if and only if `μ` has no atoms. -/
theorem measureReal_Iio_eq_cdf_iff_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ t : ℝ, μ.real (Iio t) = cdf μ t) ↔ NullSingletonClass μ := by
  constructor
  · intro h
    refine ⟨fun t ↦ ?_⟩
    have hunion : μ.real (Iio t) + μ.real {t} = cdf μ t := by
      rw [cdf_eq_real, ← Iio_union_right,
        measureReal_union (disjoint_singleton_right.mpr (lt_irrefl t)) (measurableSet_singleton t)]
    have hzero : μ.real {t} = 0 := by linarith [h t]
    exact (measureReal_eq_zero_iff (by finiteness)).mp hzero
  · intro _ t
    exact (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real μ t).symm

/-- For a real atomless probability measure `μ`, the mass of `(-∞, t)` equals `cdf μ t`. -/
theorem measureReal_Iio_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (t : ℝ) : μ.real (Iio t) = cdf μ t :=
  (measureReal_Iio_eq_cdf_iff_nullSingletonClass μ).mpr inferInstance t

/-- For a measurable real statistic `T : Ω → ℝ` under a probability measure `P`, the strict and
non-strict lower tail probabilities agree at every cutoff `t` if and only if the pushforward law
`P.map T` is atomless. -/
theorem measureReal_lt_eq_le_iff_nullSingletonClass_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) :
    (∀ t : ℝ, P.real {ω | T ω < t} = P.real {ω | T ω ≤ t}) ↔ NullSingletonClass (P.map T) := by
  have hprob : IsProbabilityMeasure (P.map T) :=
    (hasLaw_map hT.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  rw [← measureReal_Iio_eq_cdf_iff_nullSingletonClass (P.map T)]
  refine forall_congr' fun t ↦ ?_
  rw [map_measureReal_apply hT measurableSet_Iio, Measure.cdf_map P T hT.aemeasurable t]
  rfl

/-- Reflection identity `F(-x) = 1 - F(x)` for the cumulative distribution function of a symmetric
atomless real probability measure. -/
theorem cdf_neg_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] (x : ℝ) :
    cdf μ (-x) = 1 - cdf μ x := by
  rw [← measureReal_Iio_eq_cdf μ (-x), μ.measureReal_Iio_neg x]

/-- A symmetric atomless real probability measure has cumulative mass `1 / 2` at `0`. -/
theorem cdf_zero_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] :
    cdf μ 0 = 1 / 2 := by
  have h := cdf_neg_of_isNegInvariant μ 0
  rw [neg_zero] at h
  linarith

/-- Symmetric quantile reflection `q_{1 - u} = -q_u` for a symmetric atomless real probability
measure with strictly increasing cumulative distribution function at any interior level
`u ∈ (0, 1)`. -/
theorem quantile_one_sub_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    μ.quantile (1 - u) = -μ.quantile u := by
  have hcdf : cdf μ (-μ.quantile u) = 1 - u := by
    rw [cdf_neg_of_isNegInvariant μ, μ.cdf_quantile_of_noAtoms hu.1 hu.2]
  exact μ.quantile_eq_of_cdf_eq (hmono.strictMonoOn _) hcdf
    ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The median `μ.quantile (1 / 2)` of a symmetric atomless real probability measure with strictly
increasing cumulative distribution function is `0`. -/
theorem quantile_half_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) :
    μ.quantile (1 / 2) = 0 :=
  μ.quantile_eq_of_cdf_eq (hmono.strictMonoOn _) (cdf_zero_of_isNegInvariant μ)
    ⟨by norm_num, by norm_num⟩

/-- Below level `1 / 2`, positive quantiles of a symmetric atomless law with strictly increasing
cumulative distribution function are strictly negative. -/
theorem quantile_neg_of_lt_half (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 2) :
    μ.quantile u < 0 := by
  rw [← quantile_half_of_isNegInvariant μ hmono]
  exact μ.strictMonoOn_quantile_of_noAtoms ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu

/-- At or below level `1 / 2`, quantiles of a symmetric atomless law with strictly increasing
cumulative distribution function are nonpositive. -/
theorem quantile_nonpos_of_le_half (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) {u : ℝ} (hu : u ≤ 1 / 2) :
    μ.quantile u ≤ 0 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [μ.quantile_of_nonpos hu0]
  · rw [← quantile_half_of_isNegInvariant μ hmono]
    exact μ.monotoneOn_quantile ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu

/-- Strictly between `1 / 2` and `1`, quantiles of a symmetric atomless law with strictly
increasing cumulative distribution function are strictly positive. -/
theorem quantile_pos_of_half_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) {u : ℝ} (hu : 1 / 2 < u) (hu1 : u < 1) :
    0 < μ.quantile u := by
  rw [← quantile_half_of_isNegInvariant μ hmono]
  exact μ.strictMonoOn_quantile_of_noAtoms ⟨by norm_num, by norm_num⟩ ⟨by linarith, hu1⟩ hu

/-- At or above level `1 / 2`, quantiles of a symmetric atomless law with strictly increasing
cumulative distribution function are nonnegative. -/
theorem quantile_nonneg_of_half_le (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [μ.IsNegInvariant] (hmono : StrictMono (cdf μ)) {u : ℝ} (hu : 1 / 2 ≤ u) :
    0 ≤ μ.quantile u := by
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [← quantile_half_of_isNegInvariant μ hmono]
    exact μ.monotoneOn_quantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, hu1⟩ hu
  · rcases hu1.eq_or_lt with rfl | hu1'
    · have hlt1 : ∀ x : ℝ, cdf μ x < 1 :=
        μ.cdf_lt_one_of_strictMonoOn_Ici (c := 0) (hmono.strictMonoOn _)
      have hset : {x : ℝ | 1 ≤ cdf μ x} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ (hlt1 x).not_ge hx
      rw [Measure.quantile_def, hset, Real.sInf_empty]
    · rw [μ.quantile_of_one_lt hu1']

/-- The equitailed two-sided `p`-value `2 * (1 - cdf μ₀ |t|)` associated with observed statistic
`t` under a symmetric null reference law `μ₀`. -/
noncomputable def twoSidedPValue (μ₀ : Measure ℝ) (t : ℝ) : ℝ :=
  2 * (1 - cdf μ₀ |t|)

/-- Definitional unfolding of `twoSidedPValue`. -/
theorem twoSidedPValue_def (μ₀ : Measure ℝ) (t : ℝ) :
    twoSidedPValue μ₀ t = 2 * (1 - cdf μ₀ |t|) :=
  rfl

@[simp]
theorem twoSidedPValue_neg (μ₀ : Measure ℝ) (t : ℝ) :
    twoSidedPValue μ₀ (-t) = twoSidedPValue μ₀ t := by
  simp [twoSidedPValue_def]

@[simp]
theorem twoSidedPValue_abs (μ₀ : Measure ℝ) (t : ℝ) :
    twoSidedPValue μ₀ |t| = twoSidedPValue μ₀ t := by
  simp [twoSidedPValue_def]

/-- At `t = 0`, the two-sided `p`-value under a symmetric atomless null law equals `1`. -/
@[simp]
theorem twoSidedPValue_zero (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [μ₀.IsNegInvariant] :
    twoSidedPValue μ₀ 0 = 1 := by
  rw [twoSidedPValue_def, abs_zero, cdf_zero_of_isNegInvariant μ₀]
  norm_num

/-- The two-sided `p`-value is nonnegative for every measure `μ₀` and real `t`. -/
theorem twoSidedPValue_nonneg (μ₀ : Measure ℝ) (t : ℝ) :
    0 ≤ twoSidedPValue μ₀ t := by
  rw [twoSidedPValue_def]
  linarith [cdf_le_one μ₀ |t|]

/-- Under a symmetric atomless probability measure `μ₀`, the two-sided `p`-value is at most `1`. -/
theorem twoSidedPValue_le_one (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [μ₀.IsNegInvariant] (t : ℝ) :
    twoSidedPValue μ₀ t ≤ 1 := by
  have hle : 1 / 2 ≤ cdf μ₀ |t| := by
    rw [← cdf_zero_of_isNegInvariant μ₀]
    exact monotone_cdf μ₀ (abs_nonneg t)
  rw [twoSidedPValue_def]
  linarith

/-- Under a symmetric atomless probability measure `μ₀` with strictly increasing cumulative
distribution function, `twoSidedPValue μ₀ t < 1` holds if and only if `t ≠ 0`. -/
theorem twoSidedPValue_lt_one_iff (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [μ₀.IsNegInvariant] (hmono : StrictMono (cdf μ₀)) {t : ℝ} :
    twoSidedPValue μ₀ t < 1 ↔ t ≠ 0 := by
  have h0 : cdf μ₀ 0 = 1 / 2 := cdf_zero_of_isNegInvariant μ₀
  have hlt : 1 / 2 < cdf μ₀ |t| ↔ 0 < |t| := by
    rw [← h0, hmono.lt_iff_lt]
  rw [twoSidedPValue_def]
  have halg : 2 * (1 - cdf μ₀ |t|) < 1 ↔ 1 / 2 < cdf μ₀ |t| := by
    constructor <;> intro h <;> linarith
  rw [halg, hlt, abs_pos]

/-- Under a symmetric atomless probability measure `μ₀`, `twoSidedPValue μ₀ t` equals the two-tailed
null probability `μ₀.real {x | |t| ≤ |x|}`. -/
theorem twoSidedPValue_eq_measureReal_abs_ge (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [μ₀.IsNegInvariant] (t : ℝ) :
    twoSidedPValue μ₀ t = μ₀.real {x | |t| ≤ |x|} := by
  have hset : {x : ℝ | |t| ≤ |x|} = (Ioo (-|t|) |t|)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
  have hIoo : μ₀.real (Ioo (-|t|) |t|) = cdf μ₀ |t| - cdf μ₀ (-|t|) := by
    rw [measureReal_congr Ioo_ae_eq_Ioc,
      μ₀.measureReal_Ioc_eq_cdf_sub (neg_le_self (abs_nonneg t))]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Ioo, hIoo,
    cdf_neg_of_isNegInvariant μ₀ |t|, twoSidedPValue_def]
  ring

end AtomlessAndSymmetricQuantiles

/-! ### 3. Classical one-sided/two-sided tests, Kaiser (1960), and Jones–Tukey (2000) -/

section ClassicalAndThreeDecision

/-- Classical one-sided left test rejection predicate `t < μ₀.quantile α` for rejecting the upper
hypothesis `θ ≥ θ₀` at significance level `α`. -/
def oneSidedLeftReject (μ₀ : Measure ℝ) (α t : ℝ) : Prop :=
  t < μ₀.quantile α

/-- Definitional unfolding of `oneSidedLeftReject`. -/
theorem oneSidedLeftReject_def (μ₀ : Measure ℝ) (α t : ℝ) :
    oneSidedLeftReject μ₀ α t = (t < μ₀.quantile α) :=
  rfl

@[simp, grind =]
theorem oneSidedLeftReject_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    oneSidedLeftReject μ₀ α t ↔ t < μ₀.quantile α :=
  Iff.rfl

/-- Classical one-sided right test rejection predicate `μ₀.quantile (1 - α) < t` for rejecting the
lower hypothesis `θ ≤ θ₀` at significance level `α`. -/
def oneSidedRightReject (μ₀ : Measure ℝ) (α t : ℝ) : Prop :=
  μ₀.quantile (1 - α) < t

/-- Definitional unfolding of `oneSidedRightReject`. -/
theorem oneSidedRightReject_def (μ₀ : Measure ℝ) (α t : ℝ) :
    oneSidedRightReject μ₀ α t = (μ₀.quantile (1 - α) < t) :=
  rfl

@[simp, grind =]
theorem oneSidedRightReject_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    oneSidedRightReject μ₀ α t ↔ μ₀.quantile (1 - α) < t :=
  Iff.rfl

/-- Classical equitailed two-sided test rejection predicate
`t < μ₀.quantile (α / 2) ∨ μ₀.quantile (1 - α / 2) < t` for rejecting the point null `θ = θ₀` at
significance level `α`. -/
def twoSidedReject (μ₀ : Measure ℝ) (α t : ℝ) : Prop :=
  t < μ₀.quantile (α / 2) ∨ μ₀.quantile (1 - α / 2) < t

/-- Definitional unfolding of `twoSidedReject`. -/
theorem twoSidedReject_def (μ₀ : Measure ℝ) (α t : ℝ) :
    twoSidedReject μ₀ α t = (t < μ₀.quantile (α / 2) ∨ μ₀.quantile (1 - α / 2) < t) :=
  rfl

@[simp, grind =]
theorem twoSidedReject_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    twoSidedReject μ₀ α t ↔ t < μ₀.quantile (α / 2) ∨ μ₀.quantile (1 - α / 2) < t :=
  Iff.rfl

/-- Under a symmetric atomless null law `μ₀` with strictly increasing cumulative distribution
function and `α ∈ (0, 1)`, the equitailed two-sided test rejects if and only if
`μ₀.quantile (1 - α / 2) < |t|`. -/
theorem twoSidedReject_iff_abs_gt (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    [μ₀.IsNegInvariant] (hmono : StrictMono (cdf μ₀)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    twoSidedReject μ₀ α t ↔ μ₀.quantile (1 - α / 2) < |t| := by
  have hsym : μ₀.quantile (α / 2) = -μ₀.quantile (1 - α / 2) := by
    have h := quantile_one_sub_of_isNegInvariant μ₀ hmono
      (u := 1 - α / 2) ⟨by linarith [hα.2], by linarith [hα.1]⟩
    rwa [sub_sub_cancel] at h
  rw [twoSidedReject_iff, hsym, lt_abs]
  constructor <;> rintro (h | h)
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (by linarith)

/-- Under a symmetric atomless null law `μ₀` with strictly increasing cumulative distribution
function and `α ∈ (0, 1)`, the equitailed two-sided test rejects at level `α` if and only if
`twoSidedPValue μ₀ t < α`. -/
theorem twoSidedReject_iff_twoSidedPValue_lt (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [μ₀.IsNegInvariant] (hmono : StrictMono (cdf μ₀)) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    twoSidedReject μ₀ α t ↔ twoSidedPValue μ₀ t < α := by
  rw [twoSidedReject_iff_abs_gt μ₀ hmono hα t,
    μ₀.quantile_lt_iff (μ₀.continuous_cdf_of_noAtoms) (hmono.strictMonoOn _)
      (by linarith [hα.2]) (by linarith [hα.1]),
    twoSidedPValue_def]
  constructor <;> intro h <;> linarith

/-- Decision space of a three-decision directional testing procedure (Kaiser 1960;
Jones and Tukey 2000), distinguishing rejection of the upper composite hypothesis `θ ≥ θ₀`,
non-rejection, and rejection of the lower composite hypothesis `θ ≤ θ₀`. -/
inductive ThreeDecision : Type
  | rejectUpper
  | noReject
  | rejectLower
  deriving DecidableEq, Repr

/-- Finite enumeration of the three directional decisions. -/
instance instFintypeThreeDecision : Fintype ThreeDecision where
  elems := {.rejectUpper, .noReject, .rejectLower}
  complete d := by cases d <;> simp

/-- `ThreeDecision` has exactly `3` elements. -/
@[simp]
theorem card_threeDecision : Fintype.card ThreeDecision = 3 :=
  rfl

/-- Parameter subset of `ℝ` rejected by a `ThreeDecision` relative to reference value `θ₀`:
`Ici θ₀` (`θ ≥ θ₀`) for `.rejectUpper`, `∅` for `.noReject`, and `Iic θ₀` (`θ ≤ θ₀`) for
`.rejectLower`. -/
def threeDecisionRejected (θ₀ : ℝ) : ThreeDecision → Set ℝ
  | .rejectUpper => Ici θ₀
  | .noReject => ∅
  | .rejectLower => Iic θ₀

/-- Definitional unfolding of `threeDecisionRejected`. -/
theorem threeDecisionRejected_def (θ₀ : ℝ) (d : ThreeDecision) :
    threeDecisionRejected θ₀ d =
      match d with
      | .rejectUpper => Ici θ₀
      | .noReject => ∅
      | .rejectLower => Iic θ₀ :=
  rfl

@[simp, grind =]
theorem threeDecisionRejected_rejectUpper (θ₀ : ℝ) :
    threeDecisionRejected θ₀ .rejectUpper = Ici θ₀ :=
  rfl

@[simp, grind =]
theorem threeDecisionRejected_noReject (θ₀ : ℝ) :
    threeDecisionRejected θ₀ .noReject = ∅ :=
  rfl

@[simp, grind =]
theorem threeDecisionRejected_rejectLower (θ₀ : ℝ) :
    threeDecisionRejected θ₀ .rejectLower = Iic θ₀ :=
  rfl

@[simp, grind =]
theorem threeDecisionRejected_nonempty_iff {θ₀ : ℝ} {d : ThreeDecision} :
    (threeDecisionRejected θ₀ d).Nonempty ↔ d ≠ .noReject := by
  cases d <;> simp

/-- A `ThreeDecision` outcome produces a significant rejection if and only if it is not
`.noReject`. -/
theorem isSignificant_threeDecisionRejected_iff {θ₀ : ℝ} {d : ThreeDecision} :
    isSignificant (threeDecisionRejected θ₀ d) ↔ d ≠ .noReject := by
  simp

/-- Kaiser's (1960) directional two-sided three-decision rule at significance level `α` under null
reference law `μ₀`: reject `θ ≥ θ₀` when `t < μ₀.quantile (α / 2)`, reject `θ ≤ θ₀` when
`μ₀.quantile (1 - α / 2) < t`, and make no rejection otherwise. -/
noncomputable def kaiserRule (μ₀ : Measure ℝ) (α t : ℝ) : ThreeDecision :=
  if t < μ₀.quantile (α / 2) then .rejectUpper
  else if μ₀.quantile (1 - α / 2) < t then .rejectLower
  else .noReject

/-- Definitional unfolding of `kaiserRule`. -/
theorem kaiserRule_def (μ₀ : Measure ℝ) (α t : ℝ) :
    kaiserRule μ₀ α t =
      if t < μ₀.quantile (α / 2) then .rejectUpper
      else if μ₀.quantile (1 - α / 2) < t then .rejectLower
      else .noReject :=
  rfl

/-- Kaiser's (1960) sample-space three-decision testing procedure formed by applying `kaiserRule`
to a real-valued test statistic `T : Ω → ℝ`. -/
noncomputable def kaiserProc {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) (ω : Ω) :
    ThreeDecision :=
  kaiserRule μ₀ α (T ω)

/-- Definitional unfolding of `kaiserProc`. -/
theorem kaiserProc_def {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) :
    kaiserProc μ₀ T α = fun ω ↦ kaiserRule μ₀ α (T ω) :=
  rfl

@[simp, grind =]
theorem kaiserProc_apply {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) (ω : Ω) :
    kaiserProc μ₀ T α ω = kaiserRule μ₀ α (T ω) :=
  rfl

/-- Characterization of the `.rejectUpper` decision for `kaiserRule`. -/
@[simp, grind =]
theorem kaiserRule_eq_rejectUpper_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    kaiserRule μ₀ α t = .rejectUpper ↔ t < μ₀.quantile (α / 2) := by
  rw [kaiserRule_def]
  split_ifs with h1 h2 <;> simp [h1]

/-- For `0 < α < 1`, `kaiserRule` selects `.rejectLower` if and only if
`μ₀.quantile (1 - α / 2) < t`. -/
theorem kaiserRule_eq_rejectLower_iff {μ₀ : Measure ℝ} {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kaiserRule μ₀ α t = .rejectLower ↔ μ₀.quantile (1 - α / 2) < t := by
  have hq : μ₀.quantile (α / 2) ≤ μ₀.quantile (1 - α / 2) :=
    μ₀.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [kaiserRule_def]
  split_ifs with h1 h2
  · exact ⟨by simp, fun h ↦ absurd (h1.trans_le hq) h.not_gt⟩
  · simp [h2]
  · simp [h2]

/-- `kaiserRule` selects `.noReject` if and only if `t` lies in the closed interval
`[μ₀.quantile (α / 2), μ₀.quantile (1 - α / 2)]`. -/
@[simp, grind =]
theorem kaiserRule_eq_noReject_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    kaiserRule μ₀ α t = .noReject ↔
      t ∈ Icc (μ₀.quantile (α / 2)) (μ₀.quantile (1 - α / 2)) := by
  rw [kaiserRule_def]
  split_ifs with h1 h2
  · simp [not_le_of_gt h1]
  · simp [not_le_of_gt h2]
  · simp [not_lt.mp h1, not_lt.mp h2]

private lemma wrongRejectionEvent_threeDecision_null {Ω : Type*} {μ₀ : Measure ℝ} {T : Ω → ℝ}
    {θ₀ u : ℝ} (f : ℝ → ThreeDecision)
    (hupper : ∀ t, f t = .rejectUpper ↔ t < μ₀.quantile u)
    (hlower : ∀ t, f t = .rejectLower ↔ μ₀.quantile (1 - u) < t) :
    wrongRejectionEvent (threeDecisionRejected θ₀) (fun ω ↦ f (T ω)) θ₀ =
      {ω | T ω ∈ Iio (μ₀.quantile u) ∪ Ioi (μ₀.quantile (1 - u))} := by
  ext ω
  simp only [mem_wrongRejectionEvent_iff, Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  cases hfd : f (T ω) with
  | rejectUpper =>
    simp [(hupper (T ω)).mp hfd]
  | noReject =>
    have hnu : ¬T ω < μ₀.quantile u := fun h ↦ by
      rw [(hupper (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    have hnl : ¬μ₀.quantile (1 - u) < T ω := fun h ↦ by
      rw [(hlower (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    simp [hnu, hnl]
  | rejectLower =>
    simp [(hlower (T ω)).mp hfd]

private lemma wrongRejectionEvent_threeDecision_of_lt {Ω : Type*} {μ₀ : Measure ℝ} {T : Ω → ℝ}
    {θ₀ θ u : ℝ} (hθ : θ < θ₀) (f : ℝ → ThreeDecision)
    (hlower : ∀ t, f t = .rejectLower ↔ μ₀.quantile (1 - u) < t) :
    wrongRejectionEvent (threeDecisionRejected θ₀) (fun ω ↦ f (T ω)) θ =
      T ⁻¹' Ioi (μ₀.quantile (1 - u)) := by
  ext ω
  simp only [mem_wrongRejectionEvent_iff, mem_preimage, mem_Ioi]
  cases hfd : f (T ω) with
  | rejectUpper =>
    have hnl : ¬μ₀.quantile (1 - u) < T ω := fun h ↦ by
      rw [(hlower (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    simp [not_le_of_gt hθ, hnl]
  | noReject =>
    have hnl : ¬μ₀.quantile (1 - u) < T ω := fun h ↦ by
      rw [(hlower (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    simp [hnl]
  | rejectLower =>
    simp [hθ.le, (hlower (T ω)).mp hfd]

private lemma wrongRejectionEvent_threeDecision_of_gt {Ω : Type*} {μ₀ : Measure ℝ} {T : Ω → ℝ}
    {θ₀ θ u : ℝ} (hθ : θ₀ < θ) (f : ℝ → ThreeDecision)
    (hupper : ∀ t, f t = .rejectUpper ↔ t < μ₀.quantile u) :
    wrongRejectionEvent (threeDecisionRejected θ₀) (fun ω ↦ f (T ω)) θ =
      T ⁻¹' Iio (μ₀.quantile u) := by
  ext ω
  simp only [mem_wrongRejectionEvent_iff, mem_preimage, mem_Iio]
  cases hfd : f (T ω) with
  | rejectUpper =>
    simp [hθ.le, (hupper (T ω)).mp hfd]
  | noReject =>
    have hnu : ¬T ω < μ₀.quantile u := fun h ↦ by
      rw [(hupper (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    simp [hnu]
  | rejectLower =>
    have hnu : ¬T ω < μ₀.quantile u := fun h ↦ by
      rw [(hupper (T ω)).mpr h] at hfd; exact ThreeDecision.noConfusion hfd
    simp [not_le_of_gt hθ, hnu]

private lemma measureReal_two_tails_eq {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] {u : ℝ} (hu0 : 0 < u) (hle : u ≤ 1 - u) :
    μ₀.real (Iio (μ₀.quantile u) ∪ Ioi (μ₀.quantile (1 - u))) = 2 * u := by
  have hu1 : u < 1 := by linarith
  have h1u0 : 0 < 1 - u := by linarith
  have h1u1 : 1 - u < 1 := by linarith
  have hq : μ₀.quantile u ≤ μ₀.quantile (1 - u) :=
    μ₀.monotoneOn_quantile ⟨hu0, hu1⟩ ⟨h1u0, h1u1⟩ hle
  have hdisj : Disjoint (Iio (μ₀.quantile u)) (Ioi (μ₀.quantile (1 - u))) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ (hx1.trans_le hq).not_gt hx2
  rw [measureReal_union hdisj measurableSet_Ioi, measureReal_Iio_eq_cdf μ₀,
    μ₀.measureReal_Ioi_eq_one_sub_cdf, μ₀.cdf_quantile_of_noAtoms hu0 hu1,
    μ₀.cdf_quantile_of_noAtoms h1u0 h1u1]
  ring

private lemma measureReal_lower_tail_le_of_cdf_le {ν μ₀ : Measure ℝ} [IsProbabilityMeasure ν]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hcdf : ∀ x, cdf ν x ≤ cdf μ₀ x) :
    ν.real (Iio (μ₀.quantile u)) ≤ u := by
  rw [ν.measureReal_Iio_le_iff_forall_cdf_le]
  intro y hy
  exact (hcdf y).trans ((μ₀.lt_quantile_iff hu0 hu1).mp hy).le

private lemma measureReal_upper_tail_le_of_cdf_le {ν μ₀ : Measure ℝ} [IsProbabilityMeasure ν]
    {u : ℝ} (hu0 : 0 < u) (hcdf : ∀ x, cdf μ₀ x ≤ cdf ν x) :
    ν.real (Ioi (μ₀.quantile (1 - u))) ≤ u := by
  rw [ν.measureReal_Ioi_eq_one_sub_cdf]
  have hle : 1 - u ≤ cdf ν (μ₀.quantile (1 - u)) :=
    (μ₀.le_cdf_quantile (by linarith)).trans (hcdf _)
  linarith

/-- Under an atomless null law `μ₀` for `T` at `θ₀` and `0 < α < 1`, Kaiser's procedure is
exact-sized at `θ₀`: its wrong-rejection probability at `θ₀` equals `α`. -/
theorem wrongRejectionProb_kaiserProc_eq_null {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {T : Ω → ℝ} {θ₀ α : ℝ} (hT₀ : HasLaw T μ₀ (P θ₀)) (hα0 : 0 < α) (hα1 : α < 1) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (kaiserProc μ₀ T α) θ₀ = α := by
  have hev := wrongRejectionEvent_threeDecision_null (T := T) (θ₀ := θ₀) (kaiserRule μ₀ α)
    (fun _ ↦ kaiserRule_eq_rejectUpper_iff)
    (fun _ ↦ kaiserRule_eq_rejectLower_iff hα0 hα1)
  rw [wrongRejectionProb_def, kaiserProc_def, hev,
    hT₀.measureReal_eq
      (p := fun x ↦ x ∈ Iio (μ₀.quantile (α / 2)) ∪ Ioi (μ₀.quantile (1 - α / 2)))
      (measurableSet_Iio.union measurableSet_Ioi)]
  change μ₀.real (Iio (μ₀.quantile (α / 2)) ∪ Ioi (μ₀.quantile (1 - α / 2))) = α
  rw [measureReal_two_tails_eq (u := α / 2) (by linarith) (by linarith)]
  ring

/-- For `θ < θ₀` and `0 < α < 1`, if the distribution of `T` under `P θ` is stochastically smaller
than `μ₀` (`∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x`), then Kaiser's procedure has wrong-rejection
probability at most `α / 2`. -/
theorem wrongRejectionProb_kaiserProc_le_half_of_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} {T : Ω → ℝ} {θ₀ θ α : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : Measurable T) (hθ : θ < θ₀)
    (hcdf : ∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x) (hα0 : 0 < α) (hα1 : α < 1) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (kaiserProc μ₀ T α) θ ≤ α / 2 := by
  have hprob : IsProbabilityMeasure ((P θ).map T) :=
    (hasLaw_map hT.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  rw [wrongRejectionProb_def, kaiserProc_def,
    wrongRejectionEvent_threeDecision_of_lt hθ (kaiserRule μ₀ α)
      (fun _ ↦ kaiserRule_eq_rejectLower_iff hα0 hα1),
    ← map_measureReal_apply hT measurableSet_Ioi]
  exact measureReal_upper_tail_le_of_cdf_le (by linarith) hcdf

/-- For `θ₀ < θ` and `0 < α < 1`, if the distribution of `T` under `P θ` is stochastically larger
than `μ₀` (`∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x`), then Kaiser's procedure has wrong-rejection
probability at most `α / 2`. -/
theorem wrongRejectionProb_kaiserProc_le_half_of_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} {T : Ω → ℝ} {θ₀ θ α : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : Measurable T) (hθ : θ₀ < θ)
    (hcdf : ∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x) (hα0 : 0 < α) (hα1 : α < 1) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (kaiserProc μ₀ T α) θ ≤ α / 2 := by
  have hprob : IsProbabilityMeasure ((P θ).map T) :=
    (hasLaw_map hT.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  rw [wrongRejectionProb_def, kaiserProc_def,
    wrongRejectionEvent_threeDecision_of_gt hθ (kaiserRule μ₀ α)
      (fun _ ↦ kaiserRule_eq_rejectUpper_iff),
    ← map_measureReal_apply hT measurableSet_Iio]
  exact measureReal_lower_tail_le_of_cdf_le (by linarith) (by linarith) hcdf

/-- Under monotone stochastic ordering of `T` in `θ` and `HasLaw T μ₀ (P θ₀)`, Kaiser's (1960)
three-decision procedure is globally valid at every significance level `0 < α < 1` (without
requiring atomlessness of `μ₀`). -/
theorem isLevelValid_kaiserProc {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (P θ)] {μ₀ : Measure ℝ} {T : Ω → ℝ} {θ₀ α : ℝ}
    (hT : Measurable T) (hT₀ : HasLaw T μ₀ (P θ₀))
    (hanti : ∀ ⦃θ₁ θ₂ : ℝ⦄, θ₁ < θ₂ → ∀ x, cdf ((P θ₂).map T) x ≤ cdf ((P θ₁).map T) x)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevelValid P (threeDecisionRejected θ₀) (kaiserProc μ₀ T α) α := by
  intro θ
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · have hcdf : ∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x := by
      rw [← hT₀.map_eq]
      exact hanti hlt
    exact (wrongRejectionProb_kaiserProc_le_half_of_lt P hT hlt hcdf hα0 hα1).trans (by linarith)
  · have hprob : IsProbabilityMeasure μ₀ := hT₀.isProbabilityMeasure_iff.mp inferInstance
    have hev := wrongRejectionEvent_threeDecision_null (T := T) (θ₀ := θ) (kaiserRule μ₀ α)
      (fun _ ↦ kaiserRule_eq_rejectUpper_iff)
      (fun _ ↦ kaiserRule_eq_rejectLower_iff hα0 hα1)
    rw [wrongRejectionProb_def, kaiserProc_def, hev,
      hT₀.measureReal_eq
        (p := fun x ↦ x ∈ Iio (μ₀.quantile (α / 2)) ∪ Ioi (μ₀.quantile (1 - α / 2)))
        (measurableSet_Iio.union measurableSet_Ioi)]
    change μ₀.real (Iio (μ₀.quantile (α / 2)) ∪ Ioi (μ₀.quantile (1 - α / 2))) ≤ α
    calc μ₀.real (Iio (μ₀.quantile (α / 2)) ∪ Ioi (μ₀.quantile (1 - α / 2)))
        ≤ μ₀.real (Iio (μ₀.quantile (α / 2))) + μ₀.real (Ioi (μ₀.quantile (1 - α / 2))) :=
          measureReal_union_le _ _
      _ ≤ α / 2 + α / 2 := add_le_add (μ₀.measureReal_Iio_quantile_le (by linarith))
          (measureReal_upper_tail_le_of_cdf_le (by linarith) fun _ ↦ le_rfl)
      _ = α := by ring
  · have hcdf : ∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x := by
      rw [← hT₀.map_eq]
      exact hanti hgt
    exact (wrongRejectionProb_kaiserProc_le_half_of_gt P hT hgt hcdf hα0 hα1).trans (by linarith)

/-- Jones and Tukey's (2000) three-decision rule running two unadjusted level-`α` one-sided tests
under null reference law `μ₀`: reject `θ ≥ θ₀` when `t < μ₀.quantile α`, reject `θ ≤ θ₀` when
`μ₀.quantile (1 - α) < t`, and make no rejection otherwise. -/
noncomputable def jonesTukeyRule (μ₀ : Measure ℝ) (α t : ℝ) : ThreeDecision :=
  if t < μ₀.quantile α then .rejectUpper
  else if μ₀.quantile (1 - α) < t then .rejectLower
  else .noReject

/-- Definitional unfolding of `jonesTukeyRule`. -/
theorem jonesTukeyRule_def (μ₀ : Measure ℝ) (α t : ℝ) :
    jonesTukeyRule μ₀ α t =
      if t < μ₀.quantile α then .rejectUpper
      else if μ₀.quantile (1 - α) < t then .rejectLower
      else .noReject :=
  rfl

/-- Jones and Tukey's (2000) sample-space three-decision testing procedure formed by applying
`jonesTukeyRule` to a real-valued test statistic `T : Ω → ℝ`. -/
noncomputable def jonesTukeyProc {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) (ω : Ω) :
    ThreeDecision :=
  jonesTukeyRule μ₀ α (T ω)

/-- Definitional unfolding of `jonesTukeyProc`. -/
theorem jonesTukeyProc_def {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) :
    jonesTukeyProc μ₀ T α = fun ω ↦ jonesTukeyRule μ₀ α (T ω) :=
  rfl

@[simp, grind =]
theorem jonesTukeyProc_apply {Ω : Type*} (μ₀ : Measure ℝ) (T : Ω → ℝ) (α : ℝ) (ω : Ω) :
    jonesTukeyProc μ₀ T α ω = jonesTukeyRule μ₀ α (T ω) :=
  rfl

/-- Characterization of the `.rejectUpper` decision for `jonesTukeyRule`. -/
@[simp, grind =]
theorem jonesTukeyRule_eq_rejectUpper_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    jonesTukeyRule μ₀ α t = .rejectUpper ↔ t < μ₀.quantile α := by
  rw [jonesTukeyRule_def]
  split_ifs with h1 h2 <;> simp [h1]

/-- For `0 < α ≤ 1 / 2`, `jonesTukeyRule` selects `.rejectLower` if and only if
`μ₀.quantile (1 - α) < t`. -/
theorem jonesTukeyRule_eq_rejectLower_iff {μ₀ : Measure ℝ} {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    jonesTukeyRule μ₀ α t = .rejectLower ↔ μ₀.quantile (1 - α) < t := by
  have hq : μ₀.quantile α ≤ μ₀.quantile (1 - α) :=
    μ₀.monotoneOn_quantile ⟨hα0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [jonesTukeyRule_def]
  split_ifs with h1 h2
  · exact ⟨by simp, fun h ↦ absurd (h1.trans_le hq) h.not_gt⟩
  · simp [h2]
  · simp [h2]

/-- `jonesTukeyRule` selects `.noReject` if and only if `t` lies in the closed interval
`[μ₀.quantile α, μ₀.quantile (1 - α)]`. -/
@[simp, grind =]
theorem jonesTukeyRule_eq_noReject_iff {μ₀ : Measure ℝ} {α t : ℝ} :
    jonesTukeyRule μ₀ α t = .noReject ↔
      t ∈ Icc (μ₀.quantile α) (μ₀.quantile (1 - α)) := by
  rw [jonesTukeyRule_def]
  split_ifs with h1 h2
  · simp [not_le_of_gt h1]
  · simp [not_le_of_gt h2]
  · simp [not_lt.mp h1, not_lt.mp h2]

/-- For `θ < θ₀` and `0 < α ≤ 1 / 2`, if `∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x`, then Jones and
Tukey's procedure has wrong-rejection probability at most `α`. -/
theorem wrongRejectionProb_jonesTukeyProc_le_of_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} {T : Ω → ℝ} {θ₀ θ α : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : Measurable T) (hθ : θ < θ₀)
    (hcdf : ∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (jonesTukeyProc μ₀ T α) θ ≤ α := by
  have hprob : IsProbabilityMeasure ((P θ).map T) :=
    (hasLaw_map hT.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  rw [wrongRejectionProb_def, jonesTukeyProc_def,
    wrongRejectionEvent_threeDecision_of_lt hθ (jonesTukeyRule μ₀ α)
      (fun _ ↦ jonesTukeyRule_eq_rejectLower_iff hα0 hα1),
    ← map_measureReal_apply hT measurableSet_Ioi]
  exact measureReal_upper_tail_le_of_cdf_le hα0 hcdf

/-- For `θ₀ < θ` and `0 < α ≤ 1 / 2`, if `∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x`, then Jones and
Tukey's procedure has wrong-rejection probability at most `α`. -/
theorem wrongRejectionProb_jonesTukeyProc_le_of_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} {T : Ω → ℝ} {θ₀ θ α : ℝ}
    [IsProbabilityMeasure (P θ)] (hT : Measurable T) (hθ : θ₀ < θ)
    (hcdf : ∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (jonesTukeyProc μ₀ T α) θ ≤ α := by
  have hprob : IsProbabilityMeasure ((P θ).map T) :=
    (hasLaw_map hT.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  have hα1' : α < 1 := by linarith
  rw [wrongRejectionProb_def, jonesTukeyProc_def,
    wrongRejectionEvent_threeDecision_of_gt hθ (jonesTukeyRule μ₀ α)
      (fun _ ↦ jonesTukeyRule_eq_rejectUpper_iff),
    ← map_measureReal_apply hT measurableSet_Iio]
  exact measureReal_lower_tail_le_of_cdf_le hα0 hα1' hcdf

/-- Under monotone stochastic ordering of `T` in `θ` and `HasLaw T μ₀ (P θ₀)`, Jones and Tukey's
(2000) three-decision procedure is valid at level `α` on `{θ₀}ᶜ` whenever `0 < α ≤ 1 / 2` (that is,
when the point null `θ = θ₀` is excluded). -/
theorem isLevelValidOn_compl_singleton_jonesTukeyProc {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] {μ₀ : Measure ℝ} {T : Ω → ℝ}
    {θ₀ α : ℝ} (hT : Measurable T) (hT₀ : HasLaw T μ₀ (P θ₀))
    (hanti : ∀ ⦃θ₁ θ₂ : ℝ⦄, θ₁ < θ₂ → ∀ x, cdf ((P θ₂).map T) x ≤ cdf ((P θ₁).map T) x)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    IsLevelValidOn P (threeDecisionRejected θ₀) (jonesTukeyProc μ₀ T α) {θ₀}ᶜ α := by
  intro θ hθ
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hθ) with hlt | hgt
  · have hcdf : ∀ x, cdf μ₀ x ≤ cdf ((P θ).map T) x := by
      rw [← hT₀.map_eq]
      exact hanti hlt
    exact wrongRejectionProb_jonesTukeyProc_le_of_lt P hT hlt hcdf hα0 hα1
  · have hcdf : ∀ x, cdf ((P θ).map T) x ≤ cdf μ₀ x := by
      rw [← hT₀.map_eq]
      exact hanti hgt
    exact wrongRejectionProb_jonesTukeyProc_le_of_gt P hT hgt hcdf hα0 hα1

/-- At the point null `θ = θ₀`, under an atomless null law `μ₀` for `T` and `0 < α ≤ 1 / 2`, Jones
and Tukey's (2000) procedure incurs exact wrong-rejection probability `2 * α`. -/
theorem wrongRejectionProb_jonesTukeyProc_eq_two_mul_null {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {T : Ω → ℝ} {θ₀ α : ℝ} (hT₀ : HasLaw T μ₀ (P θ₀)) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    wrongRejectionProb P (threeDecisionRejected θ₀) (jonesTukeyProc μ₀ T α) θ₀ = 2 * α := by
  have hev := wrongRejectionEvent_threeDecision_null (T := T) (θ₀ := θ₀) (jonesTukeyRule μ₀ α)
    (fun _ ↦ jonesTukeyRule_eq_rejectUpper_iff)
    (fun _ ↦ jonesTukeyRule_eq_rejectLower_iff hα0 hα1)
  rw [wrongRejectionProb_def, jonesTukeyProc_def, hev,
    hT₀.measureReal_eq (p := fun x ↦ x ∈ Iio (μ₀.quantile α) ∪ Ioi (μ₀.quantile (1 - α)))
      (measurableSet_Iio.union measurableSet_Ioi)]
  change μ₀.real (Iio (μ₀.quantile α) ∪ Ioi (μ₀.quantile (1 - α))) = 2 * α
  rw [measureReal_two_tails_eq hα0 (by linarith)]

/-- Under an atomless null law `μ₀` for `T` at `θ₀` and `0 < α ≤ 1 / 2`, Jones and Tukey's (2000)
procedure is NOT globally valid at level `α` across all `ℝ`, because its wrong-rejection
probability at `θ₀` equals `2 * α > α`. -/
theorem not_isLevelValid_jonesTukeyProc {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {T : Ω → ℝ} {θ₀ α : ℝ} (hT₀ : HasLaw T μ₀ (P θ₀)) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ¬IsLevelValid P (threeDecisionRejected θ₀) (jonesTukeyProc μ₀ T α) α := by
  intro hvalid
  have h0 := hvalid θ₀
  rw [wrongRejectionProb_jonesTukeyProc_eq_two_mul_null P hT₀ hα0 hα1] at h0
  linarith

end ClassicalAndThreeDecision

/-! ### 4. Equitailed pivotal confidence intervals and coverage / test duality -/

section PivotalConfidenceInterval

/-- Lower endpoint `θHat - se * μ₀.quantile (1 - γ / 2)` of the equitailed `(1 - γ)` pivotal
confidence interval for a scalar parameter `θ` based on estimator `θHat`, standard error `se`, and
pivot reference law `μ₀`. -/
noncomputable def pivotalConfLower (μ₀ : Measure ℝ) (θHat se γ : ℝ) : ℝ :=
  θHat - se * μ₀.quantile (1 - γ / 2)

/-- Definitional unfolding of `pivotalConfLower`. -/
theorem pivotalConfLower_def (μ₀ : Measure ℝ) (θHat se γ : ℝ) :
    pivotalConfLower μ₀ θHat se γ = θHat - se * μ₀.quantile (1 - γ / 2) :=
  rfl

/-- Upper endpoint `θHat - se * μ₀.quantile (γ / 2)` of the equitailed `(1 - γ)` pivotal confidence
interval for a scalar parameter `θ`. -/
noncomputable def pivotalConfUpper (μ₀ : Measure ℝ) (θHat se γ : ℝ) : ℝ :=
  θHat - se * μ₀.quantile (γ / 2)

/-- Definitional unfolding of `pivotalConfUpper`. -/
theorem pivotalConfUpper_def (μ₀ : Measure ℝ) (θHat se γ : ℝ) :
    pivotalConfUpper μ₀ θHat se γ = θHat - se * μ₀.quantile (γ / 2) :=
  rfl

/-- Closed equitailed `(1 - γ)` pivotal confidence interval
`[pivotalConfLower μ₀ θHat se γ, pivotalConfUpper μ₀ θHat se γ]`. -/
noncomputable def pivotalConfInterval (μ₀ : Measure ℝ) (θHat se γ : ℝ) : Set ℝ :=
  Icc (pivotalConfLower μ₀ θHat se γ) (pivotalConfUpper μ₀ θHat se γ)

/-- Definitional unfolding of `pivotalConfInterval`. -/
theorem pivotalConfInterval_def (μ₀ : Measure ℝ) (θHat se γ : ℝ) :
    pivotalConfInterval μ₀ θHat se γ =
      Icc (pivotalConfLower μ₀ θHat se γ) (pivotalConfUpper μ₀ θHat se γ) :=
  rfl

@[simp, grind =]
theorem mem_pivotalConfInterval_iff {μ₀ : Measure ℝ} {θHat se γ θ : ℝ} :
    θ ∈ pivotalConfInterval μ₀ θHat se γ ↔
      pivotalConfLower μ₀ θHat se γ ≤ θ ∧ θ ≤ pivotalConfUpper μ₀ θHat se γ :=
  Iff.rfl

/-- Under a symmetric atomless pivot law `μ₀` with strictly increasing cumulative distribution
function and `γ ∈ (0, 2)`, the upper confidence endpoint takes the symmetric form
`θHat + se * μ₀.quantile (1 - γ / 2)`. -/
theorem pivotalConfUpper_of_isNegInvariant (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] [μ₀.IsNegInvariant] (hmono : StrictMono (cdf μ₀))
    (θHat se : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    pivotalConfUpper μ₀ θHat se γ = θHat + se * μ₀.quantile (1 - γ / 2) := by
  have hsym : μ₀.quantile (γ / 2) = -μ₀.quantile (1 - γ / 2) := by
    have h := quantile_one_sub_of_isNegInvariant μ₀ hmono
      (u := 1 - γ / 2) ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    rwa [sub_sub_cancel] at h
  rw [pivotalConfUpper_def, hsym]
  ring

/-- For `0 ≤ se` and `0 < γ ≤ 1`, the lower pivotal confidence bound does not exceed the upper
bound. -/
theorem pivotalConfLower_le_pivotalConfUpper (μ₀ : Measure ℝ) (θHat : ℝ) {se γ : ℝ}
    (hse : 0 ≤ se) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    pivotalConfLower μ₀ θHat se γ ≤ pivotalConfUpper μ₀ θHat se γ := by
  have hq : μ₀.quantile (γ / 2) ≤ μ₀.quantile (1 - γ / 2) :=
    μ₀.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [pivotalConfLower_def, pivotalConfUpper_def]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hq hse) θHat

/-- For `0 ≤ se` and `0 < γ ≤ 1`, the equitailed pivotal confidence interval is nonempty. -/
theorem pivotalConfInterval_nonempty (μ₀ : Measure ℝ) (θHat : ℝ) {se γ : ℝ}
    (hse : 0 ≤ se) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (pivotalConfInterval μ₀ θHat se γ).Nonempty :=
  nonempty_Icc.mpr (pivotalConfLower_le_pivotalConfUpper μ₀ θHat hse hγ0 hγ1)

/-- Increasing the nominal error level from `γ₁` to `γ₂` (with `0 ≤ se` and `0 < γ₁ ≤ γ₂ < 2`,
corresponding to decreasing nominal confidence from `1 - γ₁` to `1 - γ₂`) shrinks the pivotal
confidence interval: `pivotalConfInterval μ₀ θHat se γ₂ ⊆ pivotalConfInterval μ₀ θHat se γ₁`. -/
theorem pivotalConfInterval_subset_of_le (μ₀ : Measure ℝ) (θHat : ℝ) {se γ₁ γ₂ : ℝ}
    (hse : 0 ≤ se) (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 2) :
    pivotalConfInterval μ₀ θHat se γ₂ ⊆ pivotalConfInterval μ₀ θHat se γ₁ := by
  have hql : μ₀.quantile (1 - γ₂ / 2) ≤ μ₀.quantile (1 - γ₁ / 2) :=
    μ₀.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hqu : μ₀.quantile (γ₁ / 2) ≤ μ₀.quantile (γ₂ / 2) :=
    μ₀.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [pivotalConfInterval_def, pivotalConfInterval_def]
  exact Icc_subset_Icc
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hql hse) θHat)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hqu hse) θHat)

/-- **Exact coverage of the equitailed pivotal confidence interval**: if `(θHat ω - θ) / se ω` has
atomless law `μ₀` under `P` and `0 < se ω` everywhere, then for every `0 < γ ≤ 1`,
`P.real {ω | θ ∈ pivotalConfInterval μ₀ (θHat ω) (se ω) γ} = 1 - γ`. -/
theorem measureReal_mem_pivotalConfInterval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {θHat se : Ω → ℝ} {θ γ : ℝ} (hse : ∀ ω, 0 < se ω)
    (hpiv : HasLaw (fun ω ↦ (θHat ω - θ) / se ω) μ₀ P) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    P.real {ω | θ ∈ pivotalConfInterval μ₀ (θHat ω) (se ω) γ} = 1 - γ := by
  have hq : μ₀.quantile (γ / 2) ≤ μ₀.quantile (1 - γ / 2) :=
    μ₀.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hev : {ω | θ ∈ pivotalConfInterval μ₀ (θHat ω) (se ω) γ} =
      {ω | (θHat ω - θ) / se ω ∈ Icc (μ₀.quantile (γ / 2)) (μ₀.quantile (1 - γ / 2))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_pivotalConfInterval_iff,
      pivotalConfLower_def, pivotalConfUpper_def, mem_Icc,
      le_div_iff₀ (hse ω), div_le_iff₀ (hse ω), mul_comm _ (se ω)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hev, hpiv.measureReal_eq
    (p := fun x ↦ x ∈ Icc (μ₀.quantile (γ / 2)) (μ₀.quantile (1 - γ / 2))) measurableSet_Icc]
  change μ₀.real (Icc (μ₀.quantile (γ / 2)) (μ₀.quantile (1 - γ / 2))) = 1 - γ
  rw [← measureReal_congr Ioc_ae_eq_Icc, μ₀.measureReal_Ioc_eq_cdf_sub hq,
    μ₀.cdf_quantile_of_noAtoms (by linarith) (by linarith),
    μ₀.cdf_quantile_of_noAtoms (by linarith) (by linarith)]
  ring

/-- **Two-sided test–confidence interval duality**: for `0 < se`, `θ₀` lies outside the `(1 - α)`
pivotal confidence interval if and only if the equitailed two-sided test at level `α` rejects at
`t = (θHat - θ₀) / se`. -/
theorem notMem_pivotalConfInterval_iff_twoSidedReject (μ₀ : Measure ℝ) (θHat θ₀ : ℝ) {se α : ℝ}
    (hse : 0 < se) :
    θ₀ ∉ pivotalConfInterval μ₀ θHat se α ↔ twoSidedReject μ₀ α ((θHat - θ₀) / se) := by
  rw [mem_pivotalConfInterval_iff, not_and_or, not_le, not_le, or_comm,
    pivotalConfUpper_def, pivotalConfLower_def, twoSidedReject_iff,
    div_lt_iff₀ hse, lt_div_iff₀ hse, mul_comm _ se, mul_comm _ se]
  exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Directional upper-rejection CI duality**: for `0 < se`, `θ₀` lies strictly to the right of
the `(1 - α)` pivotal confidence interval (`pivotalConfUpper μ₀ θHat se α < θ₀`) if and only if
Kaiser's rule at `(θHat - θ₀) / se` rejects `θ ≥ θ₀` (`.rejectUpper`). -/
theorem pivotalConfUpper_lt_iff_kaiserRule_eq_rejectUpper (μ₀ : Measure ℝ) (θHat θ₀ : ℝ)
    {se α : ℝ} (hse : 0 < se) :
    pivotalConfUpper μ₀ θHat se α < θ₀ ↔ kaiserRule μ₀ α ((θHat - θ₀) / se) = .rejectUpper := by
  rw [pivotalConfUpper_def, kaiserRule_eq_rejectUpper_iff, div_lt_iff₀ hse, mul_comm _ se]
  constructor <;> intro h <;> linarith

/-- **Directional lower-rejection CI duality**: for `0 < se` and `0 < α < 1`, `θ₀` lies strictly to
the left of the `(1 - α)` pivotal confidence interval (`θ₀ < pivotalConfLower μ₀ θHat se α`) if and
only if Kaiser's rule at `(θHat - θ₀) / se` rejects `θ ≤ θ₀` (`.rejectLower`). -/
theorem lt_pivotalConfLower_iff_kaiserRule_eq_rejectLower (μ₀ : Measure ℝ) (θHat θ₀ : ℝ)
    {se α : ℝ} (hse : 0 < se) (hα0 : 0 < α) (hα1 : α < 1) :
    θ₀ < pivotalConfLower μ₀ θHat se α ↔ kaiserRule μ₀ α ((θHat - θ₀) / se) = .rejectLower := by
  rw [pivotalConfLower_def, kaiserRule_eq_rejectLower_iff hα0 hα1, lt_div_iff₀ hse, mul_comm _ se]
  constructor <;> intro h <;> linarith

/-- **Non-rejection CI duality**: for `0 < se`, `θ₀` belongs to the `(1 - α)` pivotal confidence
interval if and only if Kaiser's rule at `(θHat - θ₀) / se` makes no rejection (`.noReject`). -/
theorem mem_pivotalConfInterval_iff_kaiserRule_eq_noReject (μ₀ : Measure ℝ) (θHat θ₀ : ℝ)
    {se α : ℝ} (hse : 0 < se) :
    θ₀ ∈ pivotalConfInterval μ₀ θHat se α ↔ kaiserRule μ₀ α ((θHat - θ₀) / se) = .noReject := by
  rw [mem_pivotalConfInterval_iff, pivotalConfLower_def, pivotalConfUpper_def,
    kaiserRule_eq_noReject_iff, mem_Icc,
    le_div_iff₀ hse, div_le_iff₀ hse, mul_comm _ se, mul_comm _ se]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `0 < se`, `θ₀` lies strictly to the right of the `(1 - 2 * α)` pivotal confidence interval
if and only if the level-`α` one-sided left test rejects at `(θHat - θ₀) / se`. -/
theorem pivotalConfUpper_two_mul_lt_iff_oneSidedLeftReject (μ₀ : Measure ℝ) (θHat θ₀ : ℝ)
    {se α : ℝ} (hse : 0 < se) :
    pivotalConfUpper μ₀ θHat se (2 * α) < θ₀ ↔
      oneSidedLeftReject μ₀ α ((θHat - θ₀) / se) := by
  have h2 : 2 * α / 2 = α := by ring
  rw [pivotalConfUpper_def, h2, oneSidedLeftReject_iff, div_lt_iff₀ hse, mul_comm _ se]
  constructor <;> intro h <;> linarith

/-- For `0 < se`, `θ₀` lies strictly to the left of the `(1 - 2 * α)` pivotal confidence interval
if and only if the level-`α` one-sided right test rejects at `(θHat - θ₀) / se`. -/
theorem lt_pivotalConfLower_two_mul_iff_oneSidedRightReject (μ₀ : Measure ℝ) (θHat θ₀ : ℝ)
    {se α : ℝ} (hse : 0 < se) :
    θ₀ < pivotalConfLower μ₀ θHat se (2 * α) ↔
      oneSidedRightReject μ₀ α ((θHat - θ₀) / se) := by
  have h2 : 1 - 2 * α / 2 = 1 - α := by ring
  rw [pivotalConfLower_def, h2, oneSidedRightReject_iff, lt_div_iff₀ hse, mul_comm _ se]
  constructor <;> intro h <;> linarith

end PivotalConfidenceInterval

/-! ### 5. Concrete unit-variance Gaussian location witnesses -/

section GaussianLocationWitness

private lemma cdf_gaussianReal_one_anti :
    ∀ ⦃θ₁ θ₂ : ℝ⦄, θ₁ < θ₂ →
      ∀ x, cdf ((gaussianReal θ₂ 1).map id) x ≤ cdf ((gaussianReal θ₁ 1).map id) x := by
  intro θ₁ θ₂ hθ x
  rw [Measure.map_id, Measure.map_id,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ₂ one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ₁ one_ne_zero x]
  apply monotone_cdf (gaussianReal 0 1)
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- In the unit-variance Gaussian location model `θ ↦ gaussianReal θ 1` with `T = id`, Kaiser's
procedure has exact wrong-rejection probability `α` at the reference value `θ₀` for all
`0 < α < 1`. -/
theorem wrongRejectionProb_kaiserProc_gaussianReal_eq (θ₀ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    wrongRejectionProb (fun θ ↦ gaussianReal θ 1) (threeDecisionRejected θ₀)
      (kaiserProc (gaussianReal θ₀ 1) id α) θ₀ = α := by
  have : NullSingletonClass (gaussianReal θ₀ 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact wrongRejectionProb_kaiserProc_eq_null (fun θ ↦ gaussianReal θ 1) HasLaw.id hα0 hα1

/-- In the unit-variance Gaussian location model `θ ↦ gaussianReal θ 1` with `T = id`, Kaiser's
(1960) three-decision procedure is globally valid at every level `0 < α < 1`. -/
theorem isLevelValid_kaiserProc_gaussianReal (θ₀ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsLevelValid (fun θ ↦ gaussianReal θ 1) (threeDecisionRejected θ₀)
      (kaiserProc (gaussianReal θ₀ 1) id α) α :=
  isLevelValid_kaiserProc (fun θ ↦ gaussianReal θ 1) measurable_id HasLaw.id
    cdf_gaussianReal_one_anti hα0 hα1

/-- In the unit-variance Gaussian location model `θ ↦ gaussianReal θ 1` with `T = id`, Jones and
Tukey's (2000) three-decision procedure is valid at level `α` on `{θ₀}ᶜ` for all
`0 < α ≤ 1 / 2`. -/
theorem isLevelValidOn_compl_singleton_jonesTukeyProc_gaussianReal (θ₀ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    IsLevelValidOn (fun θ ↦ gaussianReal θ 1) (threeDecisionRejected θ₀)
      (jonesTukeyProc (gaussianReal θ₀ 1) id α) {θ₀}ᶜ α :=
  isLevelValidOn_compl_singleton_jonesTukeyProc (fun θ ↦ gaussianReal θ 1) measurable_id HasLaw.id
    cdf_gaussianReal_one_anti hα0 hα1

/-- In the unit-variance Gaussian location model `θ ↦ gaussianReal θ 1` with `T = id`, Jones and
Tukey's (2000) three-decision procedure fails global level-`α` validity on `ℝ` for every
`0 < α ≤ 1 / 2`. -/
theorem not_isLevelValid_jonesTukeyProc_gaussianReal (θ₀ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ¬IsLevelValid (fun θ ↦ gaussianReal θ 1) (threeDecisionRejected θ₀)
      (jonesTukeyProc (gaussianReal θ₀ 1) id α) α := by
  have : NullSingletonClass (gaussianReal θ₀ 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact not_isLevelValid_jonesTukeyProc (fun θ ↦ gaussianReal θ 1) HasLaw.id hα0 hα1

/-- In the unit-variance Gaussian location model `gaussianReal θ 1`, the equitailed `(1 - γ)`
pivotal confidence interval `pivotalConfInterval (gaussianReal 0 1) x 1 γ` covers `θ` with exact
probability `1 - γ` for all `0 < γ ≤ 1`. -/
theorem measureReal_mem_pivotalConfInterval_gaussianReal (θ : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (gaussianReal θ 1).real {x : ℝ | θ ∈ pivotalConfInterval (gaussianReal 0 1) x 1 γ} = 1 - γ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hpiv : HasLaw (fun x : ℝ ↦ (x - θ) / 1) (gaussianReal 0 1) (gaussianReal θ 1) := by
    simpa [div_one, sub_self] using gaussianReal_sub_const (HasLaw.id (μ := gaussianReal θ 1)) θ
  exact measureReal_mem_pivotalConfInterval (fun _ ↦ zero_lt_one) hpiv hγ0 hγ1

end GaussianLocationWitness

end Statistics

module

public import PaperLib.Probability.ConvexOrder.Coupling

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Auto-Calibration of Real-Valued Forecasts via Martingale Couplings

This module formalizes **auto-calibration** for real-valued predictive functionals `μ : χ → ℝ` of
a predictor `X : Ω → χ` targeting an integrable real response `Y : Ω → ℝ` on a finite measure
space `(Ω, m₀, P)`. Following the forecast-calibration literature (Schervish 1989; Krüger–Ziegel
2021; Gneiting–Resin 2023), `μ` is auto-calibrated (`PaperLib.Statistics.IsAutoCalibrated P X Y μ`)
when the forecast-response pair `(fun ω ↦ μ (X ω), Y)` forms a one-step random-variable martingale
coupling (`ProbabilityTheory.IsMartingaleCoupling`) under `P`, meaning `P` is a finite measure,
`μ ∘ X` is measurable, `μ ∘ X` and `Y` are integrable, and `P[Y | σ(μ ∘ X)] =ᵐ[P] μ ∘ X`.

## Main declarations

* `PaperLib.Statistics.IsAutoCalibrated`, `PaperLib.Statistics.isAutoCalibrated_def`,
  `PaperLib.Statistics.isAutoCalibrated_iff`,
  `PaperLib.Statistics.isAutoCalibrated_iff_forall_setIntegral_eq`:
  definition and σ-algebra / set-integral characterizations of auto-calibration.
* `PaperLib.Statistics.IsAutoCalibrated.globalBalance`,
  `PaperLib.Statistics.IsAutoCalibrated.setIntegral_fiber_eq`,
  `PaperLib.Statistics.IsAutoCalibrated.convexOrder_map`,
  `PaperLib.Statistics.IsAutoCalibrated.isConvexOrderLe_map`,
  `PaperLib.Statistics.IsAutoCalibrated.isCallConvexOrder_map`,
  `PaperLib.Statistics.IsAutoCalibrated.isMartingaleCouplingMeasure_map`: unconditional global
  balance, level-set fiber conditional mean identities, convex stochastic order dominance, and
  joint transport-plan martingale coupling bridges.
* `PaperLib.Statistics.isAutoCalibrated_of_condExp_le`,
  `PaperLib.Statistics.isAutoCalibrated_of_measurable_condExp`,
  `PaperLib.Statistics.isAutoCalibrated_condExp`: tower-property sufficiency from finer
  conditional expectations.
* `PaperLib.Statistics.isAutoCalibrated_of_finite_partition`,
  `PaperLib.Statistics.isAutoCalibrated_of_finite_range`,
  `PaperLib.Statistics.isAutoCalibrated_iff_of_finite_range`: finite-cell and finite-range criteria
  for step-function and empirical block regressors.
* `PaperLib.Statistics.isAutoCalibrated_const_expectation`,
  `PaperLib.Statistics.isAutoCalibrated_const_iff`,
  `PaperLib.Statistics.exists_isAutoCalibrated_nonconst`,
  `PaperLib.Statistics.exists_not_isAutoCalibrated_fin_two`:
  constant-regression calibration, non-constant nontrivial auto-calibration, and a binary
  separation witness satisfying global balance with positive variance while failing
  auto-calibration.

## References

* M. J. Schervish, *A General Method for Comparing Probability Assessors*, The Annals of
  Statistics (1989), doi:10.1214/aos/1176347398.
* M. J. Schervish, *Theory of Statistics*, Springer (1995), doi:10.1007/978-1-4612-4250-5.
* F. Krüger and J. F. Ziegel, *Generic Conditions for Forecast Dominance*, Journal of Business &
  Economic Statistics (2021), doi:10.1080/07350015.2020.1741376.
* T. Gneiting and J. Resin, *Regression diagnostics meets forecast evaluation: conditional
  calibration, reliability diagrams, and coefficient of determination*, Electronic Journal of
  Statistics (2023), doi:10.1214/23-ejs2180.
* Mario V. Wüthrich, Johanna Ziegel, *Isotonic Recalibration under a Low Signal-to-Noise Ratio*,
  arXiv:2301.02692 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace PaperLib.Statistics

/-! ### Definition and characterizations -/

section Definition

variable {Ω χ : Type*} [MeasurableSpace Ω]

/-- A real-valued forecast rule `μ : χ → ℝ` applied to predictors `X : Ω → χ` is
**auto-calibrated** for a response `Y : Ω → ℝ` under a finite measure `P` on `Ω` if the pair
`(fun ω ↦ μ (X ω), Y)` forms a random-variable one-step martingale coupling under `P`. -/
def IsAutoCalibrated (P : Measure Ω) (X : Ω → χ) (Y : Ω → ℝ) (μ : χ → ℝ) : Prop :=
  ProbabilityTheory.IsMartingaleCoupling (fun ω ↦ μ (X ω)) Y P

/-- Definitional unfolding of `PaperLib.Statistics.IsAutoCalibrated` to
`ProbabilityTheory.IsMartingaleCoupling`. -/
lemma isAutoCalibrated_def (P : Measure Ω) (X : Ω → χ) (Y : Ω → ℝ) (μ : χ → ℝ) :
    IsAutoCalibrated P X Y μ =
      ProbabilityTheory.IsMartingaleCoupling (fun ω ↦ μ (X ω)) Y P := by
  rfl

/-- Characterization of `PaperLib.Statistics.IsAutoCalibrated` in terms of finiteness of `P`,
measurability and integrability of `μ ∘ X`, integrability of `Y`, and the conditional-expectation
identity `P[Y | σ(μ ∘ X)] =ᵐ[P] μ ∘ X`. -/
lemma isAutoCalibrated_iff {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ} :
    IsAutoCalibrated P X Y μ ↔
      IsFiniteMeasure P ∧ Measurable (fun ω ↦ μ (X ω)) ∧
        Integrable (fun ω ↦ μ (X ω)) P ∧ Integrable Y P ∧
        P[Y | MeasurableSpace.comap (fun ω ↦ μ (X ω)) inferInstance] =ᵐ[P]
          fun ω ↦ μ (X ω) := by
  exact ProbabilityTheory.isMartingaleCoupling_iff

/-- Characterization of `PaperLib.Statistics.IsAutoCalibrated` via equality of set integrals over
all measurable forecast preimages `(fun ω ↦ μ (X ω)) ⁻¹' s`. -/
theorem isAutoCalibrated_iff_forall_setIntegral_eq {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ}
    {μ : χ → ℝ} :
    IsAutoCalibrated P X Y μ ↔
      IsFiniteMeasure P ∧ Measurable (fun ω ↦ μ (X ω)) ∧
        Integrable (fun ω ↦ μ (X ω)) P ∧ Integrable Y P ∧
        ∀ s : Set ℝ, MeasurableSet s →
          ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, μ (X ω) ∂P =
            ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, Y ω ∂P := by
  exact ProbabilityTheory.isMartingaleCoupling_iff_forall_setIntegral_eq

end Definition

/-! ### Accessors, global balance, fiber integrals, and convex-order bridges -/

section CoreProperties

variable {Ω χ : Type*} [MeasurableSpace Ω]

/-- View an auto-calibrated forecast as a random-variable martingale coupling
`ProbabilityTheory.IsMartingaleCoupling (fun ω ↦ μ (X ω)) Y P`. -/
lemma IsAutoCalibrated.isMartingaleCoupling {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) :
    ProbabilityTheory.IsMartingaleCoupling (fun ω ↦ μ (X ω)) Y P := by
  exact h

/-- The ambient measure of an auto-calibrated forecast is finite. -/
lemma IsAutoCalibrated.isFiniteMeasure {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) : IsFiniteMeasure P :=
  h.isMartingaleCoupling.isFiniteMeasure

/-- The composite forecast random variable `ω ↦ μ (X ω)` is measurable. -/
lemma IsAutoCalibrated.measurable_comp {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) : Measurable (fun ω ↦ μ (X ω)) :=
  h.isMartingaleCoupling.measurable_left

/-- The composite forecast random variable `ω ↦ μ (X ω)` is integrable under `P`. -/
lemma IsAutoCalibrated.integrable_comp {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) : Integrable (fun ω ↦ μ (X ω)) P :=
  h.isMartingaleCoupling.integrable_left

/-- The response random variable `Y` is integrable under `P`. -/
lemma IsAutoCalibrated.integrable_response {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) : Integrable Y P :=
  h.isMartingaleCoupling.integrable_right

/-- Almost-everywhere conditional-expectation identity `P[Y | σ(μ ∘ X)] =ᵐ[P] μ ∘ X`. -/
lemma IsAutoCalibrated.condExp_ae_eq {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) :
    P[Y | MeasurableSpace.comap (fun ω ↦ μ (X ω)) inferInstance] =ᵐ[P] fun ω ↦ μ (X ω) :=
  h.isMartingaleCoupling.condExp_ae_eq

/-- Under auto-calibration, `μ ∘ X` and `Y` have equal set integrals over every measurable
forecast preimage `(fun ω ↦ μ (X ω)) ⁻¹' s`. -/
theorem IsAutoCalibrated.setIntegral_eq {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, μ (X ω) ∂P =
      ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, Y ω ∂P :=
  h.isMartingaleCoupling.setIntegral_eq hs

/-- **Global balance (unconditional calibration)**: every auto-calibrated forecast satisfies
`∫ ω, μ (X ω) ∂P = ∫ ω, Y ω ∂P`. -/
theorem IsAutoCalibrated.globalBalance {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) :
    ∫ ω, μ (X ω) ∂P = ∫ ω, Y ω ∂P :=
  h.isMartingaleCoupling.integral_eq

/-- **Fiber conditional mean identity**: for every level `c : ℝ`, the set integral of `Y` over
the forecast fiber `(fun ω ↦ μ (X ω)) ⁻¹' {c}` equals `c * (P ((fun ω ↦ μ (X ω)) ⁻¹' {c})).toReal`.
-/
theorem IsAutoCalibrated.setIntegral_fiber_eq {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) (c : ℝ) :
    ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' {c}, Y ω ∂P =
      c * (P ((fun ω ↦ μ (X ω)) ⁻¹' {c})).toReal := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  have hset := (h.setIntegral_eq (measurableSet_singleton c)).symm
  have hcongr :
      ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' {c}, μ (X ω) ∂P =
        ∫ _ in (fun ω ↦ μ (X ω)) ⁻¹' {c}, c ∂P := by
    refine setIntegral_congr_fun (h.measurable_comp (measurableSet_singleton c)) ?_
    intro ω hω
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hω
  rw [hset, hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]

/-- On a probability space, an auto-calibrated forecast law precedes the response law in the
continuous convex stochastic order `ProbabilityTheory.ConvexOrder`. -/
theorem IsAutoCalibrated.convexOrder_map {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ} (h : IsAutoCalibrated P X Y μ) :
    ProbabilityTheory.ConvexOrder (P.map fun ω ↦ μ (X ω)) (P.map Y) :=
  h.isMartingaleCoupling.convexOrder

/-- On a finite measure space, an auto-calibrated forecast law precedes the response law in
`ProbabilityTheory.IsConvexOrderLe`. -/
theorem IsAutoCalibrated.isConvexOrderLe_map {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) :
    ProbabilityTheory.IsConvexOrderLe (P.map fun ω ↦ μ (X ω)) (P.map Y) :=
  h.isMartingaleCoupling.isConvexOrderLe

/-- An auto-calibrated forecast law precedes the response law in the call-option convex order
`ProbabilityTheory.IsCallConvexOrder`. -/
theorem IsAutoCalibrated.isCallConvexOrder_map {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) :
    ProbabilityTheory.IsCallConvexOrder (P.map fun ω ↦ μ (X ω)) (P.map Y) :=
  h.isMartingaleCoupling.isCallConvexOrder

/-- The joint pushforward law `P.map (fun ω ↦ (μ (X ω), Y ω))` of an auto-calibrated forecast
and response is a transport-plan martingale coupling between their marginal distributions. -/
theorem IsAutoCalibrated.isMartingaleCouplingMeasure_map {P : Measure Ω} {X : Ω → χ} {Y : Ω → ℝ}
    {μ : χ → ℝ} (h : IsAutoCalibrated P X Y μ) :
    ProbabilityTheory.IsMartingaleCouplingMeasure (P.map fun ω ↦ (μ (X ω), Y ω))
      (P.map fun ω ↦ μ (X ω)) (P.map Y) :=
  h.isMartingaleCoupling.isMartingaleCouplingMeasure_map

/-- Any measurable, integrable forecast `ω ↦ μ (X ω)` is auto-calibrated when targeting itself. -/
theorem isAutoCalibrated_self {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → χ) (μ : χ → ℝ)
    (hmeas : Measurable (fun ω ↦ μ (X ω))) (hint : Integrable (fun ω ↦ μ (X ω)) P) :
    IsAutoCalibrated P X (fun ω ↦ μ (X ω)) μ := by
  exact ProbabilityTheory.isMartingaleCoupling_self hmeas hint

/-- Auto-calibration is preserved under `P`-almost-everywhere modifications of an integrable
response. -/
theorem IsAutoCalibrated.congr_right_ae {P : Measure Ω} {X : Ω → χ} {Y Y' : Ω → ℝ} {μ : χ → ℝ}
    (h : IsAutoCalibrated P X Y μ) (hY' : Integrable Y' P) (h_ae : Y =ᵐ[P] Y') :
    IsAutoCalibrated P X Y' μ := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  refine isAutoCalibrated_iff.mpr
    ⟨inferInstance, h.measurable_comp, h.integrable_comp, hY', ?_⟩
  exact (condExp_congr_ae h_ae.symm).trans h.condExp_ae_eq

end CoreProperties

/-! ### Tower property from finer conditional expectations -/

section TowerProperty

/-- **Tower criterion for auto-calibration**: if `P` is finite, `μ ∘ X` is measurable, `Y` is
integrable, the σ-algebra generated by `μ ∘ X` is contained in a sub-σ-algebra `m ≤ m₀`, and
`μ ∘ X =ᵐ[P] P[Y | m]`, then `μ` is auto-calibrated. -/
theorem isAutoCalibrated_of_condExp_le {Ω χ : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (hmeas : Measurable (fun ω ↦ μ (X ω))) (hY : Integrable Y P)
    (hcomap : MeasurableSpace.comap (fun ω ↦ μ (X ω)) inferInstance ≤ m)
    (hm : m ≤ m₀) (hcond : (fun ω ↦ μ (X ω)) =ᵐ[P] P[Y | m]) :
    IsAutoCalibrated P X Y μ := by
  have hint_comp : Integrable (fun ω ↦ μ (X ω)) P := integrable_condExp.congr hcond.symm
  refine isAutoCalibrated_iff_forall_setIntegral_eq.mpr
    ⟨inferInstance, hmeas, hint_comp, hY, fun s hs ↦ ?_⟩
  have hpre_m : MeasurableSet[m] ((fun ω ↦ μ (X ω)) ⁻¹' s) := hcomap _ ⟨s, hs, rfl⟩
  calc ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, μ (X ω) ∂P
      = ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, P[Y | m] ω ∂P :=
        setIntegral_congr_ae (hmeas hs) (hcond.mono fun _ hω _ ↦ hω)
    _ = ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' s, Y ω ∂P :=
        setIntegral_condExp hm hY hpre_m

/-- **Sub-σ-algebra criterion for auto-calibration**: if `μ ∘ X` is `m`-measurable for a
sub-σ-algebra `m ≤ m₀` and agrees `P`-almost surely with `P[Y | m]`, then `μ` is auto-calibrated.
-/
theorem isAutoCalibrated_of_measurable_condExp {Ω χ : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ} (hm : m ≤ m₀) (hY : Integrable Y P)
    (hmeas_m : Measurable[m] (fun ω ↦ μ (X ω)))
    (hcond : (fun ω ↦ μ (X ω)) =ᵐ[P] P[Y | m]) :
    IsAutoCalibrated P X Y μ :=
  isAutoCalibrated_of_condExp_le (hmeas_m.mono hm le_rfl) hY
    (measurable_iff_comap_le.mp hmeas_m) hm hcond

/-- Any conditional expectation `P[Y | m]` (with `m ≤ m₀` and integrable `Y`) is auto-calibrated
as a predictor for `Y` via `id`. -/
theorem isAutoCalibrated_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ m₀) {Y : Ω → ℝ} (hY : Integrable Y P) :
    IsAutoCalibrated P (P[Y | m]) Y id :=
  isAutoCalibrated_of_measurable_condExp hm hY stronglyMeasurable_condExp.measurable
    EventuallyEq.rfl

end TowerProperty

/-! ### Finite-partition and finite-range criteria -/

section FinitePartition

/-- **Finite-partition criterion for auto-calibration**: if `Ω` is partitioned into finitely many
pairwise disjoint measurable cells `A : I → Set Ω` on each of which `μ ∘ X` takes constant value
`v i` and the cell integral of `Y` equals `v i * (P (A i)).toReal`, then `μ` is auto-calibrated
(even when distinct cells share the same forecast value `v i = v j`). -/
theorem isAutoCalibrated_of_finite_partition {Ω χ I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (hY : Integrable Y P) (A : I → Set Ω) (v : I → ℝ)
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hA_cover : ⋃ i, A i = Set.univ)
    (hconst : ∀ i, ∀ ω ∈ A i, μ (X ω) = v i)
    (hint : ∀ i, ∫ ω in A i, Y ω ∂P = v i * (P (A i)).toReal) :
    IsAutoCalibrated P X Y μ := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hpre_eq : ∀ s : Set ℝ,
      (fun ω ↦ μ (X ω)) ⁻¹' s = ⋃ i ∈ Finset.univ.filter (fun i ↦ v i ∈ s), A i := by
    intro s
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hωs
      have hω_univ : ω ∈ ⋃ i, A i := by rw [hA_cover]; trivial
      rcases Set.mem_iUnion.mp hω_univ with ⟨i, hi⟩
      exact ⟨i, hconst i ω hi ▸ hωs, hi⟩
    · rintro ⟨i, hvis, hi⟩
      rwa [hconst i ω hi]
  have hmeas : Measurable (fun ω ↦ μ (X ω)) := by
    intro s _
    rw [hpre_eq s]
    exact Finset.measurableSet_biUnion _ fun i _ ↦ hA_meas i
  have hbound : ∀ ω, ‖μ (X ω)‖ ≤ ∑ i : I, ‖v i‖ := by
    intro ω
    have hω_univ : ω ∈ ⋃ i, A i := by rw [hA_cover]; trivial
    rcases Set.mem_iUnion.mp hω_univ with ⟨i, hi⟩
    rw [hconst i ω hi]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)
  have hint_comp : Integrable (fun ω ↦ μ (X ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable (∑ i : I, ‖v i‖) (ae_of_all P hbound)
  refine isAutoCalibrated_iff_forall_setIntegral_eq.mpr
    ⟨inferInstance, hmeas, hint_comp, hY, fun s _ ↦ ?_⟩
  let J : Finset I := Finset.univ.filter (fun i ↦ v i ∈ s)
  have hdisj_J : Set.PairwiseDisjoint (↑J : Set I) A := fun _ _ _ _ hij ↦ hA_disj hij
  rw [hpre_eq s]
  rw [integral_biUnion_finset J (fun i _ ↦ hA_meas i) hdisj_J
      (fun _ _ ↦ hint_comp.integrableOn),
    integral_biUnion_finset J (fun i _ ↦ hA_meas i) hdisj_J
      (fun _ _ ↦ hY.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : ∫ ω in A i, μ (X ω) ∂P = ∫ _ in A i, v i ∂P :=
    setIntegral_congr_fun (hA_meas i) (fun ω hω ↦ hconst i ω hω)
  rw [hcell, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm, hint i]

/-- **Finite-range criterion for auto-calibration**: if `P` is finite, `μ ∘ X` is measurable
with finite range, `Y` is integrable, and every value `c ∈ Set.range (fun ω ↦ μ (X ω))` satisfies
the fiber integral identity `∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' {c}, Y ω ∂P = c * (P _).toReal`,
then `μ` is auto-calibrated. -/
theorem isAutoCalibrated_of_finite_range {Ω χ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (hmeas : Measurable (fun ω ↦ μ (X ω))) (hY : Integrable Y P)
    (hfin : (Set.range (fun ω ↦ μ (X ω))).Finite)
    (hfiber : ∀ c ∈ Set.range (fun ω ↦ μ (X ω)),
      ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' {c}, Y ω ∂P =
        c * (P ((fun ω ↦ μ (X ω)) ⁻¹' {c})).toReal) :
    IsAutoCalibrated P X Y μ := by
  have : Finite (Set.range (fun ω ↦ μ (X ω))) := hfin
  refine isAutoCalibrated_of_finite_partition hY
    (fun c : Set.range (fun ω ↦ μ (X ω)) ↦ (fun ω ↦ μ (X ω)) ⁻¹' {c.val})
    (fun c : Set.range (fun ω ↦ μ (X ω)) ↦ c.val)
    (fun c ↦ hmeas (measurableSet_singleton c.val)) ?_ ?_ ?_ ?_
  · intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext
    exact (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨⟨μ (X ω), ⟨ω, rfl⟩⟩, rfl⟩
  · intro c ω hω
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hω
  · intro c
    exact hfiber c.val c.property

/-- For a measurable forecast `μ ∘ X` with finite range and an integrable response `Y` on a
finite measure space, auto-calibration is equivalent to the fiberwise conditional-mean identity on
`Set.range (fun ω ↦ μ (X ω))`. -/
theorem isAutoCalibrated_iff_of_finite_range {Ω χ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → χ} {Y : Ω → ℝ} {μ : χ → ℝ}
    (hmeas : Measurable (fun ω ↦ μ (X ω))) (hY : Integrable Y P)
    (hfin : (Set.range (fun ω ↦ μ (X ω))).Finite) :
    IsAutoCalibrated P X Y μ ↔
      ∀ c ∈ Set.range (fun ω ↦ μ (X ω)),
        ∫ ω in (fun ω ↦ μ (X ω)) ⁻¹' {c}, Y ω ∂P =
          c * (P ((fun ω ↦ μ (X ω)) ⁻¹' {c})).toReal :=
  ⟨fun h c _ ↦ h.setIntegral_fiber_eq c,
    fun hfiber ↦ isAutoCalibrated_of_finite_range hmeas hY hfin hfiber⟩

end FinitePartition

/-! ### Constant calibration, non-vacuity, and sharpness witnesses -/

section Witnesses

/-- On a probability space `(Ω, P)`, the constant regression function `fun _ ↦ ∫ ω, Y ω ∂P` is
auto-calibrated for any predictor `X` and integrable response `Y`. -/
theorem isAutoCalibrated_const_expectation {Ω χ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → χ) {Y : Ω → ℝ}
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y (fun _ ↦ ∫ ω, Y ω ∂P) := by
  let c : ℝ := ∫ ω, Y ω ∂P
  refine isAutoCalibrated_iff_forall_setIntegral_eq.mpr
    ⟨inferInstance, measurable_const, integrable_const c, hY, fun s _ ↦ ?_⟩
  by_cases hcs : c ∈ s
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' s = Set.univ := Set.preimage_const_of_mem hcs
    rw [hpre, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' s = ∅ := Set.preimage_const_of_notMem hcs
    change ∫ _ in (fun _ : Ω ↦ c) ⁻¹' s, c ∂P = ∫ ω in (fun _ : Ω ↦ c) ⁻¹' s, Y ω ∂P
    rw [hpre]
    simp

/-- On a probability space `(Ω, P)` with integrable response `Y`, a constant forecast rule
`fun _ ↦ c` is auto-calibrated if and only if `c = ∫ ω, Y ω ∂P`. -/
theorem isAutoCalibrated_const_iff {Ω χ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → χ) {Y : Ω → ℝ}
    (hY : Integrable Y P) (c : ℝ) :
    IsAutoCalibrated P X Y (fun _ ↦ c) ↔ c = ∫ ω, Y ω ∂P := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hc ▸ isAutoCalibrated_const_expectation X hY⟩
  have hbal := h.globalBalance
  simpa [integral_const, probReal_univ, smul_eq_mul] using hbal

private noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private lemma integral_uniformFinMeasure {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∫ k, f k ∂(uniformFinMeasure n) = (n : ℝ)⁻¹ * ∑ k : Fin n, f k := by
  have : IsProbabilityMeasure (uniformFinMeasure n) :=
    isProbabilityMeasure_uniformFinMeasure n
  rw [uniformFinMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  simp [integral_fintype, Measure.real_def]

private lemma setIntegral_uniformFinMeasure {n : ℕ} [NeZero n] (s : Set (Fin n))
    (f : Fin n → ℝ) :
    ∫ k in s, f k ∂(uniformFinMeasure n) = (n : ℝ)⁻¹ * ∑ k : Fin n, s.indicator f k := by
  rw [← integral_indicator (.of_discrete), integral_uniformFinMeasure]

private lemma uniformFinMeasure_apply_toReal {n : ℕ} [NeZero n] (s : Set (Fin n)) :
    (uniformFinMeasure n s).toReal =
      (n : ℝ)⁻¹ * ∑ k : Fin n, s.indicator (fun _ ↦ (1 : ℝ)) k := by
  have : IsProbabilityMeasure (uniformFinMeasure n) :=
    isProbabilityMeasure_uniformFinMeasure n
  rw [← setIntegral_uniformFinMeasure s (fun _ ↦ 1), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def]

/-- **Non-trivial non-vacuity witness**: there exists a probability space on `Fin 4` with a
non-constant forecast `μ ∘ X` that differs everywhere from `Y` yet is auto-calibrated. -/
theorem exists_isAutoCalibrated_nonconst :
    ∃ (P : Measure (Fin 4)) (X : Fin 4 → Fin 2) (Y : Fin 4 → ℝ) (μ : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∃ ω₁ ω₂, μ (X ω₁) ≠ μ (X ω₂)) ∧
      (∀ ω, μ (X ω) ≠ Y ω) ∧
      IsAutoCalibrated P X Y μ := by
  let P : Measure (Fin 4) := uniformFinMeasure 4
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure 4
  let X : Fin 4 → Fin 2 := fun k ↦ if k.val < 2 then 0 else 1
  let Y : Fin 4 → ℝ := fun k ↦ if k = 0 then -1 else if k = 3 then 3 else 1
  let μ : Fin 2 → ℝ := fun b ↦ if b = 0 then 0 else 2
  refine ⟨P, X, Y, μ, hP, ⟨0, 2, by norm_num [X, μ]⟩, ?_, ?_⟩
  · intro ω
    fin_cases ω <;> simp [X, Y, μ]
  · let A : Fin 2 → Set (Fin 4) := fun b ↦ X ⁻¹' {b}
    refine isAutoCalibrated_of_finite_partition .of_finite A μ
      (fun _ ↦ .of_discrete) ?_ ?_ ?_ ?_
    · intro i j hij
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hij ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    · ext ω
      simp [A]
    · intro i ω hω
      have hx : X ω = i := hω
      rw [hx]
    · intro i
      rw [setIntegral_uniformFinMeasure, uniformFinMeasure_apply_toReal]
      fin_cases i <;> simp [A, X, Y, μ, Fin.sum_univ_four]; norm_num

/-- **Binary separation witness**: on `Fin 2`, there exist a probability measure `P`, predictor
`X`, response `Y`, and forecast rule `μ` such that both `μ ∘ X` and `Y` have strictly positive
variance and satisfy global balance `∫ ω, μ (X ω) ∂P = ∫ ω, Y ω ∂P`, yet `μ` is not
auto-calibrated. -/
theorem exists_not_isAutoCalibrated_fin_two :
    ∃ (P : Measure (Fin 2)) (X : Fin 2 → Fin 2) (Y : Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      μ (X 0) ≠ μ (X 1) ∧ Y 0 ≠ Y 1 ∧
      0 < ∫ ω, (μ (X ω) - ∫ ω', μ (X ω') ∂P) ^ 2 ∂P ∧
      0 < ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P ∧
      ∫ ω, μ (X ω) ∂P = ∫ ω, Y ω ∂P ∧
      ¬ IsAutoCalibrated P X Y μ := by
  let P : Measure (Fin 2) := uniformFinMeasure 2
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure 2
  let X : Fin 2 → Fin 2 := id
  let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨P, X, Y, μ, hP, by norm_num [X, μ], by norm_num [Y], ?_, ?_, ?_, ?_⟩
  · simp [P, integral_uniformFinMeasure, Fin.sum_univ_two, X, μ]
    norm_num
  · simp [P, integral_uniformFinMeasure, Fin.sum_univ_two, Y]
    norm_num
  · simp [P, integral_uniformFinMeasure, Fin.sum_univ_two, X, Y, μ]
  · intro hcal
    have hfib := hcal.setIntegral_fiber_eq 1
    have hpre : (fun ω ↦ μ (X ω)) ⁻¹' {1} = {(0 : Fin 2)} := by
      ext ω
      fin_cases ω <;> simp [X, μ]
    rw [hpre, setIntegral_uniformFinMeasure, uniformFinMeasure_apply_toReal] at hfib
    simp [Y] at hfib

end Witnesses

end PaperLib.Statistics

end

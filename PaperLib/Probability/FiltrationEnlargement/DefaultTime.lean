/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.FiltrationEnlargement.Decoupling
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Hazard
import TauCeti.Probability.Martingale.WithDensity

/-!
# Default Times, Progressive Enlargement, and Conditional Default Densities

This module develops the filtration-enlargement calculus for a nonnegative random time
`τ : Ω → ℝ≥0` (such as a credit default time) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Default indicator process, default filtration, and progressive enlargement**:
   `PaperLib.Probability.defaultIndicator`, `PaperLib.Probability.defaultFiltration`,
   `PaperLib.Probability.progressiveEnlargement`, pathwise monotonicity, càdlàg regularity,
   bounded variation, single unit jump at `τ ω`, stopping-time measurability of `τ`, and immersion
   and strong-orthogonality corollaries under independence.
2. **Compensated default process, conditional survival, and conditional default densities**:
   `PaperLib.Probability.compensatedDefaultProcess`,
   `PaperLib.Probability.conditionalTailSurvival`,
   `PaperLib.Probability.conditionalSurvival`, `PaperLib.Probability.hazardIntensity`,
   `PaperLib.Probability.HasConditionalDefaultDensity` (requiring `ℱ t`-strong measurability,
   nonnegativity, integrability on `(t, T]`, right-continuity on `[t, T)`, and the exact
   subinterval tail decomposition for all `s ∈ [t, T]`), Borel conditional density identity,
   non-atomicity on `(t, T]`, a.e. uniqueness of the density and hazard intensity on `[0, T)`,
   unconditional density-hazard bridge, and `Exp(1)` tail-term sharpness
   (`PaperLib.Probability.exists_exponential_tail_ne_zero`).
3. **Jacod density ratio and martingale transfer**:
   `PaperLib.Probability.jacodDensityRatio`, positivity/scaling API, and density-weighted martingale
   transfer under progressive enlargement.
4. **Non-vacuity and sharpness witnesses** on `Fin 2 → Bool`, `Unit`, and `Exp(1)`.

## Main declarations

* `PaperLib.Probability.defaultIndicator`, `defaultIndicator_def`, `defaultIndicator_of_le`,
  `defaultIndicator_of_lt`, `defaultIndicator_nonneg`, `defaultIndicator_le_one`,
  `defaultIndicator_eq_indicator`, `monotone_defaultIndicator`,
  `boundedVariationOn_defaultIndicator`, `isCadlag_defaultIndicator`,
  `leftLimProcess_defaultIndicator_of_pos_of_le`, `leftLimProcess_defaultIndicator_of_lt`,
  `jumpProcess_defaultIndicator_eq_one`, `jumpProcess_defaultIndicator_of_ne`,
  `jumpProcess_defaultIndicator_eq_ite`.
* `PaperLib.Probability.defaultFiltration`, `defaultFiltration_def`, `defaultFiltration_apply`,
  `stronglyMeasurable_defaultIndicator`, `stronglyAdapted_defaultIndicator`,
  `measurableSet_defaultFiltration_le`, `isStoppingTime_defaultTime`,
  `defaultFiltration_le_of_isStoppingTime`, `PaperLib.Probability.progressiveEnlargement`,
  `progressiveEnlargement_def`, `progressiveEnlargement_apply`, `le_progressiveEnlargement_left`,
  `defaultFiltration_le_progressiveEnlargement`, `isStoppingTime_progressiveEnlargement`,
  `progressiveEnlargement_le_of_isStoppingTime`, `isImmersed_progressiveEnlargement_left_of_indep`,
  `isImmersed_progressiveEnlargement_right_of_indep`,
  `isStronglyOrthogonalMartingales_sup_of_indep`,
  `isStronglyOrthogonalMartingales_progressiveEnlargement_of_indep`.
* `PaperLib.Probability.compensatedDefaultProcess`, `compensatedDefaultProcess_def`,
  `compensatedDefaultProcess_of_lt`, `compensatedDefaultProcess_of_le`,
  `compensatedDefaultProcess_zero`, `PaperLib.Probability.conditionalTailSurvival`,
  `conditionalTailSurvival_def`, `conditionalSurvival`, `conditionalSurvival_def`,
  `conditionalSurvival_eq_tail`, `conditionalTailSurvival_ae_nonneg`,
  `conditionalTailSurvival_ae_le_one`, `conditionalSurvival_ae_nonneg`,
  `conditionalSurvival_ae_le_one`.
* `PaperLib.Probability.hazardIntensity`, `hazardIntensity_def`, `hazardIntensity_nonneg`,
  `hazardIntensity_mul_survival`, `PaperLib.Probability.HasConditionalDefaultDensity`,
  `hasConditionalDefaultDensity_iff`, `HasConditionalDefaultDensity.integral_Ioc_ae_eq_sub`,
  `HasConditionalDefaultDensity.integral_Ioc_ae_le_survival`,
  `HasConditionalDefaultDensity.integral_Ioc_ae_eq_condExp`,
  `HasConditionalDefaultDensity.integral_borel_ae_eq_condExp`,
  `HasConditionalDefaultDensity.measure_eq_singleton_zero`,
  `HasConditionalDefaultDensity.tendsto_integral_div_eq`,
  `HasConditionalDefaultDensity.ae_eq_of_eq`, `HasConditionalDefaultDensity.hazardIntensity_ae_eq`,
  `one_sub_cdf_eq_integral_Ioc_add_of_eq_withDensity`,
  `one_sub_cdf_eq_exp_neg_integral_hazard_and_tail_of_eq_withDensity`,
  `exists_exponential_tail_ne_zero`, `hasConditionalDefaultDensity_expOne_bot`.
* `PaperLib.Probability.jacodDensityRatio`, `jacodDensityRatio_def`, `jacodDensityRatio_zero`,
  `jacodDensityRatio_nonneg`, `jacodDensityRatio_mul_base`,
  `martingale_progressiveEnlargement_withDensity_iff`,
  `martingale_progressiveEnlargement_withDensity_iff_jacodDensityRatio`.
* `PaperLib.Probability.exists_progressiveEnlargement_immersed_and_stronglyOrthogonal`,
  `PaperLib.Probability.exists_defaultTime_not_isImmersed_enlargement`.

## References

* A. Aksamit and M. Jeanblanc, *Enlargement of Filtration with Finance in View*, Springer, 2017
  (`doi:10.1007/978-3-319-41255-9`).
* M. Jeanblanc and Y. Le Cam, *Progressive enlargement of filtrations with initial times*,
  *Stochastic Processes and their Applications* 119 (2009), 2523–2543
  (`doi:10.1016/j.spa.2008.12.009`).
* H. Pham, *Stochastic control under progressive enlargement of filtrations and applications to
  multiple defaults risk management*, *Stochastic Processes and their Applications* 120 (2010),
  1795–1820 (`doi:10.1016/j.spa.2010.05.003`).
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005
  (`doi:10.1007/978-3-662-10061-5`).
-/

public section

noncomputable section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PaperLib.Probability

/-! ### 1. Default indicator process, default filtration, and progressive enlargement -/

section DefaultIndicator

variable {Ω : Type*}

/-- The default indicator process `H_t(ω) = 1_{τ(ω) ≤ t}` of a nonnegative random time
`τ : Ω → ℝ≥0`. -/
def defaultIndicator (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if τ ω ≤ t then 1 else 0

/-- Definitional expansion of `defaultIndicator`. -/
theorem defaultIndicator_def (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    defaultIndicator τ t ω = if τ ω ≤ t then 1 else 0 := by rfl

@[simp, grind =]
theorem defaultIndicator_of_le {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : τ ω ≤ t) :
    defaultIndicator τ t ω = 1 := by
  simp [defaultIndicator_def, h]

@[simp, grind =]
theorem defaultIndicator_of_lt {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : t < τ ω) :
    defaultIndicator τ t ω = 0 := by
  simp [defaultIndicator_def, not_le.mpr h]

theorem defaultIndicator_nonneg (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 ≤ defaultIndicator τ t ω := by
  rw [defaultIndicator_def]; split_ifs <;> norm_num

theorem defaultIndicator_le_one (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    defaultIndicator τ t ω ≤ 1 := by
  rw [defaultIndicator_def]; split_ifs <;> norm_num

theorem defaultIndicator_eq_indicator (τ : Ω → ℝ≥0) (t : ℝ≥0) :
    defaultIndicator τ t = ({ω | τ ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω; by_cases h : τ ω ≤ t <;> simp [defaultIndicator_def, h]

/-- Every sample path `t ↦ defaultIndicator τ t ω` is nondecreasing. -/
theorem monotone_defaultIndicator (τ : Ω → ℝ≥0) (ω : Ω) :
    Monotone (fun t ↦ defaultIndicator τ t ω) := by
  intro s t hst
  dsimp only
  by_cases hs : τ ω ≤ s
  · rw [defaultIndicator_of_le hs, defaultIndicator_of_le (hs.trans hst)]
  · rw [defaultIndicator_of_lt (not_le.mp hs)]; exact defaultIndicator_nonneg τ t ω

/-- Every sample path `t ↦ defaultIndicator τ t ω` has bounded variation on any subset `s ⊆ ℝ≥0`. -/
theorem boundedVariationOn_defaultIndicator (τ : Ω → ℝ≥0) (ω : Ω) (s : Set ℝ≥0) :
    BoundedVariationOn (fun t ↦ defaultIndicator τ t ω) s :=
  ((monotone_defaultIndicator τ ω).monotoneOn s).boundedVariationOn (C := 1) fun t _ ↦ by
    rw [abs_of_nonneg (defaultIndicator_nonneg τ t ω)]; exact defaultIndicator_le_one τ t ω

/-- Every sample path `t ↦ defaultIndicator τ t ω` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_defaultIndicator (τ : Ω → ℝ≥0) (ω : Ω) :
    IsCadlag (fun t ↦ defaultIndicator τ t ω) where
  isRightContinuous t := by
    by_cases ht : τ ω ≤ t
    · rw [ContinuousWithinAt, defaultIndicator_of_le ht]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (defaultIndicator_of_le (ht.trans hu.le)).symm
    · rw [ContinuousWithinAt, defaultIndicator_of_lt (not_le.mp ht)]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (not_le.mp ht))] with u hu
      exact (defaultIndicator_of_lt hu).symm
  tendsto_nhdsLT t := by
    by_cases ht : t ≤ τ ω
    · refine ⟨0, Filter.Tendsto.congr' ?_ tendsto_const_nhds⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (defaultIndicator_of_lt (lt_of_lt_of_le hu ht)).symm
    · refine ⟨1, Filter.Tendsto.congr' ?_ tendsto_const_nhds⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds (not_le.mp ht))] with u hu
      exact (defaultIndicator_of_le hu.le).symm

/-- For `0 < t ≤ τ ω`, the left limit of `defaultIndicator τ` at `t` is `0`. -/
theorem leftLimProcess_defaultIndicator_of_pos_of_le {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht0 : 0 < t) (ht : t ≤ τ ω) :
    leftLimProcess (defaultIndicator τ) t ω = 0 := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  rw [leftLimProcess_apply]
  refine leftLim_eq_of_tendsto ?_
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (defaultIndicator_of_lt (lt_of_lt_of_le hu ht)).symm

/-- For `τ ω < t`, the left limit of `defaultIndicator τ` at `t` is `1`. -/
theorem leftLimProcess_defaultIndicator_of_lt {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (ht : τ ω < t) :
    leftLimProcess (defaultIndicator τ) t ω = 1 := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨τ ω, ht⟩
  rw [leftLimProcess_apply]
  refine leftLim_eq_of_tendsto ?_
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)] with u hu
  exact (defaultIndicator_of_le hu.le).symm

/-- For strictly positive default time `0 < τ ω`, the default indicator has a unit jump at
`t = τ ω`. -/
theorem jumpProcess_defaultIndicator_eq_one {τ : Ω → ℝ≥0} {ω : Ω} (hpos : 0 < τ ω) :
    jumpProcess (defaultIndicator τ) (τ ω) ω = 1 := by
  rw [jumpProcess_apply, defaultIndicator_of_le le_rfl,
    leftLimProcess_defaultIndicator_of_pos_of_le hpos le_rfl, sub_zero]

/-- At every time `t ≠ τ ω`, the jump of `defaultIndicator τ` vanishes. -/
theorem jumpProcess_defaultIndicator_of_ne {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (hne : t ≠ τ ω) :
    jumpProcess (defaultIndicator τ) t ω = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases ht0 : t = 0
    · subst ht0; exact jumpProcess_bot (defaultIndicator τ) ω
    · rw [jumpProcess_apply, defaultIndicator_of_lt hlt,
        leftLimProcess_defaultIndicator_of_pos_of_le (pos_iff_ne_zero.mpr ht0) hlt.le, sub_self]
  · rw [jumpProcess_apply, defaultIndicator_of_le hgt.le,
      leftLimProcess_defaultIndicator_of_lt hgt, sub_self]

/-- Single-jump characterization: when `0 < τ ω`, `ΔH_t(ω) = 1` if `t = τ ω` and `0` otherwise. -/
theorem jumpProcess_defaultIndicator_eq_ite {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (hpos : 0 < τ ω) :
    jumpProcess (defaultIndicator τ) t ω = if t = τ ω then 1 else 0 := by
  by_cases h : t = τ ω
  · subst h; rw [ite_eq_left rfl, jumpProcess_defaultIndicator_eq_one hpos]
  · rw [ite_eq_right h, jumpProcess_defaultIndicator_of_ne h]

end DefaultIndicator

section DefaultFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Measurability of `defaultIndicator τ t` when `τ` is `mΩ`-measurable. -/
theorem stronglyMeasurable_defaultIndicator {τ : Ω → ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0) :
    StronglyMeasurable (defaultIndicator τ t) := by
  rw [defaultIndicator_eq_indicator]
  exact stronglyMeasurable_const.indicator (hτ measurableSet_Iic)

/-- The natural default filtration `ℋ^τ_t = σ(H_s : s ≤ t)` generated by `defaultIndicator τ`. -/
def defaultFiltration {τ : Ω → ℝ≥0} (hτ : Measurable τ) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (defaultIndicator τ) (stronglyMeasurable_defaultIndicator hτ)

/-- Definitional expansion of `defaultFiltration`. -/
theorem defaultFiltration_def {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    defaultFiltration hτ =
      Filtration.natural (defaultIndicator τ) (stronglyMeasurable_defaultIndicator hτ) := by rfl

@[simp, grind =]
theorem defaultFiltration_apply {τ : Ω → ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0) :
    defaultFiltration hτ t =
      ⨆ s ≤ t, MeasurableSpace.comap (defaultIndicator τ s) inferInstance := by rfl

/-- `defaultIndicator τ` is strongly adapted to `defaultFiltration hτ`. -/
theorem stronglyAdapted_defaultIndicator {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    StronglyAdapted (defaultFiltration hτ) (defaultIndicator τ) := fun t ↦
  StronglyMeasurable.mono
    (comap_measurable (defaultIndicator τ t)).stronglyMeasurable
    (le_iSup₂ (f := fun s (_ : s ≤ t) ↦
      MeasurableSpace.comap (defaultIndicator τ s) inferInstance) t le_rfl)

/-- Every event `{ω | τ ω ≤ t}` belongs to `defaultFiltration hτ t`. -/
theorem measurableSet_defaultFiltration_le {τ : Ω → ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0) :
    MeasurableSet[defaultFiltration hτ t] {ω | τ ω ≤ t} := by
  have heq : {ω | τ ω ≤ t} = defaultIndicator τ t ⁻¹' {1} := by
    ext ω; by_cases h : τ ω ≤ t <;> simp [defaultIndicator_def, h]
  rw [heq]
  exact (stronglyAdapted_defaultIndicator hτ t).measurable (measurableSet_singleton (1 : ℝ))

/-- The random time `ω ↦ (τ ω : WithTop ℝ≥0)` is a stopping time for `defaultFiltration hτ`. -/
theorem isStoppingTime_defaultTime {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    IsStoppingTime (defaultFiltration hτ) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := fun t ↦ by
  simpa only [WithTop.coe_le_coe] using measurableSet_defaultFiltration_le hτ t

/-- Upper bound: if `τ` is a stopping time for a filtration `𝒢`, then `defaultFiltration hτ ≤ 𝒢`. -/
theorem defaultFiltration_le_of_isStoppingTime {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {𝒢 : Filtration ℝ≥0 mΩ} (hstop : IsStoppingTime 𝒢 (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    defaultFiltration hτ ≤ 𝒢 := fun t ↦ by
  rw [defaultFiltration_apply]
  refine iSup₂_le fun s hst ↦ ?_
  have hs : MeasurableSet[𝒢 s] {ω | τ ω ≤ s} := by
    simpa only [WithTop.coe_le_coe] using hstop s
  have hsm : Measurable[𝒢 t] (defaultIndicator τ s) := by
    rw [defaultIndicator_eq_indicator]
    exact (stronglyMeasurable_const.indicator (𝒢.mono hst _ hs)).measurable
  exact hsm.comap_le

/-- The progressive enlargement `𝒢_t = ℱ_t ∨ ℋ^τ_t` of a reference filtration `ℱ` by a default
time `τ`. -/
def progressiveEnlargement (ℱ : Filtration ℝ≥0 mΩ) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Filtration ℝ≥0 mΩ :=
  ℱ ⊔ defaultFiltration hτ

/-- Definitional expansion of `progressiveEnlargement`. -/
theorem progressiveEnlargement_def (ℱ : Filtration ℝ≥0 mΩ) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) :
    progressiveEnlargement ℱ hτ = ℱ ⊔ defaultFiltration hτ := by rfl

@[simp, grind =]
theorem progressiveEnlargement_apply (ℱ : Filtration ℝ≥0 mΩ) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) (t : ℝ≥0) :
    progressiveEnlargement ℱ hτ t = ℱ t ⊔ defaultFiltration hτ t := by rfl

theorem le_progressiveEnlargement_left (ℱ : Filtration ℝ≥0 mΩ) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) : ℱ ≤ progressiveEnlargement ℱ hτ :=
  le_sup_left

theorem defaultFiltration_le_progressiveEnlargement (ℱ : Filtration ℝ≥0 mΩ)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    defaultFiltration hτ ≤ progressiveEnlargement ℱ hτ :=
  le_sup_right

/-- `τ` is a stopping time for the progressive enlargement `progressiveEnlargement ℱ hτ`. -/
theorem isStoppingTime_progressiveEnlargement (ℱ : Filtration ℝ≥0 mΩ) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) :
    IsStoppingTime (progressiveEnlargement ℱ hτ) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := fun t ↦
  defaultFiltration_le_progressiveEnlargement ℱ hτ t _ (isStoppingTime_defaultTime hτ t)

/-- `progressiveEnlargement ℱ hτ` is the smallest filtration containing `ℱ` for which `τ` is a
stopping time. -/
theorem progressiveEnlargement_le_of_isStoppingTime {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) (hℱ : ℱ ≤ 𝒢)
    (hstop : IsStoppingTime 𝒢 (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    progressiveEnlargement ℱ hτ ≤ 𝒢 :=
  sup_le hℱ (defaultFiltration_le_of_isStoppingTime hτ hstop)

/-- Under independence of `ℱ` and `defaultFiltration hτ`, `ℱ` is immersed in the progressive
enlargement `progressiveEnlargement ℱ hτ`. -/
theorem isImmersed_progressiveEnlargement_left_of_indep {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P) :
    IsImmersed ℱ (progressiveEnlargement ℱ hτ) P :=
  isImmersed_sup_left_of_indep hInd

/-- Under independence of `ℱ` and `defaultFiltration hτ`, `defaultFiltration hτ` is immersed in
`progressiveEnlargement ℱ hτ`. -/
theorem isImmersed_progressiveEnlargement_right_of_indep {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) P) :
    IsImmersed (defaultFiltration hτ) (progressiveEnlargement ℱ hτ) P :=
  isImmersed_sup_right_of_indep hInd

/-- Any two `L²`-martingales `M` and `N` adapted to independent filtrations `ℱ` and `ℋ` are
strongly orthogonal under the joined filtration `ℱ ⊔ ℋ`, provided either `t₀` is a global lower
bound on `I` or the initial product `M t₀ * N t₀` vanishes pointwise. -/
theorem isStronglyOrthogonalMartingales_sup_of_indep {I : Type*} [Preorder I]
    {ℱ ℋ : Filtration I mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P) {t₀ : I} {M N : I → Ω → ℝ}
    (ht₀ : (∀ t, t₀ ≤ t) ∨ ∀ ω, M t₀ ω * N t₀ ω = 0)
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℋ P N) :
    IsStronglyOrthogonalMartingales (ℱ ⊔ ℋ) P t₀ M N := by
  have hMJ : IsL2Martingale (ℱ ⊔ ℋ) P M := ⟨hM.1.sup_left_of_indep hInd, hM.2⟩
  have hNJ : IsL2Martingale (ℱ ⊔ ℋ) P N := ⟨hN.1.sup_right_of_indep hInd, hN.2⟩
  have hprod : Martingale (fun t ω ↦ M t ω * N t ω) (ℱ ⊔ ℋ) P := by
    have hadp : StronglyAdapted (ℱ ⊔ ℋ) (fun t ω ↦ M t ω * N t ω) := fun t ↦
      ((hM.1.stronglyAdapted t).mono (le_sup_left (a := ℱ) (b := ℋ) t)).mul
        ((hN.1.stronglyAdapted t).mono (le_sup_right (a := ℱ) (b := ℋ) t))
    rw [hadp.martingale_iff_setIntegral_eq fun t ↦ (hM.2 t).integrable_mul (hN.2 t)]
    intro s t hst S hS
    have hrect : ∀ A B, MeasurableSet[ℱ s] A → MeasurableSet[ℋ s] B →
        ∫ ω in A ∩ B, M t ω * N t ω ∂P = ∫ ω in A ∩ B, M s ω * N s ω ∂P := fun A B hA hB ↦ by
      have hmul (r : I) :
          ∫ ω in A ∩ B, M r ω * N r ω ∂P =
            (∫ ω in A, M r ω ∂P) * ∫ ω in B, N r ω ∂P := by
        let X : Ω → ℝ := A.indicator (M r)
        let Y : Ω → ℝ := B.indicator (N r)
        have hXm : StronglyMeasurable[⨆ u, ℱ u] X :=
          ((hM.1.stronglyMeasurable r).mono (le_iSup ℱ r)).indicator (le_iSup ℱ s _ hA)
        have hYm : StronglyMeasurable[⨆ u, ℋ u] Y :=
          ((hN.1.stronglyMeasurable r).mono (le_iSup ℋ r)).indicator (le_iSup ℋ s _ hB)
        have hXY : X ⟂ᵢ[P] Y :=
          indep_of_indep_of_le hInd hXm.measurable.comap_le hYm.measurable.comap_le
        have hpt : (A ∩ B).indicator (fun ω ↦ M r ω * N r ω) = fun ω ↦ X ω * Y ω :=
          funext fun ω ↦ by by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [X, Y, h1, h2]
        rw [← integral_indicator ((ℱ.le s A hA).inter (ℋ.le s B hB)), hpt,
          hXY.integral_fun_mul_eq_mul_integral
            (hXm.mono (iSup_le ℱ.le)).aestronglyMeasurable
            (hYm.mono (iSup_le ℋ.le)).aestronglyMeasurable,
          integral_indicator (ℱ.le s A hA), integral_indicator (ℋ.le s B hB)]
      rw [hmul t, hmul s, hM.1.setIntegral_eq hst hA, hN.1.setIntegral_eq hst hB]
    have hMt_int : Integrable (fun ω ↦ M t ω * N t ω) P := (hM.2 t).integrable_mul (hN.2 t)
    have hMs_int : Integrable (fun ω ↦ M s ω * N s ω) P := (hM.2 s).integrable_mul (hN.2 s)
    let R : Set (Set Ω) := {E | ∃ A B, MeasurableSet[ℱ s] A ∧ MeasurableSet[ℋ s] B ∧ E = A ∩ B}
    refine Eq.symm <| MeasurableSpace.induction_on_inter (m := (ℱ ⊔ ℋ) s) (s := R)
      (C := fun E _ ↦ ∫ ω in E, M t ω * N t ω ∂P = ∫ ω in E, M s ω * N s ω ∂P)
      (le_antisymm (sup_le
          (fun A hA ↦ .basic _ ⟨A, univ, hA, .univ, (inter_univ A).symm⟩)
          (fun B hB ↦ .basic _ ⟨univ, B, .univ, hB, (univ_inter B).symm⟩))
        (generateFrom_le fun _ ⟨_, _, hA, hB, hE⟩ ↦ hE ▸
          (le_sup_left (a := ℱ s) (b := ℋ s) _ hA).inter (le_sup_right (a := ℱ s) (b := ℋ s) _ hB)))
      (fun _ ⟨A₁, B₁, hA₁, hB₁, h1⟩ _ ⟨A₂, B₂, hA₂, hB₂, h2⟩ _ ↦
        ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by rw [h1, h2, inter_inter_inter_comm]⟩)
      (by simp) (by rintro _ ⟨A, B, hA, hB, rfl⟩; exact hrect A B hA hB)
      (fun E hEm hE ↦ by
        have huniv := hrect univ univ .univ .univ
        simp only [inter_univ, Measure.restrict_univ] at huniv
        linarith [integral_add_compl ((ℱ ⊔ ℋ).le s E hEm) hMt_int,
          integral_add_compl ((ℱ ⊔ ℋ).le s E hEm) hMs_int])
      (fun Eseq hdisj hEm hE ↦ by
        have h1 := hasSum_integral_iUnion (fun n ↦ (ℱ ⊔ ℋ).le s (Eseq n) (hEm n))
          hdisj hMt_int.integrableOn
        simp only [hE] at h1
        exact h1.unique (hasSum_integral_iUnion (fun n ↦ (ℱ ⊔ ℋ).le s (Eseq n) (hEm n))
          hdisj hMs_int.integrableOn)) S hS
  refine ⟨hMJ, hNJ, ?_⟩
  rcases ht₀ with hle | h0
  · have hconst : Martingale (fun _ ω ↦ M t₀ ω * N t₀ ω) (ℱ ⊔ ℋ) P := by
      have hadp : StronglyAdapted (ℱ ⊔ ℋ) (fun _ ω ↦ M t₀ ω * N t₀ ω) := fun t ↦
        (hprod.stronglyMeasurable t₀).mono ((ℱ ⊔ ℋ).mono (hle t))
      rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ (hM.2 t₀).integrable_mul (hN.2 t₀)]
      intro _ _ _ _ _; rfl
    exact hprod.sub hconst
  · simpa only [h0, sub_zero] using hprod

/-- Under independence of `ℱ` and `defaultFiltration hτ` under `Q`, every `(ℱ, Q)`-`L²`-martingale
and every `(defaultFiltration hτ, Q)`-`L²`-martingale are strongly orthogonal under the progressive
enlargement `progressiveEnlargement ℱ hτ`. -/
theorem isStronglyOrthogonalMartingales_progressiveEnlargement_of_indep
    {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) (hInd : Indep (⨆ s, ℱ s) (⨆ s, defaultFiltration hτ s) Q)
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsL2Martingale ℱ Q M)
    (hN : IsL2Martingale (defaultFiltration hτ) Q N) :
    IsStronglyOrthogonalMartingales (progressiveEnlargement ℱ hτ) Q 0 M N :=
  isStronglyOrthogonalMartingales_sup_of_indep hInd (Or.inl fun _ ↦ bot_le) hM hN

end DefaultFiltration

/-! ### 2. Compensated default process, conditional survival, and hazard intensities -/

section CompensatedAndHazard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Compensated default process `M_t(ω) = H_t(ω) - Λ_{t ∧ τ(ω)}(ω)` associated with a default
time `τ : Ω → ℝ≥0` and a cumulative compensator process `Λ : ℝ≥0 → Ω → ℝ`. -/
def compensatedDefaultProcess (τ : Ω → ℝ≥0) (Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  defaultIndicator τ t ω - Λ (min t (τ ω)) ω

/-- Definitional expansion of `compensatedDefaultProcess`. -/
theorem compensatedDefaultProcess_def (τ : Ω → ℝ≥0) (Λ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    compensatedDefaultProcess τ Λ t ω = defaultIndicator τ t ω - Λ (min t (τ ω)) ω := by rfl

@[simp, grind =]
theorem compensatedDefaultProcess_of_lt {τ : Ω → ℝ≥0} {Λ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : t < τ ω) : compensatedDefaultProcess τ Λ t ω = -Λ t ω := by
  rw [compensatedDefaultProcess_def, defaultIndicator_of_lt h, min_eq_left h.le, zero_sub]

@[simp, grind =]
theorem compensatedDefaultProcess_of_le {τ : Ω → ℝ≥0} {Λ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : τ ω ≤ t) : compensatedDefaultProcess τ Λ t ω = 1 - Λ (τ ω) ω := by
  rw [compensatedDefaultProcess_def, defaultIndicator_of_le h, min_eq_right h]

@[simp, grind =]
theorem compensatedDefaultProcess_zero (τ : Ω → ℝ≥0) (Λ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    compensatedDefaultProcess τ Λ 0 ω = defaultIndicator τ 0 ω - Λ 0 ω := by
  rw [compensatedDefaultProcess_def, min_eq_left (zero_le : (0 : ℝ≥0) ≤ τ ω)]

/-- Conditional tail survival `S(s | t) = P(τ > s | ℱ_t)` conditioned on `ℱ t` for threshold
`s : ℝ≥0` and conditioning time `t : ℝ≥0`. -/
def conditionalTailSurvival (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (s t : ℝ≥0) : Ω → ℝ :=
  P[{ω | s < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]

/-- Definitional expansion of `conditionalTailSurvival`. -/
theorem conditionalTailSurvival_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (s t : ℝ≥0) :
    conditionalTailSurvival ℱ P τ s t =
      P[{ω | s < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] := by rfl

/-- Conditional survival process `S_t = P(τ > t | ℱ_t) = conditionalTailSurvival ℱ P τ t t`
(the Azéma supermartingale of `τ`). -/
def conditionalSurvival (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0) (t : ℝ≥0) :
    Ω → ℝ :=
  conditionalTailSurvival ℱ P τ t t

/-- Definitional expansion of `conditionalSurvival`. -/
theorem conditionalSurvival_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0) (t : ℝ≥0) :
    conditionalSurvival ℱ P τ t = P[{ω | t < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] := by rfl

theorem conditionalSurvival_eq_tail (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (t : ℝ≥0) : conditionalSurvival ℱ P τ t = conditionalTailSurvival ℱ P τ t t := by rfl

theorem conditionalTailSurvival_ae_nonneg (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (s t : ℝ≥0) : 0 ≤ᵐ[P] conditionalTailSurvival ℱ P τ s t := by
  rw [conditionalTailSurvival_def]
  exact condExp_nonneg (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

theorem conditionalTailSurvival_ae_le_one (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {τ : Ω → ℝ≥0} (hτ : Measurable τ) (s t : ℝ≥0) :
    conditionalTailSurvival ℱ P τ s t ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
  rw [conditionalTailSurvival_def]
  have hmeas : MeasurableSet {ω | s < τ ω} := hτ measurableSet_Ioi
  have hle := condExp_mono (μ := P) (m := ℱ t) ((integrable_const (1 : ℝ)).indicator hmeas)
    (integrable_const (1 : ℝ))
    (.of_forall fun ω ↦ by by_cases h : s < τ ω <;> simp [h])
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | ℱ t] = fun _ ↦ (1 : ℝ) :=
    condExp_const (μ := P) (ℱ.le t) (1 : ℝ)
  simpa only [hconst] using hle

theorem conditionalSurvival_ae_nonneg (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (t : ℝ≥0) : 0 ≤ᵐ[P] conditionalSurvival ℱ P τ t := by
  exact conditionalTailSurvival_ae_nonneg ℱ P τ t t

theorem conditionalSurvival_ae_le_one (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {τ : Ω → ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0) :
    conditionalSurvival ℱ P τ t ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
  exact conditionalTailSurvival_ae_le_one ℱ P hτ t t

/-- Conditional hazard intensity `λ_t(ω) = p(t, t, ω) / S_t(ω)`. Meaningful under the positivity
guard `0 < S t ω`; when `p` satisfies `HasConditionalDefaultDensity ℱ P τ T p`, right-continuity
determines `p t t` and hence `hazardIntensity p (conditionalSurvival ℱ P τ) t` `P`-a.e. on
`[0, T)`. -/
def hazardIntensity (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  p t t ω / S t ω

/-- Definitional expansion of `hazardIntensity`. -/
theorem hazardIntensity_def (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hazardIntensity p S t ω = p t t ω / S t ω := by rfl

theorem hazardIntensity_nonneg {p : ℝ≥0 → ℝ≥0 → Ω → ℝ} {S : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hp : 0 ≤ p t t ω) (hS : 0 < S t ω) : 0 ≤ hazardIntensity p S t ω :=
  div_nonneg hp hS.le

theorem hazardIntensity_mul_survival {p : ℝ≥0 → ℝ≥0 → Ω → ℝ} {S : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hS : 0 < S t ω) : hazardIntensity p S t ω * S t ω = p t t ω := by
  rw [hazardIntensity_def, div_mul_cancel₀ _ hS.ne']

/-- Relational predicate asserting that `p : ℝ≥0 → ℝ≥0 → Ω → ℝ` is a conditional default density
for `τ` on `[0, T]` relative to `(ℱ, P)`:
1. For every `t, u ∈ [0, T]`, `ω ↦ p t u ω` is `ℱ t`-strongly measurable and everywhere nonnegative.
2. For every `t ∈ [0, T]` and `ω`, `u ↦ p t u.toNNReal ω` is Lebesgue-integrable on `(t, T]`.
3. For every `t ∈ [0, T]` and `ω`, `u ↦ p t u ω` is right-continuous on `[t, T)` within `[u, T]`,
   determining the diagonal value `p t t ω` as the right-hand limit at `t` for `t < T`.
4. For every `t ∈ [0, T]` and every `s ∈ [t, T]`, the exact subinterval tail identity
   `(∫ u in Set.Ioc (s : ℝ) (T : ℝ), p t u.toNNReal ω) + conditionalTailSurvival ℱ P τ T t ω =
     conditionalTailSurvival ℱ P τ s t ω`
   holds `P`-a.e. -/
def HasConditionalDefaultDensity (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (T : ℝ≥0) (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ u ∈ Set.Icc (0 : ℝ≥0) T,
    StronglyMeasurable[ℱ t] (fun ω ↦ p t u ω)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ u ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω, 0 ≤ p t u ω) ∧
  (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω,
    IntegrableOn (fun u : ℝ ↦ p t u.toNNReal ω) (Set.Ioc (t : ℝ) (T : ℝ)) volume) ∧
  (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω, ∀ u ∈ Set.Ico t T,
    ContinuousWithinAt (fun v : ℝ≥0 ↦ p t v ω) (Set.Icc u T) u) ∧
  (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ s ∈ Set.Icc t T,
    (fun ω ↦ (∫ u in Set.Ioc (s : ℝ) (T : ℝ), p t u.toNNReal ω) +
      conditionalTailSurvival ℱ P τ T t ω) =ᵐ[P] conditionalTailSurvival ℱ P τ s t)

theorem hasConditionalDefaultDensity_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (τ : Ω → ℝ≥0)
    (T : ℝ≥0) (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) :
    HasConditionalDefaultDensity ℱ P τ T p ↔
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ u ∈ Set.Icc (0 : ℝ≥0) T,
        StronglyMeasurable[ℱ t] (fun ω ↦ p t u ω)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ u ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω, 0 ≤ p t u ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω,
        IntegrableOn (fun u : ℝ ↦ p t u.toNNReal ω) (Set.Ioc (t : ℝ) (T : ℝ)) volume) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω, ∀ u ∈ Set.Ico t T,
        ContinuousWithinAt (fun v : ℝ≥0 ↦ p t v ω) (Set.Icc u T) u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∀ s ∈ Set.Icc t T,
        (fun ω ↦ (∫ u in Set.Ioc (s : ℝ) (T : ℝ), p t u.toNNReal ω) +
          conditionalTailSurvival ℱ P τ T t ω) =ᵐ[P] conditionalTailSurvival ℱ P τ s t) := by
  exact Iff.rfl

section HasConditionalDefaultDensityAPI

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → ℝ≥0} {T : ℝ≥0}
  {p : ℝ≥0 → ℝ≥0 → Ω → ℝ}

theorem HasConditionalDefaultDensity.stronglyMeasurable
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t u : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hu : u ∈ Set.Icc (0 : ℝ≥0) T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ p t u ω) := by
  exact hp.1 t ht u hu

theorem HasConditionalDefaultDensity.nonneg
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t u : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hu : u ∈ Set.Icc (0 : ℝ≥0) T) (ω : Ω) :
    0 ≤ p t u ω := by
  exact hp.2.1 t ht u hu ω

theorem HasConditionalDefaultDensity.integrableOn
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (ω : Ω) :
    IntegrableOn (fun u : ℝ ↦ p t u.toNNReal ω) (Set.Ioc (t : ℝ) (T : ℝ)) volume := by
  exact hp.2.2.1 t ht ω

theorem HasConditionalDefaultDensity.continuousWithinAt
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t u : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hu : u ∈ Set.Ico t T) (ω : Ω) :
    ContinuousWithinAt (fun v : ℝ≥0 ↦ p t v ω) (Set.Icc u T) u := by
  exact hp.2.2.2.1 t ht ω u hu

theorem HasConditionalDefaultDensity.tail_ae_eq
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t s : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hs : s ∈ Set.Icc t T) :
    (fun ω ↦ (∫ u in Set.Ioc (s : ℝ) (T : ℝ), p t u.toNNReal ω) +
      conditionalTailSurvival ℱ P τ T t ω) =ᵐ[P] conditionalTailSurvival ℱ P τ s t := by
  exact hp.2.2.2.2 t ht s hs

/-- Subinterval conditional probability formula: for `t ≤ a ≤ b ≤ T`, the integral of `p t` over
`(a, b]` equals `S(a | t) - S(b | t)` `P`-a.e. -/
theorem HasConditionalDefaultDensity.integral_Ioc_ae_eq_sub
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t a b : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (fun ω ↦ ∫ u in Set.Ioc (a : ℝ) (b : ℝ), p t u.toNNReal ω) =ᵐ[P]
      fun ω ↦ conditionalTailSurvival ℱ P τ a t ω - conditionalTailSurvival ℱ P τ b t ω := by
  filter_upwards [hp.tail_ae_eq ht ⟨hta, hab.trans hbT⟩, hp.tail_ae_eq ht ⟨hta.trans hab, hbT⟩]
    with ω ha_eq hb_eq
  have hint_aT : IntegrableOn (fun u : ℝ ↦ p t u.toNNReal ω) (Set.Ioc (a : ℝ) (T : ℝ)) volume :=
    (hp.integrableOn ht ω).mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr hta))
  have hint_ab : IntervalIntegrable (fun u : ℝ ↦ p t u.toNNReal ω) volume (a : ℝ) (b : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)).mpr
      (hint_aT.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hbT)))
  have hint_bT : IntervalIntegrable (fun u : ℝ ↦ p t u.toNNReal ω) volume (b : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hbT)).mpr
      (hint_aT.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr hab)))
  have hsplit : (∫ u in Set.Ioc (a : ℝ) (T : ℝ), p t u.toNNReal ω) =
      (∫ u in Set.Ioc (a : ℝ) (b : ℝ), p t u.toNNReal ω) +
        (∫ u in Set.Ioc (b : ℝ) (T : ℝ), p t u.toNNReal ω) := by
    rw [← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hab.trans hbT)),
      ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
      ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hbT),
      intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bT]
  linarith

/-- Under `HasConditionalDefaultDensity`, the survival integral over `(t, T]` is bounded above
`P`-a.e. by the conditional survival `conditionalSurvival ℱ P τ t`. -/
theorem HasConditionalDefaultDensity.integral_Ioc_ae_le_survival
    (hp : HasConditionalDefaultDensity ℱ P τ T p) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
    (fun ω ↦ ∫ u in Set.Ioc (t : ℝ) (T : ℝ), p t u.toNNReal ω) ≤ᵐ[P]
      conditionalSurvival ℱ P τ t := by
  filter_upwards [hp.tail_ae_eq ht ⟨le_rfl, ht.2⟩, conditionalTailSurvival_ae_nonneg ℱ P τ T t]
    with ω heq htail
  rw [conditionalSurvival_eq_tail]; dsimp at heq htail ⊢; linarith

/-- Subinterval conditional expectation identity: for `t ≤ a ≤ b ≤ T`, the integral of `p t` over
`(a, b]` agrees `P`-a.e. with `P[1_{a < τ ≤ b} | ℱ t]`. -/
theorem HasConditionalDefaultDensity.integral_Ioc_ae_eq_condExp [IsFiniteMeasure P]
    (hτ : Measurable τ) (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t a b : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (fun ω ↦ ∫ u in Set.Ioc (a : ℝ) (b : ℝ), p t u.toNNReal ω) =ᵐ[P]
      P[{ω | a < τ ω ∧ τ ω ≤ b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] := by
  have hsub_ind : {ω | a < τ ω ∧ τ ω ≤ b}.indicator (fun _ ↦ (1 : ℝ)) =
      {ω | a < τ ω}.indicator (fun _ ↦ (1 : ℝ)) -
        {ω | b < τ ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases ha : a < τ ω <;> by_cases hb : b < τ ω
    · simp [ha, hb, not_le.mpr hb]
    · simp [ha, hb, not_lt.mp hb]
    · exact absurd (lt_of_le_of_lt hab hb) ha
    · simp [ha, hb]
  have ha_int : Integrable ({ω | a < τ ω}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hτ measurableSet_Ioi)
  have hb_int : Integrable ({ω | b < τ ω}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hτ measurableSet_Ioi)
  have hce : P[{ω | a < τ ω ∧ τ ω ≤ b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
      fun ω ↦ conditionalTailSurvival ℱ P τ a t ω - conditionalTailSurvival ℱ P τ b t ω := by
    rw [hsub_ind]; exact condExp_sub ha_int hb_int (ℱ t)
  exact (hp.integral_Ioc_ae_eq_sub ht hta hab hbT).trans hce.symm

/-- Borel-set conditional density identity on `(t, T]`: for every `t ∈ [0, T]` and every Borel set
`B ⊆ (t, T]`, `ω ↦ ∫ u in B, p t u.toNNReal ω` agrees `P`-a.e. with `P[1_{τ ∈ B} | ℱ t]`. -/
theorem HasConditionalDefaultDensity.integral_borel_ae_eq_condExp [IsFiniteMeasure P]
    (hτ : Measurable τ) (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBsub : B ⊆ Set.Ioc (t : ℝ) (T : ℝ)) :
    (fun ω ↦ ∫ u in B, p t u.toNNReal ω) =ᵐ[P]
      P[{ω | (τ ω : ℝ) ∈ B}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] := by
  let S₀ : Set ℝ := Set.Ioc (t : ℝ) (T : ℝ)
  have hS₀_m : MeasurableSet S₀ := measurableSet_Ioc
  let P_cond (E : Set ℝ) : Ω → ℝ :=
    P[{ω | (τ ω : ℝ) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]
  have hMain : ∀ E : Set ℝ, MeasurableSet E →
      (fun ω ↦ ∫ u in E ∩ S₀, p t u.toNNReal ω) =ᵐ[P] P_cond (E ∩ S₀) := by
    refine MeasurableSpace.induction_on_inter
      (C := fun E _ ↦ (fun ω ↦ ∫ u in E ∩ S₀, p t u.toNNReal ω) =ᵐ[P] P_cond (E ∩ S₀))
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic ?_ ?_ ?_ ?_
    · simp [P_cond]
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x ≤ (t : ℝ)
      · have hemp : Set.Iic x ∩ S₀ = ∅ := by
          ext u; simp only [S₀, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hux, hut, _⟩; exact not_lt.mpr (hux.trans hx) hut
        rw [hemp]; simp [P_cond]
      · have htx : (t : ℝ) < x := lt_of_not_ge hx
        let b : ℝ≥0 := min ⟨x, t.coe_nonneg.trans htx.le⟩ T
        have heq_ioc : Set.Iic x ∩ S₀ = Set.Ioc (t : ℝ) (b : ℝ) := by
          ext u; simp only [S₀, b, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          refine ⟨fun ⟨hux, hut, huT⟩ ↦ ⟨hut, le_min hux huT⟩, fun ⟨hut, hub⟩ ↦ ?_⟩
          exact ⟨hub.trans (min_le_left _ _), hut, hub.trans (min_le_right _ _)⟩
        rw [heq_ioc]; dsimp only [P_cond]
        rw [show {ω | (τ ω : ℝ) ∈ Set.Ioc (t : ℝ) (b : ℝ)} = {ω | t < τ ω ∧ τ ω ≤ b} from by
          ext ω; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]]
        exact hp.integral_Ioc_ae_eq_condExp hτ ht le_rfl
          (le_min (NNReal.coe_le_coe.mp htx.le) ht.2) (min_le_right _ _)
    · intro E hEm hE
      have htop : (fun ω ↦ ∫ u in S₀, p t u.toNNReal ω) =ᵐ[P] P_cond S₀ := by
        dsimp only [P_cond, S₀]
        rw [show {ω | (τ ω : ℝ) ∈ Set.Ioc (t : ℝ) (T : ℝ)} = {ω | t < τ ω ∧ τ ω ≤ T} from by
          ext ω; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]]
        exact hp.integral_Ioc_ae_eq_condExp hτ ht le_rfl ht.2 le_rfl
      have hdiff_set : Eᶜ ∩ S₀ = S₀ \ (E ∩ S₀) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
      have hdiff_int (ω : Ω) : ∫ u in S₀ \ (E ∩ S₀), p t u.toNNReal ω =
          (∫ u in S₀, p t u.toNNReal ω) - ∫ u in E ∩ S₀, p t u.toNNReal ω := by
        have h_eq := setIntegral_union disjoint_sdiff_self_left (hEm.inter hS₀_m)
          ((hp.integrableOn ht ω).mono_set Set.sdiff_subset)
          ((hp.integrableOn ht ω).mono_set Set.inter_subset_right)
        rw [Set.sdiff_union_of_subset Set.inter_subset_right] at h_eq; linarith
      have hdiff_ind : {ω | (τ ω : ℝ) ∈ S₀ \ (E ∩ S₀)}.indicator (fun _ ↦ (1 : ℝ)) =
          {ω | (τ ω : ℝ) ∈ S₀}.indicator (fun _ ↦ (1 : ℝ)) -
            {ω | (τ ω : ℝ) ∈ E ∩ S₀}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h1 : (τ ω : ℝ) ∈ S₀ <;> by_cases h2 : (τ ω : ℝ) ∈ E <;> simp [h1, h2]
      have hf1 : Integrable ({ω | (τ ω : ℝ) ∈ S₀}.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator ((NNReal.continuous_coe.measurable.comp hτ) hS₀_m)
      have hf2 : Integrable ({ω | (τ ω : ℝ) ∈ E ∩ S₀}.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator
          ((NNReal.continuous_coe.measurable.comp hτ) (hEm.inter hS₀_m))
      have hce_diff : P_cond (S₀ \ (E ∩ S₀)) =ᵐ[P] P_cond S₀ - P_cond (E ∩ S₀) := by
        dsimp only [P_cond]; rw [hdiff_ind]; exact condExp_sub hf1 hf2 (ℱ t)
      rw [hdiff_set]; filter_upwards [htop, hE, hce_diff] with ω h1 h2 h3
      rw [hdiff_int ω]; dsimp at h1 h2 h3 ⊢; linarith
    · intro Eseq hdisj hEm hE
      have hS_disj : Pairwise fun i j ↦ Disjoint (Eseq i ∩ S₀) (Eseq j ∩ S₀) :=
        fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hS_m (n : ℕ) : MeasurableSet (Eseq n ∩ S₀) := (hEm n).inter hS₀_m
      have hi_union : (⋃ n, Eseq n) ∩ S₀ = ⋃ n, (Eseq n ∩ S₀) := Set.iUnion_inter _ _
      have hint_union (ω : Ω) :
          IntegrableOn (fun u : ℝ ↦ p t u.toNNReal ω) (⋃ n, (Eseq n ∩ S₀)) volume :=
        (hp.integrableOn ht ω).mono_set (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      have h_lhs_sum (ω : Ω) :
          HasSum (fun n ↦ ∫ u in Eseq n ∩ S₀, p t u.toNNReal ω)
            (∫ u in ⋃ n, (Eseq n ∩ S₀), p t u.toNNReal ω) :=
        hasSum_integral_iUnion hS_m hS_disj (hint_union ω)
      let g : ℕ → Ω → ℝ := fun n ↦ P_cond (Eseq n ∩ S₀)
      have hg_nn (n : ℕ) : 0 ≤ᵐ[P] g n :=
        condExp_nonneg (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      let H : Ω → ℝ := fun ω ↦ (∑' n, ENNReal.ofReal (g n ω)).toReal
      have hg_m (n : ℕ) : Measurable[ℱ t] (g n) := stronglyMeasurable_condExp.measurable
      have hH_sm : StronglyMeasurable[ℱ t] H := by
        let : MeasurableSpace Ω := ℱ t
        exact (Measurable.tsum fun n ↦
          ENNReal.measurable_ofReal.comp (hg_m n)).ennreal_toReal.stronglyMeasurable
      have hp_nn_on (ω : Ω) : ∀ u ∈ S₀, 0 ≤ p t u.toNNReal ω := fun u hu ↦
        hp.nonneg ht ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩ ω
      have h_ind_le (ω : Ω) (B' : Set ℝ) (hB' : B' ⊆ S₀) :
          ∫ u in B', p t u.toNNReal ω ≤ ∫ u in S₀, p t u.toNNReal ω :=
        setIntegral_mono_set (hp.integrableOn ht ω)
          (ae_restrict_of_forall_mem hS₀_m (hp_nn_on ω)) (Filter.Eventually.of_forall hB')
      have hp_le_top (ω : Ω) (N : ℕ) :
          (∑ k ∈ Finset.range N, ∫ u in Eseq k ∩ S₀, p t u.toNNReal ω) ≤
            ∫ u in S₀, p t u.toNNReal ω := by
        rw [← integral_biUnion_finset (Finset.range N) (fun k _ ↦ hS_m k)
          (fun i _ j _ hij ↦ hS_disj hij)
          (fun k _ ↦ (hp.integrableOn ht ω).mono_set Set.inter_subset_right)]
        exact h_ind_le ω _ (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
      have h_ae_all : ∀ᵐ ω ∂P, ∀ n,
          (∫ u in Eseq n ∩ S₀, p t u.toNNReal ω) = g n ω ∧ 0 ≤ g n ω :=
        ae_all_iff.mpr fun n ↦ (hE n).and (hg_nn n)
      have hH_ae : (fun ω ↦ ∫ u in ⋃ n, (Eseq n ∩ S₀), p t u.toNNReal ω) =ᵐ[P] H := by
        filter_upwards [h_ae_all] with ω hω
        have hpos_int : 0 ≤ ∫ u in ⋃ n, (Eseq n ∩ S₀), p t u.toNNReal ω :=
          (h_lhs_sum ω).nonneg fun n ↦ (hω n).1 ▸ (hω n).2
        have hsum_real : HasSum (fun n ↦ g n ω)
            (∫ u in ⋃ n, (Eseq n ∩ S₀), p t u.toNNReal ω) := by
          simpa only [fun n ↦ (hω n).1] using h_lhs_sum ω
        dsimp only [H]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hω n).2) hsum_real.summable,
          hsum_real.tsum_eq, ENNReal.toReal_ofReal hpos_int]
      have h_top_le_one : (fun ω ↦ ∫ u in S₀, p t u.toNNReal ω) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
        (hp.integral_Ioc_ae_le_survival ht).trans (conditionalSurvival_ae_le_one ℱ P hτ t)
      have hH_int : Integrable H P := Integrable.of_bound
        (hH_sm.mono (ℱ.le t)).aestronglyMeasurable 1 <| by
        filter_upwards [hH_ae, h_top_le_one, h_ae_all] with ω hHω htop1 hω
        have hnn : 0 ≤ H ω := by
          rw [← hHω]; exact (h_lhs_sum ω).nonneg fun n ↦ (hω n).1 ▸ (hω n).2
        have hle : H ω ≤ ∫ u in S₀, p t u.toNNReal ω :=
          hHω ▸ h_ind_le ω _ (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle.trans htop1
      let f_n (n : ℕ) : Ω → ℝ := {ω | (τ ω : ℝ) ∈ Eseq n ∩ S₀}.indicator (fun _ ↦ (1 : ℝ))
      let f_u : Ω → ℝ := {ω | (τ ω : ℝ) ∈ ⋃ n, (Eseq n ∩ S₀)}.indicator (fun _ ↦ (1 : ℝ))
      have hf_n_int (n : ℕ) : Integrable (f_n n) P :=
        (integrable_const (1 : ℝ)).indicator ((NNReal.continuous_coe.measurable.comp hτ) (hS_m n))
      have hf_u_int : Integrable f_u P :=
        (integrable_const (1 : ℝ)).indicator
          ((NNReal.continuous_coe.measurable.comp hτ) (MeasurableSet.iUnion hS_m))
      have h_sum_f (N : ℕ) (ω : Ω) :
          ∑ k ∈ Finset.range N, f_n k ω =
            {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀}.indicator (fun _ ↦ (1 : ℝ)) ω := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hN : ω ∈ {ω | (τ ω : ℝ) ∈ Eseq N ∩ S₀}
          · have hno : ω ∉ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀} :=
              fun ⟨k, hk, hm⟩ ↦ Set.disjoint_left.mp (hS_disj hk.ne) hm hN
            have hex : ω ∈ {ω | ∃ k < N + 1, (τ ω : ℝ) ∈ Eseq k ∩ S₀} :=
              ⟨N, Nat.lt_succ_self N, hN⟩
            rw [Set.indicator_of_notMem hno, Set.indicator_of_mem hex, zero_add]
            exact Set.indicator_of_mem hN _
          · have heq : (ω ∈ {ω | ∃ k < N + 1, (τ ω : ℝ) ∈ Eseq k ∩ S₀}) ↔
                (ω ∈ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀}) :=
              ⟨fun ⟨k, hk, hm⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
                (fun h ↦ ⟨k, h, hm⟩) (fun h ↦ absurd (h ▸ hm) hN),
              fun ⟨k, hk, hm⟩ ↦ ⟨k, hk.trans (Nat.lt_succ_self N), hm⟩⟩
            have hfN : f_n N ω = 0 := Set.indicator_of_notMem hN _
            rw [hfN, add_zero]
            by_cases hm : ω ∈ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀}
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (heq.mpr hm)]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt heq.mp hm)]
      have h_ce_eq : H =ᵐ[P] P_cond (⋃ n, (Eseq n ∩ S₀)) := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hf_u_int
          (fun A _ _ ↦ hH_int.integrableOn) ?_
          (hH_sm.mono (le_rfl : ℱ t ≤ ℱ t)).aestronglyMeasurable
        intro A hA _
        let sG (N : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range N, g k ω
        let sF (N : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range N, f_n k ω
        have h_lim_G : Tendsto (fun N ↦ ∫ ω in A, sG N ω ∂P) atTop (𝓝 (∫ ω in A, H ω ∂P)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun N ↦ (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
              stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable)
            (integrable_const (1 : ℝ)) (fun N ↦ ae_restrict_of_ae <| by
              filter_upwards [h_ae_all, h_top_le_one] with ω hω htop1
              have hnn : 0 ≤ sG N ω := Finset.sum_nonneg fun k _ ↦ (hω k).2
              have hle : sG N ω ≤ ∫ u in S₀, p t u.toNNReal ω := by
                dsimp only [sG]; simp_rw [← fun k ↦ (hω k).1]; exact hp_le_top ω N
              rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle.trans htop1)
            (ae_restrict_of_ae <| by
              filter_upwards [h_ae_all, hH_ae] with ω hω hHω
              have hsum_g : HasSum (fun n ↦ g n ω) (H ω) := by
                rw [← hHω]; simpa only [fun n ↦ (hω n).1] using h_lhs_sum ω
              exact hsum_g.tendsto_sum_nat)
        have h_lim_F : Tendsto (fun N ↦ ∫ ω in A, sF N ω ∂P) atTop (𝓝 (∫ ω in A, f_u ω ∂P)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun N ↦ (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
              stronglyMeasurable_const.indicator
                ((NNReal.continuous_coe.measurable.comp hτ) (hS_m k))).aestronglyMeasurable)
            (integrable_const (1 : ℝ)) (fun N ↦ ae_of_all _ fun ω ↦ by
              dsimp only [sF]; rw [h_sum_f, Real.norm_eq_abs]
              by_cases hm : ω ∈ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀}
              · rw [Set.indicator_of_mem hm]; norm_num
              · rw [Set.indicator_of_notMem hm]; norm_num)
            (ae_of_all _ fun ω ↦ by
              by_cases hmem : ω ∈ {ω | (τ ω : ℝ) ∈ ⋃ n, (Eseq n ∩ S₀)}
              · rcases Set.mem_iUnion.mp hmem with ⟨n₀, hn₀⟩
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [Filter.eventually_ge_atTop (n₀ + 1)] with N hN
                have hex : ω ∈ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀} := ⟨n₀, by omega, hn₀⟩
                dsimp only [sF, f_u]
                rw [h_sum_f, Set.indicator_of_mem hex, Set.indicator_of_mem hmem]
              · refine tendsto_const_nhds.congr' ?_
                filter_upwards with N
                have hno : ω ∉ {ω | ∃ k < N, (τ ω : ℝ) ∈ Eseq k ∩ S₀} :=
                  fun ⟨k, _, hk⟩ ↦ hmem (Set.mem_iUnion.mpr ⟨k, hk⟩)
                dsimp only [sF, f_u]
                rw [h_sum_f, Set.indicator_of_notMem hno, Set.indicator_of_notMem hmem])
        have hs_eq : (fun N ↦ ∫ ω in A, sG N ω ∂P) = fun N ↦ ∫ ω in A, sF N ω ∂P :=
          funext fun N ↦ by
            dsimp only [sG, sF]
            rw [integral_finsetSum _ (fun k _ ↦ integrable_condExp.integrableOn),
              integral_finsetSum _ (fun k _ ↦ (hf_n_int k).integrableOn)]
            exact Finset.sum_congr rfl fun k _ ↦ setIntegral_condExp (ℱ.le t) (hf_n_int k) hA
        rw [hs_eq] at h_lim_G; exact tendsto_nhds_unique h_lim_G h_lim_F
      rw [hi_union]; exact hH_ae.trans h_ce_eq
  have hB_eq : B ∩ S₀ = B := Set.inter_eq_left.mpr hBsub
  simpa only [hB_eq] using hMain B hBm

/-- **Non-atomicity on `(t, T]`**: if `τ` admits a conditional default density on `[0, T]` under
a finite measure `P`, then `τ` assigns zero measure to every singleton `{s}` with `t < s ≤ T`.
In particular, deterministic or purely atomic random times taking values in `(0, T]` cannot admit
a conditional default density. -/
theorem HasConditionalDefaultDensity.measure_eq_singleton_zero [IsFiniteMeasure P]
    (hτ : Measurable τ) (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t s : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hst : t < s) (hsT : s ≤ T) :
    P {ω | τ ω = s} = 0 := by
  let sSeq (n : ℕ) : ℝ≥0 := max t (s - 1 / ((n : ℝ≥0) + 1))
  have hle_t (n : ℕ) : t ≤ sSeq n := le_max_left _ _
  have hlt_s (n : ℕ) : sSeq n < s :=
    max_lt hst (tsub_lt_self (ht.1.trans_lt hst) (by positivity))
  have hsub (n : ℕ) : {ω | τ ω = s} ⊆ {ω | sSeq n < τ ω ∧ τ ω ≤ s} :=
    fun ω (hω : τ ω = s) ↦ ⟨hω ▸ hlt_s n, hω.le⟩
  have h_real_eq (n : ℕ) :
      P.real {ω | sSeq n < τ ω ∧ τ ω ≤ s} =
        ∫ ω, (∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω) ∂P := by
    have hm : MeasurableSet {ω | sSeq n < τ ω ∧ τ ω ≤ s} :=
      (hτ measurableSet_Ioi).inter (hτ measurableSet_Iic)
    rw [integral_congr_ae (hp.integral_Ioc_ae_eq_condExp hτ ht (hle_t n) (hlt_s n).le hsT),
      integral_condExp (ℱ.le t), integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
  have h_tendsto_inner (ω : Ω) :
      Tendsto (fun n ↦ ∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω) atTop (𝓝 0) := by
    let F (n : ℕ) (u : ℝ) : ℝ :=
      (Set.Ioc (sSeq n : ℝ) (s : ℝ)).indicator (fun v ↦ p t v.toNNReal ω) u
    have hF_aesm (n : ℕ) :
        AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))) :=
      (hp.integrableOn ht ω).aestronglyMeasurable.indicator measurableSet_Ioc
    have hF_bound (n : ℕ) : ∀ᵐ u ∂(volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))),
        ‖F n u‖ ≤ ‖p t u.toNNReal ω‖ := ae_of_all _ fun u ↦ by
      dsimp only [F]; by_cases hu : u ∈ Set.Ioc (sSeq n : ℝ) (s : ℝ) <;> simp [hu]
    have h_sSeq_tendsto : Tendsto (fun n : ℕ ↦ (sSeq n : ℝ)) atTop (𝓝 (s : ℝ)) := by
      have hsub_lim : Tendsto (fun n : ℕ ↦ (s : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      have h_eq : (fun n : ℕ ↦ (sSeq n : ℝ)) =
          fun (n : ℕ) ↦ max (t : ℝ) (max ((s : ℝ) - 1 / ((n : ℝ) + 1)) 0) := by
        ext n; dsimp only [sSeq]; rw [NNReal.coe_max, NNReal.coe_sub_def]; push_cast; rfl
      rw [h_eq]
      have h_lim := (tendsto_const_nhds (x := (t : ℝ))).max
        (hsub_lim.max (tendsto_const_nhds (x := (0 : ℝ))))
      simpa only [max_eq_left s.coe_nonneg, max_eq_right (NNReal.coe_le_coe.mpr hst.le)] using
        h_lim
    have hne : ∀ᵐ u ∂volume, u ≠ (s : ℝ) := by simp [ae_iff, measure_singleton]
    have hF_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioc (t : ℝ) (T : ℝ))),
        Tendsto (fun n ↦ F n u) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_of_ae hne] with u hu
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · obtain ⟨N, hN⟩ := (tendsto_order.mp h_sSeq_tendsto).1 u hlt |>.exists_forall_of_atTop
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hm : u ∉ Set.Ioc (sSeq n : ℝ) (s : ℝ) := fun h ↦ not_lt.mpr h.1.le (hN n hn)
        exact (Set.indicator_of_notMem hm _).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards with n
        have hm : u ∉ Set.Ioc (sSeq n : ℝ) (s : ℝ) := fun h ↦ not_le.mpr hgt h.2
        exact (Set.indicator_of_notMem hm _).symm
    have h_lim := tendsto_integral_of_dominated_convergence (fun u ↦ ‖p t u.toNNReal ω‖)
      hF_aesm (hp.integrableOn ht ω).norm hF_bound hF_lim
    have h_eq_int (n : ℕ) :
        ∫ u in Set.Ioc (t : ℝ) (T : ℝ), F n u =
          ∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω := by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
        (Set.Ioc_subset_Ioc (NNReal.coe_le_coe.mpr (hle_t n)) (NNReal.coe_le_coe.mpr hsT))]
    simpa only [h_eq_int, integral_zero] using h_lim
  have h_top_le_one : (fun ω ↦ ∫ u in Set.Ioc (t : ℝ) (T : ℝ), p t u.toNNReal ω) ≤ᵐ[P]
      fun _ ↦ (1 : ℝ) :=
    (hp.integral_Ioc_ae_le_survival ht).trans (conditionalSurvival_ae_le_one ℱ P hτ t)
  have h_outer_lim :
      Tendsto (fun n ↦ ∫ ω, (∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω) ∂P)
        atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable.congr
        (hp.integral_Ioc_ae_eq_condExp hτ ht (hle_t n) (hlt_s n).le hsT).symm)
      (integrable_const (1 : ℝ)) (fun n ↦ by
        filter_upwards [h_top_le_one] with ω htop1
        have h_sub : Set.Ioc (sSeq n : ℝ) (s : ℝ) ⊆ Set.Ioc (t : ℝ) (T : ℝ) :=
          Set.Ioc_subset_Ioc (NNReal.coe_le_coe.mpr (hle_t n)) (NNReal.coe_le_coe.mpr hsT)
        have hp_nn : ∀ u ∈ Set.Ioc (t : ℝ) (T : ℝ), 0 ≤ p t u.toNNReal ω := fun u hu ↦
          hp.nonneg ht ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩ ω
        have hnn : 0 ≤ ∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω :=
          setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hp_nn u (h_sub hu)
        have hle : (∫ u in Set.Ioc (sSeq n : ℝ) (s : ℝ), p t u.toNNReal ω) ≤
            ∫ u in Set.Ioc (t : ℝ) (T : ℝ), p t u.toNNReal ω :=
          setIntegral_mono_set (hp.integrableOn ht ω)
            (ae_restrict_of_forall_mem measurableSet_Ioc hp_nn) (Filter.Eventually.of_forall h_sub)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle.trans htop1)
      (ae_of_all _ h_tendsto_inner)
    simpa only [integral_zero] using h
  have h_real_le0 : P.real {ω | τ ω = s} ≤ 0 :=
    ge_of_tendsto h_outer_lim (Eventually.of_forall fun n ↦
      (h_real_eq n) ▸ measureReal_mono (hsub n))
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp
    (le_antisymm h_real_le0 measureReal_nonneg)

/-- Right-derivative recovery of `p t u ω` on `[t, T)` via Lebesgue averages over `(u, u + h]`. -/
theorem HasConditionalDefaultDensity.tendsto_integral_div_eq
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    {t u : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hu : u ∈ Set.Ico t T) (ω : Ω) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), p t v.toNNReal ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (p t u ω)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp (hp.continuousWithinAt ht hu ω) (ε / 2) (half_pos hε)
  have hTu : (0 : ℝ) < (T : ℝ) - (u : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu.2)
  refine ⟨min δ₀ ((T : ℝ) - (u : ℝ)), lt_min hδ₀ hTu, fun h hh_pos hh_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hh_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
  have hh_le_T : (u : ℝ) + h ≤ (T : ℝ) := by
    linarith [hh_dist.trans_le (min_le_right δ₀ ((T : ℝ) - (u : ℝ)))]
  have hh_lt_δ₀ : h < δ₀ := hh_dist.trans_le (min_le_left δ₀ ((T : ℝ) - (u : ℝ)))
  have hint_uh :
      IntegrableOn (fun v : ℝ ↦ p t v.toNNReal ω) (Set.Ioc (u : ℝ) ((u : ℝ) + h)) volume :=
    (hp.integrableOn ht ω).mono_set
      (Set.Ioc_subset_Ioc (NNReal.coe_le_coe.mpr hu.1) hh_le_T)
  have hconst_int :
      IntegrableOn (fun _ : ℝ ↦ p t u ω) (Set.Ioc (u : ℝ) ((u : ℝ) + h)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have heps_int :
      IntegrableOn (fun _ : ℝ ↦ ε / 2) (Set.Ioc (u : ℝ) ((u : ℝ) + h)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hconst_eq : ∫ _ in Set.Ioc (u : ℝ) ((u : ℝ) + h), p t u ω = h * p t u ω := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
      show (u : ℝ) + h - (u : ℝ) = h by ring, smul_eq_mul]
  have heps_eq : ∫ _ in Set.Ioc (u : ℝ) ((u : ℝ) + h), (ε / 2 : ℝ) = h * (ε / 2) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
      show (u : ℝ) + h - (u : ℝ) = h by ring, smul_eq_mul]
  have hpt_bound : ∀ v ∈ Set.Ioc (u : ℝ) ((u : ℝ) + h), |p t v.toNNReal ω - p t u ω| ≤ ε / 2 :=
    fun v hv ↦ by
      have hv0 : 0 ≤ v := le_trans u.coe_nonneg hv.1.le
      have hv_mem : v.toNNReal ∈ Set.Icc u T :=
        ⟨(Real.le_toNNReal_iff_coe_le hv0).mpr hv.1.le,
          Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans hh_le_T)⟩
      have hv_dist : dist v.toNNReal u < δ₀ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal v hv0, abs_of_pos (sub_pos.mpr hv.1)]
        linarith [hv.2]
      have hlt := hcont hv_mem hv_dist
      rw [Real.dist_eq] at hlt
      exact hlt.le
  have h_abs_int :
      |∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), (p t v.toNNReal ω - p t u ω)| ≤ h * (ε / 2) :=
    calc
      |∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), (p t v.toNNReal ω - p t u ω)|
          ≤ ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), |p t v.toNNReal ω - p t u ω| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc (u : ℝ) ((u : ℝ) + h), (ε / 2 : ℝ) :=
        setIntegral_mono_on (hint_uh.sub hconst_int).abs heps_int measurableSet_Ioc hpt_bound
      _ = h * (ε / 2) := heps_eq
  have h_eq : h⁻¹ * (∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), p t v.toNNReal ω) - p t u ω =
      h⁻¹ * ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), (p t v.toNNReal ω - p t u ω) := by
    rw [integral_sub hint_uh hconst_int, hconst_eq]
    field_simp [hh_pos.ne']
  rw [Real.dist_eq, h_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  calc
    h⁻¹ * |∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + h), (p t v.toNNReal ω - p t u ω)|
        ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left h_abs_int (inv_nonneg.mpr hh_pos.le)
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

/-- **Almost-sure uniqueness of conditional default densities on `[t, T)`**: any two conditional
default densities `p` and `p'` for `(ℱ, P, τ)` on `[0, T]` agree `P`-a.e. at every
`t ∈ [0, T]` and `u ∈ [t, T)`. -/
theorem HasConditionalDefaultDensity.ae_eq_of_eq {p' : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    (hp' : HasConditionalDefaultDensity ℱ P τ T p')
    {t u : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) (hu : u ∈ Set.Ico t T) :
    (fun ω ↦ p t u ω) =ᵐ[P] fun ω ↦ p' t u ω := by
  have hTu : (0 : ℝ) < (T : ℝ) - (u : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu.2)
  let hSeq (n : ℕ) : ℝ := min (((T : ℝ) - (u : ℝ)) / 2) (1 / ((n : ℝ) + 1))
  have hh_pos (n : ℕ) : 0 < hSeq n := lt_min (half_pos hTu) (by positivity)
  have hh_le_T (n : ℕ) : (u : ℝ) + hSeq n ≤ (T : ℝ) := by
    linarith [min_le_left (((T : ℝ) - (u : ℝ)) / 2) (1 / ((n : ℝ) + 1))]
  let bSeq (n : ℕ) : ℝ≥0 := ⟨(u : ℝ) + hSeq n, add_nonneg u.coe_nonneg (hh_pos n).le⟩
  have hub (n : ℕ) : u ≤ bSeq n := NNReal.coe_le_coe.mp (le_add_of_nonneg_right (hh_pos n).le)
  have hbT (n : ℕ) : bSeq n ≤ T := NNReal.coe_le_coe.mp (hh_le_T n)
  have h_ae_n (n : ℕ) :
      (fun ω ↦ ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p t v.toNNReal ω) =ᵐ[P]
        fun ω ↦ ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p' t v.toNNReal ω :=
    (hp.integral_Ioc_ae_eq_sub ht hu.1 (hub n) (hbT n)).trans
      (hp'.integral_Ioc_ae_eq_sub ht hu.1 (hub n) (hbT n)).symm
  have h_tendsto_hSeq : Tendsto hSeq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hh_pos⟩
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [min_eq_right (half_pos hTu).le] using
      tendsto_const_nhds (x := ((T : ℝ) - (u : ℝ)) / 2) |>.min h1
  filter_upwards [ae_all_iff.mpr h_ae_n] with ω hω
  have hp_lim : Tendsto (fun n ↦ (hSeq n)⁻¹ *
      ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p t v.toNNReal ω) atTop (𝓝 (p t u ω)) :=
    (hp.tendsto_integral_div_eq ht hu ω).comp h_tendsto_hSeq
  have hp'_lim : Tendsto (fun n ↦ (hSeq n)⁻¹ *
      ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p' t v.toNNReal ω) atTop (𝓝 (p' t u ω)) :=
    (hp'.tendsto_integral_div_eq ht hu ω).comp h_tendsto_hSeq
  have hfun_eq : (fun n ↦ (hSeq n)⁻¹ *
      ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p t v.toNNReal ω) =
      fun n ↦ (hSeq n)⁻¹ * ∫ v in Set.Ioc (u : ℝ) ((u : ℝ) + hSeq n), p' t v.toNNReal ω :=
    funext fun n ↦ by rw [hω n]
  rw [hfun_eq] at hp_lim
  exact tendsto_nhds_unique hp_lim hp'_lim

/-- **Almost-sure uniqueness of hazard intensity on `[0, T)`**: any two conditional default
densities `p` and `p'` for `(ℱ, P, τ)` on `[0, T]` induce `P`-a.e. identical hazard intensities
`hazardIntensity p (conditionalSurvival ℱ P τ) t` for every `t ∈ [0, T)`. -/
theorem HasConditionalDefaultDensity.hazardIntensity_ae_eq {p' : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hp : HasConditionalDefaultDensity ℱ P τ T p)
    (hp' : HasConditionalDefaultDensity ℱ P τ T p')
    {t : ℝ≥0} (ht : t ∈ Set.Ico (0 : ℝ≥0) T) :
    hazardIntensity p (conditionalSurvival ℱ P τ) t =ᵐ[P]
      hazardIntensity p' (conditionalSurvival ℱ P τ) t := by
  filter_upwards [hp.ae_eq_of_eq hp' ⟨ht.1, ht.2.le⟩ ⟨le_rfl, ht.2⟩] with ω hω
  simp only [hazardIntensity_def, hω]

end HasConditionalDefaultDensityAPI

/-! #### Unconditional density-hazard bridge to `TauCeti.Probability.Hazard` -/

/-- Exact finite-horizon tail decomposition for any real probability law with nonnegative density
`f`: for all `t ≤ T`, `(∫ u in Ioc t T, f u) + (1 - cdf μ T) = 1 - cdf μ t`. -/
theorem one_sub_cdf_eq_integral_Ioc_add_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {t T : ℝ} (htT : t ≤ T) :
    (∫ u in Set.Ioc t T, f u) + (1 - cdf μ T) = 1 - cdf μ t := by
  have hinc := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn t T
  rw [intervalIntegral.integral_of_le htT] at hinc
  linarith

/-- Combined unconditional bridge to `TauCeti.Probability.Hazard`: for a probability law
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` carried by `[0, ∞)` with positive survival at `T`,
both the exponential hazard representation
`1 - cdf μ t = Real.exp (-∫ s in 0..t, f s / (1 - cdf μ s))` and the exact finite-horizon tail
decomposition `(∫ u in Ioc t T, f u) + (1 - cdf μ T) = 1 - cdf μ t` hold for every `t ∈ [0, T]`. -/
theorem one_sub_cdf_eq_exp_neg_integral_hazard_and_tail_of_eq_withDensity
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0)
    {T : ℝ} (hST : cdf μ T < 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    1 - cdf μ t = Real.exp (-∫ s in (0 : ℝ)..t, f s / (1 - cdf μ s)) ∧
      (∫ u in Set.Ioc t T, f u) + (1 - cdf μ T) = 1 - cdf μ t :=
  ⟨TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity hμ hfm hnn h0
      ((monotone_cdf μ ht.2).trans_lt hST),
    one_sub_cdf_eq_integral_Ioc_add_of_eq_withDensity hμ hfm hnn ht.2⟩

private lemma integral_exp_neg_Ioc {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, Real.exp (-u) = Real.exp (-a) - Real.exp (-b) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u := fun u _ ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      ((hasDerivAt_id u).fun_neg).exp
    simpa only [mul_neg_one, neg_neg] using h2.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a b)]; ring

/-- **Tail-term sharpness theorem**: for the standard `Exp(1)` density `f u = Real.exp (-u)` on
`[0, 1]`, the truncated integral `∫ u in Ioc 1 1, Real.exp (-u)` equals `0` whereas the true
survival probability is `Real.exp (-1) > 0` (so omitting the tail term fails), while including the
tail term `Real.exp (-1)` yields the exact survival identity
`(∫ u in Ioc t 1, Real.exp (-u)) + Real.exp (-1) = Real.exp (-t)` for every `t ∈ [0, 1]`. -/
theorem exists_exponential_tail_ne_zero :
    (∫ u in Set.Ioc (1 : ℝ) 1, Real.exp (-u)) = 0 ∧
      0 < Real.exp (-1 : ℝ) ∧
      (∫ u in Set.Ioc (1 : ℝ) 1, Real.exp (-u)) ≠ Real.exp (-1 : ℝ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ u in Set.Ioc t 1, Real.exp (-u)) + Real.exp (-1 : ℝ) = Real.exp (-t)) := by
  have h1 : (∫ u in Set.Ioc (1 : ℝ) 1, Real.exp (-u)) = 0 := by simp
  have hpos : (0 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  refine ⟨h1, hpos, by rw [h1]; exact hpos.ne, fun t ht ↦ ?_⟩
  rw [integral_exp_neg_Ioc ht.2]; ring

/-- Unconditional `HasConditionalDefaultDensity` realization for `Exp(1)` on the trivial filtration
`⊥`: the constant density `p t u _ = Real.exp (-(u : ℝ))` satisfies `HasConditionalDefaultDensity`
for every finite horizon `T : ℝ≥0`. -/
theorem hasConditionalDefaultDensity_expOne_bot (T : ℝ≥0) :
    let μ : Measure ℝ := ProbabilityTheory.expMeasure 1
    let τ : ℝ → ℝ≥0 := fun x ↦ x.toNNReal
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
      Filtration.const (ι := ℝ≥0) (⊥ : MeasurableSpace ℝ) bot_le
    HasConditionalDefaultDensity ℱ μ τ T (fun _ u _ ↦ Real.exp (-(u : ℝ))) := by
  dsimp only
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  refine ⟨fun _ _ _ _ ↦ stronglyMeasurable_const, fun _ _ _ _ _ ↦ (Real.exp_pos _).le,
    fun t _ _ ↦ ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun (Set.EqOn.symm fun u hu ↦ by
        dsimp only; rw [Real.coe_toNNReal u (le_trans t.coe_nonneg hu.1.le)]; rfl)
      measurableSet_Ioc,
    fun _ _ _ _ _ ↦
      (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).continuousWithinAt,
    fun t _ s hs ↦ ?_⟩
  have hsurv (r : ℝ≥0) :
      conditionalTailSurvival (Filtration.const (ι := ℝ≥0) (⊥ : MeasurableSpace ℝ) bot_le)
          (ProbabilityTheory.expMeasure 1) (fun x ↦ x.toNNReal) r t =
        fun _ ↦ Real.exp (-(r : ℝ)) := by
    rw [conditionalTailSurvival_def, Filtration.const_apply, condExp_bot]
    have hset : {x : ℝ | r < x.toNNReal} = Set.Ioi (r : ℝ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      refine ⟨fun h ↦ ?_, fun h ↦ by
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal x (r.coe_nonneg.trans h.le)]⟩
      have hx0 : 0 < x := lt_of_not_ge fun hle ↦ not_lt_bot (Real.toNNReal_of_nonpos hle ▸ h)
      rwa [← Real.coe_toNNReal x hx0.le, NNReal.coe_lt_coe]
    ext _; rw [hset, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (r : ℝ), ite_eq_left r.coe_nonneg,
      one_mul]
  rw [hsurv T, hsurv s]
  refine .of_forall fun _ ↦ ?_
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioc (show Set.EqOn _ (fun u : ℝ ↦ Real.exp (-u)) _
      from fun u hu ↦ by rw [Real.coe_toNNReal u (le_trans s.coe_nonneg hu.1.le)]),
    integral_exp_neg_Ioc (NNReal.coe_le_coe.mpr hs.2)]
  ring

end CompensatedAndHazard

/-! ### 3. Jacod density ratio and martingale transfer -/

section JacodDensityRatio

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Jacod density ratio `r(t, u, ω) = p(t, u, ω) / p(0, u, ω)`. Meaningful under the explicit
positivity guard `0 < p 0 u ω`. -/
def jacodDensityRatio (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) : ℝ :=
  p t u ω / p 0 u ω

/-- Definitional expansion of `jacodDensityRatio`. -/
theorem jacodDensityRatio_def (p : ℝ≥0 → ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) :
    jacodDensityRatio p t u ω = p t u ω / p 0 u ω := by rfl

@[simp, grind =]
theorem jacodDensityRatio_zero {p : ℝ≥0 → ℝ≥0 → Ω → ℝ} {u : ℝ≥0} {ω : Ω}
    (hp0 : 0 < p 0 u ω) : jacodDensityRatio p 0 u ω = 1 := by
  rw [jacodDensityRatio_def, div_self hp0.ne']

theorem jacodDensityRatio_nonneg {p : ℝ≥0 → ℝ≥0 → Ω → ℝ} {t u : ℝ≥0} {ω : Ω}
    (hpt : 0 ≤ p t u ω) (hp0 : 0 < p 0 u ω) : 0 ≤ jacodDensityRatio p t u ω :=
  div_nonneg hpt hp0.le

theorem jacodDensityRatio_mul_base {p : ℝ≥0 → ℝ≥0 → Ω → ℝ} {t u : ℝ≥0} {ω : Ω}
    (hp0 : 0 < p 0 u ω) : jacodDensityRatio p t u ω * p 0 u ω = p t u ω := by
  rw [jacodDensityRatio_def, div_mul_cancel₀ _ hp0.ne']

/-- **Martingale transfer under progressive enlargement via density change**: for a decoupling
measure `Q = P.withDensity w` (with conditional density process `Z` strongly adapted to
`progressiveEnlargement ℱ hτ`), a strongly adapted `Q`-integrable process `X` is a
`(progressiveEnlargement ℱ hτ, Q)`-martingale iff `Z • X` is a
`(progressiveEnlargement ℱ hτ, P)`-martingale. -/
theorem martingale_progressiveEnlargement_withDensity_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    [SigmaFiniteFiltration P (progressiveEnlargement ℱ hτ)]
    {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P) [IsFiniteMeasure (P.withDensity w)]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted (progressiveEnlargement ℱ hτ) X)
    (hint : ∀ t, Integrable (X t) (P.withDensity w))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted (progressiveEnlargement ℱ hτ) Z)
    (hZeq : ∀ t, Z t =ᵐ[P] P[fun x ↦ (w x).toReal | progressiveEnlargement ℱ hτ t]) :
    Martingale X (progressiveEnlargement ℱ hτ) (P.withDensity w) ↔
      Martingale (fun t ω ↦ Z t ω • X t ω) (progressiveEnlargement ℱ hτ) P :=
  hX.martingale_withDensity_iff_of_ae_eq_condExp hw hint hZ hZeq

/-- Specialization to scalar processes with Jacod conditional density ratio `Z_t(ω) = r(t, τ ω, ω)`:
if `Q = P.withDensity w` is finite and `t ↦ jacodDensityRatio p t (τ ω) ω` is a strongly adapted
version of `P[w.toReal | 𝒢_t]`, then `X` is a `(𝒢, Q)`-martingale iff
`t ↦ ω ↦ jacodDensityRatio p t (τ ω) ω * X t ω` is a `(𝒢, P)`-martingale. -/
theorem martingale_progressiveEnlargement_withDensity_iff_jacodDensityRatio
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    [SigmaFiniteFiltration P (progressiveEnlargement ℱ hτ)]
    {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P) [IsFiniteMeasure (P.withDensity w)]
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted (progressiveEnlargement ℱ hτ) X)
    (hint : ∀ t, Integrable (X t) (P.withDensity w))
    {p : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hr : StronglyAdapted (progressiveEnlargement ℱ hτ)
      (fun t ω ↦ jacodDensityRatio p t (τ ω) ω))
    (hreq : ∀ t, (fun ω ↦ jacodDensityRatio p t (τ ω) ω) =ᵐ[P]
      P[fun x ↦ (w x).toReal | progressiveEnlargement ℱ hτ t]) :
    Martingale X (progressiveEnlargement ℱ hτ) (P.withDensity w) ↔
      Martingale (fun t ω ↦ jacodDensityRatio p t (τ ω) ω * X t ω)
        (progressiveEnlargement ℱ hτ) P :=
  martingale_progressiveEnlargement_withDensity_iff hτ hw hX hint hr hreq

end JacodDensityRatio

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin 2 → Bool`, `Unit`, and `Exp(1)` -/

section DefaultTimeWitnesses

private def coinRefFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t < 1 then ⊥ else MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
  mono' s t hst := by
    dsimp only; split_ifs with hs ht ht <;>
      first | exact le_rfl | exact bot_le | exact absurd (lt_of_le_of_lt hst ht) hs
  le' t := by split_ifs; exacts [bot_le, (measurable_pi_apply 0).comap_le]

private def coinDefaultTime (ω : Fin 2 → Bool) : ℝ≥0 := if ω 1 then 1 else 2

private lemma measurable_coinDefaultTime : Measurable coinDefaultTime := Measurable.of_discrete

private lemma defaultFiltration_coinDefaultTime_le (t : ℝ≥0) :
    defaultFiltration measurable_coinDefaultTime t ≤
      MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance := by
  rw [defaultFiltration_apply]; refine iSup₂_le fun s _ ↦ ?_
  have hcomp : defaultIndicator coinDefaultTime s =
      (fun b : Bool ↦ if (if b then (1 : ℝ≥0) else 2) ≤ s then (1 : ℝ) else 0) ∘
        fun ω : Fin 2 → Bool ↦ ω 1 := funext fun ω ↦ by
    simp only [Function.comp_apply, defaultIndicator_def]; rfl
  rw [hcomp]
  exact (Measurable.of_discrete.comp (comap_measurable _)).comap_le

private lemma defaultFiltration_coinDefaultTime_of_lt_one {t : ℝ≥0} (ht : t < 1) :
    defaultFiltration measurable_coinDefaultTime t = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [defaultFiltration_apply]; refine iSup₂_le fun s hst ↦ ?_
  have hconst : defaultIndicator coinDefaultTime s = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
    refine defaultIndicator_of_lt ?_
    have hs1 : s < 1 := lt_of_le_of_lt hst ht
    dsimp [coinDefaultTime]; split_ifs; exacts [hs1, hs1.trans (by norm_num)]
  rw [hconst, MeasurableSpace.comap_const]

private lemma defaultFiltration_coinDefaultTime_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    defaultFiltration measurable_coinDefaultTime t =
      MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance := by
  refine le_antisymm (defaultFiltration_coinDefaultTime_le t) ?_
  have hmem : MeasurableSet[defaultFiltration measurable_coinDefaultTime t]
      {ω : Fin 2 → Bool | ω 1 = true} := by
    have heq : {ω : Fin 2 → Bool | ω 1 = true} = {ω | coinDefaultTime ω ≤ 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, coinDefaultTime]; cases ω 1 <;> norm_num
    rw [heq]
    exact (defaultFiltration measurable_coinDefaultTime).mono ht _
      (measurableSet_defaultFiltration_le measurable_coinDefaultTime 1)
  rintro _ ⟨U, _, rfl⟩
  by_cases hT : true ∈ U <;> by_cases hF : false ∈ U
  · rw [show U = Set.univ from Set.eq_univ_iff_forall.mpr fun b ↦ b.casesOn hF hT,
      Set.preimage_univ]
    exact @MeasurableSet.univ _ (defaultFiltration measurable_coinDefaultTime t)
  · rw [show U = {true} from Set.ext fun b ↦ b.casesOn (by simp [hF]) (by simp [hT])]
    exact hmem
  · have hU : U = {false} := Set.ext fun b ↦ b.casesOn (by simp [hF]) (by simp [hT])
    have hc : (fun ω : Fin 2 → Bool ↦ ω 1) ⁻¹' {false} = ({ω | ω 1 = true})ᶜ := by
      ext ω; cases ω 1 <;> simp
    rw [hU, hc]; exact hmem.compl
  · rw [show U = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun b ↦ b.casesOn hF hT,
      Set.preimage_empty]
    exact @MeasurableSet.empty _ (defaultFiltration measurable_coinDefaultTime t)

private lemma twoCoinMeasure_integral_eval_rademacher (k : Fin 2) :
    ∫ ω, (if ω k then (1 : ℝ) else -1) ∂fairCoinPairMeasure = 0 := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmap := (measurePreserving_eval (fun _ : Fin 2 ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) k).map_eq
  have hcomp := (integral_map (μ := fairCoinPairMeasure) (φ := Function.eval k) (f := g)
    (measurable_pi_apply k).aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  change ∫ ω, g (Function.eval k ω) ∂fairCoinPairMeasure = 0
  rw [hcomp, fairCoinPairMeasure_def, hmap, ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [g]

/-- Positive `[Nontrivial]` witness on `Fin 2 → Bool`: for an independent reference filtration `ℱ`
and default time `τ` (taking values `1` and `2`), `τ` is a stopping time for
`progressiveEnlargement ℱ hτ`, both `ℱ` and `defaultFiltration hτ` are immersed in the progressive
enlargement, `defaultIndicator τ` has a unit jump at `τ ω`, and nontrivial `L²`-martingales from
`ℱ` and `defaultFiltration hτ` are strongly orthogonal under the progressive enlargement. -/
theorem exists_progressiveEnlargement_immersed_and_stronglyOrthogonal :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (τ : (Fin 2 → Bool) → ℝ≥0) (hτ : Measurable τ) (M N : ℝ≥0 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      IsStoppingTime (progressiveEnlargement ℱ hτ) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      IsImmersed ℱ (progressiveEnlargement ℱ hτ) P ∧
      IsImmersed (defaultFiltration hτ) (progressiveEnlargement ℱ hτ) P ∧
      IsStronglyOrthogonalMartingales (progressiveEnlargement ℱ hτ) P 0 M N ∧
      (∀ ω, jumpProcess (defaultIndicator τ) (τ ω) ω = 1) ∧
      M 1 ![true, false] ≠ M 1 ![false, false] ∧
      N 1 ![false, true] ≠ N 1 ![false, false] := by
  have hiInd : iIndep (fun k : Fin 2 ↦
      MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω k) inferInstance) fairCoinPairMeasure :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).iIndep
  have hInd : Indep (⨆ s, coinRefFiltration s)
      (⨆ s, defaultFiltration measurable_coinDefaultTime s) fairCoinPairMeasure := by
    refine indep_of_indep_of_le (hiInd.indep (by decide : (0 : Fin 2) ≠ 1)) ?_ ?_
    · refine iSup_le fun s ↦ ?_
      change (if s < 1 then ⊥ else _) ≤ _; split_ifs; exacts [bot_le, le_rfl]
    · exact iSup_le defaultFiltration_coinDefaultTime_le
  let M : ℝ≥0 → (Fin 2 → Bool) → ℝ := fun t ω ↦ if 1 ≤ t then (if ω 0 then 1 else -1) else 0
  let N : ℝ≥0 → (Fin 2 → Bool) → ℝ := fun t ω ↦ if 1 ≤ t then (if ω 1 then 1 else -1) else 0
  have hM_sa : StronglyAdapted coinRefFiltration M := fun t ↦ by
    by_cases ht : 1 ≤ t
    · have hseq : coinRefFiltration t =
          MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance := by
        change (if t < 1 then ⊥ else _) = _; rw [ite_eq_right (not_lt.mpr ht)]
      rw [hseq, show M t = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘
          fun ω : Fin 2 → Bool ↦ ω 0 from funext fun ω ↦ by simp [M, ht]]
      exact (Measurable.of_discrete.comp (comap_measurable _)).stronglyMeasurable
    · rw [show M t = 0 from funext fun ω ↦ by simp [M, ht]]; exact stronglyMeasurable_const
  have hN_sa : StronglyAdapted (defaultFiltration measurable_coinDefaultTime) N := fun t ↦ by
    by_cases ht : 1 ≤ t
    · rw [defaultFiltration_coinDefaultTime_of_one_le ht,
        show N t = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘
          fun ω : Fin 2 → Bool ↦ ω 1 from funext fun ω ↦ by simp [N, ht]]
      exact (Measurable.of_discrete.comp (comap_measurable _)).stronglyMeasurable
    · rw [show N t = 0 from funext fun ω ↦ by simp [N, ht]]; exact stronglyMeasurable_const
  have hM_mg : Martingale M coinRefFiltration fairCoinPairMeasure := by
    refine ⟨hM_sa, fun {s t} hst ↦ ?_⟩
    by_cases hs : 1 ≤ s
    · rw [show M t = M s from funext fun ω ↦ by simp [M, hs, hs.trans hst],
        condExp_of_stronglyMeasurable (coinRefFiltration.le s) (hM_sa s) Integrable.of_finite]
    · have hseq : coinRefFiltration s = ⊥ := by
        change (if s < 1 then ⊥ else _) = ⊥; rw [ite_eq_left (lt_of_not_ge hs)]
      rw [hseq, condExp_bot, show M s = 0 from funext fun ω ↦ by simp [M, hs]]
      by_cases ht : 1 ≤ t
      · rw [show M t = fun ω ↦ if ω 0 then (1 : ℝ) else -1 from funext fun ω ↦ by simp [M, ht],
          twoCoinMeasure_integral_eval_rademacher 0]; rfl
      · rw [show M t = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [M, ht], integral_zero]; rfl
  have hN_mg : Martingale N (defaultFiltration measurable_coinDefaultTime) fairCoinPairMeasure := by
    refine ⟨hN_sa, fun {s t} hst ↦ ?_⟩
    by_cases hs : 1 ≤ s
    · rw [show N t = N s from funext fun ω ↦ by simp [N, hs, hs.trans hst],
        condExp_of_stronglyMeasurable ((defaultFiltration measurable_coinDefaultTime).le s)
          (hN_sa s) Integrable.of_finite]
    · rw [defaultFiltration_coinDefaultTime_of_lt_one (lt_of_not_ge hs), condExp_bot,
        show N s = 0 from funext fun ω ↦ by simp [N, hs]]
      by_cases ht : 1 ≤ t
      · rw [show N t = fun ω ↦ if ω 1 then (1 : ℝ) else -1 from funext fun ω ↦ by simp [N, ht],
          twoCoinMeasure_integral_eval_rademacher 1]; rfl
      · rw [show N t = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [N, ht], integral_zero]; rfl
  have hM_L2 : IsL2Martingale coinRefFiltration fairCoinPairMeasure M :=
    ⟨hM_mg, fun _ ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun _ ↦ by dsimp [M]; split_ifs <;> norm_num)⟩
  have hN_L2 :
      IsL2Martingale (defaultFiltration measurable_coinDefaultTime) fairCoinPairMeasure N :=
    ⟨hN_mg, fun _ ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun _ ↦ by dsimp [N]; split_ifs <;> norm_num)⟩
  refine ⟨fairCoinPairMeasure, coinRefFiltration, coinDefaultTime, measurable_coinDefaultTime, M, N,
    inferInstance,
    isStoppingTime_progressiveEnlargement coinRefFiltration measurable_coinDefaultTime,
    isImmersed_progressiveEnlargement_left_of_indep measurable_coinDefaultTime hInd,
    isImmersed_progressiveEnlargement_right_of_indep measurable_coinDefaultTime hInd,
    isStronglyOrthogonalMartingales_progressiveEnlargement_of_indep
      measurable_coinDefaultTime hInd hM_L2 hN_L2,
    fun _ ↦ jumpProcess_defaultIndicator_eq_one (by
      dsimp [coinDefaultTime]; split_ifs <;> norm_num),
    by simp [M]; norm_num, by simp [N]; norm_num⟩

/-- Negative sharpness witness on `Fin 2 → Bool`: when the default time `τ` depends on the same
coin revealed at `t = 1` by `ℱ`, revealing `τ` early at `t = 0` breaks immersion
(`¬ IsImmersed ℱ (progressiveEnlargement ℱ hτ) P`). -/
theorem exists_defaultTime_not_isImmersed_enlargement :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (τ : (Fin 2 → Bool) → ℝ≥0) (hτ : Measurable τ),
      IsProbabilityMeasure P ∧ ¬ IsImmersed ℱ (progressiveEnlargement ℱ hτ) P := by
  let τ : (Fin 2 → Bool) → ℝ≥0 := fun ω ↦ if ω 0 then 0 else 1
  have hτ : Measurable τ := Measurable.of_discrete
  refine ⟨fairCoinPairMeasure, coinRefFiltration, τ, hτ, inferInstance, fun hImm ↦ ?_⟩
  let f : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else -1
  have hsm1 : StronglyMeasurable[coinRefFiltration 1] f := by
    have hseq : coinRefFiltration 1 =
        MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance := by
      change (if (1 : ℝ≥0) < 1 then ⊥ else _) = _; rw [ite_eq_right (lt_irrefl _)]
    rw [hseq]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable _) |>.stronglyMeasurable
  have hce := (isImmersed_iff_le_and_condExp_ae_eq.mp hImm).2 (zero_le : (0 : ℝ≥0) ≤ 1)
    hsm1 Integrable.of_finite
  have hG0 : StronglyMeasurable[progressiveEnlargement coinRefFiltration hτ 0] f := by
    have hset : MeasurableSet[defaultFiltration hτ 0] {ω : Fin 2 → Bool | ω 0 = true} := by
      rw [show {ω : Fin 2 → Bool | ω 0 = true} = {ω | τ ω ≤ 0} from by
        ext ω; simp only [Set.mem_ofPred_eq, τ]; cases ω 0 <;> norm_num]
      exact measurableSet_defaultFiltration_le hτ 0
    have hmem : MeasurableSet[progressiveEnlargement coinRefFiltration hτ 0]
        {ω : Fin 2 → Bool | ω 0 = true} :=
      defaultFiltration_le_progressiveEnlargement coinRefFiltration hτ 0 _ hset
    rw [show f = fun ω ↦ if ω ∈ {ω : Fin 2 → Bool | ω 0 = true} then (1 : ℝ) else -1 from
      funext fun ω ↦ by simp [f]]
    exact (Measurable.ite hmem measurable_const measurable_const).stronglyMeasurable
  have hL : fairCoinPairMeasure[f | progressiveEnlargement coinRefFiltration hτ 0] = f :=
    condExp_of_stronglyMeasurable ((progressiveEnlargement coinRefFiltration hτ).le 0) hG0
      Integrable.of_finite
  have hF0 : coinRefFiltration 0 = ⊥ := by
    change (if (0 : ℝ≥0) < 1 then ⊥ else _) = ⊥; rw [ite_eq_left zero_lt_one]
  rw [hL, hF0, condExp_bot, twoCoinMeasure_integral_eval_rademacher 0] at hce
  have hne : f (fun _ ↦ true) ≠ 0 := by simp [f]
  exact fairCoinPairMeasure_singleton_ne_zero (fun _ ↦ true) <|
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans (ae_iff.mp hce).le) bot_le

/-- Negative sharpness check: a deterministic positive default time `τ ≡ 1` on `Unit` cannot admit
any conditional default density on `[0, 1]`. -/
example (p : ℝ≥0 → ℝ≥0 → Unit → ℝ) :
    ¬ HasConditionalDefaultDensity
        (Filtration.const (ι := ℝ≥0) (⊥ : MeasurableSpace Unit) bot_le)
        (Measure.dirac ()) (fun _ ↦ (1 : ℝ≥0)) 1 p := by
  intro hp
  have h0 := hp.measure_eq_singleton_zero measurable_const ⟨le_rfl, zero_le_one⟩ zero_lt_one le_rfl
  simp at h0

/-- Negative sharpness check: perturbing the `Exp(1)` density along the diagonal `t = u` violates
`HasConditionalDefaultDensity` via right-continuity / uniqueness. -/
example :
    let μ : Measure ℝ := ProbabilityTheory.expMeasure 1
    let τ : ℝ → ℝ≥0 := fun x ↦ x.toNNReal
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
      Filtration.const (ι := ℝ≥0) (⊥ : MeasurableSpace ℝ) bot_le
    let p' : ℝ≥0 → ℝ≥0 → ℝ → ℝ := fun t u _ ↦ if u = t then 10 else Real.exp (-(u : ℝ))
    ¬ HasConditionalDefaultDensity ℱ μ τ 1 p' := by
  dsimp only; intro hp'
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  obtain ⟨x, hx⟩ := ((hasConditionalDefaultDensity_expOne_bot 1).ae_eq_of_eq hp'
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_lt_one⟩).exists
  norm_num at hx

end DefaultTimeWitnesses

end PaperLib.Probability

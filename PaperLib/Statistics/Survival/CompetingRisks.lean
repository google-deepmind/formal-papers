module

public import PaperLib.Statistics.Survival.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf.Density
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Independent Right Censoring, Nonparametric Identifiability, and Competing Risks

Right-censored observation pairs `(censoredTime T C, eventIndicator T C)`, the uncensored
subdistribution function `uncensoredSubdist`, product survival laws and subdistribution integral
representations under independent censoring, Peterson–Tsiatis hazard cancellation and unique
nonparametric survival reconstruction, Tsiatis's discrete nine-point counterexample demonstrating
marginal non-identifiability without independence, and competing-risks cumulative incidence
functions `cumIncidence` and cause-specific hazard integral representations.

## Main declarations

- `ProbabilityTheory.censoredTime`, `ProbabilityTheory.eventIndicator`,
  `ProbabilityTheory.censoredObs`: right-censored observed time, uncensored indicator, and
  observable pair.
- `ProbabilityTheory.uncensoredSubdist`: uncensored subdistribution (cumulative incidence)
  function.
- `ProbabilityTheory.survivalFun_map_censoredTime_eq_mul`,
  `ProbabilityTheory.uncensoredSubdist_eq_integral_Iic`: product survival law and subdistribution
  integral formula under independent censoring.
- `ProbabilityTheory.deriv_uncensoredSubdist_div_survivalFun`,
  `ProbabilityTheory.survivalFun_eq_exp_neg_integral_uncensoredSubdist`,
  `ProbabilityTheory.survivalFun_eq_of_map_censoredObs_eq`: Peterson–Tsiatis hazard cancellation
  and nonparametric survival identifiability.
- `ProbabilityTheory.tsiatisMarginal`, `ProbabilityTheory.tsiatisIndepLaw`,
  `ProbabilityTheory.tsiatisDepLaw`, `ProbabilityTheory.exists_dependent_censoring_nonidentifiable`:
  Tsiatis non-identifiability without independence on `{1, 2, 3} × {1, 2, 3}`.
- `ProbabilityTheory.cumIncidence`, `ProbabilityTheory.sum_cumIncidence_eq_cdf_fst`,
  `ProbabilityTheory.fst_eq_withDensity_sum`,
  `ProbabilityTheory.cumIncidence_eq_intervalIntegral_hazard`: competing-risks cumulative incidence
  partition and cause-specific hazard integral representation.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Right-censored observation pair and uncensored subdistribution -/

section CensoredDefs
/-- Right-censored observed time `Z ω = min (T ω) (C ω)` of failure time `T` and censoring time `C`.
-/
def censoredTime {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) : ℝ := min (T ω) (C ω)

/-- Definitional expansion of `censoredTime`. -/
theorem censoredTime_def {Ω : Type*} (T C : Ω → ℝ) :
    censoredTime T C = fun ω ↦ min (T ω) (C ω) := by rfl

/-- Pointwise evaluation of `censoredTime T C` at `ω`. -/
@[simp, grind =]
theorem censoredTime_apply {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    censoredTime T C ω = min (T ω) (C ω) := by rfl

/-- The right-censored observed time of measurable `T` and `C` is Borel measurable. -/
@[fun_prop]
theorem measurable_censoredTime {Ω : Type*} [MeasurableSpace Ω] {T C : Ω → ℝ}
    (hT : Measurable T) (hC : Measurable C) : Measurable (censoredTime T C) :=
  hT.min hC

/-- The right-censored observed time of `P`-a.e. measurable `T` and `C` is `P`-a.e. measurable. -/
theorem aemeasurable_censoredTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T C : Ω → ℝ}
    (hT : AEMeasurable T P) (hC : AEMeasurable C P) : AEMeasurable (censoredTime T C) P :=
  hT.inf hC

/-- Uncensored event indicator `Δ ω = decide (T ω ≤ C ω)` (`true` iff `T ω ≤ C ω`). -/
noncomputable def eventIndicator {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) : Bool := decide (T ω ≤ C ω)

/-- Definitional expansion of `eventIndicator`. -/
theorem eventIndicator_def {Ω : Type*} (T C : Ω → ℝ) :
    eventIndicator T C = fun ω ↦ decide (T ω ≤ C ω) := by rfl

/-- Pointwise evaluation of `eventIndicator T C` at `ω`. -/
@[simp, grind =]
theorem eventIndicator_apply {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    eventIndicator T C ω = decide (T ω ≤ C ω) := by rfl

/-- Characterization of uncensored observation: `eventIndicator T C ω = true ↔ T ω ≤ C ω`. -/
theorem eventIndicator_eq_true_iff {Ω : Type*} {T C : Ω → ℝ} {ω : Ω} :
    eventIndicator T C ω = true ↔ T ω ≤ C ω :=
  decide_eq_true_iff

/-- Characterization of right-censored observation: `eventIndicator T C ω = false ↔ C ω < T ω`. -/
theorem eventIndicator_eq_false_iff {Ω : Type*} {T C : Ω → ℝ} {ω : Ω} :
    eventIndicator T C ω = false ↔ C ω < T ω := by
  rw [eventIndicator_apply, decide_eq_false_iff_not, not_le]

/-- The uncensored event indicator of measurable `T` and `C` is measurable. -/
@[fun_prop]
theorem measurable_eventIndicator {Ω : Type*} [MeasurableSpace Ω] {T C : Ω → ℝ}
    (hT : Measurable T) (hC : Measurable C) : Measurable (eventIndicator T C) := by
  have hs : MeasurableSet {ω | T ω ≤ C ω} := measurableSet_le hT hC
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · convert hs.compl using 1; ext ω; simp [eventIndicator_def]
  · convert hs using 1; ext ω; simp [eventIndicator_def]

/-- The uncensored event indicator of `P`-a.e. measurable `T` and `C` is `P`-a.e. measurable. -/
theorem aemeasurable_eventIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T C : Ω → ℝ}
    (hT : AEMeasurable T P) (hC : AEMeasurable C P) : AEMeasurable (eventIndicator T C) P := by
  refine ⟨eventIndicator hT.mk hC.mk,
    measurable_eventIndicator hT.measurable_mk hC.measurable_mk, ?_⟩
  filter_upwards [hT.ae_eq_mk, hC.ae_eq_mk] with ω hTω hCω
  simp [hTω, hCω]

/-- Right-censored observable pair `(Z ω, Δ ω) = (censoredTime T C ω, eventIndicator T C ω)`. -/
noncomputable def censoredObs {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) : ℝ × Bool :=
  (censoredTime T C ω, eventIndicator T C ω)

/-- Definitional expansion of `censoredObs`. -/
theorem censoredObs_def {Ω : Type*} (T C : Ω → ℝ) :
    censoredObs T C = fun ω ↦ (censoredTime T C ω, eventIndicator T C ω) := by rfl

/-- Pointwise evaluation of `censoredObs T C` at `ω`. -/
@[simp, grind =]
theorem censoredObs_apply {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    censoredObs T C ω = (censoredTime T C ω, eventIndicator T C ω) := by rfl

/-- First coordinate of `censoredObs T C ω` is `censoredTime T C ω`. -/
theorem fst_censoredObs {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    (censoredObs T C ω).1 = censoredTime T C ω := by rfl

/-- Second coordinate of `censoredObs T C ω` is `eventIndicator T C ω`. -/
theorem snd_censoredObs {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    (censoredObs T C ω).2 = eventIndicator T C ω := by rfl

/-- The right-censored observable pair of measurable `T` and `C` is measurable. -/
@[fun_prop]
theorem measurable_censoredObs {Ω : Type*} [MeasurableSpace Ω] {T C : Ω → ℝ}
    (hT : Measurable T) (hC : Measurable C) : Measurable (censoredObs T C) := by
  rw [censoredObs_def]; fun_prop

/-- The right-censored observable pair of `P`-a.e. measurable `T` and `C` is `P`-a.e. measurable. -/
theorem aemeasurable_censoredObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T C : Ω → ℝ}
    (hT : AEMeasurable T P) (hC : AEMeasurable C P) : AEMeasurable (censoredObs T C) P :=
  (aemeasurable_censoredTime hT hC).prodMk (aemeasurable_eventIndicator hT hC)

/-- Uncensored subdistribution function `F₁(t) = P.real {ω | Z ω ≤ t ∧ Δ ω = true}`. -/
noncomputable def uncensoredSubdist {Ω : Type*} [MeasurableSpace Ω]
    (T C : Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  P.real {ω | censoredTime T C ω ≤ t ∧ eventIndicator T C ω = true}

/-- Definitional expansion of `uncensoredSubdist`. -/
theorem uncensoredSubdist_def {Ω : Type*} [MeasurableSpace Ω]
    (T C : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    uncensoredSubdist T C P t =
      P.real {ω | censoredTime T C ω ≤ t ∧ eventIndicator T C ω = true} := by rfl

/-- Latent-event form `uncensoredSubdist T C P t = P.real {ω | T ω ≤ t ∧ T ω ≤ C ω}`. -/
theorem uncensoredSubdist_eq_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (T C : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    uncensoredSubdist T C P t = P.real {ω | T ω ≤ t ∧ T ω ≤ C ω} := by
  rw [uncensoredSubdist_def]
  congr 1; ext ω
  simp only [mem_ofPred_eq, censoredTime_apply, eventIndicator_apply, decide_eq_true_eq]
  exact ⟨fun ⟨hmin, hle⟩ ↦ ⟨(min_eq_left hle ▸ hmin), hle⟩,
    fun ⟨ht, hle⟩ ↦ ⟨(min_le_left _ _).trans ht, hle⟩⟩

/-- Preimage identity `{ω | Z ω ≤ t ∧ Δ ω = true} = censoredObs T C ⁻¹' (Iic t ×ˢ {true})`. -/
theorem setOf_censoredTime_le_and_eventIndicator_eq_preimage {Ω : Type*}
    (T C : Ω → ℝ) (t : ℝ) :
    {ω | censoredTime T C ω ≤ t ∧ eventIndicator T C ω = true} =
      censoredObs T C ⁻¹' (Set.Iic t ×ˢ {true}) := by
  ext ω; simp [censoredObs_apply]

/-- Observable pushforward representation of `uncensoredSubdist` for measurable `T` and `C`. -/
theorem uncensoredSubdist_eq_map_censoredObs {Ω : Type*} [MeasurableSpace Ω]
    {T C : Ω → ℝ} (hT : Measurable T) (hC : Measurable C) (P : Measure Ω) (t : ℝ) :
    uncensoredSubdist T C P t = (P.map (censoredObs T C)).real (Set.Iic t ×ˢ {true}) := by
  rw [uncensoredSubdist_def, setOf_censoredTime_le_and_eventIndicator_eq_preimage,
    map_measureReal_apply (measurable_censoredObs hT hC)
      (measurableSet_Iic.prod (MeasurableSet.singleton true))]

/-- Observable pushforward representation of `uncensoredSubdist` for `P`-a.e. measurable `T, C`. -/
theorem uncensoredSubdist_eq_map_censoredObs_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P) (t : ℝ) :
    uncensoredSubdist T C P t = (P.map (censoredObs T C)).real (Set.Iic t ×ˢ {true}) := by
  rw [uncensoredSubdist_def, setOf_censoredTime_le_and_eventIndicator_eq_preimage,
    map_measureReal_apply_of_aemeasurable (aemeasurable_censoredObs hT hC)
      (measurableSet_Iic.prod (MeasurableSet.singleton true))]

/-- The observed-time pushforward `P.map (censoredTime T C)` is the first marginal of
`P.map (censoredObs T C)`. -/
theorem fst_map_censoredObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T C : Ω → ℝ}
    (hT : AEMeasurable T P) (hC : AEMeasurable C P) :
    (P.map (censoredObs T C)).fst = P.map (censoredTime T C) := by
  rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (aemeasurable_censoredObs hT hC)]
  rfl
end CensoredDefs

/-! ### Product survival law and subdistribution integral formula under independent censoring -/

section ProductSurvivalAndIntegral
/-- The uncensored subdistribution function is monotone nondecreasing on any finite measure space.
-/
theorem monotone_uncensoredSubdist {Ω : Type*} [MeasurableSpace Ω] (T C : Ω → ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] : Monotone (uncensoredSubdist T C P) :=
  fun _ _ hle ↦ measureReal_mono fun _ ⟨hz, hd⟩ ↦ ⟨hz.trans hle, hd⟩

/-- The uncensored subdistribution function is everywhere nonnegative. -/
theorem uncensoredSubdist_nonneg {Ω : Type*} [MeasurableSpace Ω] (T C : Ω → ℝ)
    (P : Measure Ω) (t : ℝ) : 0 ≤ uncensoredSubdist T C P t :=
  measureReal_nonneg

/-- On a probability space with a.e.-measurable `T` and `C`, `uncensoredSubdist` is bounded above
by the observed-time cumulative distribution function `cdf (P.map (censoredTime T C))`. -/
theorem uncensoredSubdist_le_cdf_map_censoredTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ}
    (hT : AEMeasurable T P) (hC : AEMeasurable C P) (t : ℝ) :
    uncensoredSubdist T C P t ≤ cdf (P.map (censoredTime T C)) t := by
  have hz : AEMeasurable (censoredTime T C) P := aemeasurable_censoredTime hT hC
  rw [uncensoredSubdist_def, Measure.cdf_map P (censoredTime T C) hz t]
  exact measureReal_mono fun _ h ↦ h.1

/-- On a probability space, `uncensoredSubdist T C P t ≤ 1` for every `t : ℝ`. -/
theorem uncensoredSubdist_le_one {Ω : Type*} [MeasurableSpace Ω] (T C : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    uncensoredSubdist T C P t ≤ 1 :=
  measureReal_le_one

/-- Product survival law for the observed time `Z = min(T, C)` under independent right censoring:
`survivalFun (P.map (censoredTime T C)) t = survivalFun μT t * survivalFun μC t`. -/
theorem survivalFun_map_censoredTime_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P) (t : ℝ) :
    survivalFun (P.map (censoredTime T C)) t = survivalFun μT t * survivalFun μC t := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  let instμC : IsProbabilityMeasure μC := hC.isProbabilityMeasure_iff.mp inferInstance
  have hz : AEMeasurable (censoredTime T C) P :=
    aemeasurable_censoredTime hT.aemeasurable hC.aemeasurable
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    survivalFun_eq_measureReal_Ioi, map_measureReal_apply_of_aemeasurable hz measurableSet_Ioi]
  have hpre : censoredTime T C ⁻¹' Set.Ioi t = T ⁻¹' Set.Ioi t ∩ C ⁻¹' Set.Ioi t := by
    ext ω; simp [censoredTime_apply, lt_min_iff]
  rw [hpre, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
    ← Measure.map_apply_of_aemeasurable hT.aemeasurable measurableSet_Ioi, hT.map_eq,
    ← Measure.map_apply_of_aemeasurable hC.aemeasurable measurableSet_Ioi, hC.map_eq,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Product weak upper-tail law `P.real {ω | t ≤ Z ω} = μT.real (Ici t) * μC.real (Ici t)` under
independent right censoring. -/
theorem measureReal_le_censoredTime_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T C : Ω → ℝ} {μT μC : Measure ℝ}
    (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P) (t : ℝ) :
    P.real {ω | t ≤ censoredTime T C ω} = μT.real (Set.Ici t) * μC.real (Set.Ici t) := by
  have hpre : {ω | t ≤ censoredTime T C ω} = T ⁻¹' Set.Ici t ∩ C ⁻¹' Set.Ici t := by
    ext ω; simp [censoredTime_apply, le_min_iff]
  rw [hpre, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici,
    ← Measure.map_apply_of_aemeasurable hT.aemeasurable measurableSet_Ici, hT.map_eq,
    ← Measure.map_apply_of_aemeasurable hC.aemeasurable measurableSet_Ici, hC.map_eq,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Tonelli subdistribution integral formula under independent censoring when `μT` has nonnegative
Lebesgue density `fT`: `F₁(t) = ∫ u in Iic t, fT u * μC.real (Ici u)`. -/
theorem uncensoredSubdist_eq_integral_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P) {fT : ℝ → ℝ}
    (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (t : ℝ) :
    uncensoredSubdist T C P t = ∫ u in Set.Iic t, fT u * μC.real (Set.Ici u) := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  let instμC : IsProbabilityMeasure μC := hC.isProbabilityMeasure_iff.mp inferInstance
  have hprod : HasLaw (fun ω ↦ (T ω, C ω)) (μT.prod μC) P := hIndep.hasLaw_prod hT hC
  let A : Set (ℝ × ℝ) := {z | z.1 ≤ t ∧ z.1 ≤ z.2}
  have hmeasA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_fst measurable_snd)
  have h1 : uncensoredSubdist T C P t = (μT.prod μC).real A := by
    rw [uncensoredSubdist_eq_measureReal_le, measureReal_def, measureReal_def,
      ← hprod.measure_eq hmeasA]
  rw [h1, ← integral_indicator_one hmeasA,
    integral_prod (A.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_const (1 : ℝ)).indicator hmeasA)]
  have hinner : ∀ u : ℝ, (∫ c : ℝ, A.indicator (1 : ℝ × ℝ → ℝ) (u, c) ∂μC) =
      (Set.Iic t).indicator (fun v ↦ μC.real (Set.Ici v)) u := fun u ↦ by
    by_cases hu : u ≤ t
    · rw [Set.indicator_of_mem hu, ← integral_indicator_one measurableSet_Ici]
      refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
      by_cases huc : u ≤ c <;> simp [A, hu, huc]
    · rw [Set.indicator_of_notMem hu]
      convert integral_zero ℝ ℝ using 2 with c
      simp [A, hu]
  simp_rw [hinner]
  rw [hμT, TauCeti.MeasureTheory.integral_withDensity_ofReal hfT_meas hfT_nn,
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Set.Iic t <;> simp [hu]

/-- When `μC` is atomless (`[NullSingletonClass μC]`), the subdistribution integral formula replaces
`μC.real (Ici u)` with `survivalFun μC u`: `F₁(t) = ∫ u in Iic t, fT u * survivalFun μC u`. -/
theorem uncensoredSubdist_eq_integral_Iic_survivalFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (t : ℝ) :
    uncensoredSubdist T C P t = ∫ u in Set.Iic t, fT u * survivalFun μC u := by
  let instμC : IsProbabilityMeasure μC := hC.isProbabilityMeasure_iff.mp inferInstance
  rw [uncensoredSubdist_eq_integral_Iic hIndep hT hC hμT hfT_meas hfT_nn t]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  have hsing := measureReal_singleton_eq_sub_survivalFun μC u
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero] at hsing
  rw [sub_eq_zero.mp hsing.symm]

private theorem ae_eq_zero_Iic_zero_of_withDensity_Iio_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hf_meas : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂volume, u ≤ 0 → f u = 0 := by
  have hlint : ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (f u) = 0 := by
    rw [← withDensity_apply _ measurableSet_Iio, ← hμ, h0]
  have hae_io : ∀ᵐ u ∂(volume.restrict (Set.Iio (0 : ℝ))), ENNReal.ofReal (f u) = 0 :=
    (lintegral_eq_zero_iff'
      (hf_meas.ennreal_ofReal.mono_ac Measure.restrict_le_self.absolutelyContinuous)).mp hlint
  rw [ae_restrict_iff' measurableSet_Iio] at hae_io
  have hae_ne : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hae_io, hf_nn, hae_ne] with u hu hnn hne hle
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hu (hle.lt_of_ne hne))) hnn

private theorem integrable_density_mul_survivalFun {μT : Measure ℝ} [IsProbabilityMeasure μT]
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (μC : Measure ℝ) :
    Integrable (fun u ↦ fT u * survivalFun μC u) volume := by
  have hint : Integrable fT volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hμT hfT_meas hfT_nn
  refine hint.norm.mono'
    (hfT_meas.aestronglyMeasurable.mul (measurable_survivalFun μC).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul, Real.norm_of_nonneg (survivalFun_nonneg μC u)]
  exact mul_le_of_le_one_right (norm_nonneg (fT u)) (survivalFun_le_one μC u)

private theorem setIntegral_Iic_sub_Iic {g : ℝ → ℝ} (hg : Integrable g volume) (a b : ℝ) :
    (∫ u in Set.Iic b, g u) - (∫ u in Set.Iic a, g u) = ∫ u in a..b, g u := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this b a (le_of_not_ge hab), neg_sub]
  have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.not_ge hx₁
  rw [intervalIntegral.integral_of_le hab, hunion,
    setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn, add_sub_cancel_left]

/-- When `μT (Iio 0) = 0` and `μC` is atomless, `uncensoredSubdist T C P x` equals the interval
integral `∫ u in 0..x, fT u * survivalFun μC u` (on `[0, ∞)` both equal `∫ u in Ioc 0 x, ...`, and
below `0` both vanish). -/
theorem uncensoredSubdist_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (h0 : μT (Set.Iio 0) = 0) (x : ℝ) :
    uncensoredSubdist T C P x = ∫ u in (0 : ℝ)..x, fT u * survivalFun μC u := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  have hg_int : Integrable (fun u ↦ fT u * survivalFun μC u) volume :=
    integrable_density_mul_survivalFun hμT hfT_meas hfT_nn μC
  have hzero_Iic : ∫ u in Set.Iic (0 : ℝ), fT u * survivalFun μC u = 0 := by
    have hae := ae_eq_zero_Iic_zero_of_withDensity_Iio_zero hμT hfT_meas hfT_nn h0
    rw [← integral_indicator measurableSet_Iic, ← integral_zero ℝ ℝ]
    exact integral_congr_ae (hae.mono fun u hu ↦ by
      by_cases hm : u ∈ Set.Iic (0 : ℝ)
      · simp [hm, hu hm]
      · simp [hm])
  have hsub := setIntegral_Iic_sub_Iic hg_int 0 x
  rw [hzero_Iic, sub_zero] at hsub
  rw [uncensoredSubdist_eq_integral_Iic_survivalFun hIndep hT hC hμT hfT_meas hfT_nn x, hsub]
end ProductSurvivalAndIntegral

/-! ### Peterson–Tsiatis nonparametric hazard cancellation and survival identifiability -/

section PetersonTsiatis
private theorem uncensoredSubdist_eq_add_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (c : ℝ) :
    uncensoredSubdist T C P =
      fun s ↦ uncensoredSubdist T C P c + ∫ u in c..s, fT u * survivalFun μC u := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  have hg_int : Integrable (fun u ↦ fT u * survivalFun μC u) volume :=
    integrable_density_mul_survivalFun hμT hfT_meas hfT_nn μC
  ext s
  rw [uncensoredSubdist_eq_integral_Iic_survivalFun hIndep hT hC hμT hfT_meas hfT_nn s,
    uncensoredSubdist_eq_integral_Iic_survivalFun hIndep hT hC hμT hfT_meas hfT_nn c,
    ← setIntegral_Iic_sub_Iic hg_int c s]
  ring

/-- Pointwise derivative `HasDerivAt (uncensoredSubdist T C P) (fT t * survivalFun μC t) t` at any
continuity point `t` of the latent failure density `fT` when `μC` is atomless. -/
theorem hasDerivAt_uncensoredSubdist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) {t : ℝ} (hc : ContinuousAt fT t) :
    HasDerivAt (uncensoredSubdist T C P) (fT t * survivalFun μC t) t := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  let instμC : IsProbabilityMeasure μC := hC.isProbabilityMeasure_iff.mp inferInstance
  have hg_int : Integrable (fun u ↦ fT u * survivalFun μC u) volume :=
    integrable_density_mul_survivalFun hμT hfT_meas hfT_nn μC
  have hg_cont : ContinuousAt (fun u ↦ fT u * survivalFun μC u) t :=
    hc.mul (continuous_survivalFun_of_noAtoms μC).continuousAt
  rw [uncensoredSubdist_eq_add_intervalIntegral hIndep hT hC hμT hfT_meas hfT_nn 0]
  exact (intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
    hg_int.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont).const_add _

/-- Peterson–Tsiatis pointwise hazard cancellation at a continuity point `t` of `fT`: whenever
`0 < survivalFun (P.map (censoredTime T C)) t`, the censoring survival factor `survivalFun μC t`
cancels identically from `deriv (uncensoredSubdist T C P) t / survivalFun (P.map Z) t`. -/
theorem deriv_uncensoredSubdist_div_survivalFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) {t : ℝ} (hc : ContinuousAt fT t)
    (hZ : 0 < survivalFun (P.map (censoredTime T C)) t) :
    deriv (uncensoredSubdist T C P) t / survivalFun (P.map (censoredTime T C)) t =
      fT t / survivalFun μT t := by
  have hd := (hasDerivAt_uncensoredSubdist hIndep hT hC hμT hfT_meas hfT_nn hc).deriv
  have hprod := survivalFun_map_censoredTime_eq_mul hIndep hT hC t
  have hpos_mul : 0 < survivalFun μT t * survivalFun μC t := hprod ▸ hZ
  have hC_ne : survivalFun μC t ≠ 0 := fun h0 ↦ by simp [h0] at hpos_mul
  rw [hd, hprod, mul_div_mul_right _ _ hC_ne]

/-- Almost-everywhere Lebesgue differentiation of `uncensoredSubdist`: for Lebesgue-a.e. `u : ℝ`,
`HasDerivAt (uncensoredSubdist T C P) (fT u * survivalFun μC u) u`. -/
theorem ae_hasDerivAt_uncensoredSubdist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) :
    ∀ᵐ u ∂volume, HasDerivAt (uncensoredSubdist T C P) (fT u * survivalFun μC u) u := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  have hg_int : Integrable (fun u ↦ fT u * survivalFun μC u) volume :=
    integrable_density_mul_survivalFun hμT hfT_meas hfT_nn μC
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable]
    with u hu
  rw [uncensoredSubdist_eq_add_intervalIntegral hIndep hT hC hμT hfT_meas hfT_nn 0]
  exact (hu 0).const_add _

/-- On `(0, x)`, `uncensoredSubdist` has derivative `fT u * survivalFun μC u` at Lebesgue-a.e. `u`.
-/
theorem ae_hasDerivAt_uncensoredSubdist_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (x : ℝ) :
    ∀ᵐ u ∂volume, u ∈ Set.Ioo 0 x →
      HasDerivAt (uncensoredSubdist T C P) (fT u * survivalFun μC u) u :=
  (ae_hasDerivAt_uncensoredSubdist hIndep hT hC hμT hfT_meas hfT_nn).mono fun _ hu _ ↦ hu

/-- Almost-everywhere Peterson–Tsiatis hazard cancellation on `[0, x]` (`Set.uIcc 0 x` for `0 ≤ x`):
without assuming continuity of `fT`, whenever `0 < survivalFun (P.map Z) x`, the observable hazard
ratio `deriv F₁ u / survivalFun (P.map Z) u` equals `fT u / survivalFun μT u` for a.e. `u ∈ [0, x]`.
-/
theorem ae_deriv_uncensoredSubdist_div_survivalFun_uIcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) {x : ℝ} (hx : 0 ≤ x)
    (hZx : 0 < survivalFun (P.map (censoredTime T C)) x) :
    ∀ᵐ u ∂volume, u ∈ Set.uIcc 0 x →
      deriv (uncensoredSubdist T C P) u / survivalFun (P.map (censoredTime T C)) u =
        fT u / survivalFun μT u := by
  filter_upwards [ae_hasDerivAt_uncensoredSubdist hIndep hT hC hμT hfT_meas hfT_nn] with u hu hmem
  have hle : u ≤ x := (Set.uIcc_of_le hx ▸ hmem).2
  have hZu : 0 < survivalFun (P.map (censoredTime T C)) u :=
    hZx.trans_le (antitone_survivalFun _ hle)
  have hprod := survivalFun_map_censoredTime_eq_mul hIndep hT hC u
  have hpos_mul : 0 < survivalFun μT u * survivalFun μC u := hprod ▸ hZu
  have hC_ne : survivalFun μC u ≠ 0 := fun h0 ↦ by simp [h0] at hpos_mul
  rw [hu.deriv, hprod, mul_div_mul_right _ _ hC_ne]

/-- Almost-everywhere Peterson–Tsiatis hazard cancellation on `(0, x)` for `0 ≤ x` and
`0 < survivalFun (P.map (censoredTime T C)) x`. -/
theorem ae_deriv_uncensoredSubdist_div_survivalFun_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) {x : ℝ} (hx : 0 ≤ x)
    (hZx : 0 < survivalFun (P.map (censoredTime T C)) x) :
    ∀ᵐ u ∂volume, u ∈ Set.Ioo 0 x →
      deriv (uncensoredSubdist T C P) u / survivalFun (P.map (censoredTime T C)) u =
        fT u / survivalFun μT u := by
  filter_upwards [ae_deriv_uncensoredSubdist_div_survivalFun_uIcc hIndep hT hC hμT hfT_meas
    hfT_nn hx hZx] with u hu hmem
  exact hu (Set.uIcc_of_le hx ▸ Set.Ioo_subset_Icc_self hmem)

/-- Interval integrability on `0..x` of the observable hazard ratio
`u ↦ deriv (uncensoredSubdist T C P) u / survivalFun (P.map (censoredTime T C)) u` when `0 ≤ x` and
`0 < survivalFun (P.map (censoredTime T C)) x`. -/
theorem intervalIntegrable_deriv_uncensoredSubdist_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) {x : ℝ} (hx : 0 ≤ x)
    (hZx : 0 < survivalFun (P.map (censoredTime T C)) x) :
    IntervalIntegrable
      (fun u ↦ deriv (uncensoredSubdist T C P) u / survivalFun (P.map (censoredTime T C)) u)
      volume 0 x := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  have hST : ∀ u ∈ Set.uIcc 0 x, 0 < survivalFun μT u := fun u hu ↦ by
    have hZu : 0 < survivalFun (P.map (censoredTime T C)) u :=
      hZx.trans_le (antitone_survivalFun _ (Set.uIcc_of_le hx ▸ hu).2)
    rw [survivalFun_map_censoredTime_eq_mul hIndep hT hC u] at hZu
    exact pos_of_mul_pos_left hZu (survivalFun_nonneg μC u)
  have hintT : IntervalIntegrable (fun u ↦ fT u / survivalFun μT u) volume 0 x :=
    intervalIntegrable_div_survivalFun hST
      ((TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμT hfT_meas hfT_nn).mono
        fun _ ht _ ↦ ht)
  refine hintT.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_deriv_uncensoredSubdist_div_survivalFun_uIcc hIndep hT hC hμT hfT_meas
    hfT_nn hx hZx] with u hu hmem
  exact (hu (Set.uIoc_subset_uIcc hmem)).symm

/-- Peterson–Tsiatis nonparametric survival reconstruction (`L¹` generality without continuity of
`fT`): for `0 ≤ x` with `0 < survivalFun (P.map (censoredTime T C)) x`,
`survivalFun μT x = exp (-∫ u in 0..x, deriv F₁ u / survivalFun (P.map Z) u)`. -/
theorem survivalFun_eq_exp_neg_integral_uncensoredSubdist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    [NullSingletonClass μC] (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    {fT : ℝ → ℝ} (hμT : μT = volume.withDensity fun u ↦ ENNReal.ofReal (fT u))
    (hfT_meas : AEMeasurable fT) (hfT_nn : 0 ≤ᵐ[volume] fT) (h0 : μT (Set.Iio 0) = 0)
    {x : ℝ} (hx : 0 ≤ x) (hZx : 0 < survivalFun (P.map (censoredTime T C)) x) :
    survivalFun μT x = Real.exp (-∫ u in (0 : ℝ)..x,
      deriv (uncensoredSubdist T C P) u / survivalFun (P.map (censoredTime T C)) u) := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  have hSTx : 0 < survivalFun μT x := by
    have hprod := survivalFun_map_censoredTime_eq_mul hIndep hT hC x
    exact pos_of_mul_pos_left (hprod ▸ hZx) (survivalFun_nonneg μC x)
  rw [survivalFun_eq_exp_neg_integral_of_eq_withDensity hμT hfT_meas hfT_nn h0 hSTx]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_deriv_uncensoredSubdist_div_survivalFun_uIcc hIndep hT hC hμT hfT_meas
    hfT_nn hx hZx] with u hu hmem
  exact (hu (Set.uIoc_subset_uIcc hmem)).symm

/-- Nonparametric identifiability uniqueness under independent right censoring: if two independent
censored models `(T₁, C₁)` on `P₁` and `(T₂, C₂)` on `P₂` induce the same observable pushforward law
`P₁.map (censoredObs T₁ C₁) = P₂.map (censoredObs T₂ C₂)`, then their latent failure survival
functions agree at every `x ≥ 0` where `0 < survivalFun (P₁.map (censoredTime T₁ C₁)) x`. -/
theorem survivalFun_eq_of_map_censoredObs_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {T₁ C₁ : Ω₁ → ℝ} {T₂ C₂ : Ω₂ → ℝ} {μT₁ μC₁ μT₂ μC₂ : Measure ℝ}
    [NullSingletonClass μC₁] [NullSingletonClass μC₂]
    (hIndep₁ : IndepFun T₁ C₁ P₁) (hT₁ : HasLaw T₁ μT₁ P₁) (hC₁ : HasLaw C₁ μC₁ P₁)
    (hIndep₂ : IndepFun T₂ C₂ P₂) (hT₂ : HasLaw T₂ μT₂ P₂) (hC₂ : HasLaw C₂ μC₂ P₂)
    {fT₁ fT₂ : ℝ → ℝ}
    (hμT₁ : μT₁ = volume.withDensity fun u ↦ ENNReal.ofReal (fT₁ u))
    (hfT₁_meas : AEMeasurable fT₁) (hfT₁_nn : 0 ≤ᵐ[volume] fT₁) (h0₁ : μT₁ (Set.Iio 0) = 0)
    (hμT₂ : μT₂ = volume.withDensity fun u ↦ ENNReal.ofReal (fT₂ u))
    (hfT₂_meas : AEMeasurable fT₂) (hfT₂_nn : 0 ≤ᵐ[volume] fT₂) (h0₂ : μT₂ (Set.Iio 0) = 0)
    (hobs : P₁.map (censoredObs T₁ C₁) = P₂.map (censoredObs T₂ C₂))
    {x : ℝ} (hx : 0 ≤ x) (hZx : 0 < survivalFun (P₁.map (censoredTime T₁ C₁)) x) :
    survivalFun μT₁ x = survivalFun μT₂ x := by
  have hZ_eq : P₁.map (censoredTime T₁ C₁) = P₂.map (censoredTime T₂ C₂) := by
    rw [← fst_map_censoredObs hT₁.aemeasurable hC₁.aemeasurable,
      ← fst_map_censoredObs hT₂.aemeasurable hC₂.aemeasurable, hobs]
  have hF₁_eq : uncensoredSubdist T₁ C₁ P₁ = uncensoredSubdist T₂ C₂ P₂ := by
    ext u
    rw [uncensoredSubdist_eq_map_censoredObs_of_aemeasurable hT₁.aemeasurable hC₁.aemeasurable u,
      uncensoredSubdist_eq_map_censoredObs_of_aemeasurable hT₂.aemeasurable hC₂.aemeasurable u,
      hobs]
  have hZx₂ : 0 < survivalFun (P₂.map (censoredTime T₂ C₂)) x := hZ_eq ▸ hZx
  rw [survivalFun_eq_exp_neg_integral_uncensoredSubdist hIndep₁ hT₁ hC₁ hμT₁ hfT₁_meas hfT₁_nn
      h0₁ hx hZx,
    survivalFun_eq_exp_neg_integral_uncensoredSubdist hIndep₂ hT₂ hC₂ hμT₂ hfT₂_meas hfT₂_nn
      h0₂ hx hZx₂,
    hF₁_eq, hZ_eq]
end PetersonTsiatis

/-! ### Tsiatis discrete counterexample: non-identifiability without independence -/

section TsiatisCounterexample
/-- Uniform discrete probability measure on `{1, 2, 3} ⊆ ℝ`: `(1/3) (δ₁ + δ₂ + δ₃)`. -/
noncomputable def tsiatisMarginal : Measure ℝ :=
  (3⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (3⁻¹ : ℝ≥0∞) • Measure.dirac 2 +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac 3

/-- Definitional expansion of `tsiatisMarginal`. -/
theorem tsiatisMarginal_def :
    tsiatisMarginal =
      (3⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (3⁻¹ : ℝ≥0∞) • Measure.dirac 2 +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac 3 := by rfl

/-- Tsiatis's independent joint law `tsiatisMarginal.prod tsiatisMarginal` on `ℝ × ℝ`, assigning
mass `1 / 9` to each of the nine points in `{1, 2, 3} × {1, 2, 3}`. -/
noncomputable def tsiatisIndepLaw : Measure (ℝ × ℝ) :=
  tsiatisMarginal.prod tsiatisMarginal

/-- Definitional expansion of `tsiatisIndepLaw`. -/
theorem tsiatisIndepLaw_def :
    tsiatisIndepLaw = tsiatisMarginal.prod tsiatisMarginal := by rfl

/-- Tsiatis's dependent joint law on `{1, 2, 3} × {1, 2, 3} ⊆ ℝ × ℝ`, obtained from
`tsiatisIndepLaw` by shifting cell mass `1 / 9` from `(3, 1)` to `(2, 1)`. -/
noncomputable def tsiatisDepLaw : Measure (ℝ × ℝ) :=
  (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) +
    (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 3) +
  (2 / 9 : ℝ≥0∞) • Measure.dirac (2, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) +
    (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 3) +
  (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 2) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3)

/-- Definitional expansion of `tsiatisDepLaw`. -/
theorem tsiatisDepLaw_def :
    tsiatisDepLaw =
      (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 3) +
      (2 / 9 : ℝ≥0∞) • Measure.dirac (2, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 3) +
      (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 2) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3) := by rfl

private lemma dirac_prod_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (b : β) : (Measure.dirac a).prod (Measure.dirac b) = Measure.dirac (a, b) := by
  rw [Measure.prod_dirac, Measure.map_dirac' (by fun_prop)]

private lemma ennreal_three_thirds : (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 1 := by
  have h : (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
  rw [h, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma ennreal_mul_third : (3⁻¹ : ℝ≥0∞) * 3⁻¹ = 9⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

/-- `tsiatisMarginal` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_tsiatisMarginal : IsProbabilityMeasure tsiatisMarginal := by
  refine ⟨?_⟩
  rw [tsiatisMarginal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ennreal_three_thirds

/-- `tsiatisIndepLaw` is a Borel probability measure on `ℝ × ℝ`. -/
instance isProbabilityMeasure_tsiatisIndepLaw : IsProbabilityMeasure tsiatisIndepLaw := by
  rw [tsiatisIndepLaw_def]; infer_instance

/-- Explicit nine-atom expansion of `tsiatisIndepLaw` on `{1, 2, 3} × {1, 2, 3}`. -/
theorem tsiatisIndepLaw_eq_sum :
    tsiatisIndepLaw =
      (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 3) +
      (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac (2, 3) +
      (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 1) + (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 2) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3) := by
  rw [tsiatisIndepLaw_def, tsiatisMarginal_def]
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right,
    dirac_prod_dirac, smul_add, smul_smul, ennreal_mul_third]
  abel

/-- `tsiatisDepLaw` is a Borel probability measure on `ℝ × ℝ`. -/
instance isProbabilityMeasure_tsiatisDepLaw : IsProbabilityMeasure tsiatisDepLaw := by
  refine ⟨?_⟩
  rw [tsiatisDepLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have hsum : (9⁻¹ : ℝ≥0∞) + 9⁻¹ + 9⁻¹ + 2 / 9 + 9⁻¹ + 9⁻¹ + 9⁻¹ + 9⁻¹ = 9 * 9⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [hsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Both `tsiatisIndepLaw` and `tsiatisDepLaw` are supported inside `{1, 2, 3} ×ˢ {1, 2, 3}` (they
assign zero mass to its complement). -/
theorem tsiatisLaws_compl_grid_eq_zero :
    tsiatisIndepLaw (({1, 2, 3} ×ˢ {1, 2, 3} : Set (ℝ × ℝ))ᶜ) = 0 ∧
      tsiatisDepLaw (({1, 2, 3} ×ˢ {1, 2, 3} : Set (ℝ × ℝ))ᶜ) = 0 := by
  have hgrid : MeasurableSet (({1, 2, 3} ×ˢ {1, 2, 3} : Set (ℝ × ℝ))ᶜ) :=
    ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet).compl
  constructor
  · rw [tsiatisIndepLaw_eq_sum]
    simp [Measure.dirac_apply' _ hgrid]
  · rw [tsiatisDepLaw_def]
    simp [Measure.dirac_apply' _ hgrid]

/-- Under `tsiatisIndepLaw`, the coordinate projections `Prod.fst` and `Prod.snd` are independent.
-/
theorem indepFun_fst_snd_tsiatisIndepLaw :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd tsiatisIndepLaw := by
  rw [tsiatisIndepLaw_def]
  exact indepFun_prod measurable_id measurable_id

/-- Both censored cells `(2, 1)` and `(3, 1)` map to `(1, false)` under `censoredObs`. -/
private lemma map_dirac_censoredObs (a b : ℝ) :
    (Measure.dirac (a, b)).map (censoredObs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) =
      Measure.dirac (min a b, decide (a ≤ b)) := by
  rw [Measure.map_dirac' (measurable_censoredObs measurable_fst measurable_snd)]
  rfl

/-- `tsiatisIndepLaw` and `tsiatisDepLaw` induce the exact same observable pushforward law on
`ℝ × Bool` under `censoredObs Prod.fst Prod.snd`. -/
theorem map_censoredObs_tsiatisIndepLaw_eq_tsiatisDepLaw :
    tsiatisIndepLaw.map (censoredObs Prod.fst Prod.snd) =
      tsiatisDepLaw.map (censoredObs Prod.fst Prod.snd) := by
  have hm : Measurable (censoredObs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) :=
    measurable_censoredObs measurable_fst measurable_snd
  rw [tsiatisIndepLaw_eq_sum, tsiatisDepLaw_def]
  repeat rw [Measure.map_add _ _ hm]
  repeat rw [Measure.map_smul _ hm.aemeasurable]
  simp only [map_dirac_censoredObs]
  have h21 : (min (2 : ℝ) 1, decide ((2 : ℝ) ≤ 1)) = ((1 : ℝ), false) := by norm_num
  have h31 : (min (3 : ℝ) 1, decide ((3 : ℝ) ≤ 1)) = ((1 : ℝ), false) := by norm_num
  have h29 : (2 / 9 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), false) =
      (9⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), false) +
        (9⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), false) := by
    rw [← add_smul, div_eq_mul_inv, two_mul]
  rw [h21, h31, h29]
  abel

/-- Under `tsiatisIndepLaw`, the latent marginal survival probability at `t = 2` is `1 / 3`. -/
theorem survivalFun_fst_tsiatisIndepLaw_two :
    survivalFun tsiatisIndepLaw.fst 2 = 1 / 3 := by
  have hfst : tsiatisIndepLaw.fst = tsiatisMarginal := by
    rw [tsiatisIndepLaw_def, Measure.fst_prod]
  rw [hfst, survivalFun_eq_measureReal_Ioi, measureReal_def, tsiatisMarginal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ioi, smul_eq_mul]
  have h1 : (1 : ℝ) ∉ Set.Ioi (2 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∉ Set.Ioi (2 : ℝ) := by norm_num
  have h3 : (3 : ℝ) ∈ Set.Ioi (2 : ℝ) := by norm_num
  simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
    Pi.one_apply, mul_zero, mul_one, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Under `tsiatisDepLaw`, the latent marginal survival probability at `t = 2` is `2 / 9`. -/
theorem survivalFun_fst_tsiatisDepLaw_two :
    survivalFun tsiatisDepLaw.fst 2 = 2 / 9 := by
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.fst_apply measurableSet_Ioi,
    tsiatisDepLaw_def]
  have hpre : MeasurableSet (Prod.fst ⁻¹' Set.Ioi (2 : ℝ) : Set (ℝ × ℝ)) :=
    measurableSet_Ioi.preimage measurable_fst
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hpre, smul_eq_mul]
  have hi1 : ∀ b : ℝ, ((1 : ℝ), b) ∉ (Prod.fst ⁻¹' Set.Ioi (2 : ℝ)) := fun _ ↦ by
    simp only [mem_preimage, mem_Ioi]; norm_num
  have hi2 : ∀ b : ℝ, ((2 : ℝ), b) ∉ (Prod.fst ⁻¹' Set.Ioi (2 : ℝ)) := fun _ ↦ by
    simp only [mem_preimage, mem_Ioi]; norm_num
  have hi3 : ∀ b : ℝ, ((3 : ℝ), b) ∈ (Prod.fst ⁻¹' Set.Ioi (2 : ℝ)) := fun _ ↦ by
    simp only [mem_preimage, mem_Ioi]; norm_num
  simp only [Set.indicator_of_notMem (hi1 _), Set.indicator_of_notMem (hi2 _),
    Set.indicator_of_mem (hi3 _), Pi.one_apply, mul_zero, mul_one, zero_add]
  rw [ENNReal.toReal_add (by norm_num) (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Tsiatis's non-identifiability theorem without independence: there exist two Borel probability
measures `P₁` and `P₂` on `ℝ × ℝ` supported on `{1, 2, 3} × {1, 2, 3}` such that `Prod.fst` and
`Prod.snd` are independent under `P₁`, `P₁` and `P₂` induce the exact same right-censored
observable law on `ℝ × Bool`, yet their marginal failure-time survival functions disagree at `2`
(`1 / 3 ≠ 2 / 9`). -/
theorem exists_dependent_censoring_nonidentifiable :
    ∃ P₁ P₂ : Measure (ℝ × ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      P₁ (({1, 2, 3} ×ˢ {1, 2, 3} : Set (ℝ × ℝ))ᶜ) = 0 ∧
      P₂ (({1, 2, 3} ×ˢ {1, 2, 3} : Set (ℝ × ℝ))ᶜ) = 0 ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P₁ ∧
      P₁.map (censoredObs Prod.fst Prod.snd) = P₂.map (censoredObs Prod.fst Prod.snd) ∧
      survivalFun P₁.fst 2 = 1 / 3 ∧
      survivalFun P₂.fst 2 = 2 / 9 ∧
      survivalFun P₁.fst 2 ≠ survivalFun P₂.fst 2 :=
  ⟨tsiatisIndepLaw, tsiatisDepLaw, inferInstance, inferInstance,
    tsiatisLaws_compl_grid_eq_zero.1, tsiatisLaws_compl_grid_eq_zero.2,
    indepFun_fst_snd_tsiatisIndepLaw, map_censoredObs_tsiatisIndepLaw_eq_tsiatisDepLaw,
    survivalFun_fst_tsiatisIndepLaw_two, survivalFun_fst_tsiatisDepLaw_two, by
      rw [survivalFun_fst_tsiatisIndepLaw_two, survivalFun_fst_tsiatisDepLaw_two]; norm_num⟩
end TsiatisCounterexample

/-! ### Competing-risks cumulative incidence functions and cause-specific hazards -/

section CompetingRisksBasic
/-- Competing-risks cumulative incidence function `F_j(t) = μ.real (Iic t ×ˢ {j})` for cause `j`
under a joint failure-time and cause measure `μ` on `ℝ × κ`. -/
noncomputable def cumIncidence {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) (j : κ) (t : ℝ) : ℝ :=
  μ.real (Set.Iic t ×ˢ {j})

/-- Definitional expansion of `cumIncidence`. -/
theorem cumIncidence_def {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) (j : κ) (t : ℝ) :
    cumIncidence μ j t = μ.real (Set.Iic t ×ˢ {j}) := by rfl

/-- The cumulative incidence function of the zero measure vanishes identically. -/
@[simp, grind =]
theorem cumIncidence_zero {κ : Type*} [MeasurableSpace κ] (j : κ) (t : ℝ) :
    cumIncidence (0 : Measure (ℝ × κ)) j t = 0 := by
  simp [cumIncidence_def]

/-- For any finite joint measure `μ` on `ℝ × κ`, `cumIncidence μ j` is monotone nondecreasing. -/
theorem monotone_cumIncidence {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsFiniteMeasure μ] (j : κ) :
    Monotone (cumIncidence μ j) :=
  fun _ _ hle ↦ measureReal_mono (Set.prod_mono_left (Set.Iic_subset_Iic.mpr hle))

/-- The cumulative incidence function is everywhere nonnegative. -/
theorem cumIncidence_nonneg {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) (j : κ) (t : ℝ) :
    0 ≤ cumIncidence μ j t :=
  measureReal_nonneg

private theorem exists_prob_cdf_eq_cumIncidence {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsFiniteMeasure μ] (j : κ) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ t : ℝ, cumIncidence μ j t = μ.real (Set.univ ×ˢ {j}) * cdf ρ t := by
  by_cases h0 : μ (Set.univ ×ˢ {j}) = 0
  · refine ⟨Measure.dirac 0, inferInstance, fun t ↦ ?_⟩
    have hsub : μ (Set.Iic t ×ˢ {j}) = 0 :=
      measure_mono_null (Set.prod_mono_left (Set.subset_univ _)) h0
    simp [cumIncidence_def, measureReal_def, h0, hsub]
  · have hne_top : μ (Set.univ ×ˢ {j}) ≠ ⊤ := measure_ne_top μ _
    let c : ℝ≥0∞ := μ (Set.univ ×ˢ {j})
    let ν : Measure ℝ := (μ.restrict (Set.univ ×ˢ {j})).fst
    have hν_apply : ∀ s : Set ℝ, MeasurableSet s → ν s = μ (s ×ˢ {j}) := fun s hs ↦ by
      rw [Measure.fst_apply hs, Measure.restrict_apply (hs.preimage measurable_fst)]
      congr 1; ext ⟨u, k⟩; simp
    let ρ : Measure ℝ := c⁻¹ • ν
    let instρ : IsProbabilityMeasure ρ := ⟨by
      rw [smul_apply, hν_apply Set.univ MeasurableSet.univ, smul_eq_mul,
        ENNReal.inv_mul_cancel h0 hne_top]⟩
    refine ⟨ρ, inferInstance, fun t ↦ ?_⟩
    rw [cumIncidence_def, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def,
      smul_apply, hν_apply _ measurableSet_Iic, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos h0 hne_top).ne', one_mul]

/-- Right-continuity of `cumIncidence μ j` at every point `t : ℝ` for any finite measure `μ`. -/
theorem rightContinuous_cumIncidence {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsFiniteMeasure μ] (j : κ) (t : ℝ) :
    ContinuousWithinAt (cumIncidence μ j) (Set.Ici t) t := by
  obtain ⟨ρ, _, hρ⟩ := exists_prob_cdf_eq_cumIncidence μ j
  rw [funext hρ]
  exact continuousWithinAt_const.mul ((cdf ρ).right_continuous t)

/-- As `t → -∞`, `cumIncidence μ j t` tends to `0`. -/
theorem tendsto_cumIncidence_atBot {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsFiniteMeasure μ] (j : κ) :
    Tendsto (cumIncidence μ j) atBot (𝓝 0) := by
  obtain ⟨ρ, _, hρ⟩ := exists_prob_cdf_eq_cumIncidence μ j
  rw [funext hρ, ← mul_zero (μ.real (Set.univ ×ˢ {j}))]
  exact tendsto_const_nhds.mul (tendsto_cdf_atBot ρ)

/-- As `t → +∞`, `cumIncidence μ j t` tends to the marginal cause probability
`μ.real (Set.univ ×ˢ {j})`. -/
theorem tendsto_cumIncidence_atTop {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsFiniteMeasure μ] (j : κ) :
    Tendsto (cumIncidence μ j) atTop (𝓝 (μ.real (Set.univ ×ˢ {j}))) := by
  obtain ⟨ρ, _, hρ⟩ := exists_prob_cdf_eq_cumIncidence μ j
  rw [funext hρ]
  nth_rw 2 [← mul_one (μ.real (Set.univ ×ˢ {j}))]
  exact tendsto_const_nhds.mul (tendsto_cdf_atTop ρ)

/-- For a joint probability measure `μ` on `ℝ × κ`, each cause-specific cumulative incidence is
bounded above by the overall failure-time distribution function `cdf μ.fst`. -/
theorem cumIncidence_le_cdf_fst {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsProbabilityMeasure μ] (j : κ) (t : ℝ) :
    cumIncidence μ j t ≤ cdf μ.fst t := by
  rw [cdf_eq_real, measureReal_def, Measure.fst_apply measurableSet_Iic, ← measureReal_def,
    cumIncidence_def]
  exact measureReal_mono fun _ h ↦ h.1

/-- For a joint probability measure `μ` on `ℝ × κ`, `cumIncidence μ j t ≤ 1`. -/
theorem cumIncidence_le_one {κ : Type*} [MeasurableSpace κ]
    (μ : Measure (ℝ × κ)) [IsProbabilityMeasure μ] (j : κ) (t : ℝ) :
    cumIncidence μ j t ≤ 1 :=
  measureReal_le_one
end CompetingRisksBasic

section CompetingRisksPartition
variable {κ : Type*} [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Fintype κ]

/-- Total-incidence partition across a finite set of causes `κ`:
`∑ j : κ, cumIncidence μ j t = cdf μ.fst t`. -/
theorem sum_cumIncidence_eq_cdf_fst (μ : Measure (ℝ × κ)) [IsProbabilityMeasure μ] (t : ℝ) :
    ∑ j : κ, cumIncidence μ j t = cdf μ.fst t := by
  rw [cdf_eq_real, measureReal_def, Measure.fst_apply measurableSet_Iic]
  have hpart : (Prod.fst ⁻¹' Set.Iic t : Set (ℝ × κ)) =
      ⋃ j ∈ (Finset.univ : Finset κ), Set.Iic t ×ˢ ({j} : Set κ) := by
    ext ⟨u, j⟩; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ) : Set κ)
      (fun j ↦ Set.Iic t ×ˢ ({j} : Set κ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hpart, measure_biUnion_finset hdisj
    (fun j _ ↦ measurableSet_Iic.prod (MeasurableSet.singleton j)),
    ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
  rfl

/-- Overall failure-time survival complement identity across a finite set of causes `κ`:
`survivalFun μ.fst t = 1 - ∑ j : κ, cumIncidence μ j t`. -/
theorem survivalFun_fst_eq_one_sub_sum_cumIncidence (μ : Measure (ℝ × κ))
    [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun μ.fst t = 1 - ∑ j : κ, cumIncidence μ j t := by
  rw [survivalFun_def, sum_cumIncidence_eq_cdf_fst]

/-- Sub-density additivity: if each cause-specific sub-measure `s ↦ μ (s ×ˢ {j})` admits a
nonnegative Lebesgue sub-density `g j`, then the overall failure-time marginal `μ.fst` admits the
Lebesgue density `u ↦ ∑ j : κ, g j u`. -/
theorem fst_eq_withDensity_sum {μ : Measure (ℝ × κ)} {g : κ → ℝ → ℝ}
    (hg_sub : ∀ j (s : Set ℝ), MeasurableSet s → μ (s ×ˢ {j}) = ∫⁻ u in s, ENNReal.ofReal (g j u))
    (hg_meas : ∀ j, AEMeasurable (g j)) (hg_nn : ∀ j, 0 ≤ᵐ[volume] g j) :
    μ.fst = volume.withDensity fun u ↦ ENNReal.ofReal (∑ j : κ, g j u) := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ hs]
  have hpart : (Prod.fst ⁻¹' s : Set (ℝ × κ)) =
      ⋃ j ∈ (Finset.univ : Finset κ), s ×ˢ ({j} : Set κ) := by
    ext ⟨u, j⟩; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ) : Set κ)
      (fun j ↦ s ×ˢ ({j} : Set κ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hpart, measure_biUnion_finset hdisj (fun j _ ↦ hs.prod (MeasurableSet.singleton j))]
  simp_rw [hg_sub _ s hs]
  rw [← lintegral_finsetSum' _ (fun j _ ↦ (hg_meas j).ennreal_ofReal.mono_ac
    Measure.restrict_le_self.absolutelyContinuous)]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_all_iff.mpr hg_nn] with u hu _
  exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hu j).symm
end CompetingRisksPartition

section CompetingRisksHazard
/-- Additivity of cause-specific hazard rates: `(∑ j : κ, g j t) / survivalFun μ.fst t` equals
`∑ j : κ, g j t / survivalFun μ.fst t` for every `t : ℝ`. -/
theorem sum_causeHazard_eq_div_survivalFun {κ : Type*} [MeasurableSpace κ] [Fintype κ]
    (μ : Measure (ℝ × κ)) (g : κ → ℝ → ℝ) (t : ℝ) :
    (∑ j : κ, g j t) / survivalFun μ.fst t = ∑ j : κ, g j t / survivalFun μ.fst t :=
  Finset.sum_div Finset.univ (fun j ↦ g j t) (survivalFun μ.fst t)

/-- Cause-specific hazard integral representation of cumulative incidence: if each cause `j` has
nonnegative Lebesgue sub-density `g j` and `μ (Iio 0 ×ˢ univ) = 0`, then for every `x ≥ 0` with
`0 < survivalFun μ.fst x`,
`cumIncidence μ j x = ∫ u in 0..x, survivalFun μ.fst u * (g j u / survivalFun μ.fst u)`. -/
theorem cumIncidence_eq_intervalIntegral_hazard {κ : Type*} [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] {μ : Measure (ℝ × κ)} [IsProbabilityMeasure μ] {g : κ → ℝ → ℝ}
    (hg_sub : ∀ k (s : Set ℝ), MeasurableSet s → μ (s ×ˢ {k}) = ∫⁻ u in s, ENNReal.ofReal (g k u))
    (hg_meas : ∀ k, AEMeasurable (g k)) (hg_nn : ∀ k, 0 ≤ᵐ[volume] g k)
    (h0 : μ (Set.Iio 0 ×ˢ Set.univ) = 0) (j : κ) {x : ℝ} (hx : 0 ≤ x)
    (hSx : 0 < survivalFun μ.fst x) :
    cumIncidence μ j x =
      ∫ u in (0 : ℝ)..x, survivalFun μ.fst u * (g j u / survivalFun μ.fst u) := by
  have hlint_lt : ∫⁻ u, ENNReal.ofReal (g j u) < ⊤ := by
    rw [← setLIntegral_univ, ← hg_sub j Set.univ MeasurableSet.univ]
    exact measure_lt_top μ _
  have hgj_int : Integrable (g j) volume :=
    ⟨(hg_meas j).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hg_nn j)).mpr hlint_lt⟩
  have h0j : μ (Set.Iio 0 ×ˢ {j}) = 0 :=
    measure_mono_null (Set.prod_mono_right (Set.subset_univ _)) h0
  have h0j_singleton : μ ({0} ×ˢ {j}) = 0 := by
    rw [hg_sub j {0} (measurableSet_singleton 0)]; simp
  have hIic0 : μ (Set.Iic 0 ×ˢ {j}) = 0 := by
    have hunion : Set.Iic (0 : ℝ) ×ˢ ({j} : Set κ) =
        (Set.Iio 0 ×ˢ {j}) ∪ ({0} ×ˢ {j}) := by
      ext ⟨u, k⟩
      simp only [mem_prod, mem_Iic, mem_singleton_iff, mem_union, mem_Iio, le_iff_lt_or_eq]
      tauto
    rw [hunion, measure_union_null h0j h0j_singleton]
  have hpart_x : Set.Iic x ×ˢ ({j} : Set κ) =
      (Set.Iic 0 ×ˢ {j}) ∪ (Set.Ioc 0 x ×ˢ {j}) := by
    rw [← Set.union_prod, Iic_union_Ioc_eq_Iic hx]
  have hdisj_x : Disjoint (Set.Iic (0 : ℝ) ×ˢ ({j} : Set κ)) (Set.Ioc 0 x ×ˢ {j}) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ h₂.1.1.not_ge h₁.1
  have hmeas_Ioc : μ (Set.Ioc 0 x ×ˢ {j}) = ∫⁻ u in Set.Ioc 0 x, ENNReal.ofReal (g j u) :=
    hg_sub j (Set.Ioc 0 x) measurableSet_Ioc
  rw [cumIncidence_def, measureReal_def, hpart_x,
    measure_union hdisj_x (measurableSet_Ioc.prod (MeasurableSet.singleton j)),
    hIic0, zero_add, hmeas_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hgj_int.integrableOn (ae_restrict_of_ae (hg_nn j)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (hg_nn j))),
    ← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
  have hSu : 0 < survivalFun μ.fst u :=
    hSx.trans_le (antitone_survivalFun μ.fst (Set.uIoc_of_le hx ▸ hu).2)
  rw [mul_div_cancel₀ _ hSu.ne']
end CompetingRisksHazard

end ProbabilityTheory

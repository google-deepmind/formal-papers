module

public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.MarkovChain.Examples.Absorbing

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Hitting-Time Poisson Equation for Positive-Recurrent Markov Kernels

Excursion (hitting-time) representation of solutions to Poisson's equation for positive-recurrent
discrete-time Markov kernels on `(S, 𝒮)` with values in a Banach space `E` (Makowski–Shwartz
1994, Theorem 6.4; Asmussen 2003, Ch. I):
`g(x) = ∫ y, c y ∂(κ.excursionSetMeasure {z} x) - ((κ.meanSetReturnTime {z} x).toReal /`
`(κ.meanReturnTime z).toReal) • ∫ y, c y ∂(κ.excursionSetMeasure {z} z)`.

## Main declarations

* `ProbabilityTheory.Kernel.measurable_excursionSetMeasure`, `measurable_meanSetReturnTime`,
  `excursionSetMeasure_eq_dirac_add_bind`, `excursionSetMeasure_singleton_eq_dirac_add_bind`,
  `isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top`,
  `meanSetReturnTime_singleton_eq_one_add_lintegral_compl`,
  `integrable_meanSetReturnTime_singleton_toReal`, `meanSetReturnTime_singleton_toReal_eq`,
  `integral_excursionSetMeasure_singleton_eq`,
  `integrable_integral_excursionSetMeasure_singleton`.
* `ProbabilityTheory.Kernel.integrable_inv_meanReturnTime_smul_cycleOccupation_iff`,
  `integral_inv_meanReturnTime_smul_cycleOccupation_eq`,
  `integrable_of_integrable_excursionSetMeasure`.
* `ProbabilityTheory.Kernel.hittingPoissonSolution`, `hittingPoissonSolution_def`,
  `hittingPoissonSolution_apply`, `hittingPoissonSolution_self`,
  `integrable_hittingPoissonSolution`,
  `hittingPoissonSolution_sub_integral_eq_inv_meanReturnTime_smul_cycleOccupation`,
  `hittingPoissonSolution_sub_integral_eq`, `hittingPoissonSolution_sub_integral_eq_of_bdd`.
* `ProbabilityTheory.Kernel.hittingPoissonSolution_const`, `hittingPoissonSolution_sub_const_eq`,
  `cycleKernel_two_hittingPoissonSolution_witness`,
  `exists_bool_meanSetReturnTime_eq_top_poisson_obstruction`.

## References

* Yunus Alp Biyikoglu, R. Srikant, *Non-Ergodic Markovian Mirror Descent with Unbounded Noise*,
  arXiv:2610.34433 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. First-step decomposition of excursion set measures and integrals -/

section FirstStepDecomposition

variable {S : Type*} [MeasurableSpace S]

private lemma measurableSet_lt_return_set {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) < Function.hittingAfter ω A 1} :=
  Filtration.le _ n _
    ((Filtration.adapted_piLE.isStoppingTime_hittingAfter hA).measurableSet_gt n)

omit [MeasurableSpace S] in
private lemma hittingAfter_zero_eq_one_of_notMem {A : Set S} {ω : ℕ → S} (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [Function.hittingAfter_le_iff, Function.hittingAfter_le_iff]
  refine ⟨?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rintro ⟨j, ⟨_, hjm⟩, hjA⟩; rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private lemma one_add_lt_iff_lt (m : ℕ) (t : WithTop ℕ) :
    ((m + 1 : ℕ) : WithTop ℕ) < 1 + t ↔ (m : WithTop ℕ) < t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    exact WithTop.coe_lt_coe.trans
      ((show m + 1 < 1 + k ↔ m < k by omega).trans WithTop.coe_lt_coe.symm)

private lemma integrable_of_integrableOn_compl_singleton [MeasurableSingletonClass S]
    {F : Type*} [NormedAddCommGroup F] {μ : Measure S} [IsFiniteMeasure μ] (z : S)
    {f : S → F} (hf : IntegrableOn f ({z}ᶜ : Set S) μ) : Integrable f μ := by
  have hu := hf.union (integrableOn_singleton eNorm_ne_top (measure_lt_top μ {z}))
  rw [Set.compl_union_self] at hu; exact integrableOn_univ.mp hu

private lemma restrict_dirac_compl_singleton [MeasurableSingletonClass S] {a z : S} (h : a ≠ z) :
    (Measure.dirac a).restrict ({z}ᶜ : Set S) = Measure.dirac a :=
  Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff (measurableSet_singleton z).compl).mpr h)

private lemma integral_eq_measureReal_smul_add_compl [MeasurableSingletonClass S] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure S} (z : S)
    {f : S → F} (hf : Integrable f μ) :
    ∫ y, f y ∂μ = μ.real {z} • f z + ∫ y in ({z}ᶜ : Set S), f y ∂μ := by
  have h := integral_add_compl (measurableSet_singleton z) hf
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, ← measureReal_def] at h
  exact h.symm

/-- For every measurable set `A : Set S`, `x ↦ κ.excursionSetMeasure A x` is measurable. -/
@[fun_prop]
theorem measurable_excursionSetMeasure (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) : Measurable (κ.excursionSetMeasure A) := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  simp_rw [excursionSetMeasure_apply κ A _ hC, ← Kernel.markovChainKernel_apply]
  exact Measurable.tsum fun n ↦ κ.markovChainKernel.measurable_coe
    ((measurableSet_lt_return_set hA n).inter (hC.preimage (measurable_pi_apply n)))

/-- For every measurable set `A : Set S`, `x ↦ κ.meanSetReturnTime A x` is measurable. -/
@[fun_prop]
theorem measurable_meanSetReturnTime (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) : Measurable (κ.meanSetReturnTime A) := by
  rw [show κ.meanSetReturnTime A = fun x ↦ κ.excursionSetMeasure A x Set.univ from
    funext fun x ↦ (excursionSetMeasure_univ κ hA x).symm]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (measurable_excursionSetMeasure κ hA)

/-- **First-step decomposition of `excursionSetMeasure`:** for measurable `A : Set S` and
`x : S`, `κ.excursionSetMeasure A x =`
`Measure.dirac x + ((κ x).restrict Aᶜ).bind (κ.excursionSetMeasure A)`. -/
theorem excursionSetMeasure_eq_dirac_add_bind (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) (x : S) :
    κ.excursionSetMeasure A x =
      Measure.dirac x + ((κ x).restrict Aᶜ).bind (κ.excursionSetMeasure A) := by
  ext C hC
  rw [add_apply, Measure.bind_apply hC (κ.measurable_excursionSetMeasure hA).aemeasurable,
    excursionSetMeasure_apply κ A x hC, tsum_eq_zero_add' CompleteLattice.summable]
  have hzero : markovChainLaw (Measure.dirac x) κ
      {ω | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter ω A 1 ∧ ω 0 ∈ C} =
      Measure.dirac x C := by
    have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter ω A 1 ∧
        ω 0 ∈ C} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' C := Set.ext fun ω ↦ by
      simpa using fun _ ↦
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one)
          (Function.start_le_hittingAfter ω A 1)
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) hC, markovChainLaw_map_eval_zero]
  let B (m : ℕ) : Set (ℕ → S) :=
    {w | (m : WithTop ℕ) < Function.hittingAfter w A 1 ∧ w m ∈ C}
  let E (m : ℕ) : Set (ℕ → S) := {w | w 0 ∈ Aᶜ} ∩ B m
  have hBm (m : ℕ) : MeasurableSet (B m) :=
    (measurableSet_lt_return_set hA m).inter (hC.preimage (measurable_pi_apply m))
  have hEm (m : ℕ) : MeasurableSet (E m) :=
    (hA.compl.preimage (measurable_pi_apply 0)).inter (hBm m)
  have hpre (m : ℕ) : {ω : ℕ → S |
      ((m + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter ω A 1 ∧ ω (m + 1) ∈ C} =
      (shift S)^[1] ⁻¹' (E m) := by
    ext ω
    simp only [E, B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.iterate_one]
    rw [hittingAfter_one_eq_one_add_shift A ω, one_add_lt_iff_lt, shift_apply]
    refine ⟨fun ⟨hlt, hCω⟩ ↦ ?_, fun ⟨h0, hlt, hCω⟩ ↦ ?_⟩
    · have h0_lt : (0 : WithTop ℕ) < Function.hittingAfter (shift S ω) A 0 :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.zero_le m)) hlt
      have h0_notMem : shift S ω 0 ∉ A := fun hmem ↦
        lt_irrefl (0 : WithTop ℕ)
          (lt_of_lt_of_le h0_lt (Function.hittingAfter_le_of_mem le_rfl hmem))
      rw [hittingAfter_zero_eq_one_of_notMem h0_notMem] at hlt
      exact ⟨h0_notMem, hlt, by simpa [shift_apply, Nat.add_comm] using hCω⟩
    · rw [← hittingAfter_zero_eq_one_of_notMem h0] at hlt
      exact ⟨hlt, by simpa [shift_apply, Nat.add_comm] using hCω⟩
  have hterm (m : ℕ) : markovChainLaw (Measure.dirac x) κ
      {ω | ((m + 1 : ℕ) : WithTop ℕ) < Function.hittingAfter ω A 1 ∧ ω (m + 1) ∈ C} =
      ∫⁻ y in Aᶜ, κ.markovChainKernel y (B m) ∂(κ x) := by
    rw [hpre m, ← Measure.map_apply (measurable_shift_iterate 1) (hEm m),
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1, pow_one,
      Measure.dirac_bind κ.measurable, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (hEm m) κ.markovChainKernel.aemeasurable, ← lintegral_indicator hA.compl]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply]
    by_cases hy : y ∈ Aᶜ
    · rw [Set.indicator_of_mem hy, Kernel.markovChainKernel_apply]
      refine measure_congr ?_
      filter_upwards [κ.ae_eval_zero_mem_of_mem hA.compl hy] with w hw0
      exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨hw0, hw⟩⟩
    · rw [Set.indicator_of_notMem hy]
      exact measure_mono_null (fun _ hw ↦ hw.1)
        (ae_iff.mp (κ.ae_eval_zero_mem_of_mem hA (by simpa using hy)))
  rw [hzero]; simp_rw [hterm]
  rw [← lintegral_tsum fun m ↦ (κ.markovChainKernel.measurable_coe (hBm m)).aemeasurable.restrict]
  refine congrArg _ (lintegral_congr fun y ↦ ?_)
  rw [excursionSetMeasure_apply κ A y hC]
  exact tsum_congr fun m ↦ by rw [Kernel.markovChainKernel_apply]

/-- **Singleton first-step decomposition of `excursionSetMeasure`:** for `z x : S`,
`κ.excursionSetMeasure {z} x =`
`Measure.dirac x + ((κ x).restrict ({z}ᶜ : Set S)).bind (κ.excursionSetMeasure {z})`. -/
theorem excursionSetMeasure_singleton_eq_dirac_add_bind [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z x : S) :
    κ.excursionSetMeasure {z} x =
      Measure.dirac x + ((κ x).restrict ({z}ᶜ : Set S)).bind (κ.excursionSetMeasure {z}) :=
  excursionSetMeasure_eq_dirac_add_bind κ (measurableSet_singleton z) x

/-- If `κ.meanSetReturnTime {z} x ≠ ∞`, then `κ.excursionSetMeasure {z} x` is finite. -/
theorem isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] {z x : S}
    (hfin : κ.meanSetReturnTime {z} x ≠ ∞) :
    IsFiniteMeasure (κ.excursionSetMeasure {z} x) := by
  rw [isFiniteMeasure_iff, excursionSetMeasure_univ κ (measurableSet_singleton z) x]
  exact lt_top_iff_ne_top.mpr hfin

/-- Extended first-step equation for `meanSetReturnTime` restricted to `{z}ᶜ`. -/
theorem meanSetReturnTime_singleton_eq_one_add_lintegral_compl [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z x : S) :
    κ.meanSetReturnTime {z} x =
      1 + ∫⁻ y in ({z}ᶜ : Set S), κ.meanSetReturnTime {z} y ∂(κ x) := by
  have hA := measurableSet_singleton z
  have heq := congrArg (fun μ : Measure S ↦ μ Set.univ)
    (excursionSetMeasure_singleton_eq_dirac_add_bind κ z x)
  rw [excursionSetMeasure_univ κ hA x, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply,
    Measure.bind_apply MeasurableSet.univ (κ.measurable_excursionSetMeasure hA).aemeasurable]
    at heq
  simpa only [excursionSetMeasure_univ κ hA] using heq

private lemma lintegral_compl_meanSetReturnTime_ne_top [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z x : S} (hfin : κ.meanSetReturnTime {z} x ≠ ∞) :
    ∫⁻ y in ({z}ᶜ : Set S), κ.meanSetReturnTime {z} y ∂(κ x) ≠ ∞ := fun htop ↦ by
  have h1 := meanSetReturnTime_singleton_eq_one_add_lintegral_compl κ z x
  rw [htop, add_top] at h1; exact hfin h1

/-- Whenever `κ.meanSetReturnTime {z} x ≠ ∞`, `y ↦ (κ.meanSetReturnTime {z} y).toReal` is
`κ x`-integrable. -/
theorem integrable_meanSetReturnTime_singleton_toReal [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z x : S} (hfin : κ.meanSetReturnTime {z} x ≠ ∞) :
    Integrable (fun y ↦ (κ.meanSetReturnTime {z} y).toReal) (κ x) := by
  have hm := κ.measurable_meanSetReturnTime (measurableSet_singleton z)
  refine integrable_of_integrableOn_compl_singleton z ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ y in ({z}ᶜ : Set S), ‖(κ.meanSetReturnTime {z} y).toReal‖ₑ ∂(κ x)
      ≤ ∫⁻ y in ({z}ᶜ : Set S), κ.meanSetReturnTime {z} y ∂(κ x) := lintegral_mono fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ < ∞ := lt_top_iff_ne_top.mpr (lintegral_compl_meanSetReturnTime_ne_top κ hfin)

/-- **Real first-step equation for mean set return times:** if `κ.meanSetReturnTime {z} x ≠ ∞`,
then `(κ.meanSetReturnTime {z} x).toReal =`
`1 + ∫ y in ({z}ᶜ : Set S), (κ.meanSetReturnTime {z} y).toReal ∂(κ x)`. -/
theorem meanSetReturnTime_singleton_toReal_eq [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z x : S} (hfin : κ.meanSetReturnTime {z} x ≠ ∞) :
    (κ.meanSetReturnTime {z} x).toReal =
      1 + ∫ y in ({z}ᶜ : Set S), (κ.meanSetReturnTime {z} y).toReal ∂(κ x) := by
  have hm := κ.measurable_meanSetReturnTime (measurableSet_singleton z)
  have hne := lintegral_compl_meanSetReturnTime_ne_top κ hfin
  rw [meanSetReturnTime_singleton_eq_one_add_lintegral_compl κ z x,
    ENNReal.toReal_add ENNReal.one_ne_top hne, ENNReal.toReal_one,
    integral_toReal hm.aemeasurable (ae_lt_top hm hne)]

section BochnerFirstStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-step Bochner integral equation for `excursionSetMeasure`:** if
`Integrable c (κ.excursionSetMeasure {z} x)`, then `∫ y, c y ∂(κ.excursionSetMeasure {z} x) =`
`c x + ∫ y in {z}ᶜ, (∫ w, c w ∂(κ.excursionSetMeasure {z} y)) ∂(κ x)`. -/
theorem integral_excursionSetMeasure_singleton_eq [MeasurableSingletonClass S] [CompleteSpace E]
    (κ : Kernel S S) [IsMarkovKernel κ] (z x : S) {c : S → E}
    (hc : Integrable c (κ.excursionSetMeasure {z} x)) :
    ∫ y, c y ∂(κ.excursionSetMeasure {z} x) =
      c x + ∫ y in ({z}ᶜ : Set S), (∫ w, c w ∂(κ.excursionSetMeasure {z} y)) ∂(κ x) := by
  have hdecomp := excursionSetMeasure_singleton_eq_dirac_add_bind κ z x
  rw [hdecomp] at hc
  obtain ⟨hdir, hbind⟩ := integrable_add_measure.mp hc
  rw [hdecomp, integral_add_measure hdir hbind, integral_dirac,
    Measure.integral_bind
      (κ.measurable_excursionSetMeasure (measurableSet_singleton z)).aemeasurable hbind]

/-- If `Integrable c (κ.excursionSetMeasure {z} x)`, then
`y ↦ ∫ w, c w ∂(κ.excursionSetMeasure {z} y)` is `κ x`-integrable. -/
theorem integrable_integral_excursionSetMeasure_singleton [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (z x : S) {c : S → E}
    (hc : Integrable c (κ.excursionSetMeasure {z} x)) :
    Integrable (fun y ↦ ∫ w, c w ∂(κ.excursionSetMeasure {z} y)) (κ x) := by
  have hdecomp := excursionSetMeasure_singleton_eq_dirac_add_bind κ z x
  rw [hdecomp] at hc
  exact integrable_of_integrableOn_compl_singleton z <| Measure.integrable_integral_bind
    (κ.measurable_excursionSetMeasure (measurableSet_singleton z)).aemeasurable
    (integrable_add_measure.mp hc).2

end BochnerFirstStep

end FirstStepDecomposition

/-! ### 2. Kac-normalized stationary integrability and expectation -/

section ExcursionStationaryIntegration

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

private lemma excursionSetMeasure_singleton_self (κ : Kernel S S) [IsMarkovKernel κ] (z : S) :
    κ.excursionSetMeasure {z} z = κ.cycleOccupation z := by
  rw [excursionSetMeasure_def, cycleOccupation_def]

/-- At a positive-recurrent state `z`, `c` is integrable against
`(κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z` iff `c` is integrable against
`κ.excursionSetMeasure {z} z`. -/
theorem integrable_inv_meanReturnTime_smul_cycleOccupation_iff (κ : Kernel S S) [IsMarkovKernel κ]
    {z : S} (hz : κ.IsPositiveRecurrent z) {c : S → E} :
    Integrable c ((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z) ↔
      Integrable c (κ.excursionSetMeasure {z} z) := by
  rw [excursionSetMeasure_singleton_self]
  exact integrable_smul_measure (ENNReal.inv_ne_zero.mpr hz.meanReturnTime_ne_top)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one one_le_meanReturnTime)))

/-- **Kac stationary expectation formula** for
`(κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z`. -/
theorem integral_inv_meanReturnTime_smul_cycleOccupation_eq [NormedSpace ℝ E] (κ : Kernel S S)
    [IsMarkovKernel κ] (z : S) (c : S → E) :
    ∫ y, c y ∂((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z) =
      (κ.meanReturnTime z).toReal⁻¹ • ∫ y, c y ∂(κ.excursionSetMeasure {z} z) := by
  rw [excursionSetMeasure_singleton_self, integral_smul_measure, ENNReal.toReal_inv]

/-- On an irreducible chain with invariant probability measure `π`, integrability of `c` under
`κ.excursionSetMeasure {z} z` yields `Integrable c π` and
`∫ y, c y ∂π = (κ.meanReturnTime z).toReal⁻¹ • ∫ y, c y ∂(κ.excursionSetMeasure {z} z)`. -/
theorem integrable_of_integrable_excursionSetMeasure [MeasurableSingletonClass S]
    [NormedSpace ℝ E] (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (z : S) {c : S → E}
    (hc : Integrable c (κ.excursionSetMeasure {z} z)) :
    Integrable c π ∧
      ∫ y, c y ∂π =
        (κ.meanReturnTime z).toReal⁻¹ • ∫ y, c y ∂(κ.excursionSetMeasure {z} z) := by
  have hz := hπ.isPositiveRecurrent z
  rw [hπ.eq_inv_meanReturnTime_smul_cycleOccupation z]
  exact ⟨(integrable_inv_meanReturnTime_smul_cycleOccupation_iff κ hz).mpr hc,
    integral_inv_meanReturnTime_smul_cycleOccupation_eq κ z c⟩

end ExcursionStationaryIntegration

/-! ### 3. Hitting-time Poisson potential and Makowski–Shwartz Poisson equation -/

section PoissonEquation

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **hitting-time (excursion) Poisson solution** based at `z : S` for `c : S → E`:
`g(x) = ∫ y, c y ∂(κ.excursionSetMeasure {z} x) - ((κ.meanSetReturnTime {z} x).toReal /`
`(κ.meanReturnTime z).toReal) • ∫ y, c y ∂(κ.excursionSetMeasure {z} z)`. -/
@[expose] noncomputable def hittingPoissonSolution (κ : Kernel S S) [IsMarkovKernel κ]
    (z : S) (c : S → E) (x : S) : E :=
  ∫ y, c y ∂(κ.excursionSetMeasure {z} x) -
    ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
      ∫ y, c y ∂(κ.excursionSetMeasure {z} z)

/-- Definitional expansion of `ProbabilityTheory.Kernel.hittingPoissonSolution`. -/
theorem hittingPoissonSolution_def (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (c : S → E) :
    κ.hittingPoissonSolution z c = fun x ↦
      ∫ y, c y ∂(κ.excursionSetMeasure {z} x) -
        ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
          ∫ y, c y ∂(κ.excursionSetMeasure {z} z) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.hittingPoissonSolution`. -/
@[simp, grind =]
theorem hittingPoissonSolution_apply (κ : Kernel S S) [IsMarkovKernel κ] (z : S) (c : S → E)
    (x : S) :
    κ.hittingPoissonSolution z c x =
      ∫ y, c y ∂(κ.excursionSetMeasure {z} x) -
        ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
          ∫ y, c y ∂(κ.excursionSetMeasure {z} z) := rfl

private lemma one_le_toReal_meanReturnTime {κ : Kernel S S} [IsMarkovKernel κ] {z : S}
    (hz : κ.IsPositiveRecurrent z) : (1 : ℝ) ≤ (κ.meanReturnTime z).toReal := by
  simpa using ENNReal.toReal_mono hz.meanReturnTime_ne_top one_le_meanReturnTime

/-- At a positive-recurrent reference state `z`, `κ.hittingPoissonSolution z c z = 0`. -/
theorem hittingPoissonSolution_self (κ : Kernel S S) [IsMarkovKernel κ] {z : S}
    (hz : κ.IsPositiveRecurrent z) (c : S → E) :
    κ.hittingPoissonSolution z c z = 0 := by
  have hm_pos : 0 < (κ.meanReturnTime z).toReal := by linarith [one_le_toReal_meanReturnTime hz]
  rw [hittingPoissonSolution_apply, meanSetReturnTime_singleton, div_self hm_pos.ne',
    one_smul, sub_self]

/-- Under `κ.meanSetReturnTime {z} x ≠ ∞` and `Integrable c (κ.excursionSetMeasure {z} x)`,
`κ.hittingPoissonSolution z c` is `κ x`-integrable. -/
theorem integrable_hittingPoissonSolution [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {z x : S} (hfin : κ.meanSetReturnTime {z} x ≠ ∞) {c : S → E}
    (hc : Integrable c (κ.excursionSetMeasure {z} x)) :
    Integrable (κ.hittingPoissonSolution z c) (κ x) := by
  have hK : Integrable (fun y ↦
      ((κ.meanSetReturnTime {z} y).toReal / (κ.meanReturnTime z).toReal) •
        ∫ w, c w ∂(κ.excursionSetMeasure {z} z)) (κ x) := by
    simpa only [Pi.smul_apply, div_eq_mul_inv, mul_comm _ ((κ.meanReturnTime z).toReal⁻¹),
      smul_smul, smul_eq_mul] using
      ((integrable_meanSetReturnTime_singleton_toReal κ hfin).smul
        ((κ.meanReturnTime z).toReal⁻¹)).smul_const (∫ w, c w ∂(κ.excursionSetMeasure {z} z))
  exact (integrable_integral_excursionSetMeasure_singleton κ z x hc).sub hK

variable [CompleteSpace E]

/-- **Hitting-time Poisson equation (general positive-recurrent reference state `z`):**
for `z` positive recurrent, `κ.meanSetReturnTime {z} x ≠ ∞`, and `c` integrable under both
`κ.excursionSetMeasure {z} x` and `κ.excursionSetMeasure {z} z`,
`κ.hittingPoissonSolution z c x - ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) =`
`c x - ∫ y, c y ∂((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z)`. -/
theorem hittingPoissonSolution_sub_integral_eq_inv_meanReturnTime_smul_cycleOccupation
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {z x : S} (hz : κ.IsPositiveRecurrent z) (hfin : κ.meanSetReturnTime {z} x ≠ ∞)
    {c : S → E} (hcx : Integrable c (κ.excursionSetMeasure {z} x))
    (hcz : Integrable c (κ.excursionSetMeasure {z} z)) :
    Integrable (κ.hittingPoissonSolution z c) (κ x) ∧
      Integrable c ((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z) ∧
      κ.hittingPoissonSolution z c x - ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) =
        c x - ∫ y, c y ∂((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z) := by
  refine ⟨integrable_hittingPoissonSolution κ hfin hcx,
    (integrable_inv_meanReturnTime_smul_cycleOccupation_iff κ hz).mpr hcz, ?_⟩
  let u : S → E := fun y ↦ ∫ w, c w ∂(κ.excursionSetMeasure {z} y)
  let m : S → ℝ := fun y ↦ (κ.meanSetReturnTime {z} y).toReal
  let K : E := ∫ w, c w ∂(κ.excursionSetMeasure {z} z)
  have hu_int : Integrable u (κ x) := integrable_integral_excursionSetMeasure_singleton κ z x hcx
  have hm_int : Integrable m (κ x) := integrable_meanSetReturnTime_singleton_toReal κ hfin
  have hK_int : Integrable (fun y ↦ (m y / m z) • K) (κ x) := by
    simpa only [Pi.smul_apply, div_eq_mul_inv, mul_comm _ ((m z)⁻¹), smul_smul, smul_eq_mul] using
      (hm_int.smul ((m z)⁻¹)).smul_const K
  have hsplit_u := integral_eq_measureReal_smul_add_compl z hu_int
  have hsplit_m := integral_eq_measureReal_smul_add_compl z hm_int
  have hu_diff : u x - ∫ y, u y ∂(κ x) = c x - (κ x).real {z} • K := by
    have hsub := eq_sub_of_add_eq' (integral_excursionSetMeasure_singleton_eq κ z x hcx).symm
    rw [hsplit_u, hsub]; abel
  have hm_diff : m x - ∫ y, m y ∂(κ x) = 1 - (κ x).real {z} * m z := by
    have hm_fs := meanSetReturnTime_singleton_toReal_eq κ hfin
    rw [hsplit_m, smul_eq_mul] at *; linarith
  have hm_z_eq : m z = (κ.meanReturnTime z).toReal := by simp only [m, meanSetReturnTime_singleton]
  have hm_pos : 0 < m z := by rw [hm_z_eq]; linarith [one_le_toReal_meanReturnTime hz]
  have hint_g : ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) =
      (∫ y, u y ∂(κ x)) - ((∫ y, m y ∂(κ x)) / m z) • K := by
    have heq : (fun y ↦ κ.hittingPoissonSolution z c y) = fun y ↦ u y - (m y / m z) • K := by
      ext y; simp only [hittingPoissonSolution_apply, u, m, K, meanSetReturnTime_singleton]
    rw [heq, integral_sub hu_int hK_int]; congr 1
    simp_rw [div_eq_mul_inv, mul_comm _ ((m z)⁻¹), ← smul_smul]
    rw [integral_smul, integral_smul_const, smul_smul, mul_comm ((m z)⁻¹)]
  rw [hittingPoissonSolution_apply, hint_g, ← hm_z_eq]
  change (u x - (m x / m z) • K) - (∫ y, u y ∂(κ x) - ((∫ y, m y ∂(κ x)) / m z) • K) =
    c x - ∫ y, c y ∂((κ.meanReturnTime z)⁻¹ • κ.cycleOccupation z)
  rw [sub_sub_sub_comm, hu_diff, ← sub_smul, ← sub_div, hm_diff,
    integral_inv_meanReturnTime_smul_cycleOccupation_eq κ z c, ← hm_z_eq,
    show (1 - (κ x).real {z} * m z) / m z = (m z)⁻¹ - (κ x).real {z} by field_simp [hm_pos.ne'],
    sub_smul, sub_sub_sub_cancel_right]

/-- **Makowski–Shwartz Poisson equation (Theorem 6.4):** for an irreducible Markov chain with
invariant probability measure `π`, reference state `z`, state `x` with
`κ.meanSetReturnTime {z} x ≠ ∞`, and payoff `c : S → E` integrable under
`κ.excursionSetMeasure {z} x` and `κ.excursionSetMeasure {z} z`, `κ.hittingPoissonSolution z c`
is `κ x`-integrable, `c` is `π`-integrable, and
`κ.hittingPoissonSolution z c x - ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) = c x - ∫ y, c y ∂π`.
-/
theorem hittingPoissonSolution_sub_integral_eq [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (z x : S)
    (hfin : κ.meanSetReturnTime {z} x ≠ ∞) {c : S → E}
    (hcx : Integrable c (κ.excursionSetMeasure {z} x))
    (hcz : Integrable c (κ.excursionSetMeasure {z} z)) :
    Integrable (κ.hittingPoissonSolution z c) (κ x) ∧
      Integrable c π ∧
      κ.hittingPoissonSolution z c x - ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) =
        c x - ∫ y, c y ∂π := by
  have hz := hπ.isPositiveRecurrent z
  rw [hπ.eq_inv_meanReturnTime_smul_cycleOccupation z]
  exact hittingPoissonSolution_sub_integral_eq_inv_meanReturnTime_smul_cycleOccupation
    κ hz hfin hcx hcz

/-- **Bounded-payoff Makowski–Shwartz Poisson equation:** for strongly measurable bounded `c`,
integrability under `κ.excursionSetMeasure {z} x` and `κ.excursionSetMeasure {z} z` is
automatic. -/
theorem hittingPoissonSolution_sub_integral_eq_of_bdd [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (z x : S)
    (hfin : κ.meanSetReturnTime {z} x ≠ ∞) {c : S → E} (hc_meas : StronglyMeasurable c)
    {M : ℝ} (hbdd : ∀ y, ‖c y‖ ≤ M) :
    Integrable (κ.hittingPoissonSolution z c) (κ x) ∧
      Integrable c π ∧
      κ.hittingPoissonSolution z c x - ∫ y, κ.hittingPoissonSolution z c y ∂(κ x) =
        c x - ∫ y, c y ∂π := by
  have hz := hπ.isPositiveRecurrent z
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} x) :=
    isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ hfin
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} z) :=
    excursionSetMeasure_singleton_self κ z ▸ hz.isFiniteMeasure_cycleOccupation
  exact hittingPoissonSolution_sub_integral_eq κ hπ z x hfin
    (Integrable.of_bound hc_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hbdd))
    (Integrable.of_bound hc_meas.aestronglyMeasurable M (Filter.Eventually.of_forall hbdd))

end PoissonEquation

/-! ### 4. Base cases, shift invariance, and sharpness witnesses -/

section BaseAndWitnesses

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- **Constant-payoff base case:** for `c = fun _ ↦ v`, the hitting-time Poisson solution
vanishes identically whenever `z` is positive recurrent and `κ.meanSetReturnTime {z} x ≠ ∞`. -/
theorem hittingPoissonSolution_const [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {z x : S} (hz : κ.IsPositiveRecurrent z)
    (hfin : κ.meanSetReturnTime {z} x ≠ ∞) (v : E) :
    κ.hittingPoissonSolution z (fun _ ↦ v) x = 0 := by
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} x) :=
    isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ hfin
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} z) :=
    excursionSetMeasure_singleton_self κ z ▸ hz.isFiniteMeasure_cycleOccupation
  have hm_pos : 0 < (κ.meanReturnTime z).toReal := by linarith [one_le_toReal_meanReturnTime hz]
  rw [hittingPoissonSolution_apply, integral_const, integral_const, measureReal_def,
    measureReal_def, excursionSetMeasure_univ κ (measurableSet_singleton z) x,
    excursionSetMeasure_univ κ (measurableSet_singleton z) z, meanSetReturnTime_singleton,
    smul_smul, div_mul_cancel₀ _ hm_pos.ne', sub_self]

/-- **Additive-shift invariance:** subtracting a constant `v : E` from an integrable payoff `c`
leaves `κ.hittingPoissonSolution z c x` unchanged. -/
theorem hittingPoissonSolution_sub_const_eq [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {z x : S} (hz : κ.IsPositiveRecurrent z)
    (hfin : κ.meanSetReturnTime {z} x ≠ ∞) {c : S → E}
    (hcx : Integrable c (κ.excursionSetMeasure {z} x))
    (hcz : Integrable c (κ.excursionSetMeasure {z} z)) (v : E) :
    κ.hittingPoissonSolution z (fun y ↦ c y - v) x = κ.hittingPoissonSolution z c x := by
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} x) :=
    isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ hfin
  have : IsFiniteMeasure (κ.excursionSetMeasure {z} z) :=
    excursionSetMeasure_singleton_self κ z ▸ hz.isFiniteMeasure_cycleOccupation
  have hlin : κ.hittingPoissonSolution z (fun y ↦ c y - v) x =
      κ.hittingPoissonSolution z c x - κ.hittingPoissonSolution z (fun _ ↦ v) x := by
    simp only [hittingPoissonSolution_apply, integral_sub hcx (integrable_const v),
      integral_sub hcz (integrable_const v), smul_sub]
    abel
  rw [hlin, hittingPoissonSolution_const κ hz hfin v, sub_zero]

private lemma excursionSetMeasure_cycleKernel_two_one :
    (cycleKernel 2).excursionSetMeasure {0} 1 = Measure.dirac 1 := by
  rw [excursionSetMeasure_singleton_eq_dirac_add_bind, cycleKernel_apply,
    show (1 : Fin 2) + 1 = 0 from rfl,
    Measure.restrict_eq_zero.mpr (by simp : (Measure.dirac (0 : Fin 2)) ({0}ᶜ : Set (Fin 2)) = 0),
    Measure.bind_zero_left, add_zero]

private lemma excursionSetMeasure_cycleKernel_two_zero :
    (cycleKernel 2).excursionSetMeasure {0} 0 = Measure.dirac 0 + Measure.dirac 1 := by
  rw [excursionSetMeasure_singleton_eq_dirac_add_bind, cycleKernel_apply,
    show (0 : Fin 2) + 1 = 1 from rfl, restrict_dirac_compl_singleton (by decide),
    Measure.dirac_bind (measurable_excursionSetMeasure _ (measurableSet_singleton 0)) 1,
    excursionSetMeasure_cycleKernel_two_one]

/-- **Concrete `[Nontrivial]` two-state positive witness (`cycleKernel 2` on `Fin 2`):**
the hitting-time Poisson potential for `c₀ x = if x = 0 then 0 else 2` satisfies `g(0) = 0`,
`g(1) = 1`, and solves Poisson's equation with respect to `uniformOn Set.univ`. -/
theorem cycleKernel_two_hittingPoissonSolution_witness :
    let c₀ : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 2
    let π := uniformOn (Set.univ : Set (Fin 2))
    Nontrivial (Fin 2) ∧ (cycleKernel 2).meanReturnTime 0 = 2 ∧
      (cycleKernel 2).meanSetReturnTime {0} 1 = 1 ∧
      (cycleKernel 2).hittingPoissonSolution 0 c₀ 0 = 0 ∧
      (cycleKernel 2).hittingPoissonSolution 0 c₀ 1 = 1 ∧
      ∀ x : Fin 2, (cycleKernel 2).hittingPoissonSolution 0 c₀ x -
          ∫ y, (cycleKernel 2).hittingPoissonSolution 0 c₀ y ∂(cycleKernel 2 x) =
          c₀ x - ∫ y, c₀ y ∂π := by
  intro c₀ π
  have hm0 : (cycleKernel 2).meanReturnTime 0 = 2 := by
    rw [← meanSetReturnTime_singleton, ← excursionSetMeasure_univ _ (measurableSet_singleton 0) 0,
      excursionSetMeasure_cycleKernel_two_zero]
    simp; norm_num
  have hm1 : (cycleKernel 2).meanSetReturnTime {0} 1 = 1 := by
    rw [← excursionSetMeasure_univ _ (measurableSet_singleton 0) 1,
      excursionSetMeasure_cycleKernel_two_one]; simp
  have hg0 : (cycleKernel 2).hittingPoissonSolution 0 c₀ 0 = 0 :=
    hittingPoissonSolution_self (cycleKernel 2) (cycleKernel_isPositiveRecurrent 2 0) c₀
  have hg1 : (cycleKernel 2).hittingPoissonSolution 0 c₀ 1 = 1 := by
    rw [hittingPoissonSolution_apply, excursionSetMeasure_cycleKernel_two_one,
      excursionSetMeasure_cycleKernel_two_zero, hm0, hm1, integral_dirac,
      integral_add_measure (integrable_dirac (by simp [c₀])) (integrable_dirac (by simp [c₀])),
      integral_dirac, integral_dirac]
    simp [c₀]; norm_num
  have hpi : ∫ y, c₀ y ∂π = 1 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [π, c₀, Measure.real, uniformOn_univ]
  refine ⟨inferInstance, hm0, hm1, hg0, hg1, fun x ↦ ?_⟩
  fin_cases x <;> (
    dsimp only; rw [cycleKernel_apply, integral_dirac]
    simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
      show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl, hg0, hg1, hpi, c₀]
    norm_num)

/-- **Sharpness witness (`meanSetReturnTime {z} x ≠ ∞` cannot be dropped):** for
`absorbingChain 1` on `Bool`, `true` is positive recurrent with invariant law `Measure.dirac true`,
and `c b = if b then 0 else 1` is excursion-integrable at `true`, yet
`meanSetReturnTime {true} false = ∞` and no function `g : Bool → ℝ` solves Poisson's equation at
`false`. -/
theorem exists_bool_meanSetReturnTime_eq_top_poisson_obstruction :
    let κ := absorbingChain 1
    let c : Bool → ℝ := fun b ↦ if b then 0 else 1
    Nontrivial Bool ∧ κ.IsPositiveRecurrent true ∧ κ.Invariant (Measure.dirac true) ∧
      Integrable c (κ.excursionSetMeasure {true} true) ∧
      κ.meanSetReturnTime {true} false = ∞ ∧
      ¬ ∃ g : Bool → ℝ, g false - ∫ y, g y ∂(κ false) =
        c false - ∫ y, c y ∂(Measure.dirac true) := by
  intro κ c
  have hκ_false : κ false = Measure.dirac false := by
    rw [show κ false = absorbingChain 1 false from rfl, absorbingChain_false, bernoulliMeasure_one]
  have hret_false : κ.meanSetReturnTime {true} false = ∞ := by
    have h1 := meanSetReturnTime_singleton_eq_one_add_lintegral_compl κ true false
    rw [hκ_false, restrict_dirac_compl_singleton (by decide), lintegral_dirac] at h1
    by_contra hne
    have h1r := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add ENNReal.one_ne_top hne, ENNReal.toReal_one] at h1r; linarith
  have hpos := absorbingChain_isPositiveRecurrent_true 1
  have : IsFiniteMeasure (κ.excursionSetMeasure {true} true) :=
    excursionSetMeasure_singleton_self κ true ▸ hpos.isFiniteMeasure_cycleOccupation
  refine ⟨inferInstance, hpos, absorbingChain_invariant_dirac 1, Integrable.of_finite,
    hret_false, ?_⟩
  rintro ⟨g, hg⟩
  rw [hκ_false, integral_dirac, sub_self, integral_dirac] at hg; simp [c] at hg

end BaseAndWitnesses

end ProbabilityTheory.Kernel

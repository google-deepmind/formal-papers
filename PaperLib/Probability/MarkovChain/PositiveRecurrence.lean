module

public import TauCeti.Probability.MarkovChain.Classification
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Classification
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Cycle Occupation Measures, Kac's Theorem, and the Positive Recurrence Dichotomy

This module complements `TauCeti.Probability.MarkovChain.Invariant` and
`TauCeti.Probability.MarkovChain.Classification` with additional characterizations of
`Kernel.cycleOccupation`, communicating-class `σ`-finiteness, Kac's reciprocal return-time formula,
the four-way equivalence for positive recurrence on irreducible chains, and explicit separation
witnesses on finite and countable state spaces.

## Main declarations

* `Kernel.isPositiveRecurrent_iff_ne_top`, `Kernel.not_isPositiveRecurrent_and_isNullRecurrent`,
  `Kernel.not_isPositiveRecurrent_and_isTransient`,
  `Kernel.not_isNullRecurrent_and_isTransient`, `Kernel.isFiniteMeasure_cycleOccupation_iff`.
* `Kernel.cycleOccupation_singleton_pos_iff_reaches` (without recurrence assumptions on `x`),
  `Kernel.IsRecurrent.cycleOccupation_singleton_lt_top_of_communicates`,
  `Kernel.IsRecurrent.cycleOccupation_singleton_pos_and_lt_top_of_communicates`,
  `Kernel.IsRecurrent.sigmaFinite_cycleOccupation_restrict_communicatingClass`,
  `Kernel.IsRecurrent.sigmaFinite_cycleOccupation`.
* `Kernel.mul_cycleOccupation_singleton_le_of_invariant`,
  `Kernel.cycleOccupation_le_of_invariant_of_one_le`,
  `Kernel.IsRecurrent.tsum_cycleOccupation_singleton_mul_eq`.
* `Kernel.Invariant.meanReturnTime_eq_inv_apply_singleton`,
  `Kernel.tfae_isPositiveRecurrent_of_isIrreducible`.
* `TauCeti.Probability.cycleKernel_two_isPositiveRecurrent_zero`,
  `TauCeti.Probability.integerWalk_half_isNullRecurrent_zero`,
  `TauCeti.Probability.integerWalk_one_isTransient_zero`.

## References

* Karim G. Seddik, *On the Stability of Random Multiple Access with Feedback Exploitation and
  Queue Priority*, arXiv:1401.1513 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

/-! ### Basic characterizations and mutual exclusions -/

section Definitions

variable {S : Type*} [MeasurableSpace S]

/-- Positive recurrence expressed as `κ.meanReturnTime x ≠ ∞`. -/
theorem isPositiveRecurrent_iff_ne_top {κ : Kernel S S} [IsMarkovKernel κ] {x : S} :
    κ.IsPositiveRecurrent x ↔ κ.meanReturnTime x ≠ ∞ :=
  (κ.isPositiveRecurrent_iff x).trans lt_top_iff_ne_top

/-- Positive recurrence and null recurrence are mutually exclusive. -/
theorem not_isPositiveRecurrent_and_isNullRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsPositiveRecurrent x ∧ κ.IsNullRecurrent x) :=
  fun ⟨h₁, h₂⟩ ↦ h₁.not_isNullRecurrent h₂

/-- Positive recurrence and transience are mutually exclusive. -/
theorem not_isPositiveRecurrent_and_isTransient (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsPositiveRecurrent x ∧ κ.IsTransient x) :=
  fun ⟨h₁, h₂⟩ ↦ h₁.not_isTransient h₂

/-- Null recurrence and transience are mutually exclusive. -/
theorem not_isNullRecurrent_and_isTransient (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsNullRecurrent x ∧ κ.IsTransient x) :=
  fun ⟨h₁, h₂⟩ ↦ h₁.not_isTransient h₂

end Definitions

/-! ### Cycle occupation measure: finiteness, reachability support, and σ-finiteness -/

section MeasurableSingletons

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The cycle occupation measure at `x` is a finite measure if and only if `x` is positive
recurrent. -/
theorem isFiniteMeasure_cycleOccupation_iff {κ : Kernel S S} [IsMarkovKernel κ] {x : S} :
    IsFiniteMeasure (κ.cycleOccupation x) ↔ κ.IsPositiveRecurrent x := by
  rw [isFiniteMeasure_iff, cycleOccupation_univ, isPositiveRecurrent_iff]

/-- **Singleton support of the cycle occupation measure.** For any state `y : S` (without requiring
`x` to be recurrent), `0 < κ.cycleOccupation x {y}` holds if and only if `y` is reachable from `x`.
-/
theorem cycleOccupation_singleton_pos_iff_reaches {κ : Kernel S S} [IsMarkovKernel κ]
    (x y : S) : 0 < κ.cycleOccupation x {y} ↔ κ.Reaches x y := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ ?_, fun hxy ↦ ?_⟩
  · exact lt_irrefl 0 (cycleOccupation_singleton_eq_zero_of_not_reaches hnot ▸ hpos)
  · classical
    have hex : ∃ n : ℕ, 0 < (κ ^ n) x {y} := (reaches_def x y).mp hxy
    set n := Nat.find hex
    have hn : 0 < (κ ^ n) x {y} := Nat.find_spec hex
    have hmin : ∀ m < n, (κ ^ m) x {y} = 0 :=
      fun m hm ↦ nonpos_iff_eq_zero.mp (not_lt.mp (Nat.find_min hex hm))
    rcases eq_or_ne n 0 with hn0 | hn_pos
    · have hyx : y = x := by
        by_contra hne
        rw [hn0, pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (by simpa [eq_comm] using hne)] at hn
        exact lt_irrefl 0 hn
      rw [hyx, cycleOccupation_singleton_self]
      exact zero_lt_one
    · rw [cycleOccupation_apply κ x (measurableSet_singleton y)]
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun hzero_exc ↦ hn.ne' ?_) (le_tsum _ n)
      set P := markovChainLaw (Measure.dirac x) κ
      set T : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {x} 1
      have hcov : {ω : ℕ → S | ω n = y} ⊆
          {ω | ω n ∈ ({y} : Set S) ∧ (n : WithTop ℕ) < T ω} ∪
            ⋃ k ∈ Finset.Icc 1 n, {ω | ω k = x ∧ ω n = y} := fun ω hω ↦ by
        rcases lt_or_ge (n : WithTop ℕ) (T ω) with hlt | hle
        · exact Or.inl ⟨hω, hlt⟩
        · have hfin : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hωk : ω k = x := by
            have hmem : ω (T ω).untopA ∈ ({x} : Set S) := Function.hittingAfter_mem_of_ne_top hfin
            rwa [show (T ω).untopA = k by rw [← hk]; rfl, Set.mem_singleton_iff] at hmem
          exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr
            ⟨WithTop.coe_le_coe.mp (hk.symm ▸ Function.start_le_hittingAfter ω {x} 1),
              WithTop.coe_le_coe.mp (hk.symm ▸ hle)⟩) ⟨hωk, hω⟩)
      have hloop : ∀ k ∈ Finset.Icc 1 n, P {ω | ω k = x ∧ ω n = y} = 0 := fun k hk ↦ by
        obtain ⟨h1k, hkn⟩ := Finset.mem_Icc.mp hk
        have hAk : MeasurableSet ({w : Fin (k + 1) → S | w (Fin.last k) = x}) :=
          (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last k))
        have hEk : MeasurableSet ((fun ω : ℕ → S ↦ ω k) ⁻¹' {x}) :=
          (measurableSet_singleton x).preimage (measurable_pi_apply k)
        have hB : MeasurableSet ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) :=
          (measurableSet_singleton y).preimage (measurable_pi_apply (n - k))
        have hset : {ω : ℕ → S | ω k = x ∧ ω n = y} =
            (shift S)^[k] ⁻¹' ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) ∩
              (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} := by
          ext ω; simp [shift_iterate_apply, Nat.sub_add_cancel hkn, and_comm]
        rw [hset, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate k)),
          ← Measure.map_apply (measurable_shift_iterate k) hB,
          show (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} =
            (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {w | w (Fin.last k) = x} from rfl,
          Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k hAk,
          show (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {w | w (Fin.last k) = x} =
            (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} from rfl,
          show ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) = {z : ℕ → S | z (n - k) = y} from rfl,
          Measure.markovChainLaw_setOf_apply_eq_comp,
          Measure.bind_apply (measurableSet_singleton y) (κ ^ (n - k)).aemeasurable,
          MeasureTheory.lintegral_map ((κ ^ (n - k)).measurable_coe (measurableSet_singleton y))
            (measurable_pi_apply k),
          setLIntegral_congr_fun hEk fun ω (hω : ω k = x) ↦ by
            rw [hω, hmin (n - k) (Nat.sub_lt (Nat.pos_of_ne_zero hn_pos) h1k)],
          lintegral_zero]
      have hPn := measure_mono_null hcov (measure_union_null hzero_exc
        ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hloop))
      rwa [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ n).measurable] at hPn

/-- If `x` is recurrent and communicates with `y`, then `κ.cycleOccupation x {y} < ∞`. -/
theorem IsRecurrent.cycleOccupation_singleton_lt_top_of_communicates {κ : Kernel S S}
    [IsMarkovKernel κ] {x y : S} (hx : κ.IsRecurrent x) (hxy : κ.Communicates x y) :
    κ.cycleOccupation x {y} < ∞ :=
  hx.cycleOccupation_singleton_lt_top_of_reaches ((communicates_def x y).mp hxy).2

/-- If `x` is recurrent and communicates with `y`, then `0 < κ.cycleOccupation x {y} < ∞`. -/
theorem IsRecurrent.cycleOccupation_singleton_pos_and_lt_top_of_communicates {κ : Kernel S S}
    [IsMarkovKernel κ] {x y : S} (hx : κ.IsRecurrent x) (hxy : κ.Communicates x y) :
    0 < κ.cycleOccupation x {y} ∧ κ.cycleOccupation x {y} < ∞ :=
  ⟨hx.cycleOccupation_singleton_pos_of_reaches ((communicates_def x y).mp hxy).1,
    hx.cycleOccupation_singleton_lt_top_of_communicates hxy⟩

private lemma countable_communicatingClass (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    (κ.communicatingClass x).Countable := by
  have hc : (⋃ n : ℕ, {y | 0 < (κ ^ n) x {y}}).Countable :=
    Set.countable_iUnion fun n ↦ Measure.countable_meas_pos_of_disjoint_iUnion
      (fun y ↦ measurableSet_singleton y) fun _ _ h ↦ Set.disjoint_singleton.mpr h
  exact hc.mono fun y hy ↦ Set.mem_iUnion.mpr
    ((reaches_def x y).mp ((communicates_def x y).mp ((mem_communicatingClass_iff x y).mp hy)).1)

/-- At a recurrent state `x`, the restriction of `κ.cycleOccupation x` to the communicating class
of `x` is `σ`-finite. -/
theorem IsRecurrent.sigmaFinite_cycleOccupation_restrict_communicatingClass {κ : Kernel S S}
    [IsMarkovKernel κ] {x : S} (hx : κ.IsRecurrent x) :
    SigmaFinite ((κ.cycleOccupation x).restrict (κ.communicatingClass x)) := by
  have hC_cnt : (κ.communicatingClass x).Countable := countable_communicatingClass κ x
  have hC_meas : MeasurableSet (κ.communicatingClass x) := hC_cnt.measurableSet
  obtain ⟨f, hf⟩ := hC_cnt.exists_surjective ⟨x, by simp⟩
  refine ⟨⟨({
    set := fun n ↦ (κ.communicatingClass x)ᶜ ∪ {(f n).val}, set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_, spanning := ?_ } :
      ((κ.cycleOccupation x).restrict (κ.communicatingClass x)).FiniteSpanningSetsIn Set.univ)⟩⟩
  · refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [Measure.restrict_apply hC_meas.compl, Set.compl_inter_self, measure_empty, zero_add]
    exact lt_of_le_of_lt (Measure.restrict_le_self _)
      (hx.cycleOccupation_singleton_lt_top_of_communicates
        ((mem_communicatingClass_iff x (f n).val).mp (f n).property))
  · ext y
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hy : y ∈ κ.communicatingClass x
    · exact let ⟨n, hn⟩ := hf ⟨y, hy⟩; ⟨n, Or.inr (congrArg Subtype.val hn.symm)⟩
    · exact ⟨0, Or.inl hy⟩

/-- On an irreducible Markov chain, `κ.cycleOccupation x` is globally `σ`-finite at every
recurrent state `x`. -/
theorem IsRecurrent.sigmaFinite_cycleOccupation {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {x : S} (hx : κ.IsRecurrent x) :
    SigmaFinite (κ.cycleOccupation x) := by
  have hC : κ.communicatingClass x = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      (mem_communicatingClass_iff x y).mpr (isIrreducible_count_iff_forall_communicates.mp ‹_› x y)
  simpa [hC] using hx.sigmaFinite_cycleOccupation_restrict_communicatingClass

/-! ### Minimal dominance among invariant measures -/

/-- **Atomwise minimal dominance among invariant measures.** For any `κ`-invariant measure `μ` and
any states `x, y : S`, `μ {x} * κ.cycleOccupation x {y} ≤ μ {y}`. -/
theorem mul_cycleOccupation_singleton_le_of_invariant {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} (hμ : κ.Invariant μ) (x y : S) : μ {x} * κ.cycleOccupation x {y} ≤ μ {y} := by
  simpa only [smul_apply, smul_eq_mul] using (hμ.smul_cycleOccupation_le x) {y}

/-- If `μ` is `κ`-invariant and `1 ≤ μ {x}`, then `κ.cycleOccupation x ≤ μ`. -/
theorem cycleOccupation_le_of_invariant_of_one_le {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} (hμ : κ.Invariant μ) {x : S} (hx : 1 ≤ μ {x}) : κ.cycleOccupation x ≤ μ :=
  fun A ↦ (one_mul _).symm.trans_le ((mul_le_mul_left hx _).trans
    (by simpa [smul_apply] using hμ.smul_cycleOccupation_le x A))

end MeasurableSingletons

/-! ### Countable singleton balance, Kac's reciprocal formula, and positive recurrence TFAE -/

section CountableBalance

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- **Singleton cycle balance equation.** On a countable space with measurable singletons, if `x`
is recurrent then `∑' y : S, κ.cycleOccupation x {y} * κ y {z} = κ.cycleOccupation x {z}` for
every `z : S`. -/
theorem IsRecurrent.tsum_cycleOccupation_singleton_mul_eq {κ : Kernel S S} [IsMarkovKernel κ]
    {x : S} (hx : κ.IsRecurrent x) (z : S) :
    ∑' y : S, κ.cycleOccupation x {y} * κ y {z} = κ.cycleOccupation x {z} :=
  invariant_iff_singleton.mp hx.invariant_cycleOccupation z

end CountableBalance

section KacIrreducible

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Kac's return-time formula.** For every `κ`-invariant probability measure `π` of an
irreducible Markov chain and every state `x : S`, `κ.meanReturnTime x = (π {x})⁻¹`. -/
theorem Invariant.meanReturnTime_eq_inv_apply_singleton {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (x : S) : κ.meanReturnTime x = (π {x})⁻¹ := by
  rw [hπ.apply_singleton_eq_inv_meanReturnTime x, inv_inv]

/-- **Four-way characterization of positive recurrence on irreducible Markov chains.** Equivalence
between: (1) existence of an invariant probability measure, (2) existence of a nonzero finite
invariant measure, (3) existence of a positive recurrent state, and (4) positive recurrence of all
states together with a unique invariant probability measure `π {y} = (κ.meanReturnTime y)⁻¹`. -/
theorem tfae_isPositiveRecurrent_of_isIrreducible (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    [ ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π,
      ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ κ.Invariant μ,
      ∃ x : S, κ.IsPositiveRecurrent x,
      (∀ x : S, κ.IsPositiveRecurrent x) ∧
        (∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π) ∧
        ∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π →
          ∀ y : S, π {y} = (κ.meanReturnTime y)⁻¹ ].TFAE := by
  tfae_have 1 → 2 := fun ⟨π, hprob, hinv⟩ ↦ by
    have := hprob; exact ⟨π, inferInstance, IsProbabilityMeasure.ne_zero π, hinv⟩
  tfae_have 2 → 1 := fun ⟨μ, hfin, hne, hinv⟩ ↦ by
    have := hfin
    refine ⟨(μ Set.univ)⁻¹ • μ, ⟨?_⟩, by rw [Invariant, Measure.comp_smul, hinv]⟩
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (by simp [hne]) (measure_ne_top μ Set.univ)]
  tfae_have 1 → 4 := fun ⟨π, hprob, hinv⟩ ↦ by
    have := hprob
    exact ⟨fun x ↦ hinv.isPositiveRecurrent x,
      ⟨π, ⟨hprob, hinv⟩, fun π' ⟨hprob', hinv'⟩ ↦ by
        have := hprob'; exact invariant_eq_of_isProbabilityMeasure hinv' hinv⟩,
      fun π' hprob' hinv' y ↦ by
        have := hprob'; exact hinv'.apply_singleton_eq_inv_meanReturnTime y⟩
  tfae_have 4 → 3 := fun ⟨hall, ⟨π, ⟨hprob, _⟩, _⟩, _⟩ ↦ by
    have := hprob
    rcases isEmpty_or_nonempty S with hE | ⟨⟨x⟩⟩
    · have hone : π Set.univ = 1 := measure_univ
      simp [Measure.eq_zero_of_isEmpty π] at hone
    · exact ⟨x, hall x⟩
  tfae_have 3 → 1 := fun ⟨x, hx⟩ ↦
    ⟨(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x,
      hx.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation,
      hx.invariant_inv_meanReturnTime_smul_cycleOccupation⟩
  tfae_finish

end KacIrreducible

end ProbabilityTheory.Kernel

/-! ### Non-vacuity and separation witnesses on nontrivial state spaces -/

namespace TauCeti.Probability

/-- Positive witness for `IsPositiveRecurrent` on `Fin 2`: `cycleKernel 2` at `0 : Fin 2`. -/
theorem cycleKernel_two_isPositiveRecurrent_zero :
    Nontrivial (Fin 2) ∧ (cycleKernel 2).IsPositiveRecurrent 0 ∧
      ¬ (cycleKernel 2).IsNullRecurrent 0 ∧ ¬ (cycleKernel 2).IsTransient 0 := by
  have h := cycleKernel_isPositiveRecurrent 2 0
  exact ⟨inferInstance, h, h.not_isNullRecurrent, h.not_isTransient⟩

/-- Positive witness for `IsNullRecurrent` on `ℤ`: `integerWalk ⟨1 / 2, _⟩` at `0 : ℤ`. -/
theorem integerWalk_half_isNullRecurrent_zero : Nontrivial ℤ ∧
    (integerWalk ⟨1 / 2, by norm_num⟩).IsNullRecurrent 0 ∧
    ¬ (integerWalk ⟨1 / 2, by norm_num⟩).IsPositiveRecurrent 0 ∧
    ¬ (integerWalk ⟨1 / 2, by norm_num⟩).IsTransient 0 := by
  have h := (integerWalk_isNullRecurrent_iff ⟨1 / 2, by norm_num⟩ 0).mpr rfl
  exact ⟨inferInstance, h, h.not_isPositiveRecurrent, h.not_isTransient⟩

/-- Positive witness for `IsTransient` on `ℤ`: `integerWalk 1` at `0 : ℤ`. -/
theorem integerWalk_one_isTransient_zero : Nontrivial ℤ ∧ (integerWalk 1).IsTransient 0 ∧
    ¬ (integerWalk 1).IsPositiveRecurrent 0 ∧ ¬ (integerWalk 1).IsNullRecurrent 0 := by
  have htr : (integerWalk 1).IsTransient 0 := (integerWalk_isTransient_iff 1 0).mpr (by norm_num)
  exact ⟨inferInstance, htr, htr.not_isPositiveRecurrent, htr.not_isNullRecurrent⟩

end TauCeti.Probability

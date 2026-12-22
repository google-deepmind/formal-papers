module

public import PaperLib.Probability.MarkovProcess.CountableJumpMarkov
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Visits
import TauCeti.Probability.Kernel.Invariance

/-!
# Discrete Doeblin Recurrence, Markov Semigroup, and Rate-Rescaled Measures

This module establishes discrete-time Doeblin positive recurrence and Kac return-time inequalities,
embedded skeleton hitting-time identities, the continuous-time transition Markov semigroup and
right-continuity, and the rate-weighted and rate-rescaled stationary candidate measures for
`ProbabilityTheory.MarkJumpProcess`, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.Kernel.isDoeblinMinorized_of_singleton_ge`,
  `ProbabilityTheory.Kernel.isPositiveRecurrent_of_pow_singleton_ge`,
  `ProbabilityTheory.Kernel.existsUnique_invariant_of_pow_singleton_ge`,
  `ProbabilityTheory.Kernel.Invariant.apply_singleton_le_inv_meanReturnTime`: discrete-time
  Doeblin positive recurrence, invariant uniqueness, and Kac singleton inequalities.
* `ProbabilityTheory.MarkJumpProcess.embeddedKernel_pow_apply`,
  `ProbabilityTheory.MarkJumpProcess.markovChainLaw_hittingAfter_singleton_eq`,
  `ProbabilityTheory.MarkJumpProcess.meanReturnTime_embeddedKernel_eq_tsum`: embedded skeleton
  law and return-time representations.
* `ProbabilityTheory.MarkJumpProcess.transitionKernel`,
  `ProbabilityTheory.MarkJumpProcess.transitionKernel_add`,
  `ProbabilityTheory.MarkJumpProcess.isMarkovSemigroup_transitionKernel`,
  `ProbabilityTheory.MarkJumpProcess.exists_jumpTime_lt_gt`,
  `ProbabilityTheory.MarkJumpProcess.continuousWithinAt_transitionKernel_singleton`,
  `ProbabilityTheory.MarkJumpProcess.continuousWithinAt_comp_transitionKernel_singleton`:
  continuous-time transition Markov semigroup and right-continuity on `[0, ∞)`.
* `ProbabilityTheory.MarkJumpProcess.rateWeightedMeasure`,
  `ProbabilityTheory.MarkJumpProcess.stationaryMeasureOfEmbedded`,
  `ProbabilityTheory.MarkJumpProcess.isProbabilityMeasure_stationaryMeasureOfEmbedded`:
  rate-weighted and normalized rate-rescaled stationary candidate measures.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

section DiscreteDoeblinAndKac

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSingletonClass S] in
/-- A Markov or sub-Markov kernel charging a singleton `{l₀}` uniformly by at least
`ENNReal.ofReal ε` satisfies global Doeblin minorization `(ε, Measure.dirac l₀)`. -/
theorem isDoeblinMinorized_of_singleton_ge (κ : Kernel S S) (l₀ : S) {ε : ℝ} (hε : 0 ≤ ε)
    (hmin : ∀ x : S, ENNReal.ofReal ε ≤ κ x {l₀}) :
    IsDoeblinMinorized κ ε (Measure.dirac l₀) := by
  refine isDoeblinMinorized_iff.mpr ⟨hε, inferInstance, fun x B hB ↦ ?_⟩
  rw [Measure.dirac_apply' _ hB]
  by_cases hl : l₀ ∈ B
  · rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
    exact (hmin x).trans (measure_mono (Set.singleton_subset_iff.mpr hl))
  · simp [hl]

private lemma block_tail_le_pow {κ : Kernel S S} [IsMarkovKernel κ] {K : ℕ} (hK : 1 ≤ K)
    {l₀ : S} {ε : ℝ} (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (κ ^ K) x {l₀}) (m : ℕ) :
    markovChainLaw (Measure.dirac l₀) κ
        {ω | ((m * K : ℕ) : WithTop ℕ) < Function.hittingAfter ω {l₀} 1} ≤
      (1 - ENNReal.ofReal ε) ^ m := by
  classical
  set P := markovChainLaw (Measure.dirac l₀) κ
  set T : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {l₀} 1
  let A : ℕ → Set (ℕ → S) := fun n ↦ {ω | (n : WithTop ℕ) < T ω}
  induction m with
  | zero => exact prob_le_one
  | succ m ih =>
    set n := m * K
    have hnK : (m + 1) * K = n + K := by dsimp [n]; ring
    have hAn_iff : ∀ ω : ℕ → S, ω ∈ A n ↔ ∀ j ∈ Finset.Icc 1 n, ω j ≠ l₀ := fun ω ↦ by
      have hcast : (n : WithTop ℕ) = WithTop.some n := by
        induction n with
        | zero => rfl
        | succ k ihk => rw [Nat.cast_succ, ihk]; rfl
      simp only [A, Set.mem_ofPred_eq, ← not_le, T, hcast, Function.hittingAfter_le_iff,
        Set.mem_Icc, Set.mem_singleton_iff, Finset.mem_Icc, not_exists, not_and]
    let H : Set (Fin (n + 1) → S) := {w | ∀ j : Fin (n + 1), 1 ≤ j.val → w j ≠ l₀}
    have hH_meas : MeasurableSet H := by
      have hH_eq : H = ⋂ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 1 ≤ j.val),
          (fun w : Fin (n + 1) → S ↦ w j) ⁻¹' ({l₀}ᶜ) := by
        ext w; simp [H]
      rw [hH_eq]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        (measurableSet_singleton l₀).compl.preimage (measurable_pi_apply j)
    have hAn_pre : A n = (fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ ω i.val) ⁻¹' H := by
      ext ω
      rw [hAn_iff, Set.mem_preimage]
      refine ⟨fun h j hj ↦ h j.val
          (Finset.mem_Icc.mpr ⟨hj, Nat.le_of_lt_succ j.isLt⟩), fun h j hj ↦ ?_⟩
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      exact h ⟨j, Nat.lt_succ_of_le hjn⟩ hj1
    have hsub : A ((m + 1) * K) ⊆ A n ∩ (shift S)^[n] ⁻¹' {z : ℕ → S | z K ≠ l₀} := by
      intro ω hω
      rw [hnK] at hω
      refine ⟨show ω ∈ A n from
        lt_of_le_of_lt ((Nat.cast_le (α := WithTop ℕ)).mpr (Nat.le_add_right n K)) hω, ?_⟩
      rw [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, Nat.add_comm K n]
      intro hmem
      have hcast : ((n + K : ℕ) : WithTop ℕ) = WithTop.some (n + K) := by
        induction n + K with
        | zero => rfl
        | succ k ihk => rw [Nat.cast_succ, ihk]; rfl
      change ((n + K : ℕ) : WithTop ℕ) < T ω at hω
      rw [hcast] at hω
      exact not_lt_of_ge (Function.hittingAfter_le_of_mem (hK.trans (Nat.le_add_left K n)) hmem) hω
    let μ₀ : Measure S := (P.restrict (A n)).map fun ω ↦ ω n
    have hfin_res : IsFiniteMeasure (P.restrict (A n)) := inferInstance
    have hfin_μ₀ : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map _ _
    have hE_meas : MeasurableSet {z : ℕ → S | z K ≠ l₀} :=
      (measurableSet_singleton l₀).compl.preimage (measurable_pi_apply K)
    have hE_comp : {z : ℕ → S | z K ≠ l₀}ᶜ = {z : ℕ → S | z K = l₀} := by ext z; simp
    have hEc_meas : MeasurableSet {z : ℕ → S | z K = l₀} := by
      rw [← hE_comp]; exact hE_meas.compl
    have hmap := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac l₀) κ n hH_meas
    rw [← hAn_pre] at hmap
    change (P.restrict (A n)).map (shift S)^[n] = markovChainLaw μ₀ κ at hmap
    have hμ₀_univ : μ₀ Set.univ = P (A n) := by
      rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ]
    have hchain_univ : markovChainLaw μ₀ κ Set.univ = P (A n) := by
      rw [← hmap, Measure.map_apply (measurable_shift_iterate n) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ]
    have hhit_K : markovChainLaw μ₀ κ {z : ℕ → S | z K = l₀} = ((κ ^ K) ∘ₘ μ₀) {l₀} := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp]
    have hge_K : ENNReal.ofReal ε * P (A n) ≤ ((κ ^ K) ∘ₘ μ₀) {l₀} := by
      rw [Measure.bind_apply (measurableSet_singleton l₀) (κ ^ K).aemeasurable, ← hμ₀_univ,
        ← MeasureTheory.lintegral_const (ENNReal.ofReal ε)]
      exact lintegral_mono fun x ↦ hmin x
    calc
      P (A ((m + 1) * K)) ≤ P (A n ∩ (shift S)^[n] ⁻¹' {z : ℕ → S | z K ≠ l₀}) :=
        measure_mono hsub
      _ = (P.restrict (A n)) ((shift S)^[n] ⁻¹' {z : ℕ → S | z K ≠ l₀}) := by
        rw [Measure.restrict_apply (hE_meas.preimage (measurable_shift_iterate n)), Set.inter_comm]
      _ = ((P.restrict (A n)).map (shift S)^[n]) {z : ℕ → S | z K ≠ l₀} :=
        (Measure.map_apply (measurable_shift_iterate n) hE_meas).symm
      _ = markovChainLaw μ₀ κ {z : ℕ → S | z K ≠ l₀} := by rw [hmap]
      _ = markovChainLaw μ₀ κ Set.univ - markovChainLaw μ₀ κ {z : ℕ → S | z K = l₀} := by
        rw [show ({z : ℕ → S | z K ≠ l₀}) = ({z : ℕ → S | z K = l₀}ᶜ) by ext z; simp,
          measure_compl hEc_meas (measure_ne_top _ _)]
      _ ≤ P (A n) - ENNReal.ofReal ε * P (A n) := by
        rw [hchain_univ, hhit_K]; exact tsub_le_tsub_left hge_K _
      _ = (1 - ENNReal.ofReal ε) * P (A n) := by
        rw [ENNReal.sub_mul (fun _ _ ↦ measure_ne_top P (A n)), one_mul]
      _ ≤ (1 - ENNReal.ofReal ε) * (1 - ENNReal.ofReal ε) ^ m := by gcongr
      _ = (1 - ENNReal.ofReal ε) ^ (m + 1) := (pow_succ' _ _).symm

/-- **Doeblin positive recurrence under `K`-step singleton minorization.** If `1 ≤ K` and
`ENNReal.ofReal ε ≤ (κ ^ K) x {l₀}` for all `x` with `0 < ε`, then `l₀` is positive recurrent
for `κ`. -/
theorem isPositiveRecurrent_of_pow_singleton_ge {κ : Kernel S S} [IsMarkovKernel κ] {K : ℕ}
    (hK : 1 ≤ K) {l₀ : S} {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (κ ^ K) x {l₀}) :
    κ.IsPositiveRecurrent l₀ := by
  rw [isPositiveRecurrent_iff, meanReturnTime_eq_tsum]
  set P := markovChainLaw (Measure.dirac l₀) κ
  set T : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {l₀} 1
  let e : ℕ × Fin K ≃ ℕ :=
    { toFun := fun p ↦ p.1 * K + p.2.val
      invFun := fun n ↦ (n / K, ⟨n % K, Nat.mod_lt n hK⟩)
      left_inv := fun ⟨m, r⟩ ↦ by
        ext
        · dsimp only; rw [mul_comm m K, Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, add_zero]
        · dsimp only; rw [mul_comm m K, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun n ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
  have hblock : ∀ m (r : Fin K),
      P {ω | ((m * K + r.val : ℕ) : WithTop ℕ) < T ω} ≤ (1 - ENNReal.ofReal ε) ^ m := fun m r ↦
    le_trans (measure_mono (fun (ω : ℕ → S) (hω : ((m * K + r.val : ℕ) : WithTop ℕ) < T ω) ↦
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right (m * K) r.val)) hω))
      (block_tail_le_pow hK hmin m)
  have hlt1 : 1 - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
  have hne0 : 1 - (1 - ENNReal.ofReal ε) ≠ 0 := (tsub_pos_of_lt hlt1).ne'
  calc
    ∑' n : ℕ, P {ω | (n : WithTop ℕ) < T ω}
        = ∑' p : ℕ × Fin K, P {ω | ((p.1 * K + p.2.val : ℕ) : WithTop ℕ) < T ω} :=
      (Equiv.tsum_eq e _).symm
    _ = ∑' m : ℕ, ∑ r : Fin K, P {ω | ((m * K + r.val : ℕ) : WithTop ℕ) < T ω} := by
      rw [tsum_prod']; simp_rw [tsum_fintype]
    _ ≤ ∑' m : ℕ, ∑ _ : Fin K, (1 - ENNReal.ofReal ε) ^ m :=
      tsum_le_tsum fun m ↦ Finset.sum_le_sum fun r _ ↦ hblock m r
    _ = (K : ℝ≥0∞) * ∑' m : ℕ, (1 - ENNReal.ofReal ε) ^ m := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.tsum_mul_left]
    _ = (K : ℝ≥0∞) * (1 - (1 - ENNReal.ofReal ε))⁻¹ := by rw [ENNReal.tsum_geometric]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) (ENNReal.inv_lt_top.mpr hne0.bot_lt)

/-- **Existence and uniqueness of the invariant probability measure under `K`-step singleton
minorization.** The normalized cycle occupation measure
`(κ.meanReturnTime l₀)⁻¹ • κ.cycleOccupation l₀` is the unique `κ`-invariant probability
measure. -/
theorem existsUnique_invariant_of_pow_singleton_ge {κ : Kernel S S} [IsMarkovKernel κ] {K : ℕ}
    (hK : 1 ≤ K) {l₀ : S} {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (κ ^ K) x {l₀}) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have hl₀ : κ.IsPositiveRecurrent l₀ := isPositiveRecurrent_of_pow_singleton_ge hK hε hmin
  refine ⟨(κ.meanReturnTime l₀)⁻¹ • κ.cycleOccupation l₀,
    ⟨hl₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation,
      hl₀.invariant_inv_meanReturnTime_smul_cycleOccupation⟩,
    fun π ⟨hprob, hinv⟩ ↦ ?_⟩
  have hdoeb : IsDoeblinMinorized (κ ^ K) ε (Measure.dirac l₀) :=
    isDoeblinMinorized_of_singleton_ge (κ ^ K) l₀ hε.le hmin
  have hprob0 := hl₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  exact hdoeb.eq_of_invariant hε (hinv.pow K)
    (hl₀.invariant_inv_meanReturnTime_smul_cycleOccupation.pow K)

/-- Dual form of the Kac inequality without irreducibility: `π {u} ≤ (κ.meanReturnTime u)⁻¹`. -/
theorem Invariant.apply_singleton_le_inv_meanReturnTime {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (u : S) :
    π {u} ≤ (κ.meanReturnTime u)⁻¹ := by
  have hle : π {u} * κ.meanReturnTime u ≤ 1 := by
    simpa only [measure_univ] using hπ.apply_singleton_mul_meanReturnTime_le u
  rcases eq_or_ne (κ.meanReturnTime u) ∞ with htop | hnetop
  · rw [htop, ENNReal.inv_top, nonpos_iff_eq_zero]
    by_contra hne
    rw [htop, ENNReal.mul_top hne] at hle
    exact ENNReal.one_ne_top (top_unique hle)
  · have hne0 : κ.meanReturnTime u ≠ 0 := (zero_lt_one.trans_le one_le_meanReturnTime).ne'
    rw [inv_eq_one_div]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr hle

end DiscreteDoeblinAndKac

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.MarkJumpProcess

universe u v

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

section EmbeddedSkeleton

/-- The `n`-step power of `M.embeddedKernel` evaluates `u` on `B` as the probability under
`markJumpClockMeasure ι` that `M.stateAtStep u ω n ∈ B`. -/
theorem embeddedKernel_pow_apply [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    (u : S) (n : ℕ) (B : Set S) :
    (M.embeddedKernel ^ n) u B = markJumpClockMeasure ι {ω | M.stateAtStep u ω n ∈ B} := by
  have hlaw := (M.hasLaw_stateAtStep u).eval_markovChainLaw _ _ n
  rw [Measure.dirac_bind (M.embeddedKernel ^ n).measurable] at hlaw
  rw [← hlaw.map_eq, Measure.map_apply (M.measurable_stateAtStep u n)
    (DiscreteMeasurableSpace.forall_measurableSet B)]
  rfl

/-- Law equivalence between avoiding `{u}` on steps `1..n` in `markovChainLaw` and on
`JumpClockSpace ι`. -/
theorem markovChainLaw_hittingAfter_singleton_eq [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] (u : S) (n : ℕ) :
    markovChainLaw (Measure.dirac u) M.embeddedKernel
        {w | (n : WithTop ℕ) < Function.hittingAfter w {u} 1} =
      markJumpClockMeasure ι {ω | ∀ j ∈ Finset.Icc 1 n, M.stateAtStep u ω j ≠ u} := by
  have hlaw := M.hasLaw_stateAtStep u
  have hm : Measurable fun (ω : JumpClockSpace ι) (k : ℕ) ↦ M.stateAtStep u ω k :=
    Measurable.of_eval fun k ↦ M.measurable_stateAtStep u k
  have hset_eq : {w : ℕ → S | (n : WithTop ℕ) < Function.hittingAfter w {u} 1} =
      {w : ℕ → S | ∀ j ∈ Finset.Icc 1 n, w j ≠ u} := by
    ext w
    simp only [Set.mem_ofPred_eq, ← not_le]
    have hcast : (n : WithTop ℕ) = WithTop.some n := by
      induction n with
      | zero => rfl
      | succ k ih => rw [Nat.cast_succ, ih]; rfl
    rw [hcast, Function.hittingAfter_le_iff]
    simp only [Set.mem_Icc, Set.mem_singleton_iff, Finset.mem_Icc, not_exists, not_and]
  have hE : MeasurableSet {w : ℕ → S | ∀ j ∈ Finset.Icc 1 n, w j ≠ u} := by
    rw [show {w : ℕ → S | ∀ j ∈ Finset.Icc 1 n, w j ≠ u} =
        ⋂ j ∈ Finset.Icc 1 n, (fun w : ℕ → S ↦ w j) ⁻¹' ({u}ᶜ) by ext w; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurableSet_singleton u).compl.preimage (measurable_pi_apply j)
  rw [hset_eq, ← hlaw.map_eq, Measure.map_apply hm hE]
  rfl

/-- Mean return time of the embedded Markov chain expressed as a sum of return-avoidance
probabilities under `markJumpClockMeasure ι`. -/
theorem meanReturnTime_embeddedKernel_eq_tsum [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] (u : S) :
    M.embeddedKernel.meanReturnTime u =
      ∑' n : ℕ, markJumpClockMeasure ι {ω | ∀ j ∈ Finset.Icc 1 n, M.stateAtStep u ω j ≠ u} := by
  rw [Kernel.meanReturnTime_eq_tsum]
  exact tsum_congr fun n ↦ M.markovChainLaw_hittingAfter_singleton_eq u n

end EmbeddedSkeleton

section ContinuousSemigroup

/-- Continuous-time transition kernel at time `t : ℝ`, pushing forward `markJumpClockMeasure ι`
along `M.processAt u t`. -/
noncomputable def transitionKernel [MeasurableSpace S] [DiscreteMeasurableSpace S] (t : ℝ) :
    Kernel S S where
  toFun u := (markJumpClockMeasure ι).map (M.processAt u t)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `ProbabilityTheory.MarkJumpProcess.transitionKernel`. -/
theorem transitionKernel_def [MeasurableSpace S] [DiscreteMeasurableSpace S] (t : ℝ) :
    (M.transitionKernel t : S → Measure S) =
      fun u ↦ (markJumpClockMeasure ι).map (M.processAt u t) := by rfl

/-- Pointwise evaluation of `M.transitionKernel t u` as a pushforward measure. -/
@[simp, grind =] theorem transitionKernel_apply [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (t : ℝ) (u : S) :
    M.transitionKernel t u = (markJumpClockMeasure ι).map (M.processAt u t) := by rfl

/-- Eventwise evaluation of `M.transitionKernel t u`. -/
theorem transitionKernel_apply' [MeasurableSpace S] [DiscreteMeasurableSpace S] (t : ℝ) (u : S)
    (B : Set S) :
    M.transitionKernel t u B = markJumpClockMeasure ι {ω | M.processAt u t ω ∈ B} := by
  rw [transitionKernel_apply,
    Measure.map_apply (M.measurable_processAt u t) (DiscreteMeasurableSpace.forall_measurableSet B)]
  rfl

/-- Singleton probability evaluation of `M.transitionKernel t u`. -/
theorem transitionKernel_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S] (t : ℝ)
    (u v : S) :
    M.transitionKernel t u {v} = markJumpClockMeasure ι {ω | M.processAt u t ω = v} :=
  M.transitionKernel_apply' t u {v}

/-- `M.transitionKernel t` is a Markov kernel for every `t : ℝ`. -/
instance isMarkovKernel_transitionKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (t : ℝ) : IsMarkovKernel (M.transitionKernel t) :=
  ⟨fun u ↦ by
    rw [transitionKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (M.measurable_processAt u t).aemeasurable).mpr
      inferInstance⟩

/-- At `t = 0`, `M.transitionKernel 0` equals the identity kernel `Kernel.id`. -/
theorem transitionKernel_zero [MeasurableSpace S] [DiscreteMeasurableSpace S] :
    M.transitionKernel 0 = Kernel.id := by
  ext u B hB
  rw [transitionKernel_apply, Kernel.id_apply,
    Measure.map_congr (M.ae_processAt_zero u), Measure.map_const, measure_univ, one_smul]

/-- **Chapman–Kolmogorov equation** for `M.transitionKernel` on non-explosive processes. -/
theorem transitionKernel_add [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    M.transitionKernel (s + t) = M.transitionKernel t ∘ₖ M.transitionKernel s := by
  ext u B hB
  rw [M.transitionKernel_apply' (s + t) u B, Kernel.comp_apply,
    Measure.bind_apply hB (M.transitionKernel t).aemeasurable, lintegral_countable']
  have hae : ({ω : JumpClockSpace ι | M.processAt u (s + t) ω ∈ B} : Set (JumpClockSpace ι))
      =ᵐ[markJumpClockMeasure ι]
      {ω | ENNReal.ofReal s < M.hittingTime u ∅ ω ∧
        M.postTimeClock u s ω ∈ {ω' | M.processAt (M.processAt u s ω) t ω' ∈ B}} := by
    filter_upwards [M.ae_processAt_postTimeClock u hs ht (hexp u)] with ω hpost
    have hhit : M.hittingTime u ∅ ω = ⊤ := by simp
    simp only [hhit, ENNReal.ofReal_lt_top, true_and, hpost]
  have hE_meas : ∀ v : S, MeasurableSet {ω' : JumpClockSpace ι | M.processAt v t ω' ∈ B} :=
    fun v ↦ hB.preimage (M.measurable_processAt v t)
  rw [measure_congr hae, M.markJumpClockMeasure_postTime_eval_eq u ∅ hs (hexp u) _ hE_meas]
  refine tsum_congr fun v ↦ ?_
  have hhit_all : ∀ ω : JumpClockSpace ι, ENNReal.ofReal s < M.hittingTime u ∅ ω := fun ω ↦ by simp
  rw [show ({v : S | v ∉ (∅ : Set S)}) = Set.univ from by ext; simp]
  simp only [Set.indicator_univ, hhit_all, true_and]
  rw [mul_comm, M.transitionKernel_singleton s u v, M.transitionKernel_apply' t v B]

/-- Under almost-sure non-explosivity from every starting state, `M.transitionKernel` forms a
continuous-time Markov semigroup. -/
theorem isMarkovSemigroup_transitionKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    IsMarkovSemigroup M.transitionKernel :=
  ⟨fun _ _ ↦ inferInstance, M.transitionKernel_zero,
    fun _ hs _ ht ↦ M.transitionKernel_add hexp hs ht⟩

/-- For a non-explosive `MarkJumpProcess` starting at `u` and any `t₀ ≥ 0`, there is a step index
`m` whose holding interval `[jumpTime m, jumpTime (m + 1))` contains `t₀`. -/
theorem exists_jumpTime_lt_gt {u : S} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ω : JumpClockSpace ι}
    (hexp : M.explosionTime u ω = ⊤) :
    ∃ m : ℕ, M.jumpTime u ω m ≤ t₀ ∧ t₀ < M.jumpTime u ω (m + 1) := by
  have hex : ∃ m : ℕ, t₀ < M.jumpTime u ω (m + 1) := by
    by_contra hnot; push Not at hnot
    have hle : M.explosionTime u ω ≤ ENNReal.ofReal t₀ := by
      rw [M.explosionTime_apply]
      exact iSup_le fun m ↦ ENNReal.ofReal_le_ofReal
        ((M.jumpTime_mono u ω (Nat.le_succ m)).trans (hnot m))
    exact not_lt_of_ge (hexp ▸ hle) ENNReal.ofReal_lt_top
  classical
  let m₀ := @Nat.find _ (Classical.decPred _) hex
  refine ⟨m₀, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
  · simpa [hm0] using ht₀
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [hk]
    exact not_lt.mp (Nat.find_min hex (by omega))

/-- Right-continuity of transition probabilities `t ↦ (M.transitionKernel t u).real {v}` on
`Set.Ici t₀` (`0 ≤ t₀`) for non-explosive processes. -/
theorem continuousWithinAt_transitionKernel_singleton [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (u v : S)
    (hexp : ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (fun t ↦ (M.transitionKernel t u).real {v}) (Set.Ici t₀) t₀ := by
  classical
  let F : ℝ → JumpClockSpace ι → ℝ := fun t ω ↦ if M.processAt u t ω = v then 1 else 0
  have hreal_eq : ∀ t : ℝ, (M.transitionKernel t u).real {v} = ∫ ω, F t ω ∂markJumpClockMeasure ι :=
    fun t ↦ by
      rw [Measure.real, M.transitionKernel_singleton]
      change (markJumpClockMeasure ι).real (M.processAt u t ⁻¹' {v}) = _
      rw [← integral_indicator_one
        ((measurableSet_singleton v).preimage (M.measurable_processAt u t))]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [F, Set.indicator]
  simp_rw [hreal_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ ?_)
    (integrable_const (1 : ℝ)) ?_
  · exact (Measurable.ite ((measurableSet_singleton v).preimage (M.measurable_processAt u t))
      measurable_const measurable_const).aestronglyMeasurable
  · dsimp only [F]; split_ifs <;> norm_num
  · filter_upwards [hexp] with ω htop
    obtain ⟨m, hm_le, hm_lt⟩ := M.exists_jumpTime_lt_gt ht₀ htop
    have hev : ∀ᶠ t in 𝓝[Set.Ici t₀] t₀, F t ω = F t₀ ω := by
      have hmem : Set.Ico t₀ (M.jumpTime u ω (m + 1)) ∈ 𝓝[Set.Ici t₀] t₀ := by
        rw [← Set.Ici_inter_Iio]
        exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hm_lt))
      filter_upwards [hmem] with t ⟨ht_ge, ht_lt⟩
      have hpt : M.processAt u t ω = M.stateAtStep u ω m :=
        M.processAt_eq_of_jumpTime_le_lt u ω (hm_le.trans ht_ge) ht_lt
      have hpt0 : M.processAt u t₀ ω = M.stateAtStep u ω m :=
        M.processAt_eq_of_jumpTime_le_lt u ω hm_le hm_lt
      dsimp only [F]; rw [hpt, hpt0]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Right-continuity of pushforward transition probabilities
`t ↦ ((M.transitionKernel t) ∘ₘ π).real {v}` on `Set.Ici t₀` (`0 ≤ t₀`) for any finite measure `π`
on `S`. -/
theorem continuousWithinAt_comp_transitionKernel_singleton [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (π : Measure S) [IsFiniteMeasure π] (v : S)
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (fun t ↦ ((M.transitionKernel t) ∘ₘ π).real {v}) (Set.Ici t₀) t₀ := by
  have hint : ∀ t : ℝ, Integrable (fun u ↦ (M.transitionKernel t u).real {v}) π := fun t ↦
    (integrable_const (1 : ℝ)).mono' (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hcomp_eq : ∀ t : ℝ,
      ((M.transitionKernel t) ∘ₘ π).real {v} = ∫ u, (M.transitionKernel t u).real {v} ∂π :=
    fun t ↦ by
      rw [Measure.real, Measure.bind_apply (measurableSet_singleton v)
        (M.transitionKernel t).aemeasurable]
      have heq_ofReal : (fun u ↦ M.transitionKernel t u {v}) =
          fun u ↦ ENNReal.ofReal ((M.transitionKernel t u).real {v}) := by
        ext u; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [heq_ofReal, ← ofReal_integral_eq_lintegral_ofReal (hint t)
        (ae_of_all _ fun _ ↦ measureReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  simp_rw [hcomp_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ (hint t).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (integrable_const (1 : ℝ)) (ae_of_all _ fun u ↦
      M.continuousWithinAt_transitionKernel_singleton u v (hexp u) ht₀)

end ContinuousSemigroup

section RateRescaledAndUniqueness

/-- Rate-weighted measure `μ.withDensity (fun s ↦ ENNReal.ofReal (M.totalRate s)⁻¹)` assigning
weight proportional to the mean holding time at each state. -/
noncomputable def rateWeightedMeasure [MeasurableSpace S] (μ : Measure S) : Measure S :=
  μ.withDensity fun s ↦ ENNReal.ofReal (M.totalRate s)⁻¹

omit [Nonempty ι] in
/-- Definitional unfolding of `ProbabilityTheory.MarkJumpProcess.rateWeightedMeasure`. -/
theorem rateWeightedMeasure_def [MeasurableSpace S] (μ : Measure S) :
    M.rateWeightedMeasure μ = μ.withDensity fun s ↦ ENNReal.ofReal (M.totalRate s)⁻¹ := by rfl

omit [Nonempty ι] in
/-- Evaluation of `M.rateWeightedMeasure μ` on any set `A : Set S`. -/
theorem rateWeightedMeasure_apply [MeasurableSpace S] [DiscreteMeasurableSpace S] (μ : Measure S)
    (A : Set S) :
    M.rateWeightedMeasure μ A = ∫⁻ s in A, ENNReal.ofReal (M.totalRate s)⁻¹ ∂μ :=
  withDensity_apply _ (DiscreteMeasurableSpace.forall_measurableSet A)

omit [Nonempty ι] in
/-- Singleton mass under `M.rateWeightedMeasure μ`. -/
@[simp, grind =] theorem rateWeightedMeasure_singleton [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (μ : Measure S) (s : S) :
    M.rateWeightedMeasure μ {s} = ENNReal.ofReal (M.totalRate s)⁻¹ * μ {s} := by
  rw [rateWeightedMeasure_apply, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, mul_comm]

/-- Real singleton mass under `M.rateWeightedMeasure μ`. -/
theorem rateWeightedMeasure_real_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : Measure S) (s : S) :
    (M.rateWeightedMeasure μ).real {s} = (M.totalRate s)⁻¹ * μ.real {s} := by
  rw [Measure.real, rateWeightedMeasure_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (M.totalRate_pos s).le), Measure.real]

/-- Normalized continuous-time stationary measure candidate
`(M.rateWeightedMeasure μ Set.univ)⁻¹ • M.rateWeightedMeasure μ` induced by an embedded
invariant measure `μ`. -/
noncomputable def stationaryMeasureOfEmbedded [MeasurableSpace S] (μ : Measure S) : Measure S :=
  (M.rateWeightedMeasure μ Set.univ)⁻¹ • M.rateWeightedMeasure μ

omit [Nonempty ι] in
/-- Definitional unfolding of `ProbabilityTheory.MarkJumpProcess.stationaryMeasureOfEmbedded`. -/
theorem stationaryMeasureOfEmbedded_def [MeasurableSpace S] (μ : Measure S) :
    M.stationaryMeasureOfEmbedded μ =
      (M.rateWeightedMeasure μ Set.univ)⁻¹ • M.rateWeightedMeasure μ := by rfl

omit [Nonempty ι] in
/-- Evaluation of `M.stationaryMeasureOfEmbedded μ` on any set `A : Set S`. -/
@[simp, grind =] theorem stationaryMeasureOfEmbedded_apply [MeasurableSpace S] (μ : Measure S)
    (A : Set S) :
    M.stationaryMeasureOfEmbedded μ A =
      (M.rateWeightedMeasure μ Set.univ)⁻¹ * M.rateWeightedMeasure μ A := by
  rw [stationaryMeasureOfEmbedded_def, smul_apply, smul_eq_mul]

omit [Nonempty ι] in
/-- Singleton mass under `M.stationaryMeasureOfEmbedded μ`. -/
theorem stationaryMeasureOfEmbedded_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : Measure S) (s : S) :
    M.stationaryMeasureOfEmbedded μ {s} =
      (M.rateWeightedMeasure μ Set.univ)⁻¹ * (ENNReal.ofReal (M.totalRate s)⁻¹ * μ {s}) := by
  rw [stationaryMeasureOfEmbedded_apply, rateWeightedMeasure_singleton]

/-- Real singleton mass under `M.stationaryMeasureOfEmbedded μ`. -/
theorem stationaryMeasureOfEmbedded_real_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : Measure S) (s : S) :
    (M.stationaryMeasureOfEmbedded μ).real {s} =
      (M.rateWeightedMeasure μ Set.univ).toReal⁻¹ * ((M.totalRate s)⁻¹ * μ.real {s}) := by
  rw [Measure.real, stationaryMeasureOfEmbedded_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (M.totalRate_pos s).le),
    Measure.real]

private lemma rateWeightedMeasure_univ_ne_zero [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] :
    M.rateWeightedMeasure μ Set.univ ≠ 0 := by
  intro h0
  rw [M.rateWeightedMeasure_apply, setLIntegral_univ,
    lintegral_eq_zero_iff (Measurable.of_discrete (α := S) (β := ℝ≥0∞))] at h0
  have hne : ∃ s : S, ENNReal.ofReal (M.totalRate s)⁻¹ = 0 := Filter.Eventually.exists h0
  rcases hne with ⟨s, hs⟩
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (M.totalRate_pos s))).ne' hs

omit [Nonempty ι] in
private lemma rateWeightedMeasure_univ_ne_top [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {Λ_min : ℝ} (hΛ : 0 < Λ_min)
    (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s) :
    M.rateWeightedMeasure μ Set.univ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Λ_min⁻¹)) ?_
  rw [M.rateWeightedMeasure_apply, setLIntegral_univ]
  calc
    ∫⁻ s, ENNReal.ofReal (M.totalRate s)⁻¹ ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal Λ_min⁻¹ ∂μ :=
      lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (inv_anti₀ hΛ (hrate_ge s))
    _ = ENNReal.ofReal Λ_min⁻¹ := by simp

/-- Whenever `μ` is a probability measure and `M.totalRate` is bounded below by `Λ_min > 0`,
`M.stationaryMeasureOfEmbedded μ` is a probability measure. -/
theorem isProbabilityMeasure_stationaryMeasureOfEmbedded [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {Λ_min : ℝ}
    (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s) :
    IsProbabilityMeasure (M.stationaryMeasureOfEmbedded μ) :=
  ⟨by
    rw [stationaryMeasureOfEmbedded_apply]
    exact ENNReal.inv_mul_cancel (M.rateWeightedMeasure_univ_ne_zero)
      (M.rateWeightedMeasure_univ_ne_top hΛ hrate_ge)⟩

end RateRescaledAndUniqueness

end ProbabilityTheory.MarkJumpProcess

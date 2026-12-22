module

public import PaperLib.Probability.RandomWalk.BarrierWalk.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Distributional and Renewal Identities for Random Walks with a Barrier

Distributional invariance, strong Markov factorizations, first-step renewal equations, undershoot
laws, and renewal-sum subadditivity for discrete-time random walks on `ℕ` with an upper barrier
`n : ℕ` driven by i.i.d. strictly positive integer steps (`1 ≤ ξ 0` a.s.). All results in this
module are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.ae_forall_one_le`, `ProbabilityTheory.ae_barrierJumpCount_le`,
  `ProbabilityTheory.ae_walkExceedTime_le`, `ProbabilityTheory.integrable_barrierJumpCount`,
  `ProbabilityTheory.integrable_walkExceedTime`: almost-sure bounds and `L¹` integrability.
* `ProbabilityTheory.hasLaw_barrierJumpCount_of_identDistrib`,
  `ProbabilityTheory.identDistrib_barrierJumpCount_shift`: coordinate-space law realization and
  shift invariance of `barrierJumpCount`.
* `ProbabilityTheory.measureReal_walkExceedTime_sub_one_and_undershoot_and_barrierJumpCount`:
  strong Markov joint-probability factorization at `walkExceedTime`.
* `ProbabilityTheory.measureReal_barrierJumpCount_eq_succ`,
  `ProbabilityTheory.measureReal_le_barrierJumpCount_eq_succ`,
  `ProbabilityTheory.integral_barrierJumpCount_eq`: first-accepted-jump renewal equations.
* `ProbabilityTheory.measureReal_walkUndershoot_eq`,
  `ProbabilityTheory.summable_renewalWeight_eval`, `ProbabilityTheory.renewalWeight_le_one`,
  `ProbabilityTheory.renewalWeight_zero_eq_one`,
  `ProbabilityTheory.integral_walkExceedTime_eq_renewalSum`,
  `ProbabilityTheory.hasLaw_shift_walkExceedTime`, `ProbabilityTheory.renewalSum_sub_le`:
  undershoot law, renewal weights, expected exceedance time, and subadditivity of `renewalSum`.
* `ProbabilityTheory.exists_iid_barrierWalk_const_two_witness`,
  `ProbabilityTheory.not_summable_renewalWeight_const_zero_witness`,
  `ProbabilityTheory.not_integral_barrierJumpCount_eq_without_indep_witness`: joint inhabitation
  and sharpness witnesses for positivity and independence.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, Wiley, 1971.
* A. Iksanov and M. Möhle, *Advances in Applied Probability* **40** (2008), 206–228.
* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Block-Sigma Measurability Helpers -/

section BlockSigmaHelpers

variable {Ω : Type*}

private lemma measurable_stepPartialSum_blockSigma_Iio (ξ : ℕ → Ω → ℕ) {N i : ℕ} (hi : i ≤ N) :
    Measurable[TauCeti.Probability.blockSigma ξ (Set.Iio N)] (stepPartialSum ξ i) :=
  @measurable_stepPartialSum_of_lt Ω (TauCeti.Probability.blockSigma ξ (Set.Iio N)) ξ i
    fun _ ht ↦ TauCeti.Probability.measurable_blockSigma_of_mem (ht.trans_le hi)

private lemma measurable_barrierJumpCount_blockSigma_Ici (ξ : ℕ → Ω → ℕ) (k n : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ (Set.Ici k)]
      (barrierJumpCount (fun i ω ↦ ξ (k + i) ω) n) :=
  @measurable_barrierJumpCount Ω (TauCeti.Probability.blockSigma ξ (Set.Ici k))
    (fun i ω ↦ ξ (k + i) ω)
    (fun i ↦ @TauCeti.Probability.measurable_blockSigma_of_mem Ω ℕ (fun _ ↦ ℕ)
      (fun _ ↦ inferInstance) ξ (Set.Ici k) (k + i) (Set.mem_Ici.mpr (Nat.le_add_right k i)))
    n

private lemma measurableSet_walkExceedTime_eq_succ_blockSigma (ξ : ℕ → Ω → ℕ)
    {n j : ℕ} (hn : 1 ≤ n) :
    MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio (j + 1))]
      {ω | walkExceedTime ξ n ω = j + 1} := by
  have hset : {ω | walkExceedTime ξ n ω = j + 1} =
      (⋂ i ∈ Finset.Icc 1 j, {ω | stepPartialSum ξ i ω < n}) ∩
        {ω | n ≤ stepPartialSum ξ (j + 1) ω} := by ext ω; simp [walkExceedTime_eq_succ_iff hn]
  rw [hset]
  refine (MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 j)) fun i hi ↦ ?_).inter ?_
  · exact (measurable_stepPartialSum_blockSigma_Iio ξ
      ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ j)))
      (MeasurableSet.of_discrete (s := {s | s < n}))
  · exact (measurable_stepPartialSum_blockSigma_Iio ξ le_rfl)
      (MeasurableSet.of_discrete (s := {s | n ≤ s}))

end BlockSigmaHelpers

/-! ### 2. Law Invariance and Strong Markov Factorization -/

section LawAndFactorization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℕ}

/-- If `ξ i` are identically distributed with `1 ≤ ξ 0` almost everywhere, then
`∀ i, 1 ≤ ξ i ω` holds almost everywhere. -/
theorem ae_forall_one_le (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) : ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ ξ i ω :=
  ae_all_iff.mpr fun i ↦ (hid i).symm.ae_snd MeasurableSet.of_discrete hpos

private lemma measureReal_congr_on_pos (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {A B : Set Ω}
    (hAB : ∀ ω, (∀ i, 1 ≤ ξ i ω) → (ω ∈ A ↔ ω ∈ B)) : P.real A = P.real B := by
  refine measureReal_congr ?_
  filter_upwards [ae_forall_one_le hid hpos] with ω hω; exact hAB ω hω

/-- Almost everywhere `barrierJumpCount ξ n ω ≤ n` when `ξ i` share the law of `ξ 0 ≥ 1` a.e. -/
theorem ae_barrierJumpCount_le (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n : ℕ) : ∀ᵐ ω ∂P, barrierJumpCount ξ n ω ≤ n :=
  (ae_forall_one_le hid hpos).mono fun _ hω ↦ barrierJumpCount_le hω

/-- Almost everywhere `walkExceedTime ξ n ω ≤ n` when `ξ i` share the law of `ξ 0 ≥ 1` a.e. -/
theorem ae_walkExceedTime_le (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n : ℕ) : ∀ᵐ ω ∂P, walkExceedTime ξ n ω ≤ n :=
  (ae_forall_one_le hid hpos).mono fun _ hω ↦ walkExceedTime_le n hω

private lemma measure_inter_eq_mul_of_Iio_Ici (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (k : ℕ) {A B : Set Ω}
    (hA : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio k)] A)
    (hB : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Ici k)] B) :
    P (A ∩ B) = P A * P B :=
  (Indep_iff _ _ P).mp
    (TauCeti.Probability.indep_blockSigma_of_disjoint hindep hmeas (Set.Iio_disjoint_Ici le_rfl))
    A B hA hB

private lemma measurableSet_forall_lt_le (hmeas : ∀ i, Measurable (ξ i)) (n i : ℕ) :
    MeasurableSet {ω | ∀ t < i, n ≤ ξ t ω} := by
  have heq : {ω | ∀ t < i, n ≤ ξ t ω} = ⋂ t ∈ Finset.range i, {ω | n ≤ ξ t ω} := by ext ω; simp
  rw [heq]; exact Finset.measurableSet_biInter (Finset.range i) fun t _ ↦
    measurableSet_le measurable_const (hmeas t)

private lemma measurableSet_forall_one_le (hmeas : ∀ i, Measurable (ξ i)) :
    MeasurableSet {ω | ∀ i : ℕ, 1 ≤ ξ i ω} := by
  have heq : {ω | ∀ i : ℕ, 1 ≤ ξ i ω} = ⋂ t : ℕ, {ω | 1 ≤ ξ t ω} := by ext ω; simp
  rw [heq]; exact MeasurableSet.iInter fun t ↦ measurableSet_le measurable_const (hmeas t)

private lemma measureReal_biUnion_disjoint (P : Measure Ω)
    (s : Finset ℕ) (g : ℕ → Set Ω) (hm : ∀ k ∈ s, MeasurableSet (g k))
    (hdisj : ∀ k₁ k₂ ω, k₁ ≠ k₂ → ω ∈ g k₁ → ω ∈ g k₂ → False)
    (hfin : ∀ k ∈ s, P (g k) ≠ ⊤ := by finiteness) :
    P.real (⋃ k ∈ s, g k) = ∑ k ∈ s, P.real (g k) :=
  measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hdisj k₁ k₂ ω hne h1 h2) hm hfin

/-- **Law invariance**: for independent and identically distributed steps `ξ`, the law of
`barrierJumpCount ξ n` depends only on the single-step distribution `P.map (ξ 0)`, realized on the
product coordinate space `Measure.infinitePi (fun _ : ℕ ↦ P.map (ξ 0))`. -/
theorem hasLaw_barrierJumpCount_of_identDistrib
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (n : ℕ) :
    HasLaw (barrierJumpCount ξ n)
      ((Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0)).map
        (barrierJumpCount (fun i (z : ℕ → ℕ) ↦ z i) n)) P := by
  have hm_traj : Measurable (fun ω (i : ℕ) ↦ ξ i ω) := measurable_pi_iff.mpr hmeas
  have hm_can : Measurable (barrierJumpCount (fun i (z : ℕ → ℕ) ↦ z i) n) :=
    measurable_barrierJumpCount (fun i ↦ measurable_pi_apply i) n
  have hpi : P.map (fun ω (i : ℕ) ↦ ξ i ω) = Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0) := by
    rw [hindep.map_fun_eq_infinitePi_map hmeas]; simp_rw [fun i ↦ (hid i).map_eq]
  refine ⟨(measurable_barrierJumpCount hmeas n).aemeasurable, ?_⟩
  have hcomp : barrierJumpCount ξ n =
      (barrierJumpCount (fun i (z : ℕ → ℕ) ↦ z i) n) ∘ (fun ω (i : ℕ) ↦ ξ i ω) := by
    ext ω; rw [Function.comp_apply,
      ← barrierJumpCount_comp (fun i (z : ℕ → ℕ) ↦ z i) (fun ω' i ↦ ξ i ω') n ω]
  rw [hcomp, ← Measure.map_map hm_can hm_traj, hpi]

/-- Shifted step sequences `i ↦ ξ (k + i)` have the same `barrierJumpCount` distribution as `ξ`. -/
theorem identDistrib_barrierJumpCount_shift
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (k n : ℕ) :
    IdentDistrib (barrierJumpCount (fun i ω ↦ ξ (k + i) ω) n) (barrierJumpCount ξ n) P P := by
  have hlaw₁ := hasLaw_barrierJumpCount_of_identDistrib (fun i ↦ hmeas (k + i))
    (hindep.precomp (add_right_injective k))
    (fun i ↦ (hid (k + i)).trans (hid k).symm) n
  have hlaw₂ := hasLaw_barrierJumpCount_of_identDistrib hmeas hindep hid n
  simp only [Nat.add_zero] at hlaw₁; rw [(hid k).map_eq] at hlaw₁
  exact hlaw₁.identDistrib hlaw₂

/-- **Strong Markov factorization at `walkExceedTime ξ n`**: for `1 ≤ k ≤ n` and `j ≤ m`,
the joint event `{walkExceedTime ξ n - 1 = j ∧ walkUndershoot ξ n = k ∧ barrierJumpCount ξ n = m}`
factorizes into `{walkExceedTime ξ n - 1 = j ∧ walkUndershoot ξ n = k}` times
`{barrierJumpCount ξ k = m - j}`. -/
theorem measureReal_walkExceedTime_sub_one_and_undershoot_and_barrierJumpCount
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {n k j m : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hjm : j ≤ m) :
    P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k ∧
        barrierJumpCount ξ n ω = m} =
      P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k} *
        P.real {ω | barrierJumpCount ξ k ω = m - j} := by
  have hn : 1 ≤ n := hk1.trans hkn
  let A : Set Ω := {ω | walkExceedTime ξ n ω = j + 1 ∧ n - stepPartialSum ξ j ω = k}
  let B : Set Ω := {ω | barrierJumpCount (fun i ω' ↦ ξ (j + 1 + i) ω') k ω = m - j}
  have hLHS : P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k ∧
      barrierJumpCount ξ n ω = m} = P.real (A ∩ B) := by
    refine measureReal_congr_on_pos hid hpos fun ω hω ↦ ?_
    have hτpos := walkExceedTime_pos hω hn
    simp only [mem_ofPred_eq, mem_inter_iff, A, B]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨⟨hτ, hu⟩, hB⟩ ↦ ?_⟩
    · have hτ : walkExceedTime ξ n ω = j + 1 := by omega
      have hc := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
      have hcg := barrierJumpCount_congr (ξ₁ := fun i ω' ↦ ξ (walkExceedTime ξ n ω' + i) ω')
        (ξ₂ := fun i ω' ↦ ξ (j + 1 + i) ω') (n := k) (ω := ω) fun i ↦ by rw [hτ]
      rw [walkUndershoot_def] at h2 hc; simp_rw [h1] at h2 hc
      rw [h2, h3, hcg] at hc; exact ⟨⟨hτ, h2⟩, by omega⟩
    · have h1 : walkExceedTime ξ n ω - 1 = j := by omega
      have hc := barrierJumpCount_eq_walkExceedTime_sub_one_add hω hn (ξ := ξ) (ω := ω)
      have hcg := barrierJumpCount_congr (ξ₁ := fun i ω' ↦ ξ (walkExceedTime ξ n ω' + i) ω')
        (ξ₂ := fun i ω' ↦ ξ (j + 1 + i) ω') (n := k) (ω := ω) fun i ↦ by rw [hτ]
      rw [walkUndershoot_def] at hc; simp_rw [h1] at hc
      rw [hu, hcg, hB] at hc; exact ⟨h1, by rw [walkUndershoot_def, h1]; exact hu, by omega⟩
  have hA_eq : P.real {ω | walkExceedTime ξ n ω - 1 = j ∧ walkUndershoot ξ n ω = k} = P.real A :=
    measureReal_congr_on_pos hid hpos fun ω hω ↦ by
      have hτpos := walkExceedTime_pos hω hn
      simp only [mem_ofPred_eq, A, walkUndershoot_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h1 ▸ h2⟩, fun ⟨hτ, h2⟩ ↦ ⟨by omega, by
        rw [show walkExceedTime ξ n ω - 1 = j by omega]; exact h2⟩⟩
  have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio (j + 1))] A := by
    have hA_eq' : A = {ω | walkExceedTime ξ n ω = j + 1} ∩
        {ω | n - stepPartialSum ξ j ω = k} := by ext ω; simp [A]
    rw [hA_eq']; exact (measurableSet_walkExceedTime_eq_succ_blockSigma ξ hn).inter
      ((measurable_stepPartialSum_blockSigma_Iio ξ (Nat.le_succ j))
        (MeasurableSet.of_discrete (s := {s | n - s = k})))
  have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Ici (j + 1))] B :=
    (measurable_barrierJumpCount_blockSigma_Ici ξ (j + 1) k)
      (MeasurableSet.of_discrete (s := {m - j}))
  have hprod := measure_inter_eq_mul_of_Iio_Ici hmeas hindep (j + 1) hA_meas hB_meas
  have hB_eq : P.real B = P.real {ω | barrierJumpCount ξ k ω = m - j} := by
    have hid_shift := identDistrib_barrierJumpCount_shift hmeas hindep hid (j + 1) k
    change (P (barrierJumpCount (fun i ω ↦ ξ (j + 1 + i) ω) k ⁻¹' {m - j})).toReal =
      (P (barrierJumpCount ξ k ⁻¹' {m - j})).toReal
    exact congrArg ENNReal.toReal (hid_shift.measure_mem_eq (measurableSet_singleton _))
  rw [hLHS, hA_eq, ← hB_eq, measureReal_def, hprod, ENNReal.toReal_mul]; rfl

private lemma measureReal_first_jump_factor (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (n j i k : ℕ) :
    P.real ({ω | (∀ t < i, n ≤ ξ t ω) ∧ ξ i ω = k} ∩
        {ω | barrierJumpCount (fun m ω' ↦ ξ (i + 1 + m) ω') (n - k) ω = j}) =
      P.real {ω | n ≤ ξ 0 ω} ^ i * P.real {ω | ξ 0 ω = k} *
        P.real {ω | barrierJumpCount ξ (n - k) ω = j} := by
  let A : Set Ω := {ω | (∀ t < i, n ≤ ξ t ω) ∧ ξ i ω = k}
  let B : Set Ω := {ω | barrierJumpCount (fun m ω' ↦ ξ (i + 1 + m) ω') (n - k) ω = j}
  have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio (i + 1))] A := by
    rw [show A = (⋂ t ∈ Finset.range i, {ω | n ≤ ξ t ω}) ∩ {ω | ξ i ω = k} by
      ext ω; simp [A, Finset.mem_range]]
    refine (MeasurableSet.biInter (Finset.countable_toSet (Finset.range i)) fun t ht ↦ ?_).inter ?_
    · exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
        ((Finset.mem_range.mp ht).trans (Nat.lt_succ_self i)))
        (MeasurableSet.of_discrete (s := {s | n ≤ s}))
    · exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
        (Set.mem_Iio.mpr (Nat.lt_succ_self i))) (MeasurableSet.of_discrete (s := {k}))
  have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Ici (i + 1))] B :=
    (measurable_barrierJumpCount_blockSigma_Ici ξ (i + 1) (n - k))
      (MeasurableSet.of_discrete (s := {j}))
  have hAB := measure_inter_eq_mul_of_Iio_Ici hmeas hindep (i + 1) hA_meas hB_meas
  have hA_inter : A = ⋂ t ∈ Finset.range (i + 1), ξ t ⁻¹' (if t < i then Set.Ici n else {k}) := by
    ext ω; simp only [A, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage]
    refine ⟨fun ⟨hpre, hk⟩ t _ ↦ ?_, fun h ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
    · split_ifs with hti
      · exact hpre t hti
      · obtain rfl : t = i := by omega
        exact hk
    · simpa [ht] using h t (ht.trans (Nat.lt_succ_self i))
    · simpa using h i (Nat.lt_succ_self i)
  have hPA : P A = P {ω | n ≤ ξ 0 ω} ^ i * P {ω | ξ 0 ω = k} := by
    rw [hA_inter, hindep.measure_inter_preimage_eq_mul (Finset.range (i + 1))
      (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_range_succ]
    have hprod_i : (∏ t ∈ Finset.range i, P (ξ t ⁻¹' (if t < i then Set.Ici n else {k}))) =
        P {ω | n ≤ ξ 0 ω} ^ i := calc
      _ = ∏ t ∈ Finset.range i, P {ω | n ≤ ξ 0 ω} := Finset.prod_congr rfl fun t ht ↦ by
        simp only [Finset.mem_range.mp ht, ↓reduceIte]
        exact (hid t).measure_mem_eq MeasurableSet.of_discrete
      _ = P {ω | n ≤ ξ 0 ω} ^ i := by simp
    have hlast : P (ξ i ⁻¹' (if i < i then Set.Ici n else {k})) = P {ω | ξ 0 ω = k} := by
      simp only [lt_self_iff_false, ↓reduceIte]
      exact (hid i).measure_mem_eq MeasurableSet.of_discrete
    rw [hprod_i, hlast]
  have hPB : P B = P {ω | barrierJumpCount ξ (n - k) ω = j} :=
    (identDistrib_barrierJumpCount_shift hmeas hindep hid (i + 1) (n - k)).measure_mem_eq
      (measurableSet_singleton _)
  rw [measureReal_def, hAB, hPA, hPB, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp only [measureReal_def]

/-! ### 3. Renewal Equations, Undershoot Distribution, and Renewal Subadditivity -/

variable [IsProbabilityMeasure P]

private lemma integrable_nat_of_ae_le {f : Ω → ℕ} (hf : Measurable f) {N : ℕ}
    (hle : ∀ᵐ ω ∂P, f ω ≤ N) : Integrable (fun ω ↦ (f ω : ℝ)) P := by
  refine Integrable.of_mem_Icc (0 : ℝ) (N : ℝ)
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hf).aemeasurable ?_
  filter_upwards [hle] with ω hω; exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hω⟩

/-- `(barrierJumpCount ξ n ω : ℝ)` is `P`-integrable when `ξ i` are measurable and `≥ 1` a.s. -/
theorem integrable_barrierJumpCount (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n : ℕ) :
    Integrable (fun ω ↦ (barrierJumpCount ξ n ω : ℝ)) P :=
  integrable_nat_of_ae_le (measurable_barrierJumpCount hmeas n) (ae_barrierJumpCount_le hid hpos n)

/-- `(walkExceedTime ξ n ω : ℝ)` is `P`-integrable when `ξ i` are measurable and `≥ 1` a.s. -/
theorem integrable_walkExceedTime (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n : ℕ) :
    Integrable (fun ω ↦ (walkExceedTime ξ n ω : ℝ)) P :=
  integrable_nat_of_ae_le (measurable_walkExceedTime hmeas n) (ae_walkExceedTime_le hid hpos n)

private lemma integral_nat_eq_sum_lt {f : Ω → ℕ} (hf : Measurable f) {N : ℕ}
    (hle : ∀ᵐ ω ∂P, f ω ≤ N) : ∫ ω, (f ω : ℝ) ∂P = ∑ j ∈ Finset.range N, P.real {ω | j < f ω} := by
  have hae : (fun ω ↦ (f ω : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range N, {ω' | j < f ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hle] with ω hω
    have hfilt : (Finset.range N).filter (fun j ↦ j < f ω) = Finset.range (f ω) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hsum : (∑ j ∈ Finset.range N, if j < f ω then (1 : ℝ) else 0) = (f ω : ℝ) := by
      rw [Finset.sum_boole, hfilt, Finset.card_range]
    rw [← hsum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator_apply]
  rw [integral_congr_ae hae, integral_finsetSum _ fun j _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hf)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (measurableSet_lt measurable_const hf)

/-- **First-step conditioning for exact jump count** at `inf {i | ξ i < n}`:
`P(ξ_0 < n) * P(M_n = j + 1) = ∑_{1 ≤ k < n} P(ξ_0 = k) * P(M_{n - k} = j)`. -/
theorem measureReal_barrierJumpCount_eq_succ
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n j : ℕ) :
    P.real {ω | ξ 0 ω < n} * P.real {ω | barrierJumpCount ξ n ω = j + 1} =
      ∑ k ∈ Finset.Ico 1 n,
        P.real {ω | ξ 0 ω = k} * P.real {ω | barrierJumpCount ξ (n - k) ω = j} := by
  let E_pos : Set Ω := {ω | ∀ i : ℕ, 1 ≤ ξ i ω}
  let J : ℕ → Set Ω := fun i ↦
    ({ω | ∀ t < i, n ≤ ξ t ω} ∩ ({ω | ξ i ω < n} ∩ {ω | barrierJumpCount ξ n ω = j + 1})) ∩ E_pos
  have hE_pos : ∀ᵐ ω ∂P, ω ∈ E_pos := ae_forall_one_le hid hpos
  have hE_m : MeasurableSet E_pos := measurableSet_forall_one_le hmeas
  have hJ_meas : ∀ i, MeasurableSet (J i) := fun i ↦ ((measurableSet_forall_lt_le hmeas n i).inter
    ((measurableSet_lt (hmeas i) measurable_const).inter
      (measurable_barrierJumpCount hmeas n (measurableSet_singleton (j + 1))))).inter hE_m
  have hJ_disj : Pairwise (Disjoint on J) := fun a b hab ↦ Set.disjoint_left.mpr fun ω hwa hwb ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact (hwb.1.1 a hlt).not_gt hwa.1.2.1
    · exact (hwa.1.1 b hlt).not_gt hwb.1.2.1
  have hae_eq : {ω | barrierJumpCount ξ n ω = j + 1} =ᵐ[P] ⋃ i : ℕ, J i := by
    filter_upwards [hE_pos] with ω hω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, J]
    refine ⟨fun hM ↦ ?_, fun ⟨_, ⟨_, _, hM⟩, _⟩ ↦ hM⟩
    by_cases hex : ∃ i, ξ i ω < n
    · classical exact ⟨Nat.find hex, ⟨fun t ht ↦ not_lt.mp (Nat.find_min hex ht),
        Nat.find_spec hex, hM⟩, hω⟩
    · push Not at hex; have := barrierJumpCount_eq_zero_of_forall_le hex; omega
  have hterm : ∀ i : ℕ, P.real (J i) = P.real {ω | n ≤ ξ 0 ω} ^ i *
      ∑ k ∈ Finset.Ico 1 n,
        P.real {ω | ξ 0 ω = k} * P.real {ω | barrierJumpCount ξ (n - k) ω = j} := by
    intro i; let A : ℕ → Set Ω := fun k ↦ ({ω | (∀ t < i, n ≤ ξ t ω) ∧ ξ i ω = k} ∩
      {ω | barrierJumpCount (fun m ω' ↦ ξ (i + 1 + m) ω') (n - k) ω = j}) ∩ E_pos
    have hJi_eq : J i = ⋃ k ∈ Finset.Ico 1 n, A k := by
      ext ω; simp only [J, A, mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpre, hlt, hM⟩, hω⟩
        have := barrierJumpCount_eq_one_add_of_first_lt hω hpre hlt
        exact ⟨ξ i ω, ⟨hω i, hlt⟩, ⟨⟨hpre, rfl⟩, by omega⟩, hω⟩
      · rintro ⟨k, ⟨_, hk_lt⟩, ⟨⟨hpre, hk_eq⟩, hM'⟩, hω⟩; subst hk_eq
        have := barrierJumpCount_eq_one_add_of_first_lt hω hpre hk_lt
        exact ⟨⟨hpre, hk_lt, by omega⟩, hω⟩
    have hA_meas : ∀ k ∈ Finset.Ico 1 n, MeasurableSet (A k) := fun k _ ↦
      (((measurableSet_forall_lt_le hmeas n i).inter ((hmeas i) (measurableSet_singleton k))).inter
        ((measurable_barrierJumpCount (fun m ↦ hmeas (i + 1 + m)) (n - k))
          (measurableSet_singleton j))).inter hE_m
    rw [hJi_eq, measureReal_biUnion_disjoint P _ A hA_meas
      (fun _ _ _ hk h1 h2 ↦ hk (h1.1.1.2.symm.trans h2.1.1.2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcg : P.real (A k) = P.real ({ω | (∀ t < i, n ≤ ξ t ω) ∧ ξ i ω = k} ∩
        {ω | barrierJumpCount (fun m ω' ↦ ξ (i + 1 + m) ω') (n - k) ω = j}) :=
      measureReal_congr_on_pos hid hpos fun ω hω ↦ by have hω' : ω ∈ E_pos := hω; simp [A, hω']
    rw [hcg, measureReal_first_jump_factor hmeas hindep hid n j i k, mul_assoc]
  let S : ℝ :=
    ∑ k ∈ Finset.Ico 1 n, P.real {ω | ξ 0 ω = k} * P.real {ω | barrierJumpCount ξ (n - k) ω = j}
  have hLHS : P.real {ω | barrierJumpCount ξ n ω = j + 1} =
      (∑' i : ℕ, P.real {ω | n ≤ ξ 0 ω} ^ i) * S := by
    rw [measureReal_congr hae_eq, measureReal_def, measure_iUnion hJ_disj hJ_meas,
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]
    simp_rw [← measureReal_def, hterm, tsum_mul_right]; rfl
  rw [hLHS]; let p : ℝ := P.real {ω | ξ 0 ω < n}
  change p * ((∑' i : ℕ, P.real {ω | n ≤ ξ 0 ω} ^ i) * S) = S
  by_cases hp : p = 0
  · have hS0 : S = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : P.real {ω | ξ 0 ω = k} = 0 := le_antisymm
        ((measureReal_mono (s₁ := {ω | ξ 0 ω = k}) (s₂ := {ω | ξ 0 ω < n}) fun ω hω ↦ by
          simp only [mem_ofPred_eq] at hω ⊢; have := (Finset.mem_Ico.mp hk).2; omega).trans_eq hp)
        measureReal_nonneg
      simp [hk0]
    rw [hp, zero_mul, hS0]
  · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hq_eq : P.real {ω | n ≤ ξ 0 ω} = 1 - p := by
      have hcompl : {ω | n ≤ ξ 0 ω} = {ω | ξ 0 ω < n}ᶜ := by ext ω; simp
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_lt (hmeas 0) measurable_const)]
    rw [hq_eq, tsum_geometric_of_lt_one (by rw [← hq_eq]; exact measureReal_nonneg) (by linarith)]
    have h1sub : 1 - (1 - p) = p := by ring
    rw [h1sub, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- **First-step conditioning for tail probabilities** `j + 1 ≤ barrierJumpCount ξ n` when
`1 ≤ n`. -/
theorem measureReal_le_barrierJumpCount_eq_succ
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    P.real {ω | ξ 0 ω < n} * P.real {ω | j + 1 ≤ barrierJumpCount ξ n ω} =
      ∑ k ∈ Finset.Ico 1 n,
        P.real {ω | ξ 0 ω = k} * P.real {ω | j ≤ barrierJumpCount ξ (n - k) ω} := by
  have hE_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ ξ i ω := ae_forall_one_le hid hpos
  have hae_L : {ω | j + 1 ≤ barrierJumpCount ξ n ω} =ᵐ[P]
      ⋃ m ∈ Finset.Ico j n, {ω | barrierJumpCount ξ n ω = m + 1} := by
    filter_upwards [hE_pos] with ω hω
    have := barrierJumpCount_lt hω (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
    exact ⟨fun hle ↦ ⟨barrierJumpCount ξ n ω - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨m, hm, heq⟩ ↦ by omega⟩
  have hL_sum := measureReal_biUnion_disjoint P (Finset.Ico j n)
    (fun m ↦ {ω | barrierJumpCount ξ n ω = m + 1})
    (fun m _ ↦ measurable_barrierJumpCount hmeas n (measurableSet_singleton (m + 1)))
    (fun _ _ _ hne h1 h2 ↦ hne (Nat.succ_inj.mp (h1.symm.trans h2)))
  rw [measureReal_congr hae_L, hL_sum, Finset.mul_sum]
  calc ∑ m ∈ Finset.Ico j n, P.real {ω | ξ 0 ω < n} * P.real {ω | barrierJumpCount ξ n ω = m + 1}
      = ∑ m ∈ Finset.Ico j n, ∑ k ∈ Finset.Ico 1 n,
          P.real {ω | ξ 0 ω = k} * P.real {ω | barrierJumpCount ξ (n - k) ω = m} :=
        Finset.sum_congr rfl fun m _ ↦
          measureReal_barrierJumpCount_eq_succ hmeas hindep hid hpos n m
    _ = ∑ k ∈ Finset.Ico 1 n, P.real {ω | ξ 0 ω = k} *
          ∑ m ∈ Finset.Ico j n, P.real {ω | barrierJumpCount ξ (n - k) ω = m} := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.Ico 1 n,
          P.real {ω | ξ 0 ω = k} * P.real {ω | j ≤ barrierJumpCount ξ (n - k) ω} := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hae_R : {ω | j ≤ barrierJumpCount ξ (n - k) ω} =ᵐ[P]
            ⋃ m ∈ Finset.Ico j n, {ω | barrierJumpCount ξ (n - k) ω = m} := by
          filter_upwards [hE_pos] with ω hω
          have := barrierJumpCount_le hω (n := n - k) (ω := ω)
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
          exact ⟨fun hjm ↦ ⟨barrierJumpCount ξ (n - k) ω, ⟨hjm, by omega⟩, rfl⟩,
            fun ⟨m, hm, heq⟩ ↦ by omega⟩
        have hR_sum := measureReal_biUnion_disjoint P (Finset.Ico j n)
          (fun m ↦ {ω | barrierJumpCount ξ (n - k) ω = m})
          (fun m _ ↦ measurable_barrierJumpCount hmeas (n - k) (measurableSet_singleton m))
          (fun _ _ _ hne h1 h2 ↦ hne (h1.symm.trans h2))
        rw [measureReal_congr hae_R, hR_sum]

/-- **Renewal equation for the expected number of barrier jumps**:
`P(ξ_0 < n) * E[M_n] = P(ξ_0 < n) + ∑_{1 ≤ k < n} P(ξ_0 = k) * E[M_{n - k}]`. -/
theorem integral_barrierJumpCount_eq
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (n : ℕ) :
    P.real {ω | ξ 0 ω < n} * ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P =
      P.real {ω | ξ 0 ω < n} +
        ∑ k ∈ Finset.Ico 1 n,
          P.real {ω | ξ 0 ω = k} * ∫ ω, (barrierJumpCount ξ (n - k) ω : ℝ) ∂P := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [integral_nat_eq_sum_lt (measurable_barrierJumpCount hmeas n)
      (ae_barrierJumpCount_le hid hpos n), Finset.mul_sum]
    calc ∑ j ∈ Finset.range n, P.real {ω | ξ 0 ω < n} * P.real {ω | j < barrierJumpCount ξ n ω}
        = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico 1 n,
            P.real {ω | ξ 0 ω = k} * P.real {ω | j ≤ barrierJumpCount ξ (n - k) ω} :=
          Finset.sum_congr rfl fun j _ ↦
            measureReal_le_barrierJumpCount_eq_succ hmeas hindep hid hpos hn j
      _ = ∑ k ∈ Finset.Ico 1 n, P.real {ω | ξ 0 ω = k} *
            ∑ j ∈ Finset.range n, P.real {ω | j ≤ barrierJumpCount ξ (n - k) ω} := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Ico 1 n, P.real {ω | ξ 0 ω = k} *
            (1 + ∫ ω, (barrierJumpCount ξ (n - k) ω : ℝ) ∂P) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ']
          have h0 : P.real {ω | 0 ≤ barrierJumpCount ξ (n - k) ω} = 1 := by
            rw [show {ω | 0 ≤ barrierJumpCount ξ (n - k) ω} = Set.univ by ext; simp, probReal_univ]
          have htail := (integral_nat_eq_sum_lt (measurable_barrierJumpCount hmeas (n - k))
            (N := n - 1)
            ((ae_barrierJumpCount_le hid hpos (n - k)).mono fun _ h ↦ h.trans (by omega))).symm
          simp_rw [Nat.lt_iff_add_one_le] at htail
          rw [Nat.sub_add_cancel hn, h0, htail, add_comm]
      _ = (∑ k ∈ Finset.Ico 1 n, P.real {ω | ξ 0 ω = k}) + ∑ k ∈ Finset.Ico 1 n,
            P.real {ω | ξ 0 ω = k} * ∫ ω, (barrierJumpCount ξ (n - k) ω : ℝ) ∂P := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      _ = P.real {ω | ξ 0 ω < n} + ∑ k ∈ Finset.Ico 1 n,
            P.real {ω | ξ 0 ω = k} * ∫ ω, (barrierJumpCount ξ (n - k) ω : ℝ) ∂P := by
          congr 1
          have hae_lt : {ω | ξ 0 ω < n} =ᵐ[P] ⋃ k ∈ Finset.Ico 1 n, {ω | ξ 0 ω = k} := by
            filter_upwards [hpos] with ω hω
            simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
            exact ⟨fun hlt ↦ ⟨ξ 0 ω, ⟨hω, hlt⟩, rfl⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
          rw [measureReal_congr hae_lt, measureReal_biUnion_disjoint P (Finset.Ico 1 n)
            (fun k ↦ {ω | ξ 0 ω = k}) (fun k _ ↦ (hmeas 0) (measurableSet_singleton k))
            (fun _ _ _ hne h1 h2 ↦ hne (h1.symm.trans h2))]

/-- **Undershoot distribution**: for `1 ≤ k ≤ n`,
`P.real {walkUndershoot ξ n = k} = renewalWeight P ξ (n - k) * P.real {k ≤ ξ 0}`. -/
theorem measureReal_walkUndershoot_eq
    (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P.real {ω | walkUndershoot ξ n ω = k} =
      renewalWeight P ξ (n - k) * P.real {ω | k ≤ ξ 0 ω} := by
  have hn : 1 ≤ n := hk1.trans hkn
  let E_pos : Set Ω := {ω | ∀ i : ℕ, 1 ≤ ξ i ω}
  have hE_pos : ∀ᵐ ω ∂P, ω ∈ E_pos := ae_forall_one_le hid hpos
  let S : ℕ → Set Ω := fun m ↦ (E_pos ∩ {ω | stepPartialSum ξ m ω = n - k}) ∩ {ω | k ≤ ξ m ω}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ ((measurableSet_forall_one_le hmeas).inter
    ((measurable_stepPartialSum hmeas m) (measurableSet_singleton (n - k)))).inter
    (measurableSet_le measurable_const (hmeas m))
  have hS_disj : Pairwise (Disjoint on S) := fun m₁ m₂ hm ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
    hm ((strictMono_stepPartialSum h1.1.1).injective (h1.1.2.trans h2.1.2.symm))
  have hae : {ω | walkUndershoot ξ n ω = k} =ᵐ[P] ⋃ m : ℕ, S m := by
    filter_upwards [hE_pos] with ω hω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, S]
    refine ⟨fun hu ↦ ?_, fun ⟨m, ⟨_, hSm⟩, hkξ⟩ ↦ ?_⟩
    · let m := walkExceedTime ξ n ω - 1
      have hm1 : m + 1 = walkExceedTime ξ n ω := Nat.sub_add_cancel (walkExceedTime_pos hω hn)
      have hlt := stepPartialSum_pred_walkExceedTime_lt hω hn
      have hSm : stepPartialSum ξ m ω = n - k := by
        rw [walkUndershoot_def] at hu; change n - stepPartialSum ξ m ω = k at hu; omega
      have hge : n ≤ stepPartialSum ξ (m + 1) ω := hm1 ▸ le_stepPartialSum_walkExceedTime hω
      rw [stepPartialSum_succ, hSm] at hge; exact ⟨m, ⟨hω, hSm⟩, by omega⟩
    · have hlt : stepPartialSum ξ m ω < n := by omega
      have hge : n ≤ stepPartialSum ξ (m + 1) ω := by rw [stepPartialSum_succ, hSm]; omega
      have hτ_eq : walkExceedTime ξ n ω = m + 1 := by
        rw [walkExceedTime_eq_succ_iff hn]
        exact ⟨fun i hi ↦ (monotone_stepPartialSum ξ ω (Finset.mem_Icc.mp hi).2).trans_lt hlt, hge⟩
      rw [walkUndershoot_def, hτ_eq, Nat.add_sub_cancel, hSm]; omega
  have hterm : ∀ m : ℕ,
      P.real (S m) = P.real {ω | stepPartialSum ξ m ω = n - k} * P.real {ω | k ≤ ξ 0 ω} := by
    intro m
    have hcg : P.real (S m) = P.real ({ω | stepPartialSum ξ m ω = n - k} ∩ {ω | k ≤ ξ m ω}) :=
      measureReal_congr_on_pos hid hpos fun ω hω ↦ by have hω' : ω ∈ E_pos := hω; simp [S, hω']
    have hL : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio m)]
        {ω | stepPartialSum ξ m ω = n - k} :=
      (measurable_stepPartialSum_blockSigma_Iio ξ le_rfl)
        (MeasurableSet.of_discrete (s := {n - k}))
    have hR : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Ici m)] {ω | k ≤ ξ m ω} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ) (Set.mem_Ici.mpr le_rfl))
        (MeasurableSet.of_discrete (s := {s | k ≤ s}))
    have hprod := measure_inter_eq_mul_of_Iio_Ici hmeas hindep m hL hR
    have hid_m : P {ω | k ≤ ξ m ω} = P {ω | k ≤ ξ 0 ω} := by
      change P (ξ m ⁻¹' {s | k ≤ s}) = P (ξ 0 ⁻¹' {s | k ≤ s})
      exact (hid m).measure_mem_eq MeasurableSet.of_discrete
    rw [hcg, measureReal_def, hprod, hid_m, ENNReal.toReal_mul]; rfl
  rw [measureReal_congr hae, measureReal_def, measure_iUnion hS_disj hS_meas,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]
  simp_rw [← measureReal_def, hterm, tsum_mul_right, renewalWeight_def]

private lemma renewalWeight_measure_eq_iUnion (P : Measure Ω) (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (k : ℕ) :
    (∑' m : ℕ, P {ω | stepPartialSum ξ m ω = k}) =
      P (⋃ m : ℕ, {ω | ∀ i, 1 ≤ ξ i ω} ∩ {ω | stepPartialSum ξ m ω = k}) := by
  let E_pos : Set Ω := {ω | ∀ i : ℕ, 1 ≤ ξ i ω}
  let S : ℕ → Set Ω := fun m ↦ E_pos ∩ {ω | stepPartialSum ξ m ω = k}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ (measurableSet_forall_one_le hmeas).inter
    ((measurable_stepPartialSum hmeas m) (measurableSet_singleton k))
  have hS_disj : Pairwise (Disjoint on S) := fun m₁ m₂ hm ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
    hm ((strictMono_stepPartialSum h1.1).injective (h1.2.trans h2.2.symm))
  have hcg : ∀ m, P {ω | stepPartialSum ξ m ω = k} = P (S m) := fun m ↦ by
    refine measure_congr ?_; filter_upwards [ae_forall_one_le hid hpos] with ω hω
    have hω' : ω ∈ E_pos := hω; simp [S, hω']
  simp_rw [hcg]; exact (measure_iUnion hS_disj hS_meas).symm

/-- Each series `m ↦ P.real {stepPartialSum ξ m = k}` is summable when `1 ≤ ξ 0` holds a.s. -/
theorem summable_renewalWeight_eval (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (k : ℕ) :
    Summable (fun m : ℕ ↦ P.real {ω | stepPartialSum ξ m ω = k}) := by
  have hle : (∑' m : ℕ, P {ω | stepPartialSum ξ m ω = k}) ≤ 1 := by
    rw [renewalWeight_measure_eq_iUnion P hmeas hid hpos k]; exact prob_le_one
  exact ENNReal.summable_toReal (hle.trans_lt ENNReal.one_lt_top).ne

/-- Every renewal weight satisfies `renewalWeight P ξ k ≤ 1` when `1 ≤ ξ 0` holds a.s. -/
theorem renewalWeight_le_one (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (k : ℕ) :
    renewalWeight P ξ k ≤ 1 := by
  rw [renewalWeight_def]; simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _),
    renewalWeight_measure_eq_iUnion P hmeas hid hpos k]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- At state `k = 0`, `renewalWeight P ξ 0 = 1` whenever `1 ≤ ξ 0` holds almost surely. -/
theorem renewalWeight_zero_eq_one (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) : renewalWeight P ξ 0 = 1 := by
  rw [renewalWeight_def, tsum_eq_single 0]
  · rw [show {ω | stepPartialSum ξ 0 ω = 0} = Set.univ by ext; simp, probReal_univ]
  · intro m hm; have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [measureReal_congr_on_pos hid hpos (B := ∅) fun ω hω ↦ by
      have := le_stepPartialSum_of_pos hω m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega, measureReal_empty]

/-- For `1 ≤ n`, the expected first exceedance time equals `renewalSum P ξ n`. -/
theorem integral_walkExceedTime_eq_renewalSum (hmeas : ∀ i, Measurable (ξ i))
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (walkExceedTime ξ n ω : ℝ) ∂P = renewalSum P ξ n := by
  rw [integral_nat_eq_sum_lt (measurable_walkExceedTime hmeas n)
    (ae_walkExceedTime_le hid hpos n)]
  have hm_lt : ∀ m ∈ Finset.range n,
      P.real {ω | m < walkExceedTime ξ n ω} = P.real {ω | stepPartialSum ξ m ω < n} :=
    fun m _ ↦ measureReal_congr_on_pos hid hpos fun ω hω ↦ by
      rcases m with _ | m
      · exact iff_of_true (walkExceedTime_pos hω hn)
          (by simp only [mem_ofPred_eq, stepPartialSum_zero]; omega)
      · simp only [mem_ofPred_eq]
        rw [← not_le, ← not_le, walkExceedTime_le_iff hω hn (Nat.succ_pos m)]
  have hsplit : ∀ m ∈ Finset.range n, P.real {ω | stepPartialSum ξ m ω < n} =
      ∑ k ∈ Finset.range n, P.real {ω | stepPartialSum ξ m ω = k} := fun m _ ↦ by
    have hlt_eq : {ω | stepPartialSum ξ m ω < n} =
        ⋃ k ∈ Finset.range n, {ω | stepPartialSum ξ m ω = k} := by ext ω; simp
    rw [hlt_eq]; exact measureReal_biUnion_disjoint P (Finset.range n)
      (fun k ↦ {ω | stepPartialSum ξ m ω = k})
      (fun k _ ↦ (measurable_stepPartialSum hmeas m) (measurableSet_singleton k))
      (fun _ _ _ hne h1 h2 ↦ hne (h1.symm.trans h2))
  calc ∑ m ∈ Finset.range n, P.real {ω | m < walkExceedTime ξ n ω}
      = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n, P.real {ω | stepPartialSum ξ m ω = k} :=
        Finset.sum_congr rfl fun m hm ↦ (hm_lt m hm).trans (hsplit m hm)
    _ = ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, P.real {ω | stepPartialSum ξ m ω = k} :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range n, renewalWeight P ξ k := Finset.sum_congr rfl fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk; rw [renewalWeight_def]
        refine (tsum_eq_sum fun m hm ↦ ?_).symm
        have hnm : n ≤ m := Nat.not_lt.mp (by simpa [Finset.mem_range] using hm)
        rw [measureReal_congr_on_pos hid hpos (B := ∅) fun ω hω ↦ by
          have := le_stepPartialSum_of_pos hω m
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega, measureReal_empty]
    _ = renewalSum P ξ n := (renewalSum_def P ξ n).symm

/-- **Strong Markov invariance of the post-exceedance increment sequence**: the sequence
`i ↦ ξ (walkExceedTime ξ a ω + i) ω` has law `Measure.infinitePi (fun _ : ℕ ↦ P.map (ξ 0))`. -/
theorem hasLaw_shift_walkExceedTime (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) (a : ℕ) :
    HasLaw (fun ω (i : ℕ) ↦ ξ (walkExceedTime ξ a ω + i) ω)
      (Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0)) P := by
  have hm_shift : Measurable (fun ω (i : ℕ) ↦ ξ (walkExceedTime ξ a ω + i) ω) := by
    rw [measurable_pi_iff]; intro i s hs
    have hpre : (fun ω ↦ ξ (walkExceedTime ξ a ω + i) ω) ⁻¹' s =
        ⋃ k : ℕ, {ω | walkExceedTime ξ a ω = k} ∩ {ω | ξ (k + i) ω ∈ s} := by
      ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨walkExceedTime ξ a ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]; exact MeasurableSet.iUnion fun k ↦
      ((measurable_walkExceedTime hmeas a) (measurableSet_singleton k)).inter ((hmeas (k + i)) hs)
  refine ⟨hm_shift.aemeasurable, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp only [walkExceedTime_zero, zero_add]
    rw [hindep.map_fun_eq_infinitePi_map hmeas]; simp_rw [fun i ↦ (hid i).map_eq]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hE_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ ξ i ω := ae_forall_one_le hid hpos
    ext B hB; rw [Measure.map_apply hm_shift hB]
    let T : ℕ → Set Ω := fun k ↦ {ω | walkExceedTime ξ a ω = k}
    have hae_part : (fun ω (i : ℕ) ↦ ξ (walkExceedTime ξ a ω + i) ω) ⁻¹' B =ᵐ[P]
        ⋃ k ∈ Finset.Icc 1 a, T k ∩ (fun ω (i : ℕ) ↦ ξ (k + i) ω) ⁻¹' B := by
      filter_upwards [hE_pos] with ω hω
      have h1 := walkExceedTime_pos hω ha1; have h2 := walkExceedTime_le a hω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, Finset.mem_Icc, T, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨walkExceedTime ξ a ω, ⟨h1, h2⟩, rfl, h⟩,
        fun ⟨_, _, hk, h⟩ ↦ hk ▸ h⟩
    have hT_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 a))
        (fun k ↦ T k ∩ (fun ω (i : ℕ) ↦ ξ (k + i) ω) ⁻¹' B) := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hT_meas : ∀ k ∈ Finset.Icc 1 a,
        MeasurableSet (T k ∩ (fun ω (i : ℕ) ↦ ξ (k + i) ω) ⁻¹' B) := fun k _ ↦
      ((measurable_walkExceedTime hmeas a) (measurableSet_singleton k)).inter
        ((measurable_pi_iff.mpr fun i ↦ hmeas (k + i)) hB)
    rw [measure_congr hae_part, measure_biUnion_finset hT_disj hT_meas]
    have hfac : ∀ k ∈ Finset.Icc 1 a, P (T k ∩ (fun ω (i : ℕ) ↦ ξ (k + i) ω) ⁻¹' B) =
          P (T k) * Measure.infinitePi (fun _ : ℕ ↦ P.map (ξ 0)) B := fun k hk ↦ by
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      subst hk'
      have hL : MeasurableSet[TauCeti.Probability.blockSigma ξ (Set.Iio (k' + 1))] (T (k' + 1)) :=
        measurableSet_walkExceedTime_eq_succ_blockSigma ξ ha1
      have hm_sh : Measurable[TauCeti.Probability.blockSigma ξ (Set.Ici (k' + 1))]
          (fun ω (i : ℕ) ↦ ξ (k' + 1 + i) ω) :=
        @measurable_pi_iff Ω ℕ (fun _ ↦ ℕ)
          (TauCeti.Probability.blockSigma ξ (Set.Ici (k' + 1))) _ |>.mpr fun i ↦
          @TauCeti.Probability.measurable_blockSigma_of_mem Ω ℕ (fun _ ↦ ℕ) (fun _ ↦ inferInstance)
            ξ (Set.Ici (k' + 1)) (k' + 1 + i) (Set.mem_Ici.mpr (Nat.le_add_right _ _))
      have hprod := measure_inter_eq_mul_of_Iio_Ici hmeas hindep (k' + 1) hL (hm_sh hB)
      have hmap_sh : P.map (fun ω (i : ℕ) ↦ ξ (k' + 1 + i) ω) =
          Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0) := by
        rw [(hindep.precomp (add_right_injective (k' + 1))).map_fun_eq_infinitePi_map
          fun i ↦ hmeas (k' + 1 + i)]
        simp_rw [fun i ↦ (hid (k' + 1 + i)).map_eq]
      rw [hprod, ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ hmeas (k' + 1 + i)) hB,
        hmap_sh]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]
    have hae_univ : Set.univ =ᵐ[P] ⋃ k ∈ Finset.Icc 1 a, T k := by
      filter_upwards [hE_pos] with ω hω
      simp only [mem_univ, mem_iUnion, Finset.mem_Icc, T, mem_ofPred_eq]
      exact ⟨fun _ ↦ ⟨walkExceedTime ξ a ω,
        ⟨walkExceedTime_pos hω ha1, walkExceedTime_le a hω⟩, rfl⟩, fun _ ↦ trivial⟩
    have hsum_T : ∑ k ∈ Finset.Icc 1 a, P (T k) = 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 a)) T := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun ω (h1 : walkExceedTime ξ a ω = _)
          (h2 : walkExceedTime ξ a ω = _) ↦ hne (h1.symm.trans h2)
      rw [← measure_biUnion_finset hdisj
          (fun k _ ↦ (measurable_walkExceedTime hmeas a) (measurableSet_singleton k)),
        ← measure_congr hae_univ, measure_univ]
    rw [hsum_T, one_mul]

/-- **Renewal subadditivity**: `renewalSum P ξ b - renewalSum P ξ a ≤ renewalSum P ξ (b - a)`
whenever `a ≤ b`. -/
theorem renewalSum_sub_le (hmeas : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω)
    {a b : ℕ} (hab : a ≤ b) :
    renewalSum P ξ b - renewalSum P ξ a ≤ renewalSum P ξ (b - a) := by
  by_cases ha0 : a = 0; · subst ha0; simp
  by_cases hab_eq : a = b; · subst hab_eq; simp
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0; have hba1 : 1 ≤ b - a := by omega
  have hb1 : 1 ≤ b := ha1.trans hab
  let ξ' : ℕ → Ω → ℕ := fun i ω ↦ ξ (walkExceedTime ξ a ω + i) ω
  have hlaw' := hasLaw_shift_walkExceedTime hmeas hindep hid hpos a
  have hlaw : HasLaw (fun ω (i : ℕ) ↦ ξ i ω) (Measure.infinitePi fun _ : ℕ ↦ P.map (ξ 0)) P :=
    ⟨(measurable_pi_iff.mpr hmeas).aemeasurable, by
      rw [hindep.map_fun_eq_infinitePi_map hmeas]; simp_rw [fun i ↦ (hid i).map_eq]⟩
  have hid_f : IdentDistrib (walkExceedTime ξ' (b - a)) (walkExceedTime ξ (b - a)) P P := by
    rw [show walkExceedTime ξ' (b - a) = (walkExceedTime (fun i (z : ℕ → ℕ) ↦ z i) (b - a)) ∘
        (fun ω (i : ℕ) ↦ ξ' i ω) from funext fun ω ↦
          walkExceedTime_comp (fun i (z : ℕ → ℕ) ↦ z i) (fun ω' i ↦ ξ' i ω') (b - a) ω,
      show walkExceedTime ξ (b - a) = (walkExceedTime (fun i (z : ℕ → ℕ) ↦ z i) (b - a)) ∘
        (fun ω (i : ℕ) ↦ ξ i ω) from funext fun ω ↦
          walkExceedTime_comp (fun i (z : ℕ → ℕ) ↦ z i) (fun ω' i ↦ ξ i ω') (b - a) ω]
    exact (hlaw'.identDistrib hlaw).comp
      (measurable_walkExceedTime (fun i ↦ measurable_pi_apply i) (b - a))
  have hae_ineq : ∀ᵐ ω ∂P, (walkExceedTime ξ b ω : ℝ) - (walkExceedTime ξ a ω : ℝ) ≤
        (walkExceedTime ξ' (b - a) ω : ℝ) := by
    filter_upwards [ae_forall_one_le hid hpos] with ω hω
    have hpos' : ∀ i, 1 ≤ ξ' i ω := fun i ↦ hω (walkExceedTime ξ a ω + i)
    have hτa := walkExceedTime_pos hω ha1; have hτ' := walkExceedTime_pos hpos' hba1
    have hSa := le_stepPartialSum_walkExceedTime hω (n := a)
    have hS' := le_stepPartialSum_walkExceedTime hpos' (n := b - a)
    have hSadd : b ≤ stepPartialSum ξ (walkExceedTime ξ a ω + walkExceedTime ξ' (b - a) ω) ω := by
      rw [stepPartialSum_add, stepPartialSum_congr
        (ξ₁ := fun i ω' ↦ ξ (walkExceedTime ξ a ω + i) ω') (ξ₂ := ξ') (fun _ _ ↦ rfl)]
      omega
    have hle := (walkExceedTime_le_iff hω hb1 (by omega)).mpr hSadd
    have hcast := (Nat.cast_le (α := ℝ)).mpr hle; push_cast at hcast; linarith
  have hint_a := integrable_walkExceedTime hmeas hid hpos a
  have hint_b := integrable_walkExceedTime hmeas hid hpos b
  have hint' : Integrable (fun ω ↦ (walkExceedTime ξ' (b - a) ω : ℝ)) P :=
    (hid_f.comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))).symm.integrable_snd
      (integrable_walkExceedTime hmeas hid hpos (b - a))
  calc renewalSum P ξ b - renewalSum P ξ a
      = ∫ ω, (walkExceedTime ξ b ω : ℝ) ∂P - ∫ ω, (walkExceedTime ξ a ω : ℝ) ∂P := by
        rw [integral_walkExceedTime_eq_renewalSum hmeas hid hpos hb1,
          integral_walkExceedTime_eq_renewalSum hmeas hid hpos ha1]
    _ = ∫ ω, ((walkExceedTime ξ b ω : ℝ) - (walkExceedTime ξ a ω : ℝ)) ∂P :=
        (integral_sub hint_b hint_a).symm
    _ ≤ ∫ ω, (walkExceedTime ξ' (b - a) ω : ℝ) ∂P :=
        integral_mono_ae (hint_b.sub hint_a) hint' hae_ineq
    _ = ∫ ω, (walkExceedTime ξ (b - a) ω : ℝ) ∂P :=
        (hid_f.comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))).integral_eq
    _ = renewalSum P ξ (b - a) := integral_walkExceedTime_eq_renewalSum hmeas hid hpos hba1

end LawAndFactorization

/-! ### 4. Probabilistic Inhabitation and Sharpness Witnesses -/

section RenewalWitnesses

private lemma iIndepFun_const_unit (c : ℕ) :
    iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ c) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  by_cases hmem : ∀ i ∈ S, c ∈ sets i
  · rw [show (⋂ i ∈ S, (fun _ : Unit ↦ c) ⁻¹' sets i) = Set.univ by ext ω; simpa using hmem,
      Finset.prod_eq_one fun i hi ↦ by
        rw [show (fun _ : Unit ↦ c) ⁻¹' sets i = Set.univ by ext; simpa using hmem i hi]; simp,
      measure_univ]
  · push Not at hmem; obtain ⟨i, hi, hni⟩ := hmem
    have hpre : (fun _ : Unit ↦ c) ⁻¹' sets i = ∅ := by ext ω; simp [hni]
    rw [show (⋂ j ∈ S, (fun _ : Unit ↦ c) ⁻¹' sets j) = ∅ by
      ext ω; exact ⟨fun h ↦ by have := Set.mem_iInter₂.mp h i hi; simp [hpre] at this, False.elim⟩,
      measure_empty, Finset.prod_eq_zero hi (by simp [hpre])]

/-- Joint inhabitation witness for the i.i.d. renewal hypotheses on `(Unit, Measure.dirac ())` with
deterministic step size `2`. -/
theorem exists_iid_barrierWalk_const_two_witness :
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → ℕ := fun _ _ ↦ 2
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧ (∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) ∧
      (∀ n, barrierJumpCount ξ n () = (n - 1) / 2) ∧
      (∀ n, walkExceedTime ξ n () = (n + 1) / 2) :=
  ⟨inferInstance, fun _ ↦ measurable_const, iIndepFun_const_unit 2,
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    Filter.Eventually.of_forall (fun _ ↦ (by decide : (1 : ℕ) ≤ 2)),
    fun n ↦ barrierJumpCount_const_two n (), fun n ↦ walkExceedTime_const_two n ()⟩

/-- Sharpness witness for `summable_renewalWeight_eval`: when `1 ≤ ξ 0` almost everywhere is
dropped (`ξ ≡ 0` on `(Unit, Measure.dirac ())`), `IsProbabilityMeasure P`, `Measurable`,
`iIndepFun`, and `IdentDistrib` all hold, yet `m ↦ P.real {stepPartialSum ξ m = 0}` is not
summable. -/
theorem not_summable_renewalWeight_const_zero_witness :
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → ℕ := fun _ _ ↦ 0
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
      ¬ Summable (fun m : ℕ ↦ P.real {ω | stepPartialSum ξ m ω = 0}) := by
  refine ⟨inferInstance, fun _ ↦ measurable_const, iIndepFun_const_unit 0,
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable, ?_⟩
  have heq : (fun m : ℕ ↦ (Measure.dirac () : Measure Unit).real
      {ω | stepPartialSum (fun _ _ ↦ 0) m ω = 0}) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext m; rw [show {ω : Unit | stepPartialSum (fun _ _ ↦ 0) m ω = 0} = Set.univ by
      ext ω; simp [stepPartialSum_def], probReal_univ]
  rw [heq]
  exact fun hsum ↦ zero_ne_one (tendsto_nhds_unique hsum.tendsto_atTop_zero tendsto_const_nhds)

/-- Sharpness witness for `integral_barrierJumpCount_eq`: when `iIndepFun ξ P` is dropped by taking
comonotonic positive steps `ξ i b = if b then 1 else 2` under the uniform measure on `Bool`,
`IsProbabilityMeasure P`, `Measurable`, `IdentDistrib`, and `1 ≤ ξ 0` everywhere all hold, yet the
renewal equation at barrier `n = 3` strictly fails (`3 / 2 ≠ 5 / 4`). -/
theorem not_integral_barrierJumpCount_eq_without_indep_witness :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let ξ : ℕ → Bool → ℕ := fun _ b ↦ if b then 1 else 2
    IsProbabilityMeasure P ∧ (∀ i, Measurable (ξ i)) ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧ (∀ᵐ b ∂P, 1 ≤ ξ 0 b) ∧
      P.real {b | ξ 0 b < 3} * ∫ b, (barrierJumpCount ξ 3 b : ℝ) ∂P ≠
        P.real {b | ξ 0 b < 3} + ∑ k ∈ Finset.Ico 1 3,
          P.real {b | ξ 0 b = k} * ∫ b, (barrierJumpCount ξ (3 - k) b : ℝ) ∂P := by
  intro P ξ
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hmeas : ∀ i, Measurable (ξ i) := fun _ ↦ Measurable.of_discrete
  have hid (i : ℕ) : IdentDistrib (ξ i) (ξ 0) P P := IdentDistrib.refl (hmeas 0).aemeasurable
  have hpos : ∀ᵐ b ∂P, 1 ≤ ξ 0 b := Filter.Eventually.of_forall fun b ↦ by cases b <;> decide
  refine ⟨hprob, hmeas, hid, hpos, ?_⟩
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hint_eval : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (2⁻¹ : ℝ) * f true + (2⁻¹ : ℝ) * f false := by
    intro f
    rw [integral_add_measure ((integrable_dirac (a := true) eNorm_lt_top).smul_measure hne)
      ((integrable_dirac (a := false) eNorm_lt_top).smul_measure hne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hpos_t : ∀ m, 1 ≤ ξ m true := fun _ ↦ le_rfl
  have hM1_t : barrierJumpCount ξ 1 true = 0 := barrierJumpCount_one hpos_t
  have hM2_t : barrierJumpCount ξ 2 true = 1 := by
    rw [barrierJumpCount_eq_one_add_of_first_lt (i := 0) hpos_t (by intro t ht; omega) (by decide)]
    change 1 + barrierJumpCount ξ 1 true = 1; rw [hM1_t]
  have hM3_t : barrierJumpCount ξ 3 true = 2 := by
    rw [barrierJumpCount_eq_one_add_of_first_lt (i := 0) hpos_t (by intro t ht; omega) (by decide)]
    change 1 + barrierJumpCount ξ 2 true = 2; rw [hM2_t]
  have h_false : ∀ n, barrierJumpCount ξ n false = (n - 1) / 2 := fun n ↦ by
    rw [barrierJumpCount_congr (ξ₁ := ξ) (ξ₂ := fun (_ : ℕ) (_ : Bool) ↦ 2) (fun _ ↦ rfl),
      barrierJumpCount_const_two]
  have hP_lt3 : P.real {b | ξ 0 b < 3} = 1 := by
    rw [show {b : Bool | ξ 0 b < 3} = Set.univ by ext b; cases b <;> simp [ξ],
      @probReal_univ _ _ P hprob]
  have hP_eq1 : P.real {b | ξ 0 b = 1} = 2⁻¹ := by
    simp [measureReal_def, P, ξ, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hP_eq2 : P.real {b | ξ 0 b = 2} = 2⁻¹ := by
    simp [measureReal_def, P, ξ, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hsum : (∑ k ∈ Finset.Ico 1 3,
      P.real {b | ξ 0 b = k} * ∫ b, (barrierJumpCount ξ (3 - k) b : ℝ) ∂P) =
      P.real {b | ξ 0 b = 1} * ∫ b, (barrierJumpCount ξ 2 b : ℝ) ∂P +
        P.real {b | ξ 0 b = 2} * ∫ b, (barrierJumpCount ξ 1 b : ℝ) ∂P := by
    rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  rw [hsum, hP_lt3, hP_eq1, hP_eq2, hint_eval, hint_eval, hint_eval, hM1_t, hM2_t, hM3_t,
    h_false 1, h_false 2, h_false 3]; norm_num

end RenewalWitnesses

end ProbabilityTheory

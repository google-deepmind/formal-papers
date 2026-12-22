module

public import PaperLib.Probability.SublinearExpectation.TailBound

import TauCeti.Data.EReal.Operations

/-!
# Axiomatic Subadditive Capacities and Extended Sublinear Expectations

This module develops Choquet–Huber–Peng axiomatic subadditive probabilities (`IsSubadditiveProb`)
and axiomatic extended sublinear expectations (`IsExtendedSublinearExpectation`) taking values in
the extended real line `EReal = [-∞, +∞]`, together with their canonical credal supremum
realizations (`upperProb` and `credalExtendedUpperExpectation`) over nonempty families of
countably additive probability measures.

We establish:
1. **Axiomatic subadditive probabilities (`IsSubadditiveProb`)**: boundary normalization,
   nonemptiness of the sample space, `[0, 1]` bounds, upward supremum continuity, finite and
   countable subadditivity (`ofReal_iUnion_le_tsum`, `iUnion_le_tsum`, `iUnion_eq_zero`),
   quasi-sure events (`IsQuasiSure`) and conjugate lower capacities (`conjLowerCapacity`), credal
   supremum realization via `upperProb` and `lowerProb`, and the axiomatic First Borel–Cantelli
   Lemma (`limsup_eq_zero`, `conjLowerCapacity_liminf_compl_eq_one`).
2. **Axiomatic extended sublinear expectations (`IsExtendedSublinearExpectation`)**: extended
   observables `Ω → EReal` with guarded subadditivity and nonnegative monotone convergence,
   induced subadditive probabilities (`inducedUpperProb`), extended Markov and two-sided
   exponential Chernoff tail bounds (`upperProb_ge_le_div`, `upperProb_gt_le_div`,
   `upperProb_sub_gt_le_exp_mul`, `upperProb_sub_lt_le_exp_mul`), and conjugate extended lower
   expectations (`extendedLowerExpectation`).
3. **Credal extended upper expectations (`credalExtendedUpperExpectation`)**: asymmetric extended
   Lebesgue integration (`extendedIntegral`) on `credalExtendedDom 𝓟`, compatibility with
   nonnegative `lintegral` and Bochner `integral`, verification of all extended sublinear
   expectation axioms, indicator identities recovering `upperProb` and `lowerProb`, and a concrete
   `Bool` Knightian separation witness (`boolDiracCredal`).

## Main declarations

* `ProbabilityTheory.IsSubadditiveProb`, `ProbabilityTheory.IsQuasiSure`,
  `ProbabilityTheory.conjLowerCapacity`: axiomatic subadditive upper capacities, quasi-sure
  events, and conjugate lower capacities.
* `ProbabilityTheory.IsSubadditiveProb.ofReal_iUnion_le_tsum`,
  `ProbabilityTheory.IsSubadditiveProb.iUnion_le_tsum`,
  `ProbabilityTheory.isSubadditiveProb_upperProb`,
  `ProbabilityTheory.conjLowerCapacity_upperProb_eq_lowerProb`,
  `ProbabilityTheory.IsSubadditiveProb.limsup_eq_zero`,
  `ProbabilityTheory.IsSubadditiveProb.conjLowerCapacity_liminf_compl_eq_one`: countable
  subadditivity, credal bridge, and axiomatic First Borel–Cantelli Lemma.
* `ProbabilityTheory.IsExtendedSublinearExpectation`, `ProbabilityTheory.inducedUpperProb`,
  `ProbabilityTheory.extendedLowerExpectation`: axiomatic extended sublinear expectations, induced
  upper probability, and conjugate extended lower expectation.
* `ProbabilityTheory.IsExtendedSublinearExpectation.isSubadditiveProb_inducedUpperProb`,
  `ProbabilityTheory.IsExtendedSublinearExpectation.isSubadditiveProb_of_indicator_eq`,
  `ProbabilityTheory.IsExtendedSublinearExpectation.upperProb_gt_le_div`,
  `ProbabilityTheory.IsExtendedSublinearExpectation.upperProb_sub_gt_le_exp_mul`,
  `ProbabilityTheory.IsExtendedSublinearExpectation.upperProb_sub_lt_le_exp_mul`: induced
  subadditive probability and extended Markov and two-sided Chernoff tail inequalities.
* `ProbabilityTheory.extendedIntegral`, `ProbabilityTheory.credalExtendedDom`,
  `ProbabilityTheory.credalExtendedUpperExpectation`,
  `ProbabilityTheory.isExtendedSublinearExpectation_credalExtendedUpperExpectation`,
  `ProbabilityTheory.credalExtendedUpperExpectation_indicator_one`,
  `ProbabilityTheory.exists_isExtendedSublinearExpectation_strict_gap_bool`: credal extended
  upper expectation and `Bool` Knightian separation witness.

## References

* Nyanga Honda Masasila, István Fazekas, *Strong law of large numbers for $φ$-sub-Gaussian
  random variables under sub-linear expectation spaces*, arXiv:2602.18175 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Axiomatic subadditive probabilities, quasi-sure events, and First Borel–Cantelli -/

section SubadditiveProb
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Axiomatic Choquet–Huber–Peng subadditive probability** (upper capacity) `V : Set Ω → ℝ` on a
measurable space `Ω`: normalized (`V Set.univ = 1`, `V ∅ = 0`), monotone and finitely subadditive
on measurable events, and upward continuous along monotone sequences of measurable events. -/
def IsSubadditiveProb (V : Set Ω → ℝ) : Prop :=
  (V Set.univ = 1 ∧ V ∅ = 0) ∧
  (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V A ≤ V B) ∧
  (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → V (A ∪ B) ≤ V A + V B) ∧
  (∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
    Filter.Tendsto (fun n ↦ V (A n)) Filter.atTop (𝓝 (V (⋃ n, A n))))

/-- Definitional unfolding of `IsSubadditiveProb V`. -/
theorem isSubadditiveProb_def (V : Set Ω → ℝ) :
    IsSubadditiveProb V =
      ((V Set.univ = 1 ∧ V ∅ = 0) ∧
        (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V A ≤ V B) ∧
        (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → V (A ∪ B) ≤ V A + V B) ∧
        (∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
          Filter.Tendsto (fun n ↦ V (A n)) Filter.atTop (𝓝 (V (⋃ n, A n))))) := by rfl

/-- Characterization of `IsSubadditiveProb V` by normalization, monotonicity, finite subadditivity,
and upward monotone continuity on measurable sets. -/
@[simp, grind =] theorem isSubadditiveProb_iff {V : Set Ω → ℝ} :
    IsSubadditiveProb V ↔
      (V Set.univ = 1 ∧ V ∅ = 0) ∧
        (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V A ≤ V B) ∧
        (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → V (A ∪ B) ≤ V A + V B) ∧
        (∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
          Filter.Tendsto (fun n ↦ V (A n)) Filter.atTop (𝓝 (V (⋃ n, A n)))) := by rfl

/-- An axiomatic subadditive probability assigns mass `1` to `Set.univ`. -/
theorem IsSubadditiveProb.univ {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    V Set.univ = 1 := hV.1.1

/-- An axiomatic subadditive probability assigns mass `0` to `∅`. -/
theorem IsSubadditiveProb.empty {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    V ∅ = 0 := hV.1.2

/-- Any measurable space supporting an axiomatic subadditive probability is nonempty. -/
theorem IsSubadditiveProb.nonempty {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    Nonempty Ω := by
  by_contra h
  have heq : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have h1 := hV.univ
  rw [heq, hV.empty] at h1
  exact zero_ne_one h1

/-- Monotonicity of `V` across measurable sets `A ⊆ B`. -/
theorem IsSubadditiveProb.mono {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    V A ≤ V B := hV.2.1 hA hB hAB

/-- Binary subadditivity `V (A ∪ B) ≤ V A + V B` on measurable sets. -/
theorem IsSubadditiveProb.union_le {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    V (A ∪ B) ≤ V A + V B := hV.2.2.1 hA hB

/-- Upward monotone continuity of `V` along an increasing sequence of measurable sets. -/
theorem IsSubadditiveProb.tendsto_iUnion_of_monotone {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n ↦ V (A n)) Filter.atTop (𝓝 (V (⋃ n, A n))) :=
  hV.2.2.2 hA hmono

/-- Every measurable event has nonnegative subadditive probability `0 ≤ V A`. -/
theorem IsSubadditiveProb.nonneg {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) {A : Set Ω}
    (hA : MeasurableSet A) : 0 ≤ V A := by
  rw [← hV.empty]; exact hV.mono MeasurableSet.empty hA (Set.empty_subset A)

/-- Every measurable event has subadditive probability at most `1` (`V A ≤ 1`). -/
theorem IsSubadditiveProb.le_one {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) {A : Set Ω}
    (hA : MeasurableSet A) : V A ≤ 1 := by
  rw [← hV.univ]; exact hV.mono hA MeasurableSet.univ (Set.subset_univ A)

/-- Supremum representation `V (⋃ n, A n) = sSup (range fun n ↦ V (A n))` along measurable
monotone sequences. -/
theorem IsSubadditiveProb.iUnion_eq_sSup_of_monotone {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    V (⋃ n, A n) = sSup (Set.range fun n ↦ V (A n)) := by
  have hmonoV : Monotone (fun n ↦ V (A n)) := fun _ _ hmn ↦ hV.mono (hA _) (hA _) (hmono hmn)
  have hbdd : BddAbove (Set.range fun n ↦ V (A n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hV.le_one (hA n)⟩
  rw [sSup_range]
  exact tendsto_nhds_unique (hV.tendsto_iUnion_of_monotone hA hmono)
    (tendsto_atTop_ciSup hmonoV hbdd)

/-- Finite subadditivity of `V` across a `Finset`-indexed union of measurable sets. -/
theorem IsSubadditiveProb.biUnion_finset_le {ι : Type*} {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    V (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, V (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, hV.empty, Finset.sum_empty,
      le_refl]
  | insert i t hi ih =>
    have hiA : MeasurableSet (A i) := hA i (Finset.mem_insert_self i t)
    have htA : ∀ j ∈ t, MeasurableSet (A j) :=
      fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have htMeas : MeasurableSet (⋃ j ∈ t, A j) := Finset.measurableSet_biUnion t htA
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert hi]
    exact (hV.union_le hiA htMeas).trans (add_le_add le_rfl (ih htA))

/-- **Countable subadditivity in `ℝ≥0∞`**: for any sequence of measurable events `A : ℕ → Set Ω`,
`ENNReal.ofReal (V (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (V (A n))`. -/
theorem IsSubadditiveProb.ofReal_iUnion_le_tsum {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    ENNReal.ofReal (V (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (V (A n)) := by
  let U : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, A k
  have hUmeas : ∀ N, MeasurableSet (U N) :=
    fun N ↦ Finset.measurableSet_biUnion (Finset.range N) fun k _ ↦ hA k
  have hUmono : Monotone U := fun M N hMN ↦
    biUnion_subset_biUnion_left (Finset.range_mono hMN)
  have hUeq : (⋃ N, U N) = ⋃ n, A n := by
    ext ω; simp only [U, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, k, _, hω⟩ ↦ ⟨k, hω⟩, fun ⟨k, hω⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hω⟩⟩
  have ht : Filter.Tendsto (fun N ↦ ENNReal.ofReal (V (U N))) Filter.atTop
      (𝓝 (ENNReal.ofReal (V (⋃ n, A n)))) := by
    rw [← hUeq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hV.tendsto_iUnion_of_monotone hUmeas hUmono)
  refine le_of_tendsto' ht fun N ↦ ?_
  calc ENNReal.ofReal (V (U N))
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, V (A k)) :=
        ENNReal.ofReal_le_ofReal (hV.biUnion_finset_le (Finset.range N) fun k _ ↦ hA k)
    _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (V (A k)) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hV.nonneg (hA k)
    _ ≤ ∑' n, ENNReal.ofReal (V (A n)) :=
        sum_le_tsum (Finset.range N)

/-- **Countable subadditivity in `ℝ`**: for any sequence of measurable events `A : ℕ → Set Ω` with
`Summable (fun n ↦ V (A n))`, `V (⋃ n, A n) ≤ ∑' n, V (A n)`. -/
theorem IsSubadditiveProb.iUnion_le_tsum {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hsum : Summable (fun n ↦ V (A n))) :
    V (⋃ n, A n) ≤ ∑' n, V (A n) := by
  have h := (hV.ofReal_iUnion_le_tsum hA).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hV.nonneg (hA n)) hsum).symm
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n ↦ hV.nonneg (hA n))).mp h

/-- Countable union of polar (`V`-null) measurable events has vanishing subadditive probability. -/
theorem IsSubadditiveProb.iUnion_eq_zero {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hzero : ∀ n, V (A n) = 0) :
    V (⋃ n, A n) = 0 := by
  apply le_antisymm _ (hV.nonneg (MeasurableSet.iUnion hA))
  have hsum : Summable (fun n ↦ V (A n)) := by simp_rw [hzero]; exact summable_zero
  simpa [hzero] using hV.iUnion_le_tsum hA hsum

end SubadditiveProb

section QuasiSureAndConjLowerCapacity

/-- An event `A : Set Ω` is **`V`-quasi-sure** if its complement is `V`-polar (`V Aᶜ = 0`). -/
def IsQuasiSure {Ω : Type*} (V : Set Ω → ℝ) (A : Set Ω) : Prop := V Aᶜ = 0

/-- Definitional unfolding of `IsQuasiSure V A`. -/
theorem isQuasiSure_def {Ω : Type*} (V : Set Ω → ℝ) (A : Set Ω) :
    IsQuasiSure V A = (V Aᶜ = 0) := by rfl

/-- Characterization `IsQuasiSure V A ↔ V Aᶜ = 0`. -/
@[simp, grind =] theorem isQuasiSure_iff {Ω : Type*} {V : Set Ω → ℝ} {A : Set Ω} :
    IsQuasiSure V A ↔ V Aᶜ = 0 := by rfl

/-- **Conjugate lower capacity** `v(A) := 1 - V(Aᶜ)` associated with an upper capacity `V`. -/
def conjLowerCapacity {Ω : Type*} (V : Set Ω → ℝ) (A : Set Ω) : ℝ := 1 - V Aᶜ

/-- Function-level unfolding of `conjLowerCapacity V`. -/
theorem conjLowerCapacity_def {Ω : Type*} (V : Set Ω → ℝ) :
    conjLowerCapacity V = fun A ↦ 1 - V Aᶜ := by rfl

/-- Pointwise evaluation `conjLowerCapacity V A = 1 - V Aᶜ`. -/
@[simp, grind =] theorem conjLowerCapacity_apply {Ω : Type*} (V : Set Ω → ℝ) (A : Set Ω) :
    conjLowerCapacity V A = 1 - V Aᶜ := by rfl

/-- `conjLowerCapacity V A = 1` if and only if `A` is `V`-quasi-sure (`V Aᶜ = 0`). -/
theorem conjLowerCapacity_eq_one_iff {Ω : Type*} {V : Set Ω → ℝ} {A : Set Ω} :
    conjLowerCapacity V A = 1 ↔ V Aᶜ = 0 := by
  rw [conjLowerCapacity_apply, sub_eq_self]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Set.univ` is quasi-sure under any axiomatic subadditive probability. -/
theorem IsSubadditiveProb.isQuasiSure_univ {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    IsQuasiSure V Set.univ := by
  rw [isQuasiSure_iff, compl_univ, hV.empty]

/-- Countable intersections of measurable `V`-quasi-sure events remain `V`-quasi-sure. -/
theorem IsSubadditiveProb.isQuasiSure_iInter {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hqs : ∀ n, IsQuasiSure V (A n)) :
    IsQuasiSure V (⋂ n, A n) := by
  rw [isQuasiSure_iff, compl_iInter]
  exact hV.iUnion_eq_zero (fun n ↦ (hA n).compl) fun n ↦ (isQuasiSure_iff.mp (hqs n))

/-- The conjugate lower capacity of `Set.univ` equals `1`. -/
theorem IsSubadditiveProb.conjLowerCapacity_univ {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    conjLowerCapacity V Set.univ = 1 := by
  rw [conjLowerCapacity_apply, compl_univ, hV.empty, sub_zero]

/-- The conjugate lower capacity of `∅` equals `0`. -/
theorem IsSubadditiveProb.conjLowerCapacity_empty {V : Set Ω → ℝ} (hV : IsSubadditiveProb V) :
    conjLowerCapacity V ∅ = 0 := by
  rw [conjLowerCapacity_apply, compl_empty, hV.univ, sub_self]

/-- Nonnegativity `0 ≤ conjLowerCapacity V A` for measurable events `A`. -/
theorem IsSubadditiveProb.conjLowerCapacity_nonneg {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : Set Ω} (hA : MeasurableSet A) : 0 ≤ conjLowerCapacity V A := by
  rw [conjLowerCapacity_apply, sub_nonneg]; exact hV.le_one hA.compl

/-- Upper bound `conjLowerCapacity V A ≤ 1` for measurable events `A`. -/
theorem IsSubadditiveProb.conjLowerCapacity_le_one {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : Set Ω} (hA : MeasurableSet A) : conjLowerCapacity V A ≤ 1 := by
  rw [conjLowerCapacity_apply, sub_le_self_iff]; exact hV.nonneg hA.compl

/-- Set monotonicity of `conjLowerCapacity V` across measurable events `A ⊆ B`. -/
theorem IsSubadditiveProb.conjLowerCapacity_mono {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    conjLowerCapacity V A ≤ conjLowerCapacity V B := by
  rw [conjLowerCapacity_apply, conjLowerCapacity_apply]
  linarith [hV.mono hB.compl hA.compl (compl_subset_compl.mpr hAB)]

/-- Downward continuity of `conjLowerCapacity V` along decreasing sequences of measurable sets. -/
theorem IsSubadditiveProb.tendsto_conjLowerCapacity_iInter_of_antitone {V : Set Ω → ℝ}
    (hV : IsSubadditiveProb V) {B : ℕ → Set Ω} (hB : ∀ n, MeasurableSet (B n))
    (hanti : Antitone B) :
    Filter.Tendsto (fun n ↦ conjLowerCapacity V (B n)) Filter.atTop
      (𝓝 (conjLowerCapacity V (⋂ n, B n))) := by
  have hmono : Monotone (fun n ↦ (B n)ᶜ) := fun _ _ hmn ↦ compl_subset_compl.mpr (hanti hmn)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hV.tendsto_iUnion_of_monotone (fun n ↦ (hB n).compl) hmono)
  simpa only [conjLowerCapacity_apply, compl_iInter] using ht

/-- **Credal supremum realization**: for any nonempty family `𝓟` of probability measures,
`upperProb 𝓟` is an axiomatic subadditive probability. -/
theorem isSubadditiveProb_upperProb {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    IsSubadditiveProb (upperProb 𝓟) :=
  ⟨⟨upperProb_univ hne hprob, upperProb_empty 𝓟⟩,
    fun _ _ _ _ hAB ↦ upperProb_mono_set hne hprob hAB,
    fun A B _ _ ↦ upperProb_union_le hne hprob A B,
    fun _ _ hmono ↦ tendsto_upperProb_iUnion_of_monotone hne hprob hmono⟩

/-- For any nonempty family `𝓟` of probability measures and measurable event `A`, the conjugate
lower capacity of `upperProb 𝓟` coincides with `lowerProb 𝓟 A`. -/
theorem conjLowerCapacity_upperProb_eq_lowerProb {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {A : Set Ω} (hA : MeasurableSet A) :
    conjLowerCapacity (upperProb 𝓟) A = lowerProb 𝓟 A := by
  rw [conjLowerCapacity_apply, lowerProb_eq_one_sub_upperProb_compl hne hprob hA]

/-- **Axiomatic First Borel–Cantelli Lemma**: if `A : ℕ → Set Ω` is a sequence of measurable events
with `Summable (fun n ↦ V (A n))`, then `V (Filter.limsup A Filter.atTop) = 0`. -/
theorem IsSubadditiveProb.limsup_eq_zero {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hsum : Summable (fun n ↦ V (A n))) :
    V (Filter.limsup A Filter.atTop) = 0 := by
  have hmeasLimsup : MeasurableSet (Filter.limsup A Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA n
  apply le_antisymm _ (hV.nonneg hmeasLimsup)
  have htail : ∀ N : ℕ,
      V (Filter.limsup A Filter.atTop) ≤ ∑' k : ℕ, V (A (k + N)) := fun N ↦ by
    have hsub : Filter.limsup A Filter.atTop ⊆ ⋃ k : ℕ, A (k + N) := fun ω hω ↦ by
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
      obtain ⟨n, hnN, hωn⟩ := hω N
      exact mem_iUnion.mpr ⟨n - N, by rwa [Nat.sub_add_cancel hnN]⟩
    exact (hV.mono hmeasLimsup (MeasurableSet.iUnion fun k ↦ hA (k + N)) hsub).trans
      (hV.iUnion_le_tsum (fun k ↦ hA (k + N)) ((summable_nat_add_iff N).mpr hsum))
  exact ge_of_tendsto (tendsto_sum_nat_add fun n : ℕ ↦ V (A n))
    (Filter.Eventually.of_forall htail)

/-- Conjugate lower-capacity form of the axiomatic First Borel–Cantelli Lemma: under
`Summable (fun n ↦ V (A n))`, `conjLowerCapacity V (Filter.liminf (fun n ↦ (A n)ᶜ) atTop) = 1`. -/
theorem IsSubadditiveProb.conjLowerCapacity_liminf_compl_eq_one {V : Set Ω → ℝ}
    (hV : IsSubadditiveProb V) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hsum : Summable (fun n ↦ V (A n))) :
    conjLowerCapacity V (Filter.liminf (fun n ↦ (A n)ᶜ) Filter.atTop) = 1 := by
  have hcompl : (Filter.liminf (fun n ↦ (A n)ᶜ) Filter.atTop)ᶜ =
      Filter.limsup A Filter.atTop := by
    ext ω
    simp [Filter.mem_liminf_iff_eventually_mem, Filter.mem_limsup_iff_frequently_mem,
      Filter.frequently_atTop, Filter.eventually_atTop]
  rw [conjLowerCapacity_eq_one_iff, hcompl]
  exact hV.limsup_eq_zero hA hsum

/-- Quasi-sure form of the axiomatic First Borel–Cantelli Lemma: `liminf Aᶜ` is `V`-quasi-sure
whenever `∑' n, V (A n)` converges. -/
theorem IsSubadditiveProb.isQuasiSure_liminf_compl {V : Set Ω → ℝ}
    (hV : IsSubadditiveProb V) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hsum : Summable (fun n ↦ V (A n))) :
    IsQuasiSure V (Filter.liminf (fun n ↦ (A n)ᶜ) Filter.atTop) :=
  isQuasiSure_iff.mpr <| conjLowerCapacity_eq_one_iff.mp
    (hV.conjLowerCapacity_liminf_compl_eq_one hA hsum)

end QuasiSureAndConjLowerCapacity

/-! ### 2. Axiomatic extended sublinear expectations and exponential tail inequalities -/

section ExtendedSublinearExpectation
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Axiomatic extended sublinear expectation** `(𝓗, Eh)` on a measurable space `Ω`: `𝓗` contains
all nonnegative measurable `EReal`-valued functions and all real constants, and `Eh` satisfies
monotonicity, constant preservation, guarded subadditivity away from `(⊤, ⊥)` and `(⊥, ⊤)`,
nonnegative real homogeneity, and upward monotone convergence on nonnegative sequences. -/
def IsExtendedSublinearExpectation (𝓗 : Set (Ω → EReal)) (Eh : (Ω → EReal) → EReal) : Prop :=
  (∀ X : Ω → EReal, Measurable X → 0 ≤ X → X ∈ 𝓗) ∧
  (∀ c : ℝ, (fun _ : Ω ↦ (c : EReal)) ∈ 𝓗) ∧
  (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
  (∀ c : ℝ, Eh (fun _ : Ω ↦ (c : EReal)) = (c : EReal)) ∧
  (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X + Y ∈ 𝓗 →
    ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
    Eh (X + Y) ≤ Eh X + Eh Y) ∧
  (∀ ⦃c : ℝ⦄ ⦃X : Ω → EReal⦄, 0 ≤ c → X ∈ 𝓗 →
    (fun ω ↦ (c : EReal) * X ω) ∈ 𝓗 ∧
      Eh (fun ω ↦ (c : EReal) * X ω) = (c : EReal) * Eh X) ∧
  (∀ ⦃X : ℕ → Ω → EReal⦄ ⦃Y : Ω → EReal⦄,
    (∀ n, X n ∈ 𝓗) → Y ∈ 𝓗 → 0 ≤ X 0 → Monotone X →
    (∀ ω, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (Y ω))) →
    Filter.Tendsto (fun n ↦ Eh (X n)) Filter.atTop (𝓝 (Eh Y)))

/-- Definitional unfolding of `IsExtendedSublinearExpectation 𝓗 Eh`. -/
theorem isExtendedSublinearExpectation_def (𝓗 : Set (Ω → EReal)) (Eh : (Ω → EReal) → EReal) :
    IsExtendedSublinearExpectation 𝓗 Eh =
      ((∀ X : Ω → EReal, Measurable X → 0 ≤ X → X ∈ 𝓗) ∧
        (∀ c : ℝ, (fun _ : Ω ↦ (c : EReal)) ∈ 𝓗) ∧
        (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
        (∀ c : ℝ, Eh (fun _ : Ω ↦ (c : EReal)) = (c : EReal)) ∧
        (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X + Y ∈ 𝓗 →
          ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
          Eh (X + Y) ≤ Eh X + Eh Y) ∧
        (∀ ⦃c : ℝ⦄ ⦃X : Ω → EReal⦄, 0 ≤ c → X ∈ 𝓗 →
          (fun ω ↦ (c : EReal) * X ω) ∈ 𝓗 ∧
            Eh (fun ω ↦ (c : EReal) * X ω) = (c : EReal) * Eh X) ∧
        (∀ ⦃X : ℕ → Ω → EReal⦄ ⦃Y : Ω → EReal⦄,
          (∀ n, X n ∈ 𝓗) → Y ∈ 𝓗 → 0 ≤ X 0 → Monotone X →
          (∀ ω, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (Y ω))) →
          Filter.Tendsto (fun n ↦ Eh (X n)) Filter.atTop (𝓝 (Eh Y)))) := by rfl

/-- Characterization of `IsExtendedSublinearExpectation 𝓗 Eh`. -/
@[simp, grind =] theorem isExtendedSublinearExpectation_iff {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} :
    IsExtendedSublinearExpectation 𝓗 Eh ↔
      (∀ X : Ω → EReal, Measurable X → 0 ≤ X → X ∈ 𝓗) ∧
        (∀ c : ℝ, (fun _ : Ω ↦ (c : EReal)) ∈ 𝓗) ∧
        (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → Eh X ≤ Eh Y) ∧
        (∀ c : ℝ, Eh (fun _ : Ω ↦ (c : EReal)) = (c : EReal)) ∧
        (∀ ⦃X Y : Ω → EReal⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X + Y ∈ 𝓗 →
          ¬ (Eh X = ⊤ ∧ Eh Y = ⊥) → ¬ (Eh X = ⊥ ∧ Eh Y = ⊤) →
          Eh (X + Y) ≤ Eh X + Eh Y) ∧
        (∀ ⦃c : ℝ⦄ ⦃X : Ω → EReal⦄, 0 ≤ c → X ∈ 𝓗 →
          (fun ω ↦ (c : EReal) * X ω) ∈ 𝓗 ∧
            Eh (fun ω ↦ (c : EReal) * X ω) = (c : EReal) * Eh X) ∧
        (∀ ⦃X : ℕ → Ω → EReal⦄ ⦃Y : Ω → EReal⦄,
          (∀ n, X n ∈ 𝓗) → Y ∈ 𝓗 → 0 ≤ X 0 → Monotone X →
          (∀ ω, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (Y ω))) →
          Filter.Tendsto (fun n ↦ Eh (X n)) Filter.atTop (𝓝 (Eh Y))) := by rfl

/-- Every nonnegative measurable `EReal`-valued function belongs to `𝓗`. -/
theorem IsExtendedSublinearExpectation.nonneg_mem {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {X : Ω → EReal}
    (hmeas : Measurable X) (hX : 0 ≤ X) : X ∈ 𝓗 :=
  hEh.1 X hmeas hX

/-- Every real constant function `fun _ ↦ (c : EReal)` belongs to `𝓗`. -/
theorem IsExtendedSublinearExpectation.const_mem {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) (c : ℝ) :
    (fun _ : Ω ↦ (c : EReal)) ∈ 𝓗 :=
  hEh.2.1 c

/-- The zero observable `(0 : Ω → EReal)` belongs to `𝓗`. -/
theorem IsExtendedSublinearExpectation.zero_mem {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    (0 : Ω → EReal) ∈ 𝓗 := by
  rw [Pi.zero_def]; simpa using hEh.const_mem 0

/-- The unit observable `(1 : Ω → EReal)` belongs to `𝓗`. -/
theorem IsExtendedSublinearExpectation.one_mem {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    (1 : Ω → EReal) ∈ 𝓗 := by
  rw [Pi.one_def]; simpa using hEh.const_mem 1

/-- Pointwise monotonicity of `Eh` on `𝓗`. -/
theorem IsExtendedSublinearExpectation.mono {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {X Y : Ω → EReal}
    (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hXY : X ≤ Y) : Eh X ≤ Eh Y :=
  hEh.2.2.1 hX hY hXY

/-- Constant preservation `Eh (fun _ ↦ (c : EReal)) = (c : EReal)`. -/
theorem IsExtendedSublinearExpectation.map_const {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) (c : ℝ) :
    Eh (fun _ : Ω ↦ (c : EReal)) = (c : EReal) :=
  hEh.2.2.2.1 c

/-- Ground normalization `Eh 0 = 0`. -/
theorem IsExtendedSublinearExpectation.map_zero {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    Eh 0 = 0 := by
  rw [Pi.zero_def]; simpa using hEh.map_const 0

/-- Unit normalization `Eh 1 = 1`. -/
theorem IsExtendedSublinearExpectation.map_one {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    Eh 1 = 1 := by
  rw [Pi.one_def]; simpa using hEh.map_const 1

/-- Guarded subadditivity `Eh (X + Y) ≤ Eh X + Eh Y` away from `(⊤, ⊥)` and `(⊥, ⊤)`. -/
theorem IsExtendedSublinearExpectation.map_add_le {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {X Y : Ω → EReal}
    (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hXY : X + Y ∈ 𝓗)
    (htb : ¬ (Eh X = ⊤ ∧ Eh Y = ⊥)) (hbt : ¬ (Eh X = ⊥ ∧ Eh Y = ⊤)) :
    Eh (X + Y) ≤ Eh X + Eh Y :=
  hEh.2.2.2.2.1 hX hY hXY htb hbt

/-- Domain closure of `𝓗` under nonnegative real scaling. -/
theorem IsExtendedSublinearExpectation.smul_mem_of_nonneg {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → EReal} (hX : X ∈ 𝓗) : (fun ω ↦ (c : EReal) * X ω) ∈ 𝓗 :=
  (hEh.2.2.2.2.2.1 hc hX).1

/-- Nonnegative real positive homogeneity `Eh (fun ω ↦ (c : EReal) * X ω) = (c : EReal) * Eh X`. -/
theorem IsExtendedSublinearExpectation.map_smul_of_nonneg {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → EReal} (hX : X ∈ 𝓗) :
    Eh (fun ω ↦ (c : EReal) * X ω) = (c : EReal) * Eh X :=
  (hEh.2.2.2.2.2.1 hc hX).2

/-- Monotone upward convergence of `Eh` along nonnegative increasing sequences in `𝓗`. -/
theorem IsExtendedSublinearExpectation.tendsto_of_monotone {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    {X : ℕ → Ω → EReal} {Y : Ω → EReal} (hX : ∀ n, X n ∈ 𝓗) (hY : Y ∈ 𝓗)
    (hX0 : 0 ≤ X 0) (hmono : Monotone X)
    (htend : ∀ ω, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (𝓝 (Y ω))) :
    Filter.Tendsto (fun n ↦ Eh (X n)) Filter.atTop (𝓝 (Eh Y)) :=
  hEh.2.2.2.2.2.2 hX hY hX0 hmono htend

/-- Nonnegativity `0 ≤ Eh X` for every `X ∈ 𝓗` with `0 ≤ X`. -/
theorem IsExtendedSublinearExpectation.nonneg_of_nonneg {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {X : Ω → EReal}
    (hX : X ∈ 𝓗) (hX0 : 0 ≤ X) : 0 ≤ Eh X := by
  rw [← hEh.map_zero]; exact hEh.mono hEh.zero_mem hX hX0

end ExtendedSublinearExpectation

section InducedProbAndTailBounds

/-- **Induced upper probability** `V_Eh(A) := (Eh (A.indicator 1)).toReal` associated with an
extended expectation `Eh`. -/
noncomputable def inducedUpperProb {Ω : Type*} (Eh : (Ω → EReal) → EReal) (A : Set Ω) : ℝ :=
  (Eh (A.indicator (1 : Ω → EReal))).toReal

/-- Function-level unfolding of `inducedUpperProb Eh`. -/
theorem inducedUpperProb_def {Ω : Type*} (Eh : (Ω → EReal) → EReal) :
    inducedUpperProb Eh = fun A ↦ (Eh (A.indicator (1 : Ω → EReal))).toReal := by rfl

/-- Pointwise evaluation `inducedUpperProb Eh A = (Eh (A.indicator 1)).toReal`. -/
@[simp, grind =] theorem inducedUpperProb_apply {Ω : Type*} (Eh : (Ω → EReal) → EReal)
    (A : Set Ω) :
    inducedUpperProb Eh A = (Eh (A.indicator (1 : Ω → EReal))).toReal := by rfl

/-- **Conjugate extended lower expectation** `ℰ(X) := -Eh (-X)` on `Ω → EReal`. -/
noncomputable def extendedLowerExpectation {Ω : Type*} (Eh : (Ω → EReal) → EReal)
    (X : Ω → EReal) : EReal :=
  -Eh (-X)

/-- Function-level unfolding of `extendedLowerExpectation Eh`. -/
theorem extendedLowerExpectation_def {Ω : Type*} (Eh : (Ω → EReal) → EReal) :
    extendedLowerExpectation Eh = fun X ↦ -Eh (-X) := by rfl

/-- Pointwise evaluation `extendedLowerExpectation Eh X = -Eh (-X)`. -/
@[simp, grind =] theorem extendedLowerExpectation_apply {Ω : Type*} (Eh : (Ω → EReal) → EReal)
    (X : Ω → EReal) :
    extendedLowerExpectation Eh X = -Eh (-X) := by rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every measurable indicator `A.indicator (1 : Ω → EReal)` belongs to `𝓗`. -/
theorem IsExtendedSublinearExpectation.indicator_one_mem {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {A : Set Ω}
    (hA : MeasurableSet A) : A.indicator (1 : Ω → EReal) ∈ 𝓗 :=
  hEh.nonneg_mem (measurable_const.indicator hA) fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- On any measurable event `A`, `Eh (A.indicator 1)` is finite and equals
`(inducedUpperProb Eh A : EReal)`. -/
theorem IsExtendedSublinearExpectation.coe_inducedUpperProb {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {A : Set Ω}
    (hA : MeasurableSet A) :
    (inducedUpperProb Eh A : EReal) = Eh (A.indicator (1 : Ω → EReal)) := by
  have hmem := hEh.indicator_one_mem hA
  have h0 : 0 ≤ Eh (A.indicator (1 : Ω → EReal)) :=
    hEh.nonneg_of_nonneg hmem fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have h1 : Eh (A.indicator (1 : Ω → EReal)) ≤ 1 := by
    rw [← hEh.map_one]
    exact hEh.mono hmem hEh.one_mem fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
  have hne_bot : Eh (A.indicator (1 : Ω → EReal)) ≠ ⊥ :=
    (EReal.bot_lt_coe 0).trans_le h0 |>.ne'
  have hne_top : Eh (A.indicator (1 : Ω → EReal)) ≠ ⊤ :=
    h1.trans_lt (EReal.coe_lt_top 1) |>.ne
  rw [inducedUpperProb_apply, EReal.coe_toReal hne_top hne_bot]

/-- Any set function `V` satisfying `(V A : EReal) = Eh (A.indicator 1)` on measurable events
agrees with `inducedUpperProb Eh` on all measurable events. -/
theorem IsExtendedSublinearExpectation.eq_inducedUpperProb_of_indicator_eq {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {A : Set Ω} (hA : MeasurableSet A) :
    V A = inducedUpperProb Eh A :=
  EReal.coe_eq_coe_iff.mp ((hVE hA).trans (hEh.coe_inducedUpperProb hA).symm)

/-- **Induced subadditive probability from indicator compatibility**: if `Eh` is an extended
sublinear expectation and `(V A : EReal) = Eh (A.indicator 1)` for all measurable `A`, then `V` is
an axiomatic subadditive probability. -/
theorem IsExtendedSublinearExpectation.isSubadditiveProb_of_indicator_eq {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal))) :
    IsSubadditiveProb V := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply EReal.coe_eq_coe_iff.mp
    rw [hVE MeasurableSet.univ, Set.indicator_univ, hEh.map_one, EReal.coe_one]
  · apply EReal.coe_eq_coe_iff.mp
    rw [hVE MeasurableSet.empty, Set.indicator_empty, ← Pi.zero_def, hEh.map_zero, EReal.coe_zero]
  · intro A B hA hB hAB
    apply EReal.coe_le_coe_iff.mp
    rw [hVE hA, hVE hB]
    exact hEh.mono (hEh.indicator_one_mem hA) (hEh.indicator_one_mem hB)
      (Set.indicator_le_indicator_of_subset hAB fun _ ↦ zero_le_one)
  · intro A B hA hB
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add]
    calc (V (A ∪ B) : EReal)
        = Eh ((A ∪ B).indicator (1 : Ω → EReal)) := hVE (hA.union hB)
      _ ≤ Eh (A.indicator (1 : Ω → EReal) + B.indicator (1 : Ω → EReal)) := by
          refine hEh.mono (hEh.indicator_one_mem (hA.union hB))
            (hEh.nonneg_mem ((measurable_const.indicator hA).add (measurable_const.indicator hB))
              fun ω ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
            fun ω ↦ ?_
          by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
            simp [hωA, hωB, ← EReal.coe_one, ← EReal.coe_add]
      _ ≤ Eh (A.indicator (1 : Ω → EReal)) + Eh (B.indicator (1 : Ω → EReal)) := by
          refine hEh.map_add_le (hEh.indicator_one_mem hA) (hEh.indicator_one_mem hB)
            (hEh.nonneg_mem ((measurable_const.indicator hA).add (measurable_const.indicator hB))
              fun ω ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)) ?_ ?_
          · rw [← hVE hA]; exact fun h ↦ EReal.coe_ne_top (V A) h.1
          · rw [← hVE hB]; exact fun h ↦ EReal.coe_ne_top (V B) h.2
      _ = (V A : EReal) + (V B : EReal) := by rw [hVE hA, hVE hB]
  · intro A hA hmono
    let X : ℕ → Ω → EReal := fun n ↦ (A n).indicator (1 : Ω → EReal)
    let Y : Ω → EReal := (⋃ n, A n).indicator (1 : Ω → EReal)
    have ht : Filter.Tendsto (fun n ↦ Eh (X n)) Filter.atTop (𝓝 (Eh Y)) := by
      refine hEh.tendsto_of_monotone (fun n ↦ hEh.indicator_one_mem (hA n))
        (hEh.indicator_one_mem (MeasurableSet.iUnion hA))
        (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (fun m n hmn ↦ Set.indicator_le_indicator_of_subset (hmono hmn) fun _ ↦ zero_le_one)
        fun ω ↦ ?_
      by_cases hω : ω ∈ ⋃ n, A n
      · obtain ⟨N, hωN⟩ := mem_iUnion.mp hω
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        simp [X, Y, hω, hmono hn hωN]
      · simp [X, Y, hω, show ∀ n, ω ∉ A n from fun n hn ↦ hω (mem_iUnion.mpr ⟨n, hn⟩)]
    have hfun : (fun n ↦ Eh (X n)) = fun n ↦ (V (A n) : EReal) :=
      funext fun n ↦ (hVE (hA n)).symm
    rw [hfun, ← hVE (MeasurableSet.iUnion hA)] at ht
    exact EReal.tendsto_coe.mp ht

/-- **Induced subadditive probability**: for every extended sublinear expectation `Eh`,
`inducedUpperProb Eh` is an axiomatic subadditive probability. -/
theorem IsExtendedSublinearExpectation.isSubadditiveProb_inducedUpperProb {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    IsSubadditiveProb (inducedUpperProb Eh) :=
  hEh.isSubadditiveProb_of_indicator_eq fun _ hA ↦ hEh.coe_inducedUpperProb hA

/-- **Extended Markov inequality (`≥` form)**: if `Y : Ω → ℝ` is nonnegative measurable with
`Eh Y ≤ B` and `0 < t`, then `V {ω | t ≤ Y ω} ≤ B / t`. -/
theorem IsExtendedSublinearExpectation.upperProb_ge_le_div {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {t B : ℝ} (ht : 0 < t)
    (hB : Eh (fun ω ↦ (Y ω : EReal)) ≤ (B : EReal)) :
    V {ω | t ≤ Y ω} ≤ B / t := by
  set A : Set Ω := {ω | t ≤ Y ω}
  have hA : MeasurableSet A := hY measurableSet_Ici
  have hIA : A.indicator (1 : Ω → EReal) ∈ 𝓗 := hEh.indicator_one_mem hA
  have hYmem : (fun ω ↦ (Y ω : EReal)) ∈ 𝓗 :=
    hEh.nonneg_mem hY.coe_real_ereal fun ω ↦ EReal.coe_nonneg.mpr (hY0 ω)
  have hle : (fun ω ↦ (t : EReal) * A.indicator (1 : Ω → EReal) ω) ≤ fun ω ↦ (Y ω : EReal) := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact EReal.coe_le_coe_iff.mpr hω
    · simp only [Set.indicator_of_notMem hω, mul_zero]
      exact EReal.coe_nonneg.mpr (hY0 ω)
  have hmul : ((t * V A : ℝ) : EReal) ≤ (B : EReal) := by
    calc ((t * V A : ℝ) : EReal)
        = (t : EReal) * Eh (A.indicator (1 : Ω → EReal)) := by rw [EReal.coe_mul, hVE hA]
      _ = Eh (fun ω ↦ (t : EReal) * A.indicator (1 : Ω → EReal) ω) :=
          (hEh.map_smul_of_nonneg ht.le hIA).symm
      _ ≤ Eh (fun ω ↦ (Y ω : EReal)) :=
          hEh.mono (hEh.smul_mem_of_nonneg ht.le hIA) hYmem hle
      _ ≤ (B : EReal) := hB
  exact (le_div_iff₀' ht).mpr (EReal.coe_le_coe_iff.mp hmul)

/-- **Extended Markov inequality (`>` form)**: if `Y : Ω → ℝ` is nonnegative measurable with
`Eh Y ≤ B` and `0 < t`, then `V {ω | t < Y ω} ≤ B / t`. -/
theorem IsExtendedSublinearExpectation.upperProb_gt_le_div {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {t B : ℝ} (ht : 0 < t)
    (hB : Eh (fun ω ↦ (Y ω : EReal)) ≤ (B : EReal)) :
    V {ω | t < Y ω} ≤ B / t :=
  ((hEh.isSubadditiveProb_of_indicator_eq hVE).mono (hY measurableSet_Ioi) (hY measurableSet_Ici)
    fun _ h ↦ h.le).trans (hEh.upperProb_ge_le_div hVE hY hY0 ht hB)

/-- **Extended upper exponential Chernoff tail bound**: for measurable `ξ : Ω → ℝ`, `0 < lam`, and
`Eh (exp (lam * (ξ - m))) ≤ B`, one has `V {ω | ε < ξ ω - m} ≤ exp (-lam * ε) * B`. -/
theorem IsExtendedSublinearExpectation.upperProb_sub_gt_le_exp_mul {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {m ε lam B : ℝ} (hlam : 0 < lam)
    (hB : Eh (fun ω ↦ (Real.exp (lam * (ξ ω - m)) : EReal)) ≤ (B : EReal)) :
    V {ω | ε < ξ ω - m} ≤ Real.exp (-lam * ε) * B := by
  have hset : {ω | ε < ξ ω - m} = {ω | Real.exp (lam * ε) < Real.exp (lam * (ξ ω - m))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Real.exp_lt_exp]
    exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hlam, fun h ↦ lt_of_mul_lt_mul_left h hlam.le⟩
  rw [hset]
  have hmarkov := hEh.upperProb_gt_le_div hVE
    (((hξ.sub measurable_const).const_mul lam).exp)
    (fun ω ↦ (Real.exp_pos _).le) (Real.exp_pos (lam * ε)) hB
  calc V {ω | Real.exp (lam * ε) < Real.exp (lam * (ξ ω - m))}
      ≤ B / Real.exp (lam * ε) := hmarkov
    _ = Real.exp (-lam * ε) * B := by rw [div_eq_inv_mul, ← Real.exp_neg, neg_mul]

/-- **Extended lower exponential Chernoff tail bound**: for measurable `ξ : Ω → ℝ`, `lam < 0`, and
`Eh (exp (lam * (ξ - m))) ≤ B`, one has `V {ω | ξ ω - m < ε} ≤ exp (-lam * ε) * B`. -/
theorem IsExtendedSublinearExpectation.upperProb_sub_lt_le_exp_mul {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {m ε lam B : ℝ} (hlam : lam < 0)
    (hB : Eh (fun ω ↦ (Real.exp (lam * (ξ ω - m)) : EReal)) ≤ (B : EReal)) :
    V {ω | ξ ω - m < ε} ≤ Real.exp (-lam * ε) * B := by
  have hset : {ω | ξ ω - m < ε} = {ω | -ε < (fun z ↦ -ξ z) ω - (-m)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hexp : (fun ω ↦ (Real.exp ((-lam) * ((fun z ↦ -ξ z) ω - (-m))) : EReal)) =
      fun ω ↦ (Real.exp (lam * (ξ ω - m)) : EReal) := by
    ext ω; congr 2; ring
  have hξneg : Measurable (fun z ↦ -ξ z) := hξ.neg
  have h := hEh.upperProb_sub_gt_le_exp_mul hVE hξneg (neg_pos.mpr hlam)
    (m := -m) (ε := -ε) (by rwa [hexp])
  have hmul : -(-lam) * (-ε) = -lam * ε := by ring
  rwa [hset, ← hmul]

/-- **Conjugate lower bound on real observables**: if both `fun ω ↦ (ξ ω : EReal)` and
`fun ω ↦ (-ξ ω : EReal)` lie in `𝓗`, then `extendedLowerExpectation Eh ξ ≤ Eh ξ`. -/
theorem IsExtendedSublinearExpectation.extendedLowerExpectation_le_of_real {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {ξ : Ω → ℝ}
    (hξ : (fun ω ↦ (ξ ω : EReal)) ∈ 𝓗) (hneg : (fun ω ↦ (-ξ ω : EReal)) ∈ 𝓗) :
    extendedLowerExpectation Eh (fun ω ↦ (ξ ω : EReal)) ≤ Eh (fun ω ↦ (ξ ω : EReal)) := by
  have hneg_eq : -(fun ω ↦ (ξ ω : EReal)) = fun ω ↦ (-ξ ω : EReal) := by
    ext ω; simp
  rw [extendedLowerExpectation_apply, hneg_eq]
  set a : EReal := Eh (fun ω ↦ (ξ ω : EReal))
  set b : EReal := Eh (fun ω ↦ (-ξ ω : EReal))
  by_cases ha : a = ⊤
  · rw [ha]; exact le_top
  by_cases hb : b = ⊤
  · rw [hb, EReal.neg_top]; exact bot_le
  have hsum_zero : (fun ω ↦ (ξ ω : EReal)) + (fun ω ↦ (-ξ ω : EReal)) = (0 : Ω → EReal) := by
    ext ω; change (ξ ω : EReal) + ((-ξ ω : ℝ) : EReal) = 0
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  have h0 : (0 : EReal) ≤ a + b := by
    calc (0 : EReal)
        = Eh ((fun ω ↦ (ξ ω : EReal)) + (fun ω ↦ (-ξ ω : EReal))) := by
          rw [hsum_zero, hEh.map_zero]
      _ ≤ a + b := hEh.map_add_le hξ hneg (hsum_zero ▸ hEh.zero_mem)
          (fun h ↦ ha h.1) (fun h ↦ hb h.2)
  generalize ha_eq : a = a' at ha h0 ⊢
  generalize hb_eq : b = b' at hb h0 ⊢
  have ha_bot : a' ≠ ⊥ := fun h ↦ by simp [h, EReal.bot_add] at h0
  have hb_bot : b' ≠ ⊥ := fun h ↦ by simp [h, EReal.add_bot] at h0
  lift a' to ℝ using ⟨ha, ha_bot⟩
  lift b' to ℝ using ⟨hb, hb_bot⟩
  rw [← EReal.coe_add, EReal.coe_nonneg] at h0
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

end InducedProbAndTailBounds

/-! ### 3. Credal supremum extended sublinear expectation and `Bool` Knightian separation -/

section CredalExtendedExpectation
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Extended measure integral** `∫⁻ X⁺ ∂Q - ∫⁻ (-X)⁺ ∂Q` of `X : Ω → EReal` in `EReal`. -/
noncomputable def extendedIntegral (Q : Measure Ω) (X : Ω → EReal) : EReal :=
  ((∫⁻ ω, (X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, (-X ω).toENNReal ∂Q : ℝ≥0∞) : EReal)

/-- Function-level unfolding of `extendedIntegral Q`. -/
theorem extendedIntegral_def (Q : Measure Ω) :
    extendedIntegral Q = fun X ↦
      ((∫⁻ ω, (X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) := by rfl

/-- Pointwise evaluation of `extendedIntegral Q X`. -/
@[simp, grind =] theorem extendedIntegral_apply (Q : Measure Ω) (X : Ω → EReal) :
    extendedIntegral Q X =
      ((∫⁻ ω, (X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) := by rfl

/-- **Credal extended domain** of measurable `EReal`-valued observables bounded away from `⊥` whose
negative part has finite `Q`-lintegral for every `Q ∈ 𝓟`. -/
def credalExtendedDom (𝓟 : Set (Measure Ω)) : Set (Ω → EReal) :=
  {X | Measurable X ∧ (∀ ω, X ω ≠ ⊥) ∧ ∀ Q ∈ 𝓟, (∫⁻ ω, (-X ω).toENNReal ∂Q) < ⊤}

/-- Definitional unfolding of `credalExtendedDom 𝓟`. -/
theorem credalExtendedDom_def (𝓟 : Set (Measure Ω)) :
    credalExtendedDom 𝓟 =
      {X | Measurable X ∧ (∀ ω, X ω ≠ ⊥) ∧ ∀ Q ∈ 𝓟, (∫⁻ ω, (-X ω).toENNReal ∂Q) < ⊤} := by rfl

/-- Membership characterization for `credalExtendedDom 𝓟`. -/
@[simp, grind =] theorem mem_credalExtendedDom_iff {𝓟 : Set (Measure Ω)} {X : Ω → EReal} :
    X ∈ credalExtendedDom 𝓟 ↔
      Measurable X ∧ (∀ ω, X ω ≠ ⊥) ∧ ∀ Q ∈ 𝓟, (∫⁻ ω, (-X ω).toENNReal ∂Q) < ⊤ := by rfl

/-- **Credal extended upper expectation** `⨆ Q ∈ 𝓟, extendedIntegral Q X` in `EReal`. -/
noncomputable def credalExtendedUpperExpectation (𝓟 : Set (Measure Ω)) (X : Ω → EReal) : EReal :=
  ⨆ Q ∈ 𝓟, extendedIntegral Q X

/-- Function-level unfolding of `credalExtendedUpperExpectation 𝓟`. -/
theorem credalExtendedUpperExpectation_def (𝓟 : Set (Measure Ω)) :
    credalExtendedUpperExpectation 𝓟 = fun X ↦ ⨆ Q ∈ 𝓟, extendedIntegral Q X := by rfl

/-- Pointwise evaluation `credalExtendedUpperExpectation 𝓟 X = ⨆ Q ∈ 𝓟, extendedIntegral Q X`. -/
@[simp, grind =] theorem credalExtendedUpperExpectation_apply (𝓟 : Set (Measure Ω))
    (X : Ω → EReal) :
    credalExtendedUpperExpectation 𝓟 X = ⨆ Q ∈ 𝓟, extendedIntegral Q X := by rfl

/-- On nonnegative `X : Ω → EReal`, `extendedIntegral Q X` reduces to the coerced `lintegral`. -/
theorem extendedIntegral_of_nonneg {Q : Measure Ω} {X : Ω → EReal} (hX : ∀ ω, 0 ≤ X ω) :
    extendedIntegral Q X = ((∫⁻ ω, (X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) := by
  have hneg : ∀ ω, (-X ω).toENNReal = 0 :=
    fun ω ↦ EReal.toENNReal_of_nonpos (by simpa using EReal.neg_le_neg_iff.mpr (hX ω))
  simp [extendedIntegral_apply, hneg]

/-- On `Q`-integrable real functions `f : Ω → ℝ`, `extendedIntegral Q` agrees with the Bochner
integral `∫ ω, f ω ∂Q`. -/
theorem extendedIntegral_coe_of_integrable {Q : Measure Ω} {f : Ω → ℝ} (hf : Integrable f Q) :
    extendedIntegral Q (fun ω ↦ (f ω : EReal)) = ((∫ ω, f ω ∂Q : ℝ) : EReal) := by
  have hpos_lt : (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q) < ⊤ :=
    (lintegral_mono fun ω ↦ Real.ofReal_le_eNorm (f ω)).trans_lt hf.hasFiniteIntegral
  have hneg_lt : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂Q) < ⊤ :=
    (lintegral_mono fun ω ↦ Real.ofReal_le_eNorm (-f ω)).trans_lt hf.neg.hasFiniteIntegral
  rw [extendedIntegral_apply]
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [← EReal.coe_ennreal_toReal hpos_lt.ne, ← EReal.coe_ennreal_toReal hneg_lt.ne,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

/-- On nonnegative `X : Ω → EReal`, `credalExtendedUpperExpectation 𝓟 X` is the supremum of coerced
Lebesgue integrals across `Q ∈ 𝓟`. -/
theorem credalExtendedUpperExpectation_of_nonneg {𝓟 : Set (Measure Ω)} {X : Ω → EReal}
    (hX : ∀ ω, 0 ≤ X ω) :
    credalExtendedUpperExpectation 𝓟 X =
      ⨆ Q ∈ 𝓟, ((∫⁻ ω, (X ω).toENNReal ∂Q : ℝ≥0∞) : EReal) := by
  simp_rw [credalExtendedUpperExpectation_apply, extendedIntegral_of_nonneg hX]

private lemma toENNReal_neg_add_le_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (-(a + b)).toENNReal ≤ (-a).toENNReal + (-b).toENNReal := by
  induction a with
  | bot => exact (ha rfl).elim
  | top => simp [EReal.top_add_of_ne_bot hb]
  | coe r =>
    induction b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rw [_root_.neg_add]
      exact ENNReal.ofReal_add_le

private lemma toENNReal_add_balance_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (a + b).toENNReal + (-a).toENNReal + (-b).toENNReal =
      a.toENNReal + b.toENNReal + (-(a + b)).toENNReal := by
  induction a with
  | bot => exact (ha rfl).elim
  | top => simp [EReal.top_add_of_ne_bot hb]
  | coe r =>
    induction b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      have hreal : max (r + s) 0 + max (-r) 0 + max (-s) 0 =
          max r 0 + max s 0 + max (-(r + s)) 0 := by
        have h1 : max (r + s) 0 - max (-(r + s)) 0 = r + s := max_zero_sub_eq_self (r + s)
        have h2 : max r 0 - max (-r) 0 = r := max_zero_sub_eq_self r
        have h3 : max s 0 - max (-s) 0 = s := max_zero_sub_eq_self s
        linarith
      simp only [ENNReal.ofReal]
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
      congr 1
      ext
      simp only [NNReal.coe_add]
      exact hreal

/-- `credalExtendedDom 𝓟` is closed under pointwise addition. -/
theorem add_mem_credalExtendedDom {𝓟 : Set (Measure Ω)} {X Y : Ω → EReal}
    (hX : X ∈ credalExtendedDom 𝓟) (hY : Y ∈ credalExtendedDom 𝓟) :
    X + Y ∈ credalExtendedDom 𝓟 := by
  rcases mem_credalExtendedDom_iff.mp hX with ⟨hXm, hXb, hXi⟩
  rcases mem_credalExtendedDom_iff.mp hY with ⟨hYm, hYb, hYi⟩
  refine mem_credalExtendedDom_iff.mpr ⟨hXm.add hYm,
    fun ω ↦ EReal.add_ne_bot_iff.mpr ⟨hXb ω, hYb ω⟩, fun Q hQ ↦ ?_⟩
  calc (∫⁻ ω, (-(X ω + Y ω)).toENNReal ∂Q)
      ≤ ∫⁻ ω, ((-X ω).toENNReal + (-Y ω).toENNReal) ∂Q :=
        lintegral_mono fun ω ↦ toENNReal_neg_add_le_of_ne_bot (hXb ω) (hYb ω)
    _ = (∫⁻ ω, (-X ω).toENNReal ∂Q) + (∫⁻ ω, (-Y ω).toENNReal ∂Q) :=
        lintegral_add_left (by fun_prop) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hXi Q hQ, hYi Q hQ⟩

/-- Additivity `extendedIntegral Q (X + Y) = extendedIntegral Q X + extendedIntegral Q Y` for
`X, Y ∈ credalExtendedDom 𝓟` and `Q ∈ 𝓟`. -/
theorem extendedIntegral_add {𝓟 : Set (Measure Ω)} {X Y : Ω → EReal}
    (hX : X ∈ credalExtendedDom 𝓟) (hY : Y ∈ credalExtendedDom 𝓟) {Q : Measure Ω} (hQ : Q ∈ 𝓟) :
    extendedIntegral Q (X + Y) = extendedIntegral Q X + extendedIntegral Q Y := by
  have hXY := add_mem_credalExtendedDom hX hY
  rcases mem_credalExtendedDom_iff.mp hX with ⟨hXm, hXb, hXi⟩
  rcases mem_credalExtendedDom_iff.mp hY with ⟨hYm, hYb, hYi⟩
  rcases mem_credalExtendedDom_iff.mp hXY with ⟨hXYm, -, hXYi⟩
  set px : ℝ≥0∞ := ∫⁻ ω, (X ω).toENNReal ∂Q
  set py : ℝ≥0∞ := ∫⁻ ω, (Y ω).toENNReal ∂Q
  set pxy : ℝ≥0∞ := ∫⁻ ω, (X ω + Y ω).toENNReal ∂Q
  set nx : ℝ≥0∞ := ∫⁻ ω, (-X ω).toENNReal ∂Q
  set ny : ℝ≥0∞ := ∫⁻ ω, (-Y ω).toENNReal ∂Q
  set nxy : ℝ≥0∞ := ∫⁻ ω, (-(X ω + Y ω)).toENNReal ∂Q
  have hbal : pxy + nx + ny = px + py + nxy := by
    have hfun : (fun ω ↦ (X ω + Y ω).toENNReal + (-X ω).toENNReal + (-Y ω).toENNReal) =
        fun ω ↦ (X ω).toENNReal + (Y ω).toENNReal + (-(X ω + Y ω)).toENNReal :=
      funext fun ω ↦ toENNReal_add_balance_of_ne_bot (hXb ω) (hYb ω)
    have h1 : ∫⁻ ω, ((X ω + Y ω).toENNReal + (-X ω).toENNReal + (-Y ω).toENNReal) ∂Q =
        pxy + nx + ny := by
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    have h2 : ∫⁻ ω, ((X ω).toENNReal + (Y ω).toENNReal + (-(X ω + Y ω)).toENNReal) ∂Q =
        px + py + nxy := by
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    exact h1.symm.trans ((congrArg (fun g ↦ ∫⁻ ω, g ω ∂Q) hfun).trans h2)
  have hnx : nx ≠ ⊤ := (hXi Q hQ).ne
  have hny : ny ≠ ⊤ := (hYi Q hQ).ne
  have hnxy : nxy ≠ ⊤ := (hXYi Q hQ).ne
  have her : (pxy : EReal) + (nx.toReal : EReal) + (ny.toReal : EReal) =
      (px : EReal) + (py : EReal) + (nxy.toReal : EReal) := by
    simpa [EReal.coe_ennreal_add, EReal.coe_ennreal_toReal, hnx, hny, hnxy, add_assoc] using
      congrArg (fun t : ℝ≥0∞ ↦ (t : EReal)) hbal
  have hsub := congrArg (fun z : EReal ↦ z + ((-(nx.toReal + ny.toReal + nxy.toReal) : ℝ) : EReal))
    her
  have hlhs : (pxy : EReal) + (nx.toReal : EReal) + (ny.toReal : EReal) +
      ((-(nx.toReal + ny.toReal + nxy.toReal) : ℝ) : EReal) =
      (pxy : EReal) - (nxy.toReal : EReal) := by
    rw [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
    congr 2; ring
  have hrhs : (px : EReal) + (py : EReal) + (nxy.toReal : EReal) +
      ((-(nx.toReal + ny.toReal + nxy.toReal) : ℝ) : EReal) =
      ((px : EReal) - (nx.toReal : EReal)) + ((py : EReal) - (ny.toReal : EReal)) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    have hsplit : ((-(nx.toReal + ny.toReal + nxy.toReal) : ℝ) : EReal) =
        ((-nxy.toReal : ℝ) : EReal) + ((-nx.toReal : ℝ) : EReal) + ((-ny.toReal : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rw [hsplit]
    have hcancel : (nxy.toReal : EReal) + ((-nxy.toReal : ℝ) : EReal) = 0 := by
      rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    calc (px : EReal) + (py : EReal) + (nxy.toReal : EReal) +
            (((-nxy.toReal : ℝ) : EReal) + ((-nx.toReal : ℝ) : EReal) +
              ((-ny.toReal : ℝ) : EReal))
        = (px : EReal) + (py : EReal) + ((nxy.toReal : EReal) + ((-nxy.toReal : ℝ) : EReal)) +
            (((-nx.toReal : ℝ) : EReal) + ((-ny.toReal : ℝ) : EReal)) := by abel
      _ = ((px : EReal) + ((-nx.toReal : ℝ) : EReal)) +
            ((py : EReal) + ((-ny.toReal : ℝ) : EReal)) := by
          rw [hcancel, add_zero]; abel
  rw [extendedIntegral_apply, extendedIntegral_apply, extendedIntegral_apply]
  change (pxy : EReal) - (nxy : EReal) =
    ((px : EReal) - (nx : EReal)) + ((py : EReal) - (ny : EReal))
  rw [← EReal.coe_ennreal_toReal hnx, ← EReal.coe_ennreal_toReal hny,
    ← EReal.coe_ennreal_toReal hnxy, ← hlhs, ← hrhs]
  exact hsub

private lemma coe_mul_coe_ennreal {c : ℝ} (hc : 0 ≤ c) (x : ℝ≥0∞) :
    ((ENNReal.ofReal c * x : ℝ≥0∞) : EReal) = (c : EReal) * (x : EReal) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hx
    · have hof : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
      rw [ENNReal.mul_top hof, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hcpos]
    · rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul hc, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hc ENNReal.toReal_nonneg), EReal.coe_mul,
        EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma coe_ennreal_iSup_nat (u : ℕ → ℝ≥0∞) :
    ((⨆ n : ℕ, u n : ℝ≥0∞) : EReal) = ⨆ n : ℕ, (u n : EReal) := by
  apply le_antisymm
  · have h0 : (0 : EReal) ≤ ⨆ n : ℕ, (u n : EReal) :=
      (EReal.coe_ennreal_nonneg (u 0)).trans (le_iSup (fun n : ℕ ↦ (u n : EReal)) 0)
    rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun n ↦ ?_
    have hle := EReal.toENNReal_le_toENNReal (le_iSup (fun k : ℕ ↦ (u k : EReal)) n)
    rwa [EReal.toENNReal_coe] at hle
  · exact iSup_le fun n ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup u n)

/-- **Credal extended upper expectation theorem**: for any nonempty family `𝓟` of countably
additive probability measures on `Ω`, `(credalExtendedDom 𝓟, credalExtendedUpperExpectation 𝓟)` is
an axiomatic extended sublinear expectation. -/
theorem isExtendedSublinearExpectation_credalExtendedUpperExpectation {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    IsExtendedSublinearExpectation (credalExtendedDom 𝓟) (credalExtendedUpperExpectation 𝓟) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hXm hX0
    refine mem_credalExtendedDom_iff.mpr ⟨hXm,
      fun ω ↦ ((EReal.bot_lt_coe 0).trans_le (hX0 ω)).ne', fun Q _ ↦ ?_⟩
    have hneg : ∀ ω, (-X ω).toENNReal = 0 :=
      fun ω ↦ EReal.toENNReal_of_nonpos (by simpa using EReal.neg_le_neg_iff.mpr (hX0 ω))
    simp [hneg]
  · intro c
    refine mem_credalExtendedDom_iff.mpr ⟨measurable_const, fun _ ↦ EReal.coe_ne_bot c,
      fun Q hQ ↦ ?_⟩
    have := hprob Q hQ
    simp [← EReal.coe_neg]
  · intro X Y _ _ hXY
    rw [credalExtendedUpperExpectation_apply, credalExtendedUpperExpectation_apply]
    refine iSup₂_mono fun Q _ ↦ EReal.sub_le_sub ?_ ?_
    · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (hXY ω))
    · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hXY ω)))
  · intro c
    rw [credalExtendedUpperExpectation_apply]
    have hconst : ∀ Q ∈ 𝓟, extendedIntegral Q (fun _ : Ω ↦ (c : EReal)) = (c : EReal) := by
      intro Q hQ
      have := hprob Q hQ
      rw [extendedIntegral_coe_of_integrable (integrable_const c : Integrable (fun _ : Ω ↦ c) Q),
        integral_const]
      simp [probReal_univ]
    apply le_antisymm
    · exact iSup₂_le fun Q hQ ↦ (hconst Q hQ).le
    · obtain ⟨Q₀, hQ₀⟩ := hne
      exact le_iSup₂_of_le Q₀ hQ₀ (hconst Q₀ hQ₀).symm.le
  · intro X Y hX hY _ _ _
    rw [credalExtendedUpperExpectation_apply]
    refine iSup₂_le fun Q hQ ↦ ?_
    rw [extendedIntegral_add hX hY hQ]
    exact add_le_add
      (le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' X) Q hQ)
      (le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' Y) Q hQ)
  · intro c X hc hX
    rcases mem_credalExtendedDom_iff.mp hX with ⟨hXm, hXb, hXi⟩
    have hsmul_mem : (fun ω ↦ (c : EReal) * X ω) ∈ credalExtendedDom 𝓟 := by
      refine mem_credalExtendedDom_iff.mpr ⟨measurable_const.mul hXm, ?_, fun Q hQ ↦ ?_⟩
      · intro ω
        exact (EReal.mul_ne_bot (c : EReal) (X ω)).mpr
          ⟨.inl (EReal.coe_ne_bot c), .inr (hXb ω),
            .inl (EReal.coe_ne_top c), .inl (EReal.coe_nonneg.mpr hc)⟩
      · have hfun : (fun ω ↦ (-((c : EReal) * X ω)).toENNReal) =
            fun ω ↦ ENNReal.ofReal c * (-X ω).toENNReal := by
          ext ω
          rw [← mul_neg, EReal.toENNReal_mul (EReal.coe_nonneg.mpr hc), EReal.real_coe_toENNReal]
        rw [hfun, lintegral_const_mul _ (by fun_prop)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hXi Q hQ)
    refine ⟨hsmul_mem, ?_⟩
    have hQeq : ∀ Q ∈ 𝓟, extendedIntegral Q (fun ω ↦ (c : EReal) * X ω) =
        (c : EReal) * extendedIntegral Q X := by
      intro Q _
      have hfpos : (fun ω ↦ ((c : EReal) * X ω).toENNReal) =
          fun ω ↦ ENNReal.ofReal c * (X ω).toENNReal := by
        ext ω; rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr hc), EReal.real_coe_toENNReal]
      have hfneg : (fun ω ↦ (-((c : EReal) * X ω)).toENNReal) =
          fun ω ↦ ENNReal.ofReal c * (-X ω).toENNReal := by
        ext ω
        rw [← mul_neg, EReal.toENNReal_mul (EReal.coe_nonneg.mpr hc), EReal.real_coe_toENNReal]
      rw [extendedIntegral_apply, extendedIntegral_apply, hfpos, hfneg,
        lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        coe_mul_coe_ennreal hc, coe_mul_coe_ennreal hc,
        ← EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]
    rcases hc.eq_or_lt with rfl | hcpos
    · obtain ⟨Q₀, hQ₀⟩ := hne
      have hzero : (fun ω : Ω ↦ ((0 : ℝ) : EReal) * X ω) = fun _ ↦ ((0 : ℝ) : EReal) := by
        ext ω; simp
      rw [hzero, EReal.coe_zero, zero_mul, credalExtendedUpperExpectation_apply]
      apply le_antisymm
      · refine iSup₂_le fun Q _ ↦ ?_
        simp [extendedIntegral_apply]
      · refine le_iSup₂_of_le Q₀ hQ₀ ?_
        simp [extendedIntegral_apply]
    · rw [credalExtendedUpperExpectation_apply, credalExtendedUpperExpectation_apply]
      apply le_antisymm
      · refine iSup₂_le fun Q hQ ↦ ?_
        rw [hQeq Q hQ]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' X) Q hQ)
          (EReal.coe_nonneg.mpr hcpos.le)
      · rw [← EReal.coe_mul_le_coe_mul_iff (inv_pos.mpr hcpos)]
        have hcancel : ∀ z : EReal, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
          intro z
          rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hcpos.ne', EReal.coe_one, one_mul]
        rw [hcancel]
        refine iSup₂_le fun Q hQ ↦ ?_
        rw [← hcancel (extendedIntegral Q X), ← hQeq Q hQ]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' (fun ω ↦ (c : EReal) * X ω)) Q hQ)
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr hcpos.le))
  · intro X Y hX _ hX0 hmono htend
    have hXn0 : ∀ n ω, 0 ≤ X n ω := fun n ω ↦ (hX0 ω).trans (hmono (Nat.zero_le n) ω)
    have hY0 : ∀ ω, 0 ≤ Y ω := fun ω ↦
      ge_of_tendsto (htend ω) (Filter.Eventually.of_forall fun n ↦ hXn0 n ω)
    have hmonoEh : Monotone (fun n ↦ credalExtendedUpperExpectation 𝓟 (X n)) := by
      intro m n hmn; dsimp only
      rw [credalExtendedUpperExpectation_of_nonneg (hXn0 m),
        credalExtendedUpperExpectation_of_nonneg (hXn0 n)]
      refine iSup₂_mono fun Q _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (hmono hmn ω))
    have hXYle : ∀ n ω, X n ω ≤ Y ω := fun n ω ↦
      ge_of_tendsto (htend ω) <| Filter.eventually_atTop.mpr ⟨n, fun k hnk ↦ hmono hnk ω⟩
    have hsupEq : credalExtendedUpperExpectation 𝓟 Y =
        ⨆ n : ℕ, credalExtendedUpperExpectation 𝓟 (X n) := by
      apply le_antisymm
      · rw [credalExtendedUpperExpectation_of_nonneg hY0]
        refine iSup₂_le fun Q hQ ↦ ?_
        have hf_eq : (fun ω ↦ (Y ω).toENNReal) = fun ω ↦ ⨆ n : ℕ, (X n ω).toENNReal := by
          ext ω
          have htω := (EReal.continuous_toENNReal.tendsto (Y ω)).comp (htend ω)
          have hmω : Monotone (fun n : ℕ ↦ (X n ω).toENNReal) :=
            fun m n hmn ↦ EReal.toENNReal_le_toENNReal (hmono hmn ω)
          exact tendsto_nhds_unique htω (tendsto_atTop_iSup hmω)
        have hlint : (∫⁻ ω, (Y ω).toENNReal ∂Q) = ⨆ n : ℕ, ∫⁻ ω, (X n ω).toENNReal ∂Q := by
          rw [hf_eq]
          exact lintegral_iSup (fun n ↦ (mem_credalExtendedDom_iff.mp (hX n)).1.ereal_toENNReal)
            fun m n hmn ω ↦ EReal.toENNReal_le_toENNReal (hmono hmn ω)
        rw [hlint, coe_ennreal_iSup_nat]
        refine iSup_le fun n ↦ ?_
        refine le_trans ?_
          (le_iSup (fun k : ℕ ↦ credalExtendedUpperExpectation 𝓟 (X k)) n)
        rw [credalExtendedUpperExpectation_of_nonneg (hXn0 n)]
        exact le_iSup₂ (f := fun Q' _ ↦ ((∫⁻ ω, (X n ω).toENNReal ∂Q' : ℝ≥0∞) : EReal)) Q hQ
      · refine iSup_le fun n ↦ ?_
        rw [credalExtendedUpperExpectation_of_nonneg (hXn0 n),
          credalExtendedUpperExpectation_of_nonneg hY0]
        exact iSup₂_mono fun Q _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (hXYle n ω))
    rw [hsupEq]
    exact tendsto_atTop_iSup hmonoEh

/-- **Indicator identity for `credalExtendedUpperExpectation`**: on any measurable event `A`,
`credalExtendedUpperExpectation 𝓟 (A.indicator 1) = (upperProb 𝓟 A : EReal)`. -/
theorem credalExtendedUpperExpectation_indicator_one {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {A : Set Ω} (hA : MeasurableSet A) :
    credalExtendedUpperExpectation 𝓟 (A.indicator (1 : Ω → EReal)) = (upperProb 𝓟 A : EReal) := by
  have hind : A.indicator (1 : Ω → EReal) =
      fun ω ↦ ((A.indicator (1 : Ω → ℝ) ω : ℝ) : EReal) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hQeq : ∀ Q ∈ 𝓟, extendedIntegral Q (A.indicator (1 : Ω → EReal)) = (Q.real A : EReal) := by
    intro Q hQ
    have := hprob Q hQ
    have hint : Integrable (A.indicator (1 : Ω → ℝ)) Q := by
      rw [Pi.one_def]; exact (integrable_const (1 : ℝ)).indicator hA
    rw [hind, extendedIntegral_coe_of_integrable hint, integral_indicator_one hA]
  rw [credalExtendedUpperExpectation_apply]
  apply le_antisymm
  · refine iSup₂_le fun Q hQ ↦ ?_
    rw [hQeq Q hQ, EReal.coe_le_coe_iff]
    exact le_upperProb_of_mem hprob hQ A
  · have ⟨Q₀, hQ₀⟩ := hne
    have h0 : (0 : EReal) ≤ ⨆ Q ∈ 𝓟, extendedIntegral Q (A.indicator (1 : Ω → EReal)) := by
      have hQ0 : (0 : EReal) ≤ extendedIntegral Q₀ (A.indicator (1 : Ω → EReal)) := by
        rw [hQeq Q₀ hQ₀, EReal.coe_nonneg]; exact measureReal_nonneg
      exact hQ0.trans (le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) Q₀ hQ₀)
    have h1 : (⨆ Q ∈ 𝓟, extendedIntegral Q (A.indicator (1 : Ω → EReal))) ≤ 1 := by
      refine iSup₂_le fun Q hQ ↦ ?_
      have := hprob Q hQ
      rw [hQeq Q hQ, ← EReal.coe_one, EReal.coe_le_coe_iff]
      exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    set S := ⨆ Q ∈ 𝓟, extendedIntegral Q (A.indicator (1 : Ω → EReal))
    have hScoe : (S.toReal : EReal) = S :=
      EReal.coe_toReal (h1.trans_lt (EReal.coe_lt_top 1)).ne
        ((EReal.bot_lt_coe 0).trans_le h0).ne'
    rw [← hScoe, EReal.coe_le_coe_iff, upperProb_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [← EReal.coe_le_coe_iff, hScoe, ← hQeq Q hQ]
    exact le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' _) Q hQ

/-- **Conjugate lower indicator identity**: on any measurable event `A`,
`extendedLowerExpectation (credalExtendedUpperExpectation 𝓟) (A.indicator 1) = lowerProb 𝓟 A`. -/
theorem extendedLowerExpectation_credal_indicator_one {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {A : Set Ω} (hA : MeasurableSet A) :
    extendedLowerExpectation (credalExtendedUpperExpectation 𝓟) (A.indicator (1 : Ω → EReal)) =
      (lowerProb 𝓟 A : EReal) := by
  have hQeq : ∀ Q ∈ 𝓟, extendedIntegral Q (-(A.indicator (1 : Ω → EReal))) =
      (Q.real Aᶜ : EReal) - ((1 : ℝ) : EReal) := by
    intro Q hQ
    have := hprob Q hQ
    have hind : -(A.indicator (1 : Ω → EReal)) =
        fun ω ↦ (((-(A.indicator (1 : Ω → ℝ))) ω : ℝ) : EReal) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    have hint : Integrable (-(A.indicator (1 : Ω → ℝ))) Q := by
      rw [Pi.one_def]; exact ((integrable_const (1 : ℝ)).indicator hA).neg
    rw [hind, extendedIntegral_coe_of_integrable hint]
    simp_rw [Pi.neg_apply]
    rw [integral_neg, integral_indicator_one hA, probReal_compl_eq_one_sub hA, ← EReal.coe_sub]
    congr 1; ring
  have hsup : credalExtendedUpperExpectation 𝓟 (-(A.indicator (1 : Ω → EReal))) =
      (upperProb 𝓟 Aᶜ : EReal) - ((1 : ℝ) : EReal) := by
    have hindc : ∀ Q ∈ 𝓟, (Q.real Aᶜ : EReal) =
        extendedIntegral Q (Aᶜ.indicator (1 : Ω → EReal)) := by
      intro Q hQ
      have := hprob Q hQ
      have h : Aᶜ.indicator (1 : Ω → EReal) =
          fun ω ↦ ((Aᶜ.indicator (1 : Ω → ℝ) ω : ℝ) : EReal) := by
        ext ω
        by_cases hω : ω ∈ Aᶜ
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω]
      have hintc : Integrable (Aᶜ.indicator (1 : Ω → ℝ)) Q := by
        rw [Pi.one_def]; exact (integrable_const (1 : ℝ)).indicator hA.compl
      rw [h, extendedIntegral_coe_of_integrable hintc, integral_indicator_one hA.compl]
    rw [← credalExtendedUpperExpectation_indicator_one hne hprob hA.compl,
      credalExtendedUpperExpectation_apply, credalExtendedUpperExpectation_apply]
    apply le_antisymm
    · refine iSup₂_le fun Q hQ ↦ ?_
      rw [hQeq Q hQ, hindc Q hQ]
      exact EReal.sub_le_sub (le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' _) Q hQ) le_rfl
    · rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot 1)) (.inl (EReal.coe_ne_top 1))]
      refine iSup₂_le fun Q hQ ↦ ?_
      rw [← hindc Q hQ, ← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot 1))
        (.inl (EReal.coe_ne_top 1)), ← hQeq Q hQ]
      exact le_iSup₂ (f := fun Q' _ ↦ extendedIntegral Q' _) Q hQ
  rw [extendedLowerExpectation_apply, hsup, EReal.neg_sub_coe, ← EReal.coe_sub,
    ← lowerProb_eq_one_sub_upperProb_compl hne hprob hA]

/-- The constant infinite observable `fun _ ↦ ⊤` belongs to `credalExtendedDom 𝓟` and has
`credalExtendedUpperExpectation 𝓟 (fun _ ↦ ⊤) = ⊤` for any nonempty probability credal set `𝓟`. -/
theorem credalExtendedUpperExpectation_const_top {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    credalExtendedUpperExpectation 𝓟 (fun _ : Ω ↦ (⊤ : EReal)) = ⊤ := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  have := hprob Q₀ hQ₀
  rw [eq_top_iff, credalExtendedUpperExpectation_apply]
  refine le_trans ?_ (le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) Q₀ hQ₀)
  rw [extendedIntegral_of_nonneg (fun _ ↦ le_top)]
  simp

end CredalExtendedExpectation

section BoolExtendedSeparationWitness

/-- `(credalExtendedDom boolDiracCredal, credalExtendedUpperExpectation boolDiracCredal)` is an
axiomatic extended sublinear expectation on `Bool`. -/
theorem isExtendedSublinearExpectation_boolDiracCredal :
    IsExtendedSublinearExpectation (credalExtendedDom boolDiracCredal)
      (credalExtendedUpperExpectation boolDiracCredal) :=
  isExtendedSublinearExpectation_credalExtendedUpperExpectation nonempty_boolDiracCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP

/-- Strict Knightian gap `0 = extendedLowerExpectation < credalExtendedUpperExpectation = 1` on
`Bool` under `boolDiracCredal` at `({true} : Set Bool).indicator 1`. -/
theorem extendedLowerExpectation_lt_credal_boolDiracCredal :
    extendedLowerExpectation (credalExtendedUpperExpectation boolDiracCredal)
      (({true} : Set Bool).indicator (1 : Bool → EReal)) <
    credalExtendedUpperExpectation boolDiracCredal
      (({true} : Set Bool).indicator (1 : Bool → EReal)) := by
  rw [extendedLowerExpectation_credal_indicator_one nonempty_boolDiracCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP) trivial,
    credalExtendedUpperExpectation_indicator_one nonempty_boolDiracCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP) trivial,
    EReal.coe_lt_coe_iff]
  exact lowerProb_lt_upperProb_boolDiracCredal

/-- Under `boolDiracCredal`, the constant `⊤` observable evaluates to `⊤`. -/
theorem credalExtendedUpperExpectation_boolDiracCredal_const_top :
    credalExtendedUpperExpectation boolDiracCredal (fun _ : Bool ↦ (⊤ : EReal)) = ⊤ :=
  credalExtendedUpperExpectation_const_top nonempty_boolDiracCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_boolDiracCredal hP

/-- **Non-vacuity witness on `Bool`**: there exists an axiomatic extended sublinear expectation
`(𝓗, Eh)` on `Bool` admitting both `⊤`-valued expectations (`Eh (fun _ ↦ ⊤) = ⊤`) and a measurable
indicator observable `X` with `X, -X ∈ 𝓗` and strict Knightian gap
`extendedLowerExpectation Eh X < Eh X`. -/
theorem exists_isExtendedSublinearExpectation_strict_gap_bool :
    ∃ (𝓗 : Set (Bool → EReal)) (Eh : (Bool → EReal) → EReal) (X : Bool → EReal),
      IsExtendedSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ -X ∈ 𝓗 ∧
        extendedLowerExpectation Eh X < Eh X ∧ Eh (fun _ ↦ ⊤) = ⊤ := by
  refine ⟨credalExtendedDom boolDiracCredal, credalExtendedUpperExpectation boolDiracCredal,
    ({true} : Set Bool).indicator (1 : Bool → EReal),
    isExtendedSublinearExpectation_boolDiracCredal,
    isExtendedSublinearExpectation_boolDiracCredal.indicator_one_mem trivial, ?_,
    extendedLowerExpectation_lt_credal_boolDiracCredal,
    credalExtendedUpperExpectation_boolDiracCredal_const_top⟩
  refine mem_credalExtendedDom_iff.mpr ⟨measurable_of_finite _, ?_, fun Q hQ ↦ ?_⟩
  · intro b
    cases b
    · simp
    · rw [Pi.neg_apply, Set.indicator_of_mem rfl, Pi.one_apply, ← EReal.coe_one, ← EReal.coe_neg]
      exact EReal.coe_ne_bot (-1)
  · have := isProbabilityMeasure_of_mem_boolDiracCredal hQ
    calc (∫⁻ b, (-(-(({true} : Set Bool).indicator (1 : Bool → EReal)) b)).toENNReal ∂Q)
        ≤ ∫⁻ _ : Bool, (1 : ℝ≥0∞) ∂Q := by
          refine lintegral_mono fun b ↦ ?_
          cases b
          · simp
          · simp only [neg_neg]
            rw [Set.indicator_of_mem rfl, Pi.one_apply, ← EReal.coe_one,
              EReal.real_coe_toENNReal, ENNReal.ofReal_one]
      _ < ⊤ := by simp

end BoolExtendedSeparationWitness

end ProbabilityTheory

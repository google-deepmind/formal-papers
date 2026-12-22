module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.StrongLaw

/-!
# Ascending Ladder Epochs, Ladder Heights, and the Sparre Andersen Pollaczek–Khinchine Formula

Strict ascending ladder epochs, the (defective) ascending ladder height measure, its normalized
probability law, and the Sparre Andersen Pollaczek–Khinchine renewal representation for the
all-time supremum survival probability of a real-valued i.i.d. random walk `S_n = walkSum Y n`:

1. **First strict ascending ladder events and epochs**: `ProbabilityTheory.firstAscLadderEvent` and
   `ProbabilityTheory.firstAscLadderEpoch`, with measurability, pairwise disjointness, union
   decomposition, and finite/infinite characterization APIs.
2. **Ascending ladder height measure and normalization**: `ProbabilityTheory.ascLadderMeasure` and
   `ProbabilityTheory.ascLadderNormMeasure` (finiteness, support on `(0, ∞)`, mass formulas,
   convolution-power support/bounds, probability normalization, and power scaling).
3. **All-time survival, renewal equation, and Pollaczek–Khinchine series**:
   `ProbabilityTheory.walkAllSurvProb`, `ProbabilityTheory.walkAllSurvProb_eq_ascLadder_renewal`,
   `ProbabilityTheory.walkAllSurvProb_eq_tsum_ascLadder`, and
   `ProbabilityTheory.walkAllSurvProb_eq_tsum_ascLadderNorm`.
4. **Explicit examples**: binary `-2`/`+1` walk (`φ(0) = (3 - √5)/2`), constant zero walk
   (`φ(0) = 1`), and unit positive-drift walk (`φ(0) = 0`).

## Main declarations

* `ProbabilityTheory.firstAscLadderEvent`, `ProbabilityTheory.firstAscLadderEpoch`
* `ProbabilityTheory.ascLadderMeasure`, `ProbabilityTheory.ascLadderNormMeasure`
* `ProbabilityTheory.walkAllSurvProb`, `ProbabilityTheory.walkAllSurvProb_eq_ascLadder_renewal`
* `ProbabilityTheory.walkAllSurvProb_eq_tsum_ascLadder`,
  `ProbabilityTheory.walkAllSurvProb_eq_tsum_ascLadderNorm`
* `ProbabilityTheory.exists_binaryNegDrift_ascLadder_witness`,
  `ProbabilityTheory.zeroWalk_ascLadder_witness`,
  `ProbabilityTheory.unitPosDrift_ascLadder_witness`

## References

* Andrius Grigutis, Arvydas Karbonskis, Jonas Šiaulys, *Ruin probability for renewal risk models
  with neutral net profit condition*, arXiv:2306.01502 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset Function MeasureTheory PaperLib.Probability Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. First strict ascending ladder events and epochs -/

section LadderEpoch

variable {Ω : Type*}

/-- The `k`-th first strict ascending ladder event for `walkSum Y`: empty at `k = 0`, and
`{ω | (∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y (k + 1) ω}` at `k + 1`. -/
def firstAscLadderEvent (Y : ℕ → Ω → ℝ) : ℕ → Set Ω
  | 0 => ∅
  | k + 1 =>
      {ω | (∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y (k + 1) ω}

/-- Function-level unfolding of `ProbabilityTheory.firstAscLadderEvent`. -/
theorem firstAscLadderEvent_def (Y : ℕ → Ω → ℝ) :
    firstAscLadderEvent Y = fun n ↦ match n with
      | 0 => ∅
      | k + 1 =>
          {ω | (∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y (k + 1) ω} := rfl

/-- At `k = 0`, `firstAscLadderEvent Y 0` is empty. -/
@[simp, grind =]
theorem firstAscLadderEvent_zero (Y : ℕ → Ω → ℝ) : firstAscLadderEvent Y 0 = ∅ := rfl

/-- Unfolding of `firstAscLadderEvent Y (k + 1)`. -/
theorem firstAscLadderEvent_succ (Y : ℕ → Ω → ℝ) (k : ℕ) :
    firstAscLadderEvent Y (k + 1) =
      {ω | (∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y (k + 1) ω} := rfl

/-- Membership characterization for `firstAscLadderEvent Y (k + 1)`. -/
@[simp, grind =]
theorem mem_firstAscLadderEvent_succ {Y : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    ω ∈ firstAscLadderEvent Y (k + 1) ↔
      (∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y (k + 1) ω := Iff.rfl

/-- General membership characterization for `firstAscLadderEvent Y n`. -/
theorem mem_firstAscLadderEvent_iff {Y : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ firstAscLadderEvent Y n ↔
      1 ≤ n ∧ (∀ j ∈ Finset.Ico 1 n, walkSum Y j ω ≤ 0) ∧ 0 < walkSum Y n ω := by
  cases n with | zero => simp | succ k => simp

/-- Measurability of `firstAscLadderEvent Y n` when every increment `Y m` is measurable. -/
theorem measurableSet_firstAscLadderEvent [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) : MeasurableSet (firstAscLadderEvent Y n) := by
  cases n with
  | zero => simp
  | succ k =>
    have hS : ∀ m, Measurable (walkSum Y m) := fun m ↦ Finset.measurable_sum _ fun i _ ↦ hmeas i
    rw [firstAscLadderEvent_succ, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (hS (k + 1)))
    rw [show {ω | ∀ j ∈ Finset.Ico 1 (k + 1), walkSum Y j ω ≤ 0} =
        ⋂ j ∈ Finset.Ico 1 (k + 1), {ω | walkSum Y j ω ≤ 0} by ext; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hS j) measurable_const

/-- The first strict ascending ladder events `(firstAscLadderEvent Y n)_{n ∈ ℕ}` are pairwise
disjoint. -/
theorem pairwise_disjoint_firstAscLadderEvent (Y : ℕ → Ω → ℝ) :
    Pairwise (Disjoint on firstAscLadderEvent Y) := by
  intro m n hne; rw [Function.onFun, Set.disjoint_left]; intro ω hm hn
  rcases mem_firstAscLadderEvent_iff.mp hm with ⟨hm1, hm_le, hm_pos⟩
  rcases mem_firstAscLadderEvent_iff.mp hn with ⟨hn1, hn_le, hn_pos⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hn_le m (Finset.mem_Ico.mpr ⟨hm1, hlt⟩)]
  · linarith [hm_le n (Finset.mem_Ico.mpr ⟨hn1, hgt⟩)]

/-- The union of `firstAscLadderEvent Y k` over `k : ℕ` equals
`{ω | ∃ k ≥ 1, 0 < walkSum Y k ω}`. -/
theorem iUnion_firstAscLadderEvent (Y : ℕ → Ω → ℝ) :
    (⋃ k : ℕ, firstAscLadderEvent Y k) = {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} := by
  classical
  ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨k, hk⟩
    rcases mem_firstAscLadderEvent_iff.mp hk with ⟨hk1, -, hk_pos⟩; exact ⟨k, hk1, hk_pos⟩
  · rintro ⟨k, hk1, hk_pos⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ 0 < walkSum Y m ω := ⟨k, hk1, hk_pos⟩
    let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
    refine ⟨k₀, mem_firstAscLadderEvent_iff.mpr ⟨hk₀.1, fun j hj ↦ ?_, hk₀.2⟩⟩
    have hj_mem := Finset.mem_Ico.mp hj
    have hnot : ¬ (1 ≤ j ∧ 0 < walkSum Y j ω) := Nat.find_min hex hj_mem.2
    push Not at hnot; exact hnot hj_mem.1

/-- Union of `firstAscLadderEvent Y (k + 1)` over `k : ℕ`. -/
theorem iUnion_firstAscLadderEvent_succ (Y : ℕ → Ω → ℝ) :
    (⋃ k : ℕ, firstAscLadderEvent Y (k + 1)) = {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} := by
  rw [← iUnion_firstAscLadderEvent Y]; ext ω; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩, fun ⟨k, hk⟩ ↦ by
    cases k with | zero => simp at hk | succ m => exact ⟨m, hk⟩⟩

/-- The first strict ascending ladder epoch
`N^+(ω) = ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ 0 < walkSum Y n ω}, (n : ℕ∞)`. -/
noncomputable def firstAscLadderEpoch (Y : ℕ → Ω → ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ 0 < walkSum Y n ω}, (n : ℕ∞)

/-- Function-level unfolding of `ProbabilityTheory.firstAscLadderEpoch`. -/
theorem firstAscLadderEpoch_def (Y : ℕ → Ω → ℝ) :
    firstAscLadderEpoch Y =
      fun ω ↦ ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ 0 < walkSum Y n ω}, (n : ℕ∞) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.firstAscLadderEpoch`. -/
theorem firstAscLadderEpoch_apply (Y : ℕ → Ω → ℝ) (ω : Ω) :
    firstAscLadderEpoch Y ω = ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ 0 < walkSum Y n ω}, (n : ℕ∞) := rfl

/-- Every positive ladder index is at least `1`, so `1 ≤ firstAscLadderEpoch Y ω` everywhere. -/
theorem one_le_firstAscLadderEpoch (Y : ℕ → Ω → ℝ) (ω : Ω) :
    (1 : ℕ∞) ≤ firstAscLadderEpoch Y ω := le_iInf₂ fun _ hn ↦ by exact_mod_cast hn.1

/-- Characterization of `firstAscLadderEpoch Y ω = (k : ℕ∞)`: iff `1 ≤ k` and
`ω ∈ firstAscLadderEvent Y k`. -/
theorem firstAscLadderEpoch_eq_coe_iff {Y : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    firstAscLadderEpoch Y ω = (k : ℕ∞) ↔ 1 ≤ k ∧ ω ∈ firstAscLadderEvent Y k := by
  classical
  constructor
  · intro heq
    have hlt : firstAscLadderEpoch Y ω < ⊤ := heq ▸ ENat.natCast_lt_top k
    have hex : ∃ n : ℕ, 1 ≤ n ∧ 0 < walkSum Y n ω := by
      by_contra hnone; push Not at hnone
      have htop : firstAscLadderEpoch Y ω = ⊤ := by
        rw [firstAscLadderEpoch_apply, eq_top_iff]
        exact le_iInf₂ fun n hn ↦ absurd hn.2 (not_lt.mpr (hnone n hn.1))
      exact hlt.ne htop
    let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
    have hk₀_ev : ω ∈ firstAscLadderEvent Y k₀ := by
      refine mem_firstAscLadderEvent_iff.mpr ⟨hk₀.1, fun j hj ↦ ?_, hk₀.2⟩
      have hj_mem := Finset.mem_Ico.mp hj; by_contra! hpos
      exact Nat.find_min hex hj_mem.2 ⟨hj_mem.1, hpos⟩
    have heq₀ : firstAscLadderEpoch Y ω = (k₀ : ℕ∞) :=
      le_antisymm (iInf₂_le k₀ hk₀) (le_iInf₂ fun n hn ↦ by exact_mod_cast Nat.find_min' hex hn)
    have hkk₀ : k = k₀ := Nat.cast_injective (heq.symm.trans heq₀); subst hkk₀
    exact ⟨hk₀.1, hk₀_ev⟩
  · rintro ⟨hk1, hk_ev⟩; rcases mem_firstAscLadderEvent_iff.mp hk_ev with ⟨-, hk_le, hk_pos⟩
    refine le_antisymm (iInf₂_le k ⟨hk1, hk_pos⟩) (le_iInf₂ fun n ⟨hn1, _⟩ ↦ ?_)
    have hle : k ≤ n := by by_contra! hlt; linarith [hk_le n (Finset.mem_Ico.mpr ⟨hn1, hlt⟩)]
    exact_mod_cast hle

/-- Successor characterization: `firstAscLadderEpoch Y ω = ((k + 1 : ℕ) : ℕ∞)` iff
`ω ∈ firstAscLadderEvent Y (k + 1)`. -/
@[grind =]
theorem firstAscLadderEpoch_eq_coe_succ_iff {Y : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    firstAscLadderEpoch Y ω = ((k + 1 : ℕ) : ℕ∞) ↔ ω ∈ firstAscLadderEvent Y (k + 1) := by
  rw [firstAscLadderEpoch_eq_coe_iff]; simp

/-- Finiteness characterization: `firstAscLadderEpoch Y ω < ⊤` iff `∃ k ≥ 1, 0 < walkSum Y k ω`. -/
theorem firstAscLadderEpoch_lt_top_iff {Y : ℕ → Ω → ℝ} {ω : Ω} :
    firstAscLadderEpoch Y ω < ⊤ ↔ ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω := by
  constructor
  · intro hlt; obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    exact ⟨k, (firstAscLadderEpoch_eq_coe_iff.mp hk.symm).1,
      (mem_firstAscLadderEvent_iff.mp (firstAscLadderEpoch_eq_coe_iff.mp hk.symm).2).2.2⟩
  · rintro ⟨k, hk1, hk_pos⟩; exact (iInf₂_le k ⟨hk1, hk_pos⟩).trans_lt (ENat.natCast_lt_top k)

/-- Infinite-epoch characterization: `firstAscLadderEpoch Y ω = ⊤` iff
`∀ k ≥ 1, walkSum Y k ω ≤ 0`. -/
theorem firstAscLadderEpoch_eq_top_iff {Y : ℕ → Ω → ℝ} {ω : Ω} :
    firstAscLadderEpoch Y ω = ⊤ ↔ ∀ k : ℕ, 1 ≤ k → walkSum Y k ω ≤ 0 := by
  have hiff : firstAscLadderEpoch Y ω = ⊤ ↔ ¬ firstAscLadderEpoch Y ω < ⊤ :=
    ⟨fun h hlt ↦ hlt.ne h, fun h ↦ eq_top_iff.mpr (not_lt.mp h)⟩
  rw [hiff, firstAscLadderEpoch_lt_top_iff]; push Not; rfl

end LadderEpoch

/-! ### 2. Ascending ladder height measure and normalization -/

section LadderMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The (possibly defective) ascending ladder height measure `μ_+` on `ℝ`. -/
noncomputable def ascLadderMeasure (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ (P.restrict (firstAscLadderEvent Y (k + 1))).map (walkSum Y (k + 1))

/-- Structural unfolding of `ProbabilityTheory.ascLadderMeasure`. -/
theorem ascLadderMeasure_def (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    ascLadderMeasure P Y =
      Measure.sum fun k : ℕ ↦
        (P.restrict (firstAscLadderEvent Y (k + 1))).map (walkSum Y (k + 1)) := rfl

/-- `ascLadderMeasure P Y` is `s`-finite whenever `P` is `s`-finite. -/
instance instSFiniteAscLadderMeasure {P : Measure Ω} [SFinite P] (Y : ℕ → Ω → ℝ) :
    SFinite (ascLadderMeasure P Y) := by rw [ascLadderMeasure_def]; infer_instance

/-- Evaluation of `ascLadderMeasure P Y` on a measurable set `s`. -/
theorem ascLadderMeasure_apply (P : Measure Ω) (Y : ℕ → Ω → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ascLadderMeasure P Y s =
      ∑' k : ℕ, ((P.restrict (firstAscLadderEvent Y (k + 1))).map (walkSum Y (k + 1))) s :=
  Measure.sum_apply _ hs

private lemma measurable_walkSum_local {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) :
    Measurable (walkSum Y n) := Finset.measurable_sum _ fun i _ ↦ hmeas i

/-- Under measurable increments `hmeas`, `ascLadderMeasure P Y` evaluates on any measurable set
`s ⊆ ℝ` to `∑' k, P (firstAscLadderEvent Y (k + 1) ∩ walkSum Y (k + 1) ⁻¹' s)`. -/
theorem ascLadderMeasure_apply_eq_tsum {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) {s : Set ℝ} (hs : MeasurableSet s) :
    ascLadderMeasure P Y s =
      ∑' k : ℕ, P (firstAscLadderEvent Y (k + 1) ∩ walkSum Y (k + 1) ⁻¹' s) := by
  rw [ascLadderMeasure_apply P Y hs]; refine tsum_congr fun k ↦ ?_
  rw [Measure.map_apply (measurable_walkSum_local hmeas (k + 1)) hs,
    Measure.restrict_apply ((measurable_walkSum_local hmeas (k + 1)) hs), Set.inter_comm]

/-- Under a finite measure `P` and measurable increments, `ascLadderMeasure P Y` is finite. -/
theorem isFiniteMeasure_ascLadderMeasure {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : IsFiniteMeasure (ascLadderMeasure P Y) := by
  refine ⟨?_⟩; rw [ascLadderMeasure_apply_eq_tsum hmeas MeasurableSet.univ]
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ firstAscLadderEvent Y (k + 1)) :=
    fun _ _ hij ↦ pairwise_disjoint_firstAscLadderEvent Y (Nat.succ_ne_succ_iff.mpr hij)
  simp_rw [Set.preimage_univ, Set.inter_univ]
  rw [← measure_iUnion hdisj fun k ↦ measurableSet_firstAscLadderEvent hmeas (k + 1)]
  exact measure_lt_top P _

/-- Under measurable increments, `ascLadderMeasure P Y` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem ascLadderMeasure_Iic_zero (P : Measure Ω) {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : ascLadderMeasure P Y (Set.Iic 0) = 0 := by
  rw [ascLadderMeasure_apply_eq_tsum hmeas measurableSet_Iic, tsum_eq_zero_iff]; intro k
  rw [show firstAscLadderEvent Y (k + 1) ∩ walkSum Y (k + 1) ⁻¹' Set.Iic 0 = ∅ by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
      mem_firstAscLadderEvent_succ, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hgt⟩, hle⟩; exact hle.not_gt hgt, measure_empty]

/-- Under measurable increments, `ascLadderMeasure P Y` assigns zero mass to `(-∞, 0)`. -/
@[simp, grind =]
theorem ascLadderMeasure_Iio_zero (P : Measure Ω) {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : ascLadderMeasure P Y (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (ascLadderMeasure_Iic_zero P hmeas)

/-- Almost every point under `ascLadderMeasure P Y` is strictly positive. -/
theorem ae_pos_ascLadderMeasure (P : Measure Ω) {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : ∀ᵐ s ∂ascLadderMeasure P Y, 0 < s := by
  rw [ae_iff, show {s : ℝ | ¬ 0 < s} = Set.Iic 0 by ext s; simp]
  exact ascLadderMeasure_Iic_zero P hmeas

/-- Total mass of `ascLadderMeasure P Y` equals `P {ω | ∃ k ≥ 1, 0 < walkSum Y k ω}` in
`ℝ≥0∞`. -/
theorem ascLadderMeasure_univ {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) :
    ascLadderMeasure P Y Set.univ = P {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} := by
  rw [ascLadderMeasure_apply_eq_tsum hmeas MeasurableSet.univ]
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ firstAscLadderEvent Y (k + 1)) :=
    fun _ _ hij ↦ pairwise_disjoint_firstAscLadderEvent Y (Nat.succ_ne_succ_iff.mpr hij)
  simp_rw [Set.preimage_univ, Set.inter_univ]
  rw [← measure_iUnion hdisj fun k ↦ measurableSet_firstAscLadderEvent hmeas (k + 1),
    iUnion_firstAscLadderEvent_succ]

/-- Real total mass `(ascLadderMeasure P Y).real Set.univ` equals
`P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω}`. -/
theorem ascLadderMeasure_real_univ {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) :
    (ascLadderMeasure P Y).real Set.univ = P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} := by
  simp only [measureReal_def, ascLadderMeasure_univ hmeas]

/-- On `Set.Iic u`, `ascLadderMeasure P Y (Set.Iic u)` equals the hitting mass up to `u`. -/
theorem ascLadderMeasure_Iic {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (u : ℝ) :
    ascLadderMeasure P Y (Set.Iic u) =
      P {ω | ∃ k : ℕ, 1 ≤ k ∧ ω ∈ firstAscLadderEvent Y k ∧ walkSum Y k ω ≤ u} := by
  rw [ascLadderMeasure_apply_eq_tsum hmeas measurableSet_Iic]
  let F : ℕ → Set Ω := fun k ↦ firstAscLadderEvent Y (k + 1) ∩ walkSum Y (k + 1) ⁻¹' Set.Iic u
  have hdisj : Pairwise (Disjoint on F) := fun _ _ hij ↦
    (pairwise_disjoint_firstAscLadderEvent Y (Nat.succ_ne_succ_iff.mpr hij)).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [← measure_iUnion hdisj fun k ↦ (measurableSet_firstAscLadderEvent hmeas (k + 1)).inter
    ((measurable_walkSum_local hmeas (k + 1)) measurableSet_Iic)]
  congr 1; ext ω; simp only [F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k + 1, Nat.succ_pos k, hk, hle⟩, fun ⟨k, hk1, hk, hle⟩ ↦ by
    cases k with | zero => omega | succ m => exact ⟨m, hk, hle⟩⟩

/-- Real CDF formula: `(ascLadderMeasure P Y).real (Set.Iic u)` equals
`P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ ω ∈ firstAscLadderEvent Y k ∧ walkSum Y k ω ≤ u}`. -/
theorem ascLadderMeasure_real_Iic {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) (u : ℝ) :
    (ascLadderMeasure P Y).real (Set.Iic u) =
      P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ ω ∈ firstAscLadderEvent Y k ∧ walkSum Y k ω ≤ u} := by
  simp only [measureReal_def, ascLadderMeasure_Iic hmeas u]

/-- Every convolution power of `ascLadderMeasure P Y` assigns zero mass to `(-∞, 0)`. -/
theorem convolutionPower_ascLadderMeasure_Iio_zero (P : Measure Ω) [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) :
    ∀ n : ℕ, ((ascLadderMeasure P Y).convolutionPower n) (Set.Iio 0) = 0
  | 0 => by simp
  | n + 1 => by
      set μ := ascLadderMeasure P Y
      have ih := convolutionPower_ascLadderMeasure_Iio_zero P hmeas n
      have hμ : μ (Set.Iio 0) = 0 := ascLadderMeasure_Iio_zero P hmeas
      have hm_ind : Measurable ((Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_const.indicator measurableSet_Iio
      rw [← lintegral_indicator_one measurableSet_Iio,
        Measure.lintegral_convolutionPower_succ μ n _ hm_ind]
      refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
      filter_upwards [show ∀ᵐ x ∂μ.convolutionPower n, 0 ≤ x by
        simpa [ae_iff, Set.Iio_def] using ih] with x hx
      refine (lintegral_eq_zero_iff (hm_ind.comp (measurable_const_add x))).mpr ?_
      filter_upwards [show ∀ᵐ y ∂μ, 0 ≤ y by simpa [ae_iff, Set.Iio_def] using hμ] with y hy
      simp [not_lt.mpr (add_nonneg hx hy)]

/-- Every positive convolution power of `ascLadderMeasure P Y` assigns zero mass to `(-∞, 0]`. -/
theorem convolutionPower_ascLadderMeasure_succ_Iic_zero (P : Measure Ω) [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) :
    ((ascLadderMeasure P Y).convolutionPower (n + 1)) (Set.Iic 0) = 0 := by
  set μ := ascLadderMeasure P Y
  have hnn_pow : ∀ᵐ x ∂μ.convolutionPower n, 0 ≤ x := by
    simpa [ae_iff, Set.Iio_def] using convolutionPower_ascLadderMeasure_Iio_zero P hmeas n
  have hm_ind : Measurable ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iic
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_convolutionPower_succ μ n _ hm_ind]
  refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
  filter_upwards [hnn_pow] with x hx
  refine (lintegral_eq_zero_iff (hm_ind.comp (measurable_const_add x))).mpr ?_
  filter_upwards [ae_pos_ascLadderMeasure P hmeas] with y hy
  simp [not_le.mpr (add_pos_of_nonneg_of_pos hx hy)]

/-- Total-mass formula for convolution powers of `ascLadderMeasure P Y`. -/
theorem convolutionPower_ascLadderMeasure_univ (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    ((ascLadderMeasure P Y).convolutionPower n) Set.univ = (ascLadderMeasure P Y Set.univ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Measure.convolutionPower_succ, conv_apply_univ, ih, pow_succ]

/-- Real total-mass formula for convolution powers of `ascLadderMeasure P Y`. -/
theorem convolutionPower_ascLadderMeasure_real_univ {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) :
    ((ascLadderMeasure P Y).convolutionPower n).real Set.univ =
      ((ascLadderMeasure P Y).real Set.univ) ^ n := by
  have : IsFiniteMeasure (ascLadderMeasure P Y) := isFiniteMeasure_ascLadderMeasure hmeas
  simp only [measureReal_def, convolutionPower_ascLadderMeasure_univ, ENNReal.toReal_pow]

/-- Under a probability measure `P` with measurable increments, every convolution power of
`ascLadderMeasure P Y` has total mass at most `1`. -/
theorem convolutionPower_ascLadderMeasure_univ_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) :
    ((ascLadderMeasure P Y).convolutionPower n) Set.univ ≤ 1 := by
  rw [convolutionPower_ascLadderMeasure_univ]
  have huniv : ascLadderMeasure P Y Set.univ ≤ 1 := by
    rw [ascLadderMeasure_univ hmeas]; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact pow_le_one huniv n

/-- Under a probability measure `P` with measurable increments, every convolution power of
`ascLadderMeasure P Y` assigns real mass at most `1` to every set `s ⊆ ℝ`. -/
theorem convolutionPower_ascLadderMeasure_real_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) (s : Set ℝ) :
    ((ascLadderMeasure P Y).convolutionPower n).real s ≤ 1 := by
  have hmono : ((ascLadderMeasure P Y).convolutionPower n) s ≤ 1 :=
    (measure_mono (Set.subset_univ s)).trans (convolutionPower_ascLadderMeasure_univ_le_one hmeas n)
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmono)

/-- Normalized ascending ladder height measure `ascLadderNormMeasure P Y`:
the rescaling of `ascLadderMeasure P Y` by `((ascLadderMeasure P Y).real Set.univ)⁻¹`. -/
noncomputable def ascLadderNormMeasure (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Measure ℝ :=
  ENNReal.ofReal (((ascLadderMeasure P Y).real Set.univ)⁻¹) • ascLadderMeasure P Y

/-- Definitional unfolding of `ProbabilityTheory.ascLadderNormMeasure`. -/
theorem ascLadderNormMeasure_def (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    ascLadderNormMeasure P Y =
      ENNReal.ofReal (((ascLadderMeasure P Y).real Set.univ)⁻¹) • ascLadderMeasure P Y := rfl

/-- Set evaluation of `ProbabilityTheory.ascLadderNormMeasure`. -/
theorem ascLadderNormMeasure_apply (P : Measure Ω) (Y : ℕ → Ω → ℝ) (s : Set ℝ) :
    ascLadderNormMeasure P Y s =
      ENNReal.ofReal (((ascLadderMeasure P Y).real Set.univ)⁻¹) * ascLadderMeasure P Y s := rfl

/-- Whenever `0 < (ascLadderMeasure P Y).real Set.univ`, `ascLadderNormMeasure P Y` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ascLadderNormMeasure {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hpos : 0 < (ascLadderMeasure P Y).real Set.univ) :
    IsProbabilityMeasure (ascLadderNormMeasure P Y) := by
  refine ⟨?_⟩
  rw [ascLadderNormMeasure_apply]
  have hne_top : ascLadderMeasure P Y Set.univ ≠ ⊤ := ((ENNReal.toReal_pos_iff.mp hpos).2).ne
  have huniv_eq : ascLadderMeasure P Y Set.univ =
      ENNReal.ofReal ((ascLadderMeasure P Y).real Set.univ) :=
    (ENNReal.ofReal_toReal hne_top).symm
  rw [huniv_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

/-- When `0 < (ascLadderMeasure P Y).real Set.univ`, `ascLadderNormMeasure P Y` agrees with
`((ascLadderMeasure P Y) Set.univ)⁻¹ • ascLadderMeasure P Y`. -/
theorem ascLadderNormMeasure_eq_inv_univ_smul {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hpos : 0 < (ascLadderMeasure P Y).real Set.univ) :
    ascLadderNormMeasure P Y = ((ascLadderMeasure P Y) Set.univ)⁻¹ • ascLadderMeasure P Y := by
  have hne_top : ascLadderMeasure P Y Set.univ ≠ ⊤ := ((ENNReal.toReal_pos_iff.mp hpos).2).ne
  rw [ascLadderNormMeasure_def, ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
    ENNReal.ofReal_toReal hne_top]

/-- Under measurable increments, `ascLadderNormMeasure P Y` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem ascLadderNormMeasure_Iic_zero (P : Measure Ω) {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : ascLadderNormMeasure P Y (Set.Iic 0) = 0 := by
  rw [ascLadderNormMeasure_apply, ascLadderMeasure_Iic_zero P hmeas, mul_zero]

/-- Under measurable increments, `ascLadderNormMeasure P Y` assigns zero mass to `(-∞, 0)`. -/
@[simp, grind =]
theorem ascLadderNormMeasure_Iio_zero (P : Measure Ω) {Y : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (Y n)) : ascLadderNormMeasure P Y (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (ascLadderNormMeasure_Iic_zero P hmeas)

private lemma convolutionPower_nnreal_smul (c : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (n : ℕ) : (c • ν).convolutionPower n = c ^ n • ν.convolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.convolutionPower_succ,
      ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ← ENNReal.coe_mul,
      ← pow_succ, ENNReal.coe_pow]

/-- Scaling of convolution powers of `ascLadderMeasure`:
`(ascLadderMeasure P Y).convolutionPower n =
  ENNReal.ofReal (p ^ n) • (ascLadderNormMeasure P Y).convolutionPower n`,
where `p = (ascLadderMeasure P Y).real Set.univ`. -/
theorem convolutionPower_ascLadderMeasure_eq_pow_smul {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) :
    (ascLadderMeasure P Y).convolutionPower n =
      ENNReal.ofReal (((ascLadderMeasure P Y).real Set.univ) ^ n) •
        (ascLadderNormMeasure P Y).convolutionPower n := by
  set μ := ascLadderMeasure P Y
  set p := μ.real Set.univ
  have : IsFiniteMeasure μ := isFiniteMeasure_ascLadderMeasure hmeas
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hp0 | hp_pos
  · have hp0' : p = 0 := hp0.symm
    have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top μ Set.univ)).mp hp0'
    cases n with
    | zero => simp [hp0']
    | succ m =>
      rw [hμ0, Measure.convolutionPower_succ, Measure.conv_zero, hp0',
        zero_pow (Nat.succ_ne_zero m), ENNReal.ofReal_zero, zero_smul]
  · have : IsProbabilityMeasure (ascLadderNormMeasure P Y) :=
      isProbabilityMeasure_ascLadderNormMeasure hp_pos
    have hμ_eq : p.toNNReal • ascLadderNormMeasure P Y = μ := by
      have hp_coe : (p.toNNReal : ℝ≥0∞) = ENNReal.ofReal p := rfl
      rw [ascLadderNormMeasure_def, ← Measure.coe_nnreal_smul, smul_smul, hp_coe,
        ← ENNReal.ofReal_mul hp_pos.le, mul_inv_cancel₀ hp_pos.ne', ENNReal.ofReal_one, one_smul]
    calc μ.convolutionPower n
        = (p.toNNReal • ascLadderNormMeasure P Y).convolutionPower n := by rw [hμ_eq]
      _ = p.toNNReal ^ n • (ascLadderNormMeasure P Y).convolutionPower n :=
          convolutionPower_nnreal_smul p.toNNReal (ascLadderNormMeasure P Y) n
      _ = ENNReal.ofReal (p ^ n) • (ascLadderNormMeasure P Y).convolutionPower n := by
          have hp_pow : ((p.toNNReal ^ n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (p ^ n) := by
            rw [ENNReal.coe_pow, show (p.toNNReal : ℝ≥0∞) = ENNReal.ofReal p from rfl,
              ← ENNReal.ofReal_pow hp_pos.le]
          rw [← Measure.coe_nnreal_smul, hp_pow]

/-- Real-measure scaling of convolution powers of `ascLadderMeasure P Y`. -/
theorem convolutionPower_ascLadderMeasure_real_eq_pow_mul {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (n : ℕ) (s : Set ℝ) :
    ((ascLadderMeasure P Y).convolutionPower n).real s =
      ((ascLadderMeasure P Y).real Set.univ) ^ n *
        ((ascLadderNormMeasure P Y).convolutionPower n).real s := by
  rw [measureReal_def, convolutionPower_ascLadderMeasure_eq_pow_smul hmeas n, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg measureReal_nonneg n),
    ← measureReal_def]

end LadderMeasure

/-! ### 3. All-time survival probability and defective renewal equation -/

section RenewalEquation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All-time non-exceedance survival probability `φ₀(u) = P(∀ n ≥ 1, walkSum Y n ≤ u)`. -/
noncomputable def walkAllSurvProb (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) : ℝ :=
  P.real {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u}

/-- Function-level unfolding of `ProbabilityTheory.walkAllSurvProb`. -/
theorem walkAllSurvProb_def (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    walkAllSurvProb P Y = fun u ↦ P.real {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} := rfl

/-- Pointwise evaluation of `ProbabilityTheory.walkAllSurvProb`. -/
theorem walkAllSurvProb_apply (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) :
    walkAllSurvProb P Y u = P.real {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} := rfl

/-- Nonnegativity of `walkAllSurvProb P Y u`. -/
theorem walkAllSurvProb_nonneg (P : Measure Ω) (Y : ℕ → Ω → ℝ) (u : ℝ) :
    0 ≤ walkAllSurvProb P Y u := measureReal_nonneg

/-- Upper bound `walkAllSurvProb P Y u ≤ 1` on any probability space. -/
theorem walkAllSurvProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (u : ℝ) :
    walkAllSurvProb P Y u ≤ 1 := measureReal_le_one

/-- Monotonicity of `u ↦ walkAllSurvProb P Y u` under a finite measure `P`. -/
theorem monotone_walkAllSurvProb (P : Measure Ω) [IsFiniteMeasure P] (Y : ℕ → Ω → ℝ) :
    Monotone (walkAllSurvProb P Y) := fun _ _ huv ↦
  measureReal_mono fun _ hω n hn ↦ (hω n hn).trans huv

/-- Measurability of the all-time survival event `{ω | ∀ n ≥ 1, walkSum Y n ω ≤ u}`. -/
theorem measurableSet_walkAllSurvEvent {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n))
    (u : ℝ) : MeasurableSet {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} := by
  rw [show {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} =
      ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), {ω | walkSum Y n ω ≤ u} by ext; simp]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_walkSum_local hmeas n) measurable_const

/-- Defect mass identity: `(ascLadderMeasure P Y).real Set.univ = 1 - walkAllSurvProb P Y 0`. -/
theorem ascLadderMeasure_real_univ_eq_one_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) :
    (ascLadderMeasure P Y).real Set.univ = 1 - walkAllSurvProb P Y 0 := by
  rw [ascLadderMeasure_real_univ hmeas, walkAllSurvProb_apply]
  have hcompl : {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0} =
      ({ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω})ᶜ := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
  have hm_hit : MeasurableSet {ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} := by
    rw [← iUnion_firstAscLadderEvent_succ]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_firstAscLadderEvent hmeas (k + 1)
  rw [hcompl, probReal_compl_eq_one_sub hm_hit, sub_sub_cancel]

omit [MeasurableSpace Ω] in
private lemma finPrefSum_eq_walkSum_zero (Y : ℕ → Ω → ℝ) (m r : ℕ) (hr : r ≤ m) (ω : Ω) :
    finPrefSum (fun i : Fin m ↦ Y i.val ω) r = walkSum Y r ω := by
  simpa using finPrefSum_eq_walkSum Y 0 m r hr ω

private lemma tendsto_walkSurv_fin {P : Measure Ω} [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ n, Measurable (Z n)) (v : ℝ) :
    Tendsto (fun R : ℕ ↦ P.real {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Z r ω ≤ v})
      atTop (𝓝 (P.real {ω | ∀ r : ℕ, 1 ≤ r → walkSum Z r ω ≤ v})) := by
  let G : ℕ → Set Ω := fun R ↦ {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Z r ω ≤ v}
  have hG_m : ∀ R, MeasurableSet (G R) := fun R ↦ by
    rw [show G R = ⋂ r ∈ Finset.Icc 1 R, {ω | walkSum Z r ω ≤ v} by ext; simp [G]]
    exact Finset.measurableSet_biInter _ fun r _ ↦
      measurableSet_le (measurable_walkSum_local hZ r) measurable_const
  have hG_iInter : (⋂ R : ℕ, G R) = {ω | ∀ r : ℕ, 1 ≤ r → walkSum Z r ω ≤ v} := by
    ext ω; simp only [G, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨fun h r hr ↦ h r r ⟨hr, le_rfl⟩, fun h R r hr ↦ h r hr.1⟩
  have ht := tendsto_measure_iInter_atTop (fun R ↦ (hG_m R).nullMeasurableSet)
    (fun _ _ hab _ hω r hr ↦ hω r (Finset.Icc_subset_Icc_right hab hr)) ⟨0, measure_ne_top P _⟩
  rw [hG_iInter] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

private lemma lintegral_ladder_prod_fin {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (k R : ℕ) (u : ℝ) :
    let E_k := firstAscLadderEvent Y (k + 1)
    let A_fin := E_k ∩ {ω | walkSum Y (k + 1) ω ≤ u} ∩
      {ω | ∀ r ∈ Finset.Icc 1 R, walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω}
    let μ_k := (P.restrict E_k).map (walkSum Y (k + 1))
    P A_fin = ∫⁻ s in Set.Ioc 0 u,
      P {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Y r ω ≤ u - s} ∂μ_k := by
  classical
  intro E_k A_fin μ_k
  let U : Ω → Fin (k + 1) → ℝ := fun ω i ↦ Y i.val ω
  let V : Ω → Fin R → ℝ := fun ω i ↦ Y (k + 1 + i.val) ω
  let V₀ : Ω → Fin R → ℝ := fun ω i ↦ Y i.val ω
  have hU_m : Measurable U := measurable_pi_iff.mpr fun i ↦ hmeas i.val
  have hV_m : Measurable V := measurable_pi_iff.mpr fun i ↦ hmeas (k + 1 + i.val)
  have hV₀_m : Measurable V₀ := measurable_pi_iff.mpr fun i ↦ hmeas i.val
  have hindUV : IndepFun U V P :=
    indepFun_fin_blocks hind (fun i ↦ (hmeas i).aemeasurable) (k + 1) R
  have hV_id : IdentDistrib V V₀ P P := identDistrib_fin_shift hind hident (k + 1) R
  let B : Set (Fin (k + 1) → ℝ) :=
    {x | (∀ j ∈ Finset.Ico 1 (k + 1), finPrefSum x j ≤ 0) ∧ 0 < finPrefSum x (k + 1)}
  have hB_m : MeasurableSet B := by
    rw [show B = (⋂ j ∈ Finset.Ico 1 (k + 1), {x | finPrefSum x j ≤ 0}) ∩
        {x | 0 < finPrefSum x (k + 1)} by ext; simp [B]]
    exact (Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_le (measurable_finPrefSum j) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_finPrefSum (k + 1)))
  have hEU : E_k = U ⁻¹' B := by
    ext ω; simp only [E_k, B, Set.mem_preimage, Set.mem_ofPred_eq, mem_firstAscLadderEvent_succ]
    refine and_congr (forall₂_congr fun j hj ↦ ?_) ?_
    · rw [finPrefSum_eq_walkSum_zero Y (k + 1) j (Finset.mem_Ico.mp hj).2.le ω]
    · rw [finPrefSum_eq_walkSum_zero Y (k + 1) (k + 1) le_rfl ω]
  let C : Set ((Fin (k + 1) → ℝ) × (Fin R → ℝ)) :=
    {p | p.1 ∈ B ∧ finPrefSum p.1 (k + 1) ≤ u ∧
      ∀ r ∈ Finset.Icc 1 R, finPrefSum p.2 r ≤ u - finPrefSum p.1 (k + 1)}
  have hC_m : MeasurableSet C := by
    have h3 : MeasurableSet {p : (Fin (k + 1) → ℝ) × (Fin R → ℝ) |
        ∀ r ∈ Finset.Icc 1 R, finPrefSum p.2 r ≤ u - finPrefSum p.1 (k + 1)} := by
      rw [show {p : (Fin (k + 1) → ℝ) × (Fin R → ℝ) |
          ∀ r ∈ Finset.Icc 1 R, finPrefSum p.2 r ≤ u - finPrefSum p.1 (k + 1)} =
          ⋂ r ∈ Finset.Icc 1 R, {p | finPrefSum p.2 r ≤ u - finPrefSum p.1 (k + 1)} by ext; simp]
      exact Finset.measurableSet_biInter _ fun r _ ↦ measurableSet_le
        ((measurable_finPrefSum r).comp measurable_snd)
        (measurable_const.sub ((measurable_finPrefSum (k + 1)).comp measurable_fst))
    rw [show C = ({p : (Fin (k + 1) → ℝ) × (Fin R → ℝ) | p.1 ∈ B} ∩
        {p | finPrefSum p.1 (k + 1) ≤ u}) ∩
        {p | ∀ r ∈ Finset.Icc 1 R, finPrefSum p.2 r ≤ u - finPrefSum p.1 (k + 1)} by
      ext p; simp [C, and_assoc]]
    exact ((hB_m.preimage measurable_fst).inter (measurableSet_le
      ((measurable_finPrefSum (k + 1)).comp measurable_fst) measurable_const)).inter h3
  have hA_pre : A_fin = (fun ω ↦ (U ω, V ω)) ⁻¹' C := by
    ext ω; simp only [A_fin, C, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hEU]
    rw [finPrefSum_eq_walkSum_zero Y (k + 1) (k + 1) le_rfl ω,
      show (∀ r ∈ Finset.Icc 1 R,
          walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω) ↔
          (∀ r ∈ Finset.Icc 1 R, finPrefSum (V ω) r ≤ u - walkSum Y (k + 1) ω) from
        forall₂_congr fun r hr ↦ by
          rw [finPrefSum_eq_walkSum Y (k + 1) R r (Finset.mem_Icc.mp hr).2 ω], and_assoc]
  let g : ℝ → ℝ≥0∞ := fun s ↦
    if s ≤ u then P {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Y r ω ≤ u - s} else 0
  have hg_m : Measurable g :=
    Measurable.ite measurableSet_Iic (Antitone.measurable fun _ _ h12 ↦
      measure_mono fun _ hω r hr ↦ (hω r hr).trans (sub_le_sub_left h12 u)) measurable_const
  have hg_prod : ∀ x : Fin (k + 1) → ℝ,
      (P.map V₀) (Prod.mk x ⁻¹' C) = B.indicator (fun y ↦ g (finPrefSum y (k + 1))) x := fun x ↦ by
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      by_cases hxu : finPrefSum x (k + 1) ≤ u
      · rw [show g (finPrefSum x (k + 1)) =
            P {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Y r ω ≤ u - finPrefSum x (k + 1)} from
            ite_eq_left hxu,
          show Prod.mk x ⁻¹' C =
            ⋂ r ∈ Finset.Icc 1 R, {v : Fin R → ℝ | finPrefSum v r ≤ u - finPrefSum x (k + 1)} by
              ext v; simp only [C, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
                Finset.mem_Icc, hxB, hxu, true_and, and_imp],
          Measure.map_apply hV₀_m (Finset.measurableSet_biInter _ fun r _ ↦
            measurableSet_le (measurable_finPrefSum r) measurable_const)]
        congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        exact forall₂_congr fun r hr ↦ by
          rw [finPrefSum_eq_walkSum_zero Y R r (Finset.mem_Icc.mp hr).2 ω]
      · rw [show g (finPrefSum x (k + 1)) = 0 from ite_eq_right hxu, show Prod.mk x ⁻¹' C = ∅ by
          ext v; simp only [C, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]; exact fun h ↦ hxu h.2.1, measure_empty]
    · rw [Set.indicator_of_notMem hxB, show Prod.mk x ⁻¹' C = ∅ by
        ext v; simp only [C, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]; exact fun h ↦ hxB h.1, measure_empty]
  have hPA : P A_fin = ∫⁻ x in B, g (∑ i, x i) ∂(P.map U) := by
    rw [hA_pre, ← Measure.map_apply (hU_m.prodMk hV_m) hC_m,
      hindUV.map_prod_eq_prod_map_map hU_m.aemeasurable hV_m.aemeasurable, hV_id.map_eq,
      Measure.prod_apply hC_m]
    simp_rw [hg_prod, finPrefSum_self]; rw [lintegral_indicator hB_m]
  have hμk_eq : ∫⁻ x in B, g (∑ i, x i) ∂(P.map U) = ∫⁻ z, g z ∂μ_k := by
    have hfun : Measurable (fun x : Fin (k + 1) → ℝ ↦ g (∑ i, x i)) :=
      hg_m.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)
    have hμk_def : μ_k = (P.restrict (U ⁻¹' B)).map (walkSum Y (k + 1)) := by
      dsimp only [μ_k]; rw [hEU]
    rw [← lintegral_indicator hB_m, lintegral_map (hfun.indicator hB_m) hU_m, hμk_def,
      lintegral_map hg_m (measurable_walkSum_local hmeas (k + 1)),
      ← lintegral_indicator (hU_m hB_m)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : U ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω),
        walkSum_def, ← Fin.sum_univ_eq_sum_range]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hω)]
  have hμk_Iic0 : μ_k (Set.Iic 0) = 0 := by
    rw [Measure.map_apply (measurable_walkSum_local hmeas (k + 1)) measurableSet_Iic,
      Measure.restrict_apply ((measurable_walkSum_local hmeas (k + 1)) measurableSet_Iic)]
    have hempty : (walkSum Y (k + 1) ⁻¹' Set.Iic 0) ∩ E_k = ∅ := by
      ext ω; simp only [E_k, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        mem_firstAscLadderEvent_succ, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, _, hgt⟩; exact hle.not_gt hgt
    rw [hempty, measure_empty]
  have hμk_ae_pos : ∀ᵐ s ∂μ_k, 0 < s := by
    rw [ae_iff, show {s : ℝ | ¬ 0 < s} = Set.Iic 0 by ext; simp]; exact hμk_Iic0
  rw [hPA, hμk_eq, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [hμk_ae_pos] with s hs_pos
  dsimp only [g]
  by_cases hsu : s ≤ u
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs_pos, hsu⟩), ite_eq_left hsu]
  · rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc 0 u) ↦ hsu h.2), ite_eq_right hsu]

/-- **Defective renewal equation for `walkAllSurvProb`**: for any measurable i.i.d. real-valued
random variables `Y : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and every `0 ≤ u`,
`walkAllSurvProb P Y u = walkAllSurvProb P Y 0 +
  ∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂(ascLadderMeasure P Y)`. -/
theorem walkAllSurvProb_eq_ascLadder_renewal {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) {u : ℝ} (hu : 0 ≤ u) :
    walkAllSurvProb P Y u = walkAllSurvProb P Y 0 +
      ∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂(ascLadderMeasure P Y) := by
  let E_inf : Set Ω := {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0}
  let E_k : ℕ → Set Ω := fun k ↦ firstAscLadderEvent Y (k + 1)
  let A : ℕ → Set Ω := fun k ↦ E_k k ∩ {ω | walkSum Y (k + 1) ω ≤ u} ∩
    {ω | ∀ r : ℕ, 1 ≤ r → walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω}
  have hS_m : ∀ k, Measurable (walkSum Y k) := measurable_walkSum_local hmeas
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦ by
    refine ((measurableSet_firstAscLadderEvent hmeas (k + 1)).inter
      (measurableSet_le (hS_m (k + 1)) measurable_const)).inter ?_
    rw [show {ω | ∀ r : ℕ, 1 ≤ r →
        walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω} =
        ⋂ r : ℕ, ⋂ (_ : 1 ≤ r),
          {ω | walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω} by ext; simp]
    exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_walkSum_local (fun i ↦ hmeas (k + 1 + i)) r)
        (measurable_const.sub (hS_m (k + 1)))
  have hdisj_A : Pairwise (Disjoint on A) := fun _ _ hij ↦
    (pairwise_disjoint_firstAscLadderEvent Y (Nat.succ_ne_succ_iff.mpr hij)).mono
      (Set.inter_subset_left.trans Set.inter_subset_left)
      (Set.inter_subset_left.trans Set.inter_subset_left)
  have hdisj_inf : Disjoint E_inf (⋃ k : ℕ, A k) := by
    rw [Set.disjoint_left]; rintro ω hinf hU; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
    exact (hinf (k + 1) (Nat.succ_pos k)).not_gt ((mem_firstAscLadderEvent_succ.mp hk.1.1).2)
  have hdecomp : {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} = E_inf ∪ ⋃ k : ℕ, A k := by
    ext ω; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hle
      by_cases h0 : ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0
      · exact Or.inl h0
      · push Not at h0
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (by rw [iUnion_firstAscLadderEvent_succ]; exact h0)
        refine Or.inr ⟨k, ⟨hk, hle (k + 1) (Nat.succ_pos k)⟩, fun r hr ↦ ?_⟩
        linarith [hle (k + 1 + r) (by omega), walkSum_add Y (k + 1) r ω]
    · rintro (hinf | ⟨k, ⟨hk, hku⟩, htail⟩) n hn
      · exact (hinf n hn).trans hu
      · rcases lt_trichotomy n (k + 1) with hlt | rfl | hgt
        · exact ((mem_firstAscLadderEvent_succ.mp hk).1 n
            (Finset.mem_Ico.mpr ⟨hn, hlt⟩)).trans hu
        · exact hku
        · have hadd := walkSum_add Y (k + 1) (n - (k + 1)) ω
          rw [show k + 1 + (n - (k + 1)) = n by omega] at hadd
          linarith [htail (n - (k + 1)) (by omega)]
  have hPA_eq : ∀ k : ℕ, P.real (A k) =
      ∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s)
        ∂((P.restrict (E_k k)).map (walkSum Y (k + 1))) := fun k ↦ by
    let μ_k := (P.restrict (E_k k)).map (walkSum Y (k + 1))
    have : IsFiniteMeasure μ_k := inferInstance
    let A_fin : ℕ → Set Ω := fun R ↦ E_k k ∩ {ω | walkSum Y (k + 1) ω ≤ u} ∩
      {ω | ∀ r ∈ Finset.Icc 1 R, walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω}
    have hA_fin_m : ∀ R, MeasurableSet (A_fin R) := fun R ↦ by
      refine ((measurableSet_firstAscLadderEvent hmeas (k + 1)).inter
        (measurableSet_le (hS_m (k + 1)) measurable_const)).inter ?_
      rw [show {ω | ∀ r ∈ Finset.Icc 1 R,
          walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω} =
          ⋂ r ∈ Finset.Icc 1 R,
            {ω | walkSum (fun i ↦ Y (k + 1 + i)) r ω ≤ u - walkSum Y (k + 1) ω} by ext; simp]
      exact Finset.measurableSet_biInter _ fun r _ ↦
        measurableSet_le (measurable_walkSum_local (fun i ↦ hmeas (k + 1 + i)) r)
          (measurable_const.sub (hS_m (k + 1)))
    have hA_iInter : (⋂ R : ℕ, A_fin R) = A k := by
      ext ω; simp only [A_fin, A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨(h 0).1, fun r hr ↦ (h r).2 r ⟨hr, le_rfl⟩⟩,
        fun h R ↦ ⟨h.1, fun r hr ↦ h.2 r hr.1⟩⟩
    have hlim_lhs : Tendsto (fun R : ℕ ↦ P.real (A_fin R)) atTop (𝓝 (P.real (A k))) := by
      have ht := tendsto_measure_iInter_atTop (fun R ↦ (hA_fin_m R).nullMeasurableSet)
        (fun _ _ hab _ hω ↦ ⟨hω.1, fun r hr ↦ hω.2 r (Finset.Icc_subset_Icc_right hab hr)⟩)
        ⟨0, measure_ne_top P _⟩
      rw [hA_iInter] at ht; exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
    let fR : ℕ → ℝ → ℝ := fun R s ↦
      P.real {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Y r ω ≤ u - s}
    have hm_f : ∀ R, Measurable (fun s ↦ P {ω | ∀ r ∈ Finset.Icc 1 R, walkSum Y r ω ≤ u - s}) :=
      fun R ↦ Antitone.measurable fun _ _ hab ↦ measure_mono (by
        intro ω hω r hr; exact (hω r hr).trans (sub_le_sub_left hab u))
    have hfR_eq : ∀ R : ℕ, P.real (A_fin R) = ∫ s in Set.Ioc 0 u, fR R s ∂μ_k := fun R ↦ by
      rw [measureReal_def, lintegral_ladder_prod_fin hmeas hind hident k R u, ← integral_toReal
        (hm_f R).aemeasurable.restrict (ae_of_all _ fun _ ↦ measure_lt_top P _)]; rfl
    have hfR_m : ∀ R, AEStronglyMeasurable (fR R) (μ_k.restrict (Set.Ioc 0 u)) := fun R ↦
      (hm_f R).ennreal_toReal.aestronglyMeasurable
    have hlim_rhs : Tendsto (fun R : ℕ ↦ P.real (A_fin R)) atTop
        (𝓝 (∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂μ_k)) := by
      simp_rw [hfR_eq]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hfR_m
        (integrable_const (1 : ℝ)) (fun R ↦ ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        (ae_of_all _ fun s ↦ tendsto_walkSurv_fin Y hmeas (u - s))
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hsum_int : (∑' k : ℕ, P.real (A k)) =
      ∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂(ascLadderMeasure P Y) := by
    have hφ_m : Measurable (fun s ↦ walkAllSurvProb P Y (u - s)) :=
      (monotone_walkAllSurvProb P Y).measurable.comp (measurable_const.sub measurable_id)
    have hμ_fin : IsFiniteMeasure (ascLadderMeasure P Y) := isFiniteMeasure_ascLadderMeasure hmeas
    have h_int_eq_lint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        (∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂ν) =
          (∫⁻ s in Set.Ioc 0 u, ENNReal.ofReal (walkAllSurvProb P Y (u - s)) ∂ν).toReal :=
      fun ν _ ↦ integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ walkAllSurvProb_nonneg P Y _) hφ_m.aestronglyMeasurable
    rw [h_int_eq_lint (ascLadderMeasure P Y), ascLadderMeasure_def,
      Measure.restrict_sum_of_countable, lintegral_sum_measure,
      ENNReal.tsum_toReal_eq fun k ↦ by
        have : IsFiniteMeasure ((P.restrict (E_k k)).map (walkSum Y (k + 1))) := inferInstance
        have hle : (∫⁻ s in Set.Ioc 0 u, ENNReal.ofReal (walkAllSurvProb P Y (u - s))
            ∂((P.restrict (E_k k)).map (walkSum Y (k + 1)))) ≤
            ∫⁻ _ in Set.Ioc 0 u, (1 : ℝ≥0∞) ∂((P.restrict (E_k k)).map (walkSum Y (k + 1))) :=
          lintegral_mono fun _ ↦ ENNReal.ofReal_le_one.mpr (walkAllSurvProb_le_one P Y _)
        exact (hle.trans_lt (by simp [measure_lt_top])).ne]
    refine tsum_congr fun k ↦ ?_
    rw [hPA_eq k, h_int_eq_lint ((P.restrict (E_k k)).map (walkSum Y (k + 1)))]
  rw [walkAllSurvProb_apply, hdecomp, measureReal_union hdisj_inf (MeasurableSet.iUnion hA_m),
    show P.real E_inf = walkAllSurvProb P Y 0 from rfl, measureReal_def,
    measure_iUnion hdisj_A hA_m, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _]
  simp_rw [← measureReal_def, hsum_int]

end RenewalEquation

/-! ### 4. Sparre Andersen Pollaczek–Khinchine series representations -/

section PollaczekKhinchineSeries

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma walkAllSurvProb_clamped_step_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) {u : ℝ} (z : ℝ) :
    let φc : ℝ → ℝ := fun v ↦ if 0 ≤ v then walkAllSurvProb P Y v else 0
    φc (u - z) = (Set.Iic u).indicator (fun _ ↦ walkAllSurvProb P Y 0) z +
      ∫ s, φc (u - (z + s)) ∂(ascLadderMeasure P Y) := by
  intro φc
  set μ := ascLadderMeasure P Y
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_ascLadderMeasure hmeas
  by_cases hzu : z ≤ u
  · have huz : 0 ≤ u - z := sub_nonneg.mpr hzu
    rw [show φc (u - z) = walkAllSurvProb P Y (u - z) from ite_eq_left huz,
      Set.indicator_of_mem hzu, walkAllSurvProb_eq_ascLadder_renewal hmeas hind hident huz]
    congr 1
    have hcongr : (Set.Ioc 0 (u - z)).indicator (fun s ↦ walkAllSurvProb P Y ((u - z) - s)) =ᵐ[μ]
        fun s ↦ φc (u - (z + s)) := by
      filter_upwards [ae_pos_ascLadderMeasure P hmeas] with s hs_pos
      by_cases hsu : s ≤ u - z
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs_pos, hsu⟩)]
        dsimp only [φc]; rw [ite_eq_left (by linarith), show u - (z + s) = (u - z) - s by ring]
      · rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc 0 (u - z)) ↦ hsu h.2)]
        dsimp only [φc]; rw [ite_eq_right (by linarith)]
    rw [← integral_indicator measurableSet_Ioc, integral_congr_ae hcongr]
  · have huz : ¬ (0 ≤ u - z) := by linarith
    rw [show φc (u - z) = 0 from ite_eq_right huz, Set.indicator_of_notMem hzu, zero_add]
    have hcongr : (fun s ↦ φc (u - (z + s))) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_pos_ascLadderMeasure P hmeas] with s hs_pos
      dsimp only [φc]; exact ite_eq_right (by linarith)
    rw [integral_congr_ae hcongr, integral_zero]

private lemma integrable_clamped_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (u : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun z : ℝ ↦ if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0) ν := by
  have hφc_m : Measurable (fun v : ℝ ↦ if 0 ≤ v then walkAllSurvProb P Y v else 0) :=
    Measurable.ite measurableSet_Ici (monotone_walkAllSurvProb P Y).measurable measurable_const
  refine (integrable_const (1 : ℝ)).mono'
    (hφc_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (walkAllSurvProb_nonneg P Y _)]; exact walkAllSurvProb_le_one P Y _
  · rw [norm_zero]; exact zero_le_one

private lemma iter_clamped_step_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) {u : ℝ} (n : ℕ) :
    ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
        ∂((ascLadderMeasure P Y).convolutionPower n) =
      walkAllSurvProb P Y 0 *
        (((ascLadderMeasure P Y).convolutionPower n).real (Set.Iic u)) +
      ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
        ∂((ascLadderMeasure P Y).convolutionPower (n + 1)) := by
  set μ := ascLadderMeasure P Y
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_ascLadderMeasure hmeas
  have hμn_fin : ∀ m, IsFiniteMeasure (μ.convolutionPower m) := fun m ↦ inferInstance
  let φc : ℝ → ℝ := fun v ↦ if 0 ≤ v then walkAllSurvProb P Y v else 0
  let f₁ : ℝ → ℝ := fun z ↦ φc (u - z)
  let f₂ : ℝ → ℝ := (Set.Iic u).indicator (fun _ ↦ walkAllSurvProb P Y 0)
  let f₃ : ℝ → ℝ := fun z ↦ ∫ s, φc (u - (z + s)) ∂μ
  have hf₁ : Integrable f₁ (μ.convolutionPower n) := integrable_clamped_sub u _
  have hf₂ : Integrable f₂ (μ.convolutionPower n) :=
    (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ z, f₁ z = f₂ z + f₃ z := walkAllSurvProb_clamped_step_eq hmeas hind hident
  have hf₃ : Integrable f₃ (μ.convolutionPower n) :=
    (show f₃ = f₁ - f₂ from funext fun z ↦ by simp only [Pi.sub_apply]; linarith [hpt z]) ▸
      (hf₁.sub hf₂)
  have hJ_split : (∫ z, f₁ z ∂(μ.convolutionPower n)) =
      ∫ z, f₂ z ∂(μ.convolutionPower n) + ∫ z, f₃ z ∂(μ.convolutionPower n) := by
    rw [show f₁ = fun z ↦ f₂ z + f₃ z from funext hpt, integral_add hf₂ hf₃]
  have h2 : ∫ z, f₂ z ∂(μ.convolutionPower n) =
      walkAllSurvProb P Y 0 * ((μ.convolutionPower n).real (Set.Iic u)) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : ∫ z, f₃ z ∂(μ.convolutionPower n) = ∫ w, f₁ w ∂(μ.convolutionPower (n + 1)) := by
    have hf_conv : Integrable f₁ (μ.convolutionPower n ∗ μ) := integrable_clamped_sub u _
    rw [Measure.convolutionPower_succ, integral_conv hf_conv]
  exact hJ_split.trans (congrArg₂ (· + ·) h2 h3)

private lemma iter_clamped_telescoping {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    ∑ k ∈ Finset.range m,
        walkAllSurvProb P Y 0 * (((ascLadderMeasure P Y).convolutionPower k).real (Set.Iic u)) =
      walkAllSurvProb P Y u -
        ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
          ∂((ascLadderMeasure P Y).convolutionPower m) := by
  let J : ℕ → ℝ := fun k ↦
    ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
      ∂((ascLadderMeasure P Y).convolutionPower k)
  have htele : ∑ k ∈ Finset.range m, (J k - J (k + 1)) = J 0 - J m := by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hstep : ∀ k, walkAllSurvProb P Y 0 *
      (((ascLadderMeasure P Y).convolutionPower k).real (Set.Iic u)) = J k - J (k + 1) :=
    fun k ↦ by linarith [iter_clamped_step_eq hmeas hind hident (u := u) k]
  have hJ0 : J 0 = walkAllSurvProb P Y u := by
    dsimp only [J]; rw [Measure.convolutionPower_zero, integral_dirac, sub_zero, ite_eq_left hu]
  simp_rw [hstep, htele, hJ0]; rfl

/-- Summability of `n ↦ ((ascLadderMeasure P Y).convolutionPower n).real (Set.Iic u)` when
`0 < walkAllSurvProb P Y 0` and `0 ≤ u`. -/
theorem summable_convolutionPower_ascLadderMeasure_real_Iic {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h0 : 0 < walkAllSurvProb P Y 0) {u : ℝ} (hu : 0 ≤ u) :
    Summable fun n : ℕ ↦ ((ascLadderMeasure P Y).convolutionPower n).real (Set.Iic u) := by
  set μ := ascLadderMeasure P Y
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_ascLadderMeasure hmeas
  have hJ_nn : ∀ k, 0 ≤ ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
      ∂(μ.convolutionPower k) := fun k ↦ integral_nonneg fun z ↦ by
    split_ifs; exacts [walkAllSurvProb_nonneg P Y _, le_rfl]
  have hsum_le : ∀ m,
      ∑ k ∈ Finset.range m, walkAllSurvProb P Y 0 * ((μ.convolutionPower k).real (Set.Iic u)) ≤
        walkAllSurvProb P Y u := fun m ↦ by
    rw [iter_clamped_telescoping hmeas hind hident hu m]; linarith [hJ_nn m]
  exact (summable_mul_left_iff h0.ne').mp (summable_of_sum_range_le
    (fun _ ↦ mul_nonneg (walkAllSurvProb_nonneg P Y 0) measureReal_nonneg) hsum_le)

/-- **Sparre Andersen Pollaczek–Khinchine series formula** (defective ladder measure form):
for measurable i.i.d. increments `Y` on `(Ω, P)` with `0 < walkAllSurvProb P Y 0` and `0 ≤ u`,
`walkAllSurvProb P Y u = walkAllSurvProb P Y 0 *
  ∑' n : ℕ, ((ascLadderMeasure P Y).convolutionPower n).real (Set.Iic u)`. -/
theorem walkAllSurvProb_eq_tsum_ascLadder {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (h0 : 0 < walkAllSurvProb P Y 0)
    {u : ℝ} (hu : 0 ≤ u) :
    walkAllSurvProb P Y u = walkAllSurvProb P Y 0 *
      ∑' n : ℕ, ((ascLadderMeasure P Y).convolutionPower n).real (Set.Iic u) := by
  have hμ_fin : IsFiniteMeasure (ascLadderMeasure P Y) := isFiniteMeasure_ascLadderMeasure hmeas
  let J : ℕ → ℝ := fun k ↦
    ∫ z, (if 0 ≤ u - z then walkAllSurvProb P Y (u - z) else 0)
      ∂((ascLadderMeasure P Y).convolutionPower k)
  have hJ_lim : Tendsto J atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - walkAllSurvProb P Y 0)
        (by linarith [walkAllSurvProb_le_one P Y 0]) (by linarith))
      (fun k ↦ integral_nonneg fun z ↦ by split_ifs; exacts [walkAllSurvProb_nonneg P Y _, le_rfl])
      fun k ↦ ?_
    have hle : J k ≤ ∫ _ : ℝ, (1 : ℝ) ∂((ascLadderMeasure P Y).convolutionPower k) :=
      integral_mono (integrable_clamped_sub u _) (integrable_const 1) fun z ↦ by
        split_ifs; exacts [walkAllSurvProb_le_one P Y _, zero_le_one]
    rw [integral_const, smul_eq_mul, mul_one, convolutionPower_ascLadderMeasure_real_univ hmeas k,
      ascLadderMeasure_real_univ_eq_one_sub hmeas] at hle; exact hle
  have hpart_lim : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, walkAllSurvProb P Y 0 *
      (((ascLadderMeasure P Y).convolutionPower k).real (Set.Iic u)))
      atTop (𝓝 (walkAllSurvProb P Y u)) := by
    rw [show (fun m ↦ ∑ k ∈ Finset.range m, walkAllSurvProb P Y 0 *
        (((ascLadderMeasure P Y).convolutionPower k).real (Set.Iic u))) =
        fun m ↦ walkAllSurvProb P Y u - J m from
      funext fun m ↦ iter_clamped_telescoping hmeas hind hident hu m]
    simpa only [sub_zero] using tendsto_const_nhds.sub hJ_lim
  have hs := summable_convolutionPower_ascLadderMeasure_real_Iic hmeas hind hident h0 hu
  rw [← tsum_mul_left]
  exact tendsto_nhds_unique hpart_lim (hs.mul_left _).hasSum.tendsto_sum_nat

/-- Summability of the normalized ascending-ladder geometric-convolution series when
`0 < walkAllSurvProb P Y 0` and `0 ≤ u`. -/
theorem summable_pow_mul_convolutionPower_ascLadderNormMeasure_real_Iic {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (h0 : 0 < walkAllSurvProb P Y 0) {u : ℝ} (hu : 0 ≤ u) :
    Summable fun n : ℕ ↦ (1 - walkAllSurvProb P Y 0) ^ (n + 1) *
      ((ascLadderNormMeasure P Y).convolutionPower (n + 1)).real (Set.Iic u) := by
  have hs := (summable_convolutionPower_ascLadderMeasure_real_Iic
    hmeas hind hident h0 hu).comp_injective Nat.succ_injective
  refine hs.congr fun n ↦ ?_
  rw [Function.comp_apply, convolutionPower_ascLadderMeasure_real_eq_pow_mul hmeas (n + 1) _,
    ascLadderMeasure_real_univ_eq_one_sub hmeas]

/-- **Sparre Andersen Pollaczek–Khinchine series formula** (normalized ladder height form):
for measurable i.i.d. increments `Y` on `(Ω, P)` with `0 < walkAllSurvProb P Y 0` and `0 ≤ u`,
`walkAllSurvProb P Y u = walkAllSurvProb P Y 0 *
  (1 + ∑' n : ℕ, (1 - walkAllSurvProb P Y 0) ^ (n + 1) *
    ((ascLadderNormMeasure P Y).convolutionPower (n + 1)).real (Set.Iic u))`. -/
theorem walkAllSurvProb_eq_tsum_ascLadderNorm {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (h0 : 0 < walkAllSurvProb P Y 0)
    {u : ℝ} (hu : 0 ≤ u) :
    walkAllSurvProb P Y u = walkAllSurvProb P Y 0 *
      (1 + ∑' n : ℕ, (1 - walkAllSurvProb P Y 0) ^ (n + 1) *
        ((ascLadderNormMeasure P Y).convolutionPower (n + 1)).real (Set.Iic u)) := by
  have hs := summable_convolutionPower_ascLadderMeasure_real_Iic hmeas hind hident h0 hu
  rw [walkAllSurvProb_eq_tsum_ascLadder hmeas hind hident h0 hu, hs.tsum_eq_zero_add]
  have hdirac : ((ascLadderMeasure P Y).convolutionPower 0).real (Set.Iic u) = 1 := by
    simp [Measure.convolutionPower_zero, measureReal_def, Measure.dirac_apply', hu]
  rw [hdirac]; congr 2; refine tsum_congr fun n ↦ ?_
  rw [convolutionPower_ascLadderMeasure_real_eq_pow_mul hmeas (n + 1) _,
    ascLadderMeasure_real_univ_eq_one_sub hmeas]

end PollaczekKhinchineSeries

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma iIndepFun_const_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : iIndepFun (fun _ : ℕ ↦ fun _ : Ω ↦ c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, c ∈ sets i
  · have hl : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
    have hr : ∀ i ∈ S, P ((fun _ : Ω ↦ c) ⁻¹' sets i) = 1 := fun i hi ↦ by
      rw [show (fun _ : Ω ↦ c) ⁻¹' sets i = Set.univ by ext; simp [hall i hi], measure_univ]
    rw [hl, measure_univ, Finset.prod_eq_one hr]
  · push Not at hall; obtain ⟨j, hjS, hj⟩ := hall
    have hl : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; exact hj (h j hjS)
    have hj0 : P ((fun _ : Ω ↦ c) ⁻¹' sets j) = 0 := by
      rw [show (fun _ : Ω ↦ c) ⁻¹' sets j = ∅ by ext; simp [hj], measure_empty]
    rw [hl, measure_empty,
      (Finset.prod_eq_zero (f := fun i ↦ P ((fun _ : Ω ↦ c) ⁻¹' sets i)) hjS hj0).symm]

/-- **Sharpness witness (`φ(0) = 1`, vanishing ladder measure)**: for `Y _ _ = 0` on any
probability space `(Ω, P)`, `walkAllSurvProb P Y 0 = 1`, `ascLadderMeasure P Y = 0`, and
`¬ IsProbabilityMeasure (ascLadderNormMeasure P Y)`. -/
theorem zeroWalk_ascLadder_witness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let Y : ℕ → Ω → ℝ := fun _ _ ↦ 0
    (∀ n, Measurable (Y n)) ∧ iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
      walkAllSurvProb P Y 0 = 1 ∧ ascLadderMeasure P Y = 0 ∧
      (ascLadderMeasure P Y).real Set.univ = 0 ∧ ascLadderNormMeasure P Y = 0 ∧
      ¬ IsProbabilityMeasure (ascLadderNormMeasure P Y) ∧
      (∀ u : ℝ, 0 ≤ u → walkAllSurvProb P Y u = 1) := by
  let Y : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hmeas : ∀ n, Measurable (Y n) := fun _ ↦ measurable_const
  have hind : iIndepFun Y P := iIndepFun_const_real P 0
  have hident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun _ ↦
    IdentDistrib.refl measurable_const.aemeasurable
  have hsurv : ∀ u : ℝ, 0 ≤ u → walkAllSurvProb P Y u = 1 := fun u hu ↦ by
    rw [walkAllSurvProb_apply, show {ω : Ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} = Set.univ by
      ext ω; simp [Y, walkSum_def, hu], probReal_univ]
  have hμ0 : ascLadderMeasure P Y = 0 := by
    rw [← Measure.measure_univ_eq_zero, ascLadderMeasure_univ hmeas,
      show {ω : Ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < walkSum Y k ω} = ∅ by ext ω; simp [Y, walkSum_def],
      measure_empty]
  have hnorm0 : ascLadderNormMeasure P Y = 0 := by rw [ascLadderNormMeasure_def, hμ0, smul_zero]
  have hnot : ¬ IsProbabilityMeasure (ascLadderNormMeasure P Y) := fun h ↦ by
    have huniv := h.measure_univ; simp [hnorm0] at huniv
  refine ⟨hmeas, hind, hident, hsurv 0 le_rfl, hμ0, ?_, hnorm0, hnot, hsurv⟩
  rw [measureReal_def, hμ0]; simp

/-- **Unit positive-drift boundary witness (`φ(0) = 0`)**: for `Y _ _ = 1` on any probability
space `(Ω, P)`, `walkAllSurvProb P Y u = 0` for all `u`, and `ascLadderMeasure P Y =
ascLadderNormMeasure P Y = Measure.dirac 1`. -/
theorem unitPosDrift_ascLadder_witness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let Y : ℕ → Ω → ℝ := fun _ _ ↦ 1
    (∀ n, Measurable (Y n)) ∧ iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
      (∀ u : ℝ, walkAllSurvProb P Y u = 0) ∧
      ascLadderMeasure P Y = Measure.dirac 1 ∧ ascLadderNormMeasure P Y = Measure.dirac 1 := by
  let Y : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hmeas : ∀ n, Measurable (Y n) := fun _ ↦ measurable_const
  have hind : iIndepFun Y P := iIndepFun_const_real P 1
  have hident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun _ ↦
    IdentDistrib.refl measurable_const.aemeasurable
  have hsurv : ∀ u : ℝ, walkAllSurvProb P Y u = 0 := fun u ↦ by
    rw [walkAllSurvProb_apply]; obtain ⟨N, hN⟩ := exists_nat_gt u
    rw [show {ω : Ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ u} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      refine ⟨max N 1, le_max_right N 1, ?_⟩
      simp only [Y, walkSum_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact hN.trans_le (Nat.cast_le.mpr (le_max_left N 1)), measureReal_def, measure_empty,
      ENNReal.toReal_zero]
  have hE0 : firstAscLadderEvent Y 1 = Set.univ := by ext ω; simp [Y, walkSum_def]
  have hEk : ∀ k : ℕ, firstAscLadderEvent Y (k + 2) = ∅ := fun k ↦ by
    ext ω; simp only [mem_firstAscLadderEvent_succ, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    have h1 := hle 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simp only [Y, walkSum_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    norm_num at h1
  have hμ_eq : ascLadderMeasure P Y = Measure.dirac 1 := by
    rw [ascLadderMeasure_def]; ext s hs; rw [Measure.sum_apply _ hs, tsum_eq_single 0]
    · simp only [hE0, Measure.restrict_univ, show walkSum Y 1 = fun _ ↦ (1 : ℝ) by
        ext ω; simp [Y, walkSum_def], Measure.map_const, measure_univ, one_smul]
    · intro k hk; rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩; simp [hEk m]
  exact ⟨hmeas, hind, hident, hsurv, hμ_eq, by rw [ascLadderNormMeasure_def, hμ_eq]; simp⟩

private lemma shift_event_prob_eq {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {Y : ℕ → (ℕ → ℝ) → ℝ} (hmeas : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (K : ℕ) (v : ℝ) :
    P.real {ω | ∀ n : ℕ, 1 ≤ n → walkSum (fun i ↦ Y (K + i)) n ω ≤ v} =
      walkAllSurvProb P Y v := by
  have h_fin_eq : ∀ R : ℕ,
      P.real {ω | ∀ n ∈ Finset.Icc 1 R, walkSum (fun i ↦ Y (K + i)) n ω ≤ v} =
        P.real {ω | ∀ n ∈ Finset.Icc 1 R, walkSum Y n ω ≤ v} := fun R ↦ by
    have hid := identDistrib_fin_shift hind hident K R
    let A : Set (Fin R → ℝ) := {x | ∀ n ∈ Finset.Icc 1 R, finPrefSum x n ≤ v}
    have hA_m : MeasurableSet A := by
      rw [show A = ⋂ n ∈ Finset.Icc 1 R, {x : Fin R → ℝ | finPrefSum x n ≤ v} by ext; simp [A]]
      exact Finset.measurableSet_biInter _ fun n _ ↦
        measurableSet_le (measurable_finPrefSum n) measurable_const
    have hpre1 : {ω | ∀ n ∈ Finset.Icc 1 R, walkSum (fun i ↦ Y (K + i)) n ω ≤ v} =
        (fun ω (i : Fin R) ↦ Y (K + i.val) ω) ⁻¹' A := by
      ext ω; simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
      exact forall₂_congr fun n hn ↦ by
        rw [finPrefSum_eq_walkSum Y K R n (Finset.mem_Icc.mp hn).2 ω]
    have hpre2 : {ω | ∀ n ∈ Finset.Icc 1 R, walkSum Y n ω ≤ v} =
        (fun ω (i : Fin R) ↦ Y i.val ω) ⁻¹' A := by
      ext ω; simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
      exact forall₂_congr fun n hn ↦ by
        rw [finPrefSum_eq_walkSum_zero Y R n (Finset.mem_Icc.mp hn).2 ω]
    rw [hpre1, hpre2, measureReal_def, measureReal_def, hid.measure_mem_eq hA_m]
  have hlim1 := tendsto_walkSurv_fin (P := P) (fun i ↦ Y (K + i)) (fun i ↦ hmeas (K + i)) v
  have hlim2 := tendsto_walkSurv_fin (P := P) Y hmeas v
  simp_rw [h_fin_eq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Non-vacuity witness (binary `-2`/`+1` negative-drift walk on Rademacher product space)**:
there exists a probability space `(ℕ → ℝ, P)` and i.i.d. measurable steps `Y` taking values in
`{-2, 1}` with `P(Y_0 = 1) = P(Y_0 = -2) = 1 / 2` (mean `-1 / 2`) such that
`walkAllSurvProb P Y 0 = (3 - Real.sqrt 5) / 2 ∈ (0, 1)`,
`IsProbabilityMeasure (ascLadderNormMeasure P Y)`,
`ascLadderMeasure P Y = ENNReal.ofReal ((Real.sqrt 5 - 1) / 2) • Measure.dirac 1`,
`ascLadderNormMeasure P Y = Measure.dirac 1`, and
`walkAllSurvProb P Y u = 1 - ((Real.sqrt 5 - 1) / 2) ^ (⌊u⌋₊ + 1)` for all `0 ≤ u`. -/
theorem exists_binaryNegDrift_ascLadder_witness :
    ∃ (P : Measure (ℕ → ℝ)) (Y : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (Y n)) ∧ iIndepFun Y P ∧
      (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ (∀ n ω, Y n ω = 1 ∨ Y n ω = -2) ∧
      P.real {ω | Y 0 ω = 1} = 1 / 2 ∧ P.real {ω | Y 0 ω = -2} = 1 / 2 ∧
      walkAllSurvProb P Y 0 = (3 - Real.sqrt 5) / 2 ∧
      0 < walkAllSurvProb P Y 0 ∧ walkAllSurvProb P Y 0 < 1 ∧
      0 < (ascLadderMeasure P Y).real Set.univ ∧
      IsProbabilityMeasure (ascLadderNormMeasure P Y) ∧
      ascLadderMeasure P Y = ENNReal.ofReal ((Real.sqrt 5 - 1) / 2) • Measure.dirac 1 ∧
      ascLadderNormMeasure P Y = Measure.dirac 1 ∧
      (∀ u : ℝ, 0 ≤ u → walkAllSurvProb P Y u = 1 - ((Real.sqrt 5 - 1) / 2) ^ (⌊u⌋₊ + 1)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -2
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ f (ω n)
  have hf_m : Measurable f := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hmeas : ∀ n, Measurable (Y n) := fun n ↦ hf_m.comp (measurable_pi_apply n)
  have hind : iIndepFun Y P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp (fun _ ↦ f) (fun _ ↦ hf_m)
  have hlaw0 : ∀ n, HasLaw (Y n) (TauCeti.Probability.rademacherMeasure.map f) P := fun n ↦
    ⟨(hmeas n).aemeasurable, by
      rw [show Y n = f ∘ (fun ω : ℕ → ℝ ↦ ω n) from rfl, ← Measure.map_map hf_m
        (measurable_pi_apply n), Measure.infinitePi_map_eval]⟩
  have hident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    ⟨(hmeas j).aemeasurable, (hmeas 0).aemeasurable, (hlaw0 j).map_eq.trans (hlaw0 0).map_eq.symm⟩
  have hval : ∀ n ω, Y n ω = 1 ∨ Y n ω = -2 := fun n ω ↦ by dsimp only [Y, f]; split_ifs <;> simp
  have hf1_pre : f ⁻¹' {1} = Set.Ici (0 : ℝ) := by
    ext x; simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
    split_ifs with h <;> [simp [h]; (simp [h]; norm_num)]
  have hP1 : P.real {ω | Y 0 ω = 1} = 1 / 2 := by
    rw [show {ω : ℕ → ℝ | Y 0 ω = 1} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' (f ⁻¹' {1}) from rfl, hf1_pre,
      measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici,
      Measure.infinitePi_map_eval, ← measureReal_def,
      show Set.Ici (0 : ℝ) = (Set.Iio 0)ᶜ from (Set.compl_Iio (α := ℝ)).symm,
      probReal_compl_eq_one_sub measurableSet_Iio]
    have hIio : TauCeti.Probability.rademacherMeasure (Set.Iio 0) = 1 / 2 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iio]; norm_num
    rw [measureReal_def, hIio]; norm_num
  have hPneg2 : P.real {ω | Y 0 ω = -2} = 1 / 2 := by
    have hcompl : {ω : ℕ → ℝ | Y 0 ω = -2} = ({ω : ℕ → ℝ | Y 0 ω = 1})ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases hval 0 ω with h | h <;> simp [h] <;> norm_num
    rw [hcompl, probReal_compl_eq_one_sub
      (show MeasurableSet {ω : ℕ → ℝ | Y 0 ω = 1} from (hmeas 0) (measurableSet_singleton 1)), hP1]
    norm_num
  have hφ0_lt1 : walkAllSurvProb P Y 0 < 1 := by
    have hsub : {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0} ⊆ {ω | Y 0 ω = -2} :=
      fun ω hω ↦ by
        have h1 : Y 0 ω ≤ 0 := by simpa [walkSum_def] using hω 1 le_rfl
        rcases hval 0 ω with h | h <;> [linarith; exact h]
    rw [walkAllSurvProb_apply]; linarith [(measureReal_mono hsub).trans_eq hPneg2]
  have hae_bot : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkSum Y n ω) atTop atBot := by
    have hslln := TauCeti.Probability.strong_law_ae_infinitePi TauCeti.Probability.rademacherMeasure
      (TauCeti.Probability.integrable_rademacherMeasure f)
    have h_mean : ∫ y : ℝ, f y ∂TauCeti.Probability.rademacherMeasure = -1 / 2 := by
      rw [TauCeti.Probability.integral_rademacherMeasure,
        show f (-1) = -2 by simp [f], show f 1 = 1 by simp [f]]; norm_num
    filter_upwards [hslln] with ω hω
    rw [h_mean] at hω
    refine (hω.neg_mul_atTop (by norm_num : (-1 / 2 : ℝ) < 0)
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [smul_eq_mul, walkSum_def, Y]
    rw [mul_comm _ (n : ℝ), ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  have hex_pos_K : ∃ K : ℕ, 0 < walkAllSurvProb P Y (K : ℝ) := by
    let S_ev : ℕ → Set (ℕ → ℝ) := fun K ↦ {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ (K : ℝ)}
    have hcov : (⋃ K : ℕ, S_ev K) ∈ ae P := by
      filter_upwards [hae_bot] with ω hω
      obtain ⟨N, hN⟩ := tendsto_atTop_atBot.mp hω 0
      let M := ((Finset.range (N + 1)).image fun n ↦ walkSum Y n ω).max' (by simp)
      refine Set.mem_iUnion.mpr ⟨⌈max M 0⌉₊, fun n _ ↦ ?_⟩
      rcases le_or_gt n N with hn | hn
      · exact (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans
          ((le_max_left M 0).trans (Nat.le_ceil _))
      · exact (hN n hn.le).trans (Nat.cast_nonneg _)
    have huniv : P (⋃ K : ℕ, S_ev K) = 1 := (prob_compl_eq_zero_iff
      (MeasurableSet.iUnion fun K : ℕ ↦ measurableSet_walkAllSurvEvent hmeas (K : ℝ))).mp
      (mem_ae_iff.mp hcov)
    by_contra hnone; push Not at hnone
    have h_eq0 : (1 : ℝ≥0∞) = 0 := huniv.symm.trans (measure_iUnion_null fun K ↦
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (hnone K) (walkAllSurvProb_nonneg P Y (K : ℝ))))
    simp at h_eq0
  obtain ⟨K, hK_pos⟩ := hex_pos_K
  have hφ0_pos : 0 < walkAllSurvProb P Y 0 := by
    let E_pref : Set (ℕ → ℝ) := {ω | ∀ i ∈ Finset.range K, Y i ω = -2}
    let E_suff : Set (ℕ → ℝ) :=
      {ω | ∀ r : ℕ, 1 ≤ r → walkSum (fun i ↦ Y (K + i)) r ω ≤ 2 * (K : ℝ)}
    have hsub : E_pref ∩ E_suff ⊆ {ω | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0} := by
      rintro ω ⟨hp, hs⟩ n hn
      rcases le_or_gt n K with hnk | hnk
      · rw [walkSum_def, Finset.sum_congr rfl fun i hi ↦ hp i (Finset.mem_range.mpr
          ((Finset.mem_range.mp hi).trans_le hnk))]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · have hadd := walkSum_add Y K (n - K) ω; rw [show K + (n - K) = n by omega] at hadd
        have hpref : walkSum Y K ω = -2 * (K : ℝ) := by
          rw [walkSum_def, Finset.sum_congr rfl fun i hi ↦ hp i hi]
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        linarith [hs (n - K) (by omega)]
    let S₁ : Set ℕ := Set.range (fun i : Fin K ↦ i.val)
    let S₂ : Set ℕ := Set.range (fun i : ℕ ↦ K + i)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; have := i.isLt; dsimp at hj; omega
    let g₁ : (S₁ → ℝ) → (Fin K → ℝ) := fun x i ↦ x ⟨i.val, Set.mem_range_self i⟩
    let g₂ : (S₂ → ℝ) → (ℕ → ℝ) := fun x i ↦ x ⟨K + i, Set.mem_range_self i⟩
    have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hind_blocks : IndepFun (fun ω (i : Fin K) ↦ Y i.val ω)
        (fun ω (i : ℕ) ↦ Y (K + i) ω) P :=
      (hind.indepFun_set S₁ S₂ hdisj hmeas).comp hg₁ hg₂
    have hEp_m : MeasurableSet {x : Fin K → ℝ | ∀ i : Fin K, x i = -2} := by
      rw [show {x : Fin K → ℝ | ∀ i : Fin K, x i = -2} = ⋂ i : Fin K, {x | x i = -2} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (-2))
    have hEs_m : MeasurableSet
        {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ 2 * (K : ℝ)} := by
      rw [show {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ 2 * (K : ℝ)} =
          ⋂ r : ℕ, ⋂ (_ : 1 ≤ r), {z | (∑ i ∈ Finset.range r, z i) ≤ 2 * (K : ℝ)} by ext; simp]
      exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
    have hE_pref_eq : E_pref = (fun ω (i : Fin K) ↦ Y i.val ω) ⁻¹' {x | ∀ i : Fin K, x i = -2} := by
      ext ω; simp only [E_pref, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_range]
      exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩
    have hmul : P.real (E_pref ∩ E_suff) = P.real E_pref * P.real E_suff := by
      rw [hE_pref_eq, show E_suff = (fun ω (i : ℕ) ↦ Y (K + i) ω) ⁻¹'
          {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ 2 * (K : ℝ)} from rfl,
        measureReal_def, measureReal_def, measureReal_def,
        hind_blocks.measure_inter_preimage_eq_mul _ _ hEp_m hEs_m, ENNReal.toReal_mul]
    have hP_pref : P.real E_pref = (1 / 2 : ℝ) ^ K := by
      rw [show E_pref = ⋂ i ∈ Finset.range K, Y i ⁻¹' {-2} by ext ω; simp [E_pref], measureReal_def,
        hind.meas_biInter (S := Finset.range K) fun i _ ↦ ⟨{-2}, measurableSet_singleton (-2), rfl⟩]
      simp_rw [ENNReal.toReal_prod, ← measureReal_def, show ∀ i, P.real (Y i ⁻¹' {-2}) = 1 / 2 from
        fun i ↦ by
          rw [measureReal_def, ← Measure.map_apply (hmeas i) (measurableSet_singleton (-2)),
            (hident i).map_eq, Measure.map_apply (hmeas 0) (measurableSet_singleton (-2)),
            ← measureReal_def]; exact hPneg2, Finset.prod_const, Finset.card_range]
    have hP_suff : walkAllSurvProb P Y (K : ℝ) ≤ P.real E_suff := by
      rw [show P.real E_suff = walkAllSurvProb P Y (2 * (K : ℝ)) from
        shift_event_prob_eq hmeas hind hident K (2 * (K : ℝ))]
      exact monotone_walkAllSurvProb P Y (by linarith [Nat.cast_nonneg (α := ℝ) K])
    calc 0 < (1 / 2 : ℝ) ^ K * walkAllSurvProb P Y (K : ℝ) := by positivity
      _ ≤ P.real E_pref * P.real E_suff := by
          rw [hP_pref]; exact mul_le_mul_of_nonneg_left hP_suff (by positivity)
      _ = P.real (E_pref ∩ E_suff) := hmul.symm
      _ ≤ walkAllSurvProb P Y 0 := measureReal_mono hsub
  have h_ladder_one : ∀ k ω, ω ∈ firstAscLadderEvent Y (k + 1) → walkSum Y (k + 1) ω = 1 := by
    intro k ω hk; rcases mem_firstAscLadderEvent_succ.mp hk with ⟨hle, hgt⟩
    cases k with
    | zero =>
      simp only [walkSum_def] at hgt ⊢; rw [Finset.sum_range_one] at hgt ⊢
      rcases hval 0 ω with h | h <;> [exact h; linarith]
    | succ m =>
      have hm_le : walkSum Y (m + 1) ω ≤ 0 :=
        hle (m + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos m, by omega⟩)
      rw [walkSum_succ] at hgt ⊢
      have hm_int : ∃ z : ℤ, walkSum Y (m + 1) ω = z := by
        clear hle hgt hm_le
        induction (m + 1) with
        | zero => exact ⟨0, by simp⟩
        | succ t iht =>
          obtain ⟨z, hz⟩ := iht; rcases hval t ω with h | h
          · exact ⟨z + 1, by rw [walkSum_succ, hz, h]; push_cast; ring⟩
          · exact ⟨z - 2, by rw [walkSum_succ, hz, h]; push_cast; ring⟩
      rcases hval (m + 1) ω with h1 | hneg2
      · obtain ⟨z, hz⟩ := hm_int; rw [hz, h1] at hgt; rw [hz] at hm_le
        have hz0 : z = 0 := by
          have : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
          have : z ≤ 0 := by exact_mod_cast (by linarith : (z : ℝ) ≤ 0)
          omega
        rw [hz, hz0, h1, Int.cast_zero, zero_add]
      · linarith
  have hμ_fin : IsFiniteMeasure (ascLadderMeasure P Y) := isFiniteMeasure_ascLadderMeasure hmeas
  have hμ_dirac : ascLadderMeasure P Y =
      ENNReal.ofReal ((ascLadderMeasure P Y).real Set.univ) • Measure.dirac 1 := by
    have heach : ∀ k : ℕ, (P.restrict (firstAscLadderEvent Y (k + 1))).map (walkSum Y (k + 1)) =
        P (firstAscLadderEvent Y (k + 1)) • Measure.dirac 1 := fun k ↦ by
      have hae_eq : walkSum Y (k + 1) =ᵐ[P.restrict (firstAscLadderEvent Y (k + 1))]
          fun _ ↦ (1 : ℝ) :=
        ae_restrict_of_forall_mem (measurableSet_firstAscLadderEvent hmeas (k + 1))
          fun ω hω ↦ h_ladder_one k ω hω
      rw [Measure.map_congr hae_eq, Measure.map_const, Measure.restrict_apply_univ]
    ext s hs; rw [ascLadderMeasure_apply _ _ hs, smul_apply, smul_eq_mul]
    simp_rw [heach, smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]; congr 1
    have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ firstAscLadderEvent Y (k + 1)) :=
      fun _ _ hij ↦ pairwise_disjoint_firstAscLadderEvent Y (Nat.succ_ne_succ_iff.mpr hij)
    rw [← measure_iUnion hdisj fun k ↦ measurableSet_firstAscLadderEvent hmeas (k + 1),
      iUnion_firstAscLadderEvent_succ, ← ascLadderMeasure_univ hmeas, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (ascLadderMeasure P Y) Set.univ)]
  have hφ0_eq_half_φ2 : walkAllSurvProb P Y 0 = (1 / 2 : ℝ) * walkAllSurvProb P Y 2 := by
    have hsplit : {ω : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n → walkSum Y n ω ≤ 0} =
        {ω | Y 0 ω = -2} ∩ {ω | ∀ r : ℕ, 1 ≤ r → walkSum (fun i ↦ Y (1 + i)) r ω ≤ 2} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hY0 : Y 0 ω = -2 := by
          have h1 : Y 0 ω ≤ 0 := by simpa [walkSum_def] using h 1 le_rfl
          rcases hval 0 ω with h' | h' <;> [linarith; exact h']
        refine ⟨hY0, fun r hr ↦ ?_⟩
        have hadd := walkSum_add Y 1 r ω
        have h1 : walkSum Y 1 ω = -2 := by simp [walkSum_def, hY0]
        linarith [h (1 + r) (by omega)]
      · rintro ⟨hY0, hr⟩ n hn
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp [walkSum_def, hY0]
        · have hadd := walkSum_add Y 1 (n - 1) ω; rw [show 1 + (n - 1) = n by omega] at hadd
          have h1 : walkSum Y 1 ω = -2 := by simp [walkSum_def, hY0]
          linarith [hr (n - 1) (by omega)]
    let T₀ : Set ℕ := {0}; let T₁ : Set ℕ := Set.range (fun i : ℕ ↦ 1 + i)
    have hdisj : Disjoint T₀ T₁ := by
      rw [Set.disjoint_left]; rintro _ h0 ⟨j, rfl⟩; simp [T₀] at h0
    let q₀ : (T₀ → ℝ) → ℝ := fun x ↦ x ⟨0, Set.mem_singleton 0⟩
    let q₁ : (T₁ → ℝ) → (ℕ → ℝ) := fun x i ↦ x ⟨1 + i, Set.mem_range_self i⟩
    have hq₀ : Measurable q₀ := measurable_pi_apply _
    have hq₁ : Measurable q₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hind_0_tail : IndepFun (Y 0) (fun ω (i : ℕ) ↦ Y (1 + i) ω) P :=
      (hind.indepFun_set T₀ T₁ hdisj hmeas).comp hq₀ hq₁
    have hm_tail : MeasurableSet
        {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ (2 : ℝ)} := by
      rw [show {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ (2 : ℝ)} =
          ⋂ r : ℕ, ⋂ (_ : 1 ≤ r), {z | (∑ i ∈ Finset.range r, z i) ≤ 2} by ext; simp]
      exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
    rw [walkAllSurvProb_apply, hsplit, show {ω : ℕ → ℝ | Y 0 ω = -2} = Y 0 ⁻¹' {-2} from rfl,
      show {ω : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → walkSum (fun i ↦ Y (1 + i)) r ω ≤ 2} =
        (fun ω (i : ℕ) ↦ Y (1 + i) ω) ⁻¹'
          {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ (2 : ℝ)} from rfl,
      measureReal_def, hind_0_tail.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (-2))
        hm_tail, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      show Y 0 ⁻¹' {-2} = {ω | Y 0 ω = -2} from rfl, hPneg2,
      show ((fun ω (i : ℕ) ↦ Y (1 + i) ω) ⁻¹'
          {z : ℕ → ℝ | ∀ r : ℕ, 1 ≤ r → (∑ i ∈ Finset.range r, z i) ≤ (2 : ℝ)}) =
        {ω | ∀ r : ℕ, 1 ≤ r → walkSum (fun i ↦ Y (1 + i)) r ω ≤ 2} from rfl,
      shift_event_prob_eq hmeas hind hident 1 2]
  have h_dirac_int : ∀ {u : ℝ}, 1 ≤ u →
      (∫ s in Set.Ioc 0 u, walkAllSurvProb P Y (u - s) ∂(ascLadderMeasure P Y)) =
        (1 - walkAllSurvProb P Y 0) * walkAllSurvProb P Y (u - 1) := fun {u} hu ↦ by
    rw [hμ_dirac, Measure.restrict_smul, integral_smul_measure,
      ← integral_indicator measurableSet_Ioc, integral_dirac,
      Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨zero_lt_one, hu⟩),
      ENNReal.toReal_ofReal measureReal_nonneg, ascLadderMeasure_real_univ_eq_one_sub hmeas,
      smul_eq_mul]
  have hφ1 : walkAllSurvProb P Y 1 =
      walkAllSurvProb P Y 0 + (1 - walkAllSurvProb P Y 0) * walkAllSurvProb P Y 0 := by
    have hr := walkAllSurvProb_eq_ascLadder_renewal hmeas hind hident zero_le_one
    rw [h_dirac_int le_rfl, sub_self] at hr; exact hr
  have hφ2 : walkAllSurvProb P Y 2 =
      walkAllSurvProb P Y 0 + (1 - walkAllSurvProb P Y 0) * walkAllSurvProb P Y 1 := by
    have hr := walkAllSurvProb_eq_ascLadder_renewal hmeas hind hident (by norm_num : (0 : ℝ) ≤ 2)
    rw [h_dirac_int (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num] at hr; exact hr
  have hquad : walkAllSurvProb P Y 0 ^ 2 - 3 * walkAllSurvProb P Y 0 + 1 = 0 := by
    have hsub : walkAllSurvProb P Y 0 *
        (walkAllSurvProb P Y 0 ^ 2 - 3 * walkAllSurvProb P Y 0 + 1) = 0 := by
      calc walkAllSurvProb P Y 0 * (walkAllSurvProb P Y 0 ^ 2 - 3 * walkAllSurvProb P Y 0 + 1)
          = -2 * (walkAllSurvProb P Y 0 - (1 / 2 : ℝ) * (walkAllSurvProb P Y 0 +
              (1 - walkAllSurvProb P Y 0) * (walkAllSurvProb P Y 0 +
                (1 - walkAllSurvProb P Y 0) * walkAllSurvProb P Y 0))) := by ring
        _ = 0 := by rw [← hφ1, ← hφ2, ← hφ0_eq_half_φ2, sub_self, mul_zero]
    exact (mul_eq_zero.mp hsub).resolve_left hφ0_pos.ne'
  have hsqrt_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ0_val : walkAllSurvProb P Y 0 = (3 - Real.sqrt 5) / 2 := by
    have hfac : (walkAllSurvProb P Y 0 - (3 - Real.sqrt 5) / 2) *
        (walkAllSurvProb P Y 0 - (3 + Real.sqrt 5) / 2) = 0 := by
      calc (walkAllSurvProb P Y 0 - (3 - Real.sqrt 5) / 2) *
            (walkAllSurvProb P Y 0 - (3 + Real.sqrt 5) / 2)
          = (walkAllSurvProb P Y 0 ^ 2 - 3 * walkAllSurvProb P Y 0 + 1) +
              (5 - Real.sqrt 5 ^ 2) / 4 := by ring
        _ = 0 := by rw [hquad, Real.sq_sqrt (by norm_num)]; norm_num
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; linarith [sub_eq_zero.mp h2]
  have hμ_univ_pos : 0 < (ascLadderMeasure P Y).real Set.univ := by
    rw [ascLadderMeasure_real_univ_eq_one_sub hmeas]; linarith
  have hμ_exact :
      ascLadderMeasure P Y = ENNReal.ofReal ((Real.sqrt 5 - 1) / 2) • Measure.dirac 1 := by
    rw [hμ_dirac, ascLadderMeasure_real_univ_eq_one_sub hmeas, hφ0_val]; congr 2; ring
  have hnorm_exact : ascLadderNormMeasure P Y = Measure.dirac 1 := by
    have hreal_univ : (ascLadderMeasure P Y).real Set.univ = (Real.sqrt 5 - 1) / 2 := by
      rw [ascLadderMeasure_real_univ_eq_one_sub hmeas, hφ0_val]; ring
    rw [ascLadderNormMeasure_def, hreal_univ, hμ_exact, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith),
      ENNReal.ofReal_one, one_smul]
  have hφ_formula : ∀ u : ℝ, 0 ≤ u →
      walkAllSurvProb P Y u = 1 - ((Real.sqrt 5 - 1) / 2) ^ (⌊u⌋₊ + 1) := fun u hu ↦ by
    let α : ℝ := (Real.sqrt 5 - 1) / 2
    have hα_lt1 : α < 1 := by
      have : Real.sqrt 5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dsimp only [α]; linarith
    have hp0_eq : walkAllSurvProb P Y 0 = 1 - α := by rw [hφ0_val]; dsimp only [α]; ring
    rw [walkAllSurvProb_eq_tsum_ascLadderNorm hmeas hind hident hφ0_pos hu, hnorm_exact]
    have hterm : ∀ n : ℕ, (1 - walkAllSurvProb P Y 0) ^ (n + 1) *
        ((Measure.dirac (1 : ℝ)).convolutionPower (n + 1)).real (Set.Iic u) =
        if n < ⌊u⌋₊ then α ^ (n + 1) else 0 := fun n ↦ by
      rw [Measure.convolutionPower_dirac, nsmul_eq_mul, mul_one, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic]
      have hle_iff : ((n + 1 : ℕ) : ℝ) ≤ u ↔ n < ⌊u⌋₊ :=
        (Nat.le_floor_iff hu).symm.trans Nat.lt_iff_add_one_le.symm
      rw [show 1 - walkAllSurvProb P Y 0 = α by rw [hp0_eq]; ring]
      split_ifs with h1
      · rw [Set.indicator_of_mem (hle_iff.mpr h1), Pi.one_apply, ENNReal.toReal_one, mul_one]
      · rw [Set.indicator_of_notMem (mt hle_iff.mp h1), ENNReal.toReal_zero, mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range ⌊u⌋₊) fun n hn ↦
        ite_eq_right (by simpa [Finset.mem_range] using hn),
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn),
      show 1 + ∑ n ∈ Finset.range ⌊u⌋₊, α ^ (n + 1) = ∑ n ∈ Finset.range (⌊u⌋₊ + 1), α ^ n by
        rw [Finset.sum_range_succ', pow_zero, add_comm],
      hp0_eq, geom_sum_eq (ne_of_lt hα_lt1),
      show (1 - α) * ((α ^ (⌊u⌋₊ + 1) - 1) / (α - 1)) = 1 - α ^ (⌊u⌋₊ + 1) by
        have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα_lt1.ne; field_simp [hne]; ring]
  exact ⟨P, Y, inferInstance, hmeas, hind, hident, hval, hP1, hPneg2, hφ0_val, hφ0_pos,
    hφ0_lt1, hμ_univ_pos, isProbabilityMeasure_ascLadderNormMeasure hμ_univ_pos,
    hμ_exact, hnorm_exact, hφ_formula⟩

end Witnesses

end ProbabilityTheory

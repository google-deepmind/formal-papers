module

public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Markov Time-Shift, Past–Future Independence, Multi-Time FKG, and Rate Continuity

This module under standard Lean axioms develops the Markov restart, past–future independence,
interval-union void
probability, multi-time Harris–FKG correlation inequality, and infection-rate continuity tools on
the canonical Poisson graphical space `ProbabilityTheory.ContactGraphicalSample`.

## Main declarations

* `ProbabilityTheory.streamClockRate`, `ProbabilityTheory.pastTruncStream`,
  `ProbabilityTheory.futureRestartStream`, `ProbabilityTheory.pastTruncSample`,
  `ProbabilityTheory.bgmeShiftSample`.
* `ProbabilityTheory.measurePreserving_futureRestartStream`,
  `ProbabilityTheory.bgasurePreserving_timeShiftSample`,
  `ProbabilityTheory.indepFun_pastTruncStream_futureRestartStream`,
  `ProbabilityTheory.iIndepFun_pastTrunc_timeShift`,
  `ProbabilityTheory.indepFun_pastTruncSample_timeShiftSample`,
  `ProbabilityTheory.indepFun_pastTruncSample_restrict_pair`.
* `ProbabilityTheory.ae_pastTruncSample_hasOpenPath_iff`,
  `ProbabilityTheory.ae_timeShiftSample_hasOpenPath_iff`,
  `ProbabilityTheory.ae_infectedSet_add_eq_timeShiftSample`.
* `ProbabilityTheory.poissonStreamMeasure_real_noArrival_Ioc`,
  `ProbabilityTheory.poissonStreamMeasure_real_noArrival_Icc`,
  `ProbabilityTheory.poissonStreamMeasure_real_existsArrival_Ioc`,
  `ProbabilityTheory.poissonStreamMeasure_real_noArrival_sortedIoc`.
* `ProbabilityTheory.graphInfectedFinset`, `ProbabilityTheory.contactMultiExpect`,
  `ProbabilityTheory.integral_contactMultiExpect_eq`,
  `ProbabilityTheory.contactMultiExpect_mono`,
  `ProbabilityTheory.contactMultiExpect_mul_ge_of_monotone`,
  `ProbabilityTheory.prod_one_sub_le_contactMultiExpect_prod_compl`,
  `ProbabilityTheory.bgCont_cpSemi_rate`,
  `ProbabilityTheory.continuous_contactMultiExpect_rate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Past truncation and future restart of unit-rate Poisson clock streams -/

section PastFutureRestart

/-- Unit-rate nonnegative inter-arrival coordinate `k ↦ Real.toNNReal (w k)` of a clock stream. -/
def streamGapNNReal (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)

private lemma measurable_streamGapNNReal (k : ℕ) : Measurable (streamGapNNReal k) :=
  measurable_real_toNNReal.comp (measurable_pi_apply k)

private lemma iIndepFun_streamGapNNReal :
    iIndepFun streamGapNNReal poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)

/-- Each coordinate `w ↦ w k` of `poissonStreamMeasure` has the unit exponential law. -/
theorem hasLaw_poissonStreamMeasure_eval (k : ℕ) :
    HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ≥0)) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]
  refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
  simpa using Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure (1 : ℝ≥0)) k

private lemma hasLaw_streamGapNNReal (k : ℕ) :
    HasLaw (fun w ↦ (streamGapNNReal k w : ℝ)) (expMeasure (1 : ℝ≥0))
      poissonStreamMeasure :=
  (hasLaw_poissonStreamMeasure_eval k).congr <|
    (ae_pos_of_hasLaw_expMeasure (hasLaw_poissonStreamMeasure_eval k)).mono fun w hw ↦
      Real.coe_toNNReal (w k) hw.le

private lemma streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp [streamPartialSum_zero]
  | succ k ih => rw [streamPartialSum_succ, ih, Finset.sum_range_succ]

private lemma arrival_streamGapNNReal_coe (n : ℕ) (w : ℕ → ℝ) :
    (arrival streamGapNNReal n w : ℝ) = streamPartialSum n w := by
  rw [arrival_def, NNReal.coe_sum, streamPartialSum_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k)

/-- Past-truncated clock stream retaining exactly the arrivals of `w` in `[0, u]` and pushing all
subsequent arrivals strictly past `u`. -/
def pastTruncStream (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < renewalCountNat streamGapNNReal u w then max (w k) 0 else (u : ℝ) + 1

/-- Definitional expansion of `pastTruncStream`. -/
theorem pastTruncStream_def (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    pastTruncStream u w k =
      if k < renewalCountNat streamGapNNReal u w then max (w k) 0 else (u : ℝ) + 1 := rfl

/-- Future-restarted clock stream obtained by restarting `w` at cutoff `u` via `renewalRestart`. -/
def futureRestartStream (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (renewalRestart streamGapNNReal u k w : ℝ)

/-- Definitional expansion of `futureRestartStream`. -/
theorem futureRestartStream_def (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    futureRestartStream u w k = (renewalRestart streamGapNNReal u k w : ℝ) := rfl

/-- `pastTruncStream u` is measurable for every cutoff `u : ℝ≥0`. -/
theorem measurable_pastTruncStream (u : ℝ≥0) : Measurable (pastTruncStream u) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hc : Measurable (renewalCountNat streamGapNNReal u) :=
    measurable_renewalCountNat measurable_streamGapNNReal u
  exact Measurable.ite (measurableSet_lt measurable_const hc)
    ((measurable_pi_apply k).max measurable_const) measurable_const

/-- `futureRestartStream u` is measurable for every cutoff `u : ℝ≥0`. -/
theorem measurable_futureRestartStream (u : ℝ≥0) : Measurable (futureRestartStream u) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hr : Measurable (renewalRestart streamGapNNReal u k) := by
    cases k with
    | zero =>
      rw [renewalRestart_zero]
      exact measurable_renewalExcess measurable_streamGapNNReal u
    | succ n =>
      have hfun : renewalRestart streamGapNNReal u (n + 1) =
          (fun f : ℕ → ℝ≥0 ↦ f n) ∘ renewalUnusedTail streamGapNNReal u := by
        funext w
        simp [renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
      rw [hfun]
      exact (measurable_pi_apply n).comp (measurable_renewalUnusedTail measurable_streamGapNNReal u)
  exact hr.coe_nnreal_real

/-- Restarting a unit-rate Poisson clock stream at any deterministic cutoff `u : ℝ≥0` preserves
`poissonStreamMeasure`. -/
theorem measurePreserving_futureRestartStream (u : ℝ≥0) :
    MeasurePreserving (futureRestartStream u) poissonStreamMeasure poissonStreamMeasure where
  measurable := measurable_futureRestartStream u
  map_eq := by
    have hrest := identDistrib_renewalRestart_of_expMeasure measurable_streamGapNNReal
      iIndepFun_streamGapNNReal hasLaw_streamGapNNReal u
    have hcoe : IdentDistrib (fun w k ↦ (renewalRestart streamGapNNReal u k w : ℝ))
        (fun w k ↦ (streamGapNNReal k w : ℝ)) poissonStreamMeasure poissonStreamMeasure :=
      hrest.comp (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).coe_nnreal_real)
    have horig : poissonStreamMeasure.map (fun w k ↦ (streamGapNNReal k w : ℝ)) =
        poissonStreamMeasure := by
      have hae : (fun w k ↦ (streamGapNNReal k w : ℝ)) =ᵐ[poissonStreamMeasure] id := by
        have hall : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < w k :=
          ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hasLaw_poissonStreamMeasure_eval k)
        filter_upwards [hall] with w hw
        funext k
        exact Real.coe_toNNReal (w k) (hw k).le
      rw [Measure.map_congr hae, Measure.map_id]
    exact hcoe.map_eq.trans horig

/-- Past-truncated stream `pastTruncStream u` and future-restarted stream `futureRestartStream u`
are independent under `poissonStreamMeasure`. -/
theorem indepFun_pastTruncStream_futureRestartStream (u : ℝ≥0) :
    IndepFun (pastTruncStream u) (futureRestartStream u) poissonStreamMeasure := by
  let join : ℝ × (ℕ → ℝ≥0) → (ℕ → ℝ) := fun p k ↦ match k with
    | 0 => p.1
    | n + 1 => (p.2 n : ℝ)
  have hjoin : Measurable join := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | zero => exact measurable_fst
    | succ n => exact ((measurable_pi_apply n).comp measurable_snd).coe_nnreal_real
  let Y : (ℕ → ℝ) → ℝ × (ℕ → ℝ≥0) := fun w ↦
    ((renewalExcess streamGapNNReal u w : ℝ), renewalUnusedTail streamGapNNReal u w)
  have hY : Measurable Y :=
    ((measurable_renewalExcess measurable_streamGapNNReal u).coe_nnreal_real).prodMk
      (measurable_renewalUnusedTail measurable_streamGapNNReal u)
  have hfut_eq : futureRestartStream u = join ∘ Y := by
    funext w k
    cases k with
    | zero =>
      simp [futureRestartStream, join, Y, renewalRestart_zero]
    | succ n =>
      simp [futureRestartStream, join, Y, renewalRestart_succ, renewalUnusedTail_apply,
        Nat.add_right_comm]
  rw [hfut_eq]
  refine IndepFun.comp ?_ measurable_id hjoin
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let μ := poissonStreamMeasure
  let L : Measure (ℝ × (ℕ → ℝ≥0)) :=
    (expMeasure (1 : ℝ≥0)).prod (Measure.infinitePi fun _ : ℕ ↦ μ.map (streamGapNNReal 0))
  have hpart_A : pastTruncStream u ⁻¹' A =
      ⋃ n : ℕ, {w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hslice (n : ℕ) :
      ∃ C : Set (Fin n → ℝ≥0), MeasurableSet C ∧
        {w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A} =
          {w | (fun i : Fin n ↦ streamGapNNReal i w) ∈ C ∧
            renewalCountNat streamGapNNReal u w = n} := by
    let extN (x : Fin n → ℝ≥0) (k : ℕ) : ℝ :=
      if h : k < n then (x ⟨k, h⟩ : ℝ) else (u : ℝ) + 1
    have hextN : Measurable extN := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      dsimp only [extN]
      by_cases hk : k < n
      · simp only [hk, ↓reduceDIte]
        exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).coe_nnreal_real
      · simp only [hk, ↓reduceDIte]
        exact measurable_const
    refine ⟨extN ⁻¹' A, hextN hA, ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hn, hA'⟩
      refine ⟨?_, hn⟩
      convert hA' using 1
      funext k
      simp only [extN, pastTruncStream, hn]
      split_ifs with hk
      · exact (Real.coe_toNNReal' (w k)).symm
      · rfl
    · rintro ⟨hC, hn⟩
      refine ⟨hn, ?_⟩
      convert hC using 1
      funext k
      simp only [extN, pastTruncStream, hn]
      split_ifs with hk
      · exact Real.coe_toNNReal' (w k)
      · rfl
  choose C hC hCeq using hslice
  have hslice_eq (n : ℕ) :
      μ ({w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A} ∩
          Y ⁻¹' B) =
        μ {w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A} * L B := by
    rw [hCeq n]
    have hmap := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
      measurable_streamGapNNReal iIndepFun_streamGapNNReal hasLaw_streamGapNNReal n (hC n) u
    have h1 := congrArg (fun m : Measure (ℝ × (ℕ → ℝ≥0)) ↦ m B) hmap
    rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), smul_apply,
      smul_eq_mul] at h1
    simpa only [Set.inter_comm] using h1
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A}) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun w hm hn ↦ hmn (hm.1.symm.trans hn.1)
  have hmeas_n (n : ℕ) : MeasurableSet
      {w | renewalCountNat streamGapNNReal u w = n ∧ pastTruncStream u w ∈ A} :=
    ((measurable_renewalCountNat measurable_streamGapNNReal u) (measurableSet_singleton n)).inter
      ((measurable_pastTruncStream u) hA)
  have hLB_eq : L B = μ (Y ⁻¹' B) := by
    have huniv : (Set.univ : Set (ℕ → ℝ)) =
        ⋃ n : ℕ, {w | renewalCountNat streamGapNNReal u w = n} := by
      ext w; simp
    have hmap_all (n : ℕ) :
        μ ({w | renewalCountNat streamGapNNReal u w = n} ∩ Y ⁻¹' B) =
          μ {w | renewalCountNat streamGapNNReal u w = n} * L B := by
      have hmap := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
        measurable_streamGapNNReal iIndepFun_streamGapNNReal hasLaw_streamGapNNReal n
        MeasurableSet.univ u
      have h1 := congrArg (fun m : Measure (ℝ × (ℕ → ℝ≥0)) ↦ m B) hmap
      rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), smul_apply,
        smul_eq_mul] at h1
      simpa only [Set.mem_univ, true_and, Set.inter_comm] using h1
    have hdisj_all : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
        {w | renewalCountNat streamGapNNReal u w = n}) :=
      fun m n hmn ↦ Set.disjoint_left.mpr fun w hm hn ↦ hmn (hm.symm.trans hn)
    have hmeas_all (n : ℕ) : MeasurableSet {w | renewalCountNat streamGapNNReal u w = n} :=
      (measurable_renewalCountNat measurable_streamGapNNReal u) (measurableSet_singleton n)
    have hsum1 : μ (Y ⁻¹' B) =
        ∑' n : ℕ, μ ({w | renewalCountNat streamGapNNReal u w = n} ∩ Y ⁻¹' B) := by
      calc μ (Y ⁻¹' B)
          = μ (Set.univ ∩ Y ⁻¹' B) := by rw [Set.univ_inter]
        _ = μ (⋃ n : ℕ, {w | renewalCountNat streamGapNNReal u w = n} ∩ Y ⁻¹' B) := by
            rw [huniv, Set.iUnion_inter]
        _ = ∑' n : ℕ, μ ({w | renewalCountNat streamGapNNReal u w = n} ∩ Y ⁻¹' B) :=
            measure_iUnion
              (hdisj_all.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left)
              fun n ↦ (hmeas_all n).inter (hY hB)
    have hsum2 : ∑' n : ℕ, μ {w | renewalCountNat streamGapNNReal u w = n} = 1 := by
      rw [← measure_iUnion hdisj_all hmeas_all, ← huniv, measure_univ]
    rw [hsum1]
    simp_rw [hmap_all, ENNReal.tsum_mul_right, hsum2, one_mul]
  change μ (pastTruncStream u ⁻¹' A ∩ Y ⁻¹' B) =
    μ (pastTruncStream u ⁻¹' A) * μ (Y ⁻¹' B)
  rw [hpart_A, Set.iUnion_inter,
    measure_iUnion (hdisj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left)
      fun n ↦ (hmeas_n n).inter (hY hB),
    measure_iUnion hdisj hmeas_n]
  simp_rw [hslice_eq, ENNReal.tsum_mul_right, hLB_eq]

/-- Clock-rate scaling factor of a graphical stream index: `1` for recovery streams and
`max rate 0` for transmission arrow streams. -/
def streamClockRate {V : Type*} (rate : ℝ) : ContactStreamIndex V → ℝ≥0
  | .inl _ => 1
  | .inr _ => Real.toNNReal rate

/-- Definitional evaluation of `streamClockRate` on recovery streams. -/
@[simp, grind =] theorem streamClockRate_inl {V : Type*} (rate : ℝ) (u : V) :
    streamClockRate rate (.inl u) = 1 := rfl

/-- Definitional evaluation of `streamClockRate` on arrow streams. -/
@[simp, grind =] theorem streamClockRate_inr {V : Type*} (rate : ℝ) (e : V × V) :
    streamClockRate rate (.inr e) = Real.toNNReal rate := rfl

/-- Past-truncated graphical sample retaining all recovery and arrow marks in `[0, t]`. -/
def pastTruncSample {V : Type*} (rate t : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V :=
  fun i ↦ pastTruncStream (streamClockRate rate i * Real.toNNReal t) (ω i)

/-- Definitional expansion of `pastTruncSample`. -/
theorem pastTruncSample_def {V : Type*} (rate t : ℝ) (ω : ContactGraphicalSample V)
    (i : ContactStreamIndex V) :
    pastTruncSample rate t ω i =
      pastTruncStream (streamClockRate rate i * Real.toNNReal t) (ω i) := rfl

/-- Time-shifted graphical sample obtained by restarting every Poisson clock stream at time `t`. -/
def bgmeShiftSample {V : Type*} (rate t : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V :=
  fun i ↦ futureRestartStream (streamClockRate rate i * Real.toNNReal t) (ω i)

/-- Definitional expansion of `bgmeShiftSample`. -/
theorem timeShiftSample_def {V : Type*} (rate t : ℝ) (ω : ContactGraphicalSample V)
    (i : ContactStreamIndex V) :
    bgmeShiftSample rate t ω i =
      futureRestartStream (streamClockRate rate i * Real.toNNReal t) (ω i) := rfl

/-- `pastTruncSample rate t` is measurable. -/
theorem measurable_pastTruncSample {V : Type*} (rate t : ℝ) :
    Measurable (pastTruncSample (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_pastTruncStream _).comp (measurable_pi_apply i)

/-- `bgmeShiftSample rate t` is measurable. -/
theorem bgasurable_timeShiftSample {V : Type*} (rate t : ℝ) :
    Measurable (bgmeShiftSample (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_futureRestartStream _).comp (measurable_pi_apply i)

/-- Restarting all streams at any deterministic time `t` preserves `contactGraphicalMeasure V`. -/
theorem bgasurePreserving_timeShiftSample {V : Type*} (rate t : ℝ) :
    MeasurePreserving (bgmeShiftSample (V := V) rate t)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  measurable := bgasurable_timeShiftSample rate t
  map_eq := by
    rw [contactGraphicalMeasure_def]
    change (Measure.infinitePi fun _ : ContactStreamIndex V ↦ poissonStreamMeasure).map
      (fun ω i ↦ futureRestartStream (streamClockRate rate i * Real.toNNReal t) (ω i)) = _
    rw [Measure.infinitePi_map_pi _ fun i ↦ measurable_futureRestartStream _]
    congr 1
    funext i
    exact (measurePreserving_futureRestartStream _).map_eq

/-- Full coordinatewise past/future mutual independence across all stream indices `i` and
past/future flags `b : Bool`. -/
theorem iIndepFun_pastTrunc_timeShift {V : Type*} (rate t : ℝ) :
    iIndepFun
      (fun (p : ContactStreamIndex V × Bool) (ω : ContactGraphicalSample V) ↦
        if p.2 then bgmeShiftSample rate t ω p.1 else pastTruncSample rate t ω p.1)
      (contactGraphicalMeasure V) := by
  let X : ContactStreamIndex V → Bool → ContactGraphicalSample V → (ℕ → ℝ) :=
    fun i b ω ↦ if b then bgmeShiftSample rate t ω i else pastTruncSample rate t ω i
  have hm : ∀ i b, Measurable (X i b) := fun i b ↦ by
    cases b <;> dsimp [X]
    · exact (measurable_pi_apply i).comp (measurable_pastTruncSample rate t)
    · exact (measurable_pi_apply i).comp (bgasurable_timeShiftSample rate t)
  have h1 : iIndepFun (fun i ω ↦ (X i · ω)) (contactGraphicalMeasure V) := by
    rw [contactGraphicalMeasure_def]
    let f : ContactStreamIndex V → (ℕ → ℝ) → (Bool → ℕ → ℝ) := fun i w b ↦
      if b then futureRestartStream (streamClockRate rate i * Real.toNNReal t) w
      else pastTruncStream (streamClockRate rate i * Real.toNNReal t) w
    have hf : ∀ i, Measurable (f i) := fun i ↦ measurable_pi_iff.mpr fun b ↦ by
      cases b <;> dsimp [f]
      · exact measurable_pastTruncStream _
      · exact measurable_futureRestartStream _
    exact iIndepFun_infinitePi hf
  have h2 : ∀ i, iIndepFun (X i) (contactGraphicalMeasure V) := fun i ↦ by
    have hind : IndepFun (X i false) (X i true) (contactGraphicalMeasure V) := by
      let u := streamClockRate rate i * Real.toNNReal t
      have hcoord := indepFun_pastTruncStream_futureRestartStream u
      have hmp : MeasurePreserving (fun ω : ContactGraphicalSample V ↦ ω i)
          (contactGraphicalMeasure V) poissonStreamMeasure := by
        refine ⟨measurable_pi_apply i, ?_⟩
        rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
      rw [indepFun_iff_measure_inter_preimage_eq_mul] at hcoord ⊢
      intro A B hA hB
      have h1' := hmp.measure_preimage
        (((measurable_pastTruncStream u hA).inter
          (measurable_futureRestartStream u hB)).nullMeasurableSet)
      have h2' := hmp.measure_preimage ((measurable_pastTruncStream u hA).nullMeasurableSet)
      have h3' := hmp.measure_preimage ((measurable_futureRestartStream u hB).nullMeasurableSet)
      simpa [X, pastTruncSample, bgmeShiftSample, u, Set.preimage_inter, Set.preimage_preimage]
        using h1'.trans ((hcoord A B hA hB).trans (congrArg₂ (· * ·) h2'.symm h3'.symm))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
    · have hs : s = {false, true} := by ext b; cases b <;> simp [h0, h1]
      subst hs
      have hI : (⋂ b ∈ ({false, true} : Finset Bool), X i b ⁻¹' f b) =
          X i false ⁻¹' f false ∩ X i true ⁻¹' f true := by ext ω; simp
      rw [hI, Finset.prod_pair Bool.false_ne_true]
      exact hind (f false) (f true) (hf false (by simp)) (hf true (by simp))
    · have hs : s = {false} := by ext b; cases b <;> simp [h0, h1]
      subst hs; simp
    · have hs : s = {true} := by ext b; cases b <;> simp [h0, h1]
      subst hs; simp
    · have hs : s = ∅ := by ext b; cases b <;> simp [h0, h1]
      subst hs; simp
  exact iIndepFun_uncurry' hm h1 h2

/-- The entire past-truncated graphical sample on `[0, t]` is independent of the entire
time-shifted graphical sample after `t`. -/
theorem indepFun_pastTruncSample_timeShiftSample {V : Type*} (rate t : ℝ) :
    IndepFun (pastTruncSample (V := V) rate t) (bgmeShiftSample (V := V) rate t)
      (contactGraphicalMeasure V) := by
  let S₀ : Set (ContactStreamIndex V × Bool) := {p | p.2 = false}
  let S₁ : Set (ContactStreamIndex V × Bool) := {p | p.2 = true}
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 ↦ by simp_all [S₀, S₁]
  have hset := (iIndepFun_pastTrunc_timeShift rate t).indepFun_set S₀ S₁ hdisj fun p ↦ by
    cases p.2
    · exact (measurable_pi_apply p.1).comp (measurable_pastTruncSample rate t)
    · exact (measurable_pi_apply p.1).comp (bgasurable_timeShiftSample rate t)
  let φ₀ (f : S₀ → ℕ → ℝ) : ContactGraphicalSample V := fun i ↦ f ⟨(i, false), rfl⟩
  let φ₁ (f : S₁ → ℕ → ℝ) : ContactGraphicalSample V := fun i ↦ f ⟨(i, true), rfl⟩
  have hφ₀ : Measurable φ₀ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, false), rfl⟩ : S₀)
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, true), rfl⟩ : S₁)
  exact hset.comp hφ₀ hφ₁

/-- Coordinate-subset restriction of `pastTruncSample`, complementary subset of `pastTruncSample`,
and the full `bgmeShiftSample` are mutually independent. -/
theorem indepFun_pastTruncSample_restrict_pair {V : Type*} (rate t : ℝ)
    (I : Set (ContactStreamIndex V)) :
    IndepFun
      (fun ω (i : I) ↦ pastTruncSample rate t ω i.val)
      (fun ω ↦
        ((fun (i : (Iᶜ : Set (ContactStreamIndex V))) ↦ pastTruncSample rate t ω i.val),
          bgmeShiftSample rate t ω))
      (contactGraphicalMeasure V) := by
  let S₀ : Set (ContactStreamIndex V × Bool) := {p | p.2 = false ∧ p.1 ∈ I}
  let S₁ : Set (ContactStreamIndex V × Bool) :=
    {p | p.2 = false ∧ p.1 ∉ I} ∪ {p | p.2 = true}
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 ↦ by
    rcases h1 with h1 | h1 <;> simp_all [S₀]
  have hset := (iIndepFun_pastTrunc_timeShift rate t).indepFun_set S₀ S₁ hdisj fun p ↦ by
    cases p.2
    · exact (measurable_pi_apply p.1).comp (measurable_pastTruncSample rate t)
    · exact (measurable_pi_apply p.1).comp (bgasurable_timeShiftSample rate t)
  let φ₀ : (S₀ → ℕ → ℝ) → (I → ℕ → ℝ) :=
    fun f i ↦ f (⟨(i.val, false), ⟨rfl, i.property⟩⟩ : S₀)
  let φ₁ : (S₁ → ℕ → ℝ) →
      ((Iᶜ : Set (ContactStreamIndex V)) → ℕ → ℝ) × ContactGraphicalSample V :=
    fun f ↦
      (fun i ↦ f (⟨(i.val, false), Or.inl ⟨rfl, i.property⟩⟩ : S₁),
       fun i ↦ f (⟨(i, true), Or.inr rfl⟩ : S₁))
  have hφ₀ : Measurable φ₀ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i.val, false), ⟨rfl, i.property⟩⟩ : S₀)
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (⟨(i.val, false), Or.inl ⟨rfl, i.property⟩⟩ : S₁)).prodMk
    (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (⟨(i, true), Or.inr rfl⟩ : S₁))
  exact hset.comp hφ₀ hφ₁

/-! ### Almost-sure pathwise equivalence for `pastTruncSample` and `bgmeShiftSample` -/

private lemma ae_stream_good (u : ℝ≥0) :
    ∀ᵐ w ∂poissonStreamMeasure,
      (∀ k : ℕ, 0 < w k) ∧
      Tendsto (fun n ↦ arrival streamGapNNReal n w) atTop atTop ∧
      (∀ n : ℕ, streamPartialSum (n + 1) w ≠ (u : ℝ)) := by
  have hpos : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < w k :=
    ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hasLaw_poissonStreamMeasure_eval k)
  have hnonexp : ∀ᵐ w ∂poissonStreamMeasure,
      Tendsto (fun n ↦ arrival streamGapNNReal n w) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_streamGapNNReal hasLaw_streamGapNNReal
  have hno_u : ∀ᵐ w ∂poissonStreamMeasure,
      ∀ n : ℕ, streamPartialSum (n + 1) w ≠ (u : ℝ) :=
    ae_all_iff.mpr fun n ↦ by
      rw [ae_iff]
      simpa [streamArrival_def, one_pos] using
        poissonStreamMeasure_streamArrival_eq_zero one_pos n (u : ℝ)
  filter_upwards [hpos, hnonexp, hno_u] with w h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma pastTruncStream_arrivals_iff {u : ℝ≥0} {w : ℕ → ℝ}
    (hnonexp : Tendsto (fun n ↦ arrival streamGapNNReal n w) atTop atTop)
    {x : ℝ} (hx : x ≤ (u : ℝ)) :
    (∃ n : ℕ, streamPartialSum (n + 1) (pastTruncStream u w) = x) ↔
      (∃ n : ℕ, streamPartialSum (n + 1) w = x) := by
  let N := renewalCountNat streamGapNNReal u w
  have hsum_le (k : ℕ) (hk : k ≤ N) :
      streamPartialSum k (pastTruncStream u w) = streamPartialSum k w := by
    rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    simp [pastTruncStream, N, hjN]
  have hsum_gt (n : ℕ) (hn : N ≤ n) :
      (u : ℝ) < streamPartialSum (n + 1) (pastTruncStream u w) := by
    have hstep : (u : ℝ) + 1 ≤ streamPartialSum (N + 1) (pastTruncStream u w) := by
      rw [streamPartialSum_succ]
      have h1 : 0 ≤ streamPartialSum N (pastTruncStream u w) := streamPartialSum_nonneg _ _
      have h2 : pastTruncStream u w N = (u : ℝ) + 1 := by simp [pastTruncStream, N]
      rw [h2, max_eq_left (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
      linarith
    have hmono : streamPartialSum (N + 1) (pastTruncStream u w) ≤
        streamPartialSum (n + 1) (pastTruncStream u w) :=
      monotone_streamPartialSum _ (Nat.succ_le_succ hn)
    linarith
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n < N
    · exact ⟨n, (hsum_le (n + 1) hn).symm⟩
    · exfalso; linarith [hsum_gt n (not_lt.mp hn)]
  · rintro ⟨n, rfl⟩
    have hn : n < N := by
      by_contra hge
      have hle : N + 1 ≤ n + 1 := Nat.succ_le_succ (not_lt.mp hge)
      have hlt : (u : ℝ) < (arrival streamGapNNReal (N + 1) w : ℝ) :=
        NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hnonexp u)
      rw [arrival_streamGapNNReal_coe] at hlt
      have hmono := monotone_streamPartialSum w hle
      linarith
    exact ⟨n, hsum_le (n + 1) hn⟩

private lemma futureRestartStream_arrivals_iff {u : ℝ≥0} {w : ℕ → ℝ}
    (hnonexp : Tendsto (fun n ↦ arrival streamGapNNReal n w) atTop atTop)
    (hno_u : ∀ n : ℕ, streamPartialSum (n + 1) w ≠ (u : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    (∃ n : ℕ, streamPartialSum (n + 1) (futureRestartStream u w) = x) ↔
      (∃ n : ℕ, streamPartialSum (n + 1) w = (u : ℝ) + x) := by
  let N := renewalCountNat streamGapNNReal u w
  have hsum (n : ℕ) :
      (u : ℝ) + streamPartialSum (n + 1) (futureRestartStream u w) =
        streamPartialSum (N + n + 1) w := by
    have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hnonexp u n)
    rw [NNReal.coe_add, arrival_streamGapNNReal_coe] at hadd
    rw [← hadd]
    congr 1
    rw [arrival_def, NNReal.coe_sum, streamPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [futureRestartStream_def]
    exact max_eq_left (NNReal.coe_nonneg _)
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨N + n, (hsum n).symm⟩
  · rintro ⟨n, hn⟩
    have hgt : (u : ℝ) < streamPartialSum (n + 1) w :=
      lt_of_le_of_ne (by linarith) (Ne.symm (hno_u n))
    have hN : N ≤ n := by
      by_contra hlt
      have hle : n + 1 ≤ N := not_le.mp hlt
      have h1 : streamPartialSum (n + 1) w ≤ streamPartialSum N w :=
        monotone_streamPartialSum w hle
      have h2 : streamPartialSum N w ≤ (u : ℝ) := by
        rw [← arrival_streamGapNNReal_coe]
        exact NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hnonexp u)
      linarith
    refine ⟨n - N, ?_⟩
    have h1 := hsum (n - N)
    rw [show N + (n - N) + 1 = n + 1 by omega] at h1
    linarith

private lemma ae_sample_good {V : Type*} [Countable V] (rate t : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ i : ContactStreamIndex V,
        (∀ k : ℕ, 0 < ω i k) ∧
        Tendsto (fun n ↦ arrival streamGapNNReal n (ω i)) atTop atTop ∧
        (∀ n : ℕ, streamPartialSum (n + 1) (ω i) ≠
          ((streamClockRate rate i * Real.toNNReal t : ℝ≥0) : ℝ)) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp : MeasurePreserving (fun ω : ContactGraphicalSample V ↦ ω i)
      (contactGraphicalMeasure V) poissonStreamMeasure := by
    refine ⟨measurable_pi_apply i, ?_⟩
    rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
  exact hmp.quasiMeasurePreserving.ae (ae_stream_good _)

/-- Almost surely under `contactGraphicalMeasure V`, arrow arrivals in `bgmeShiftSample rate s ω`
at nonnegative times `u ≥ 0` coincide with arrow arrivals in `ω` at times `s + u`. -/
theorem ae_timeShiftSample_arrowArrival_iff {V : Type*} [Countable V] {rate s : ℝ}
    (hr : 0 < rate) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ (e : V × V) {u : ℝ}, 0 ≤ u →
      ((∃ n : ℕ, streamArrival rate n (bgmeShiftSample rate s ω (.inr e)) = u) ↔
        (∃ n : ℕ, streamArrival rate n (ω (.inr e)) = s + u)) := by
  filter_upwards [ae_sample_good (V := V) rate s] with ω hω e u hu
  have hmul : ∀ w : ℕ → ℝ, ∀ τ : ℝ, (∃ n : ℕ, streamArrival rate n w = τ) ↔
      (∃ n : ℕ, streamPartialSum (n + 1) w = rate * τ) := fun w τ ↦
    exists_congr fun n ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
  rw [hmul, hmul, timeShiftSample_def, streamClockRate_inr]
  have h := futureRestartStream_arrivals_iff (hω (.inr e)).2.1 (hω (.inr e)).2.2
    (mul_nonneg hr.le hu)
  have hcoe : ((Real.toNNReal rate * Real.toNNReal s : ℝ≥0) : ℝ) = rate * s := by
    rw [NNReal.coe_mul, Real.coe_toNNReal rate hr.le, Real.coe_toNNReal s hs]
  simpa only [streamClockRate_inr, hcoe, ← mul_add] using h

/-- Almost surely under `contactGraphicalMeasure V`, open paths inside `[0, t]` in
`canonicalHarrisEnv rate ω` agree identically with those in
`canonicalHarrisEnv rate (pastTruncSample rate t ω)`. -/
theorem ae_pastTruncSample_hasOpenPath_iff {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : V⦄, s₂ ≤ t →
        ((canonicalHarrisEnv rate (pastTruncSample rate t ω)).HasOpenPath G rate s₁ u s₂ v ↔
          (canonicalHarrisEnv rate ω).HasOpenPath G rate s₁ u s₂ v) := by
  filter_upwards [ae_sample_good (V := V) rate t] with ω hω
  have hrec (u : V) {τ : ℝ} (hτ : τ ≤ t) :
      τ ∈ (canonicalHarrisEnv rate (pastTruncSample rate t ω)).recoveries u ↔
        τ ∈ (canonicalHarrisEnv rate ω).recoveries u := by
    simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, streamArrival_def,
      one_pos, ↓reduceIte, div_one, pastTruncSample_def, streamClockRate_inl, one_mul]
    exact pastTruncStream_arrivals_iff (hω (.inl u)).2.1 (by rwa [Real.coe_toNNReal t ht])
  have harr (u v : V) {τ : ℝ} (hτ : τ ≤ t) :
      (canonicalHarrisEnv rate (pastTruncSample rate t ω)).HasActiveArrow G rate u v τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate u v τ := by
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, pastTruncSample_def, streamClockRate_inr]
    refine and_congr_right fun _ ↦ and_congr_right fun hr ↦ ?_
    have hmul : ∀ w : ℕ → ℝ, (∃ n : ℕ, streamArrival rate n w = τ) ↔
        (∃ n : ℕ, streamPartialSum (n + 1) w = rate * τ) := fun w ↦
      exists_congr fun n ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
    rw [hmul, hmul]
    refine pastTruncStream_arrivals_iff (hω (.inr (u, v))).2.1 ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal rate hr.le, Real.coe_toNNReal t ht]
    exact mul_le_mul_of_nonneg_left hτ hr.le
  intro s₁ s₂ u v hs₂
  constructor
  · intro hp
    induction hp with
    | residence hle hf =>
      exact .residence hle ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ
          ((hrec _ (hτ.2.trans hs₂)).mpr hmem))
    | arrowStep hsm hmt hf ha _ ih =>
      exact .arrowStep hsm hmt
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ
            ((hrec _ (hτ.2.trans (hmt.trans hs₂))).mpr hmem))
        ((harr _ _ (hmt.trans hs₂)).mp ha) (ih hs₂)
  · intro hp
    induction hp with
    | residence hle hf =>
      exact .residence hle ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ
          ((hrec _ (hτ.2.trans hs₂)).mp hmem))
    | arrowStep hsm hmt hf ha _ ih =>
      exact .arrowStep hsm hmt
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ
            ((hrec _ (hτ.2.trans (hmt.trans hs₂))).mp hmem))
        ((harr _ _ (hmt.trans hs₂)).mpr ha) (ih hs₂)

/-- Almost surely under `contactGraphicalMeasure V`, open paths on `[s₁, s₂]` ($0 \le s₁$) in
`canonicalHarrisEnv rate (bgmeShiftSample rate t ω)` agree identically with open paths on
`[t + s₁, t + s₂]` in `canonicalHarrisEnv rate ω`. -/
theorem ae_timeShiftSample_hasOpenPath_iff {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ ⦃s₁ s₂ : ℝ⦄ ⦃u v : V⦄, 0 ≤ s₁ →
        ((canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).HasOpenPath G rate s₁ u s₂ v ↔
          (canonicalHarrisEnv rate ω).HasOpenPath G rate (t + s₁) u (t + s₂) v) := by
  filter_upwards [ae_sample_good (V := V) rate t] with ω hω
  have hrec (u : V) {τ : ℝ} (hτ : 0 ≤ τ) :
      τ ∈ (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).recoveries u ↔
        t + τ ∈ (canonicalHarrisEnv rate ω).recoveries u := by
    simp only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, streamArrival_def,
      one_pos, ↓reduceIte, div_one, timeShiftSample_def, streamClockRate_inl, one_mul]
    have hno : ∀ n, streamPartialSum (n + 1) (ω (.inl u)) ≠ (t.toNNReal : ℝ) := fun n ↦ by
      have h1 := (hω (.inl u)).2.2 n; rwa [streamClockRate_inl, one_mul] at h1
    have h := futureRestartStream_arrivals_iff (hω (.inl u)).2.1 hno hτ
    simpa [Real.coe_toNNReal t ht] using h
  have harr (u v : V) {τ : ℝ} (hτ : 0 ≤ τ) :
      (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).HasActiveArrow G rate u v τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate u v (t + τ) := by
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, timeShiftSample_def, streamClockRate_inr]
    refine and_congr_right fun _ ↦ and_congr_right fun hr ↦ ?_
    have hmul : ∀ (w : ℕ → ℝ) (y : ℝ), (∃ n : ℕ, streamArrival rate n w = y) ↔
        (∃ n : ℕ, streamPartialSum (n + 1) w = rate * y) := fun w y ↦
      exists_congr fun n ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
    rw [hmul, hmul]
    have hno : ∀ n : ℕ, streamPartialSum (n + 1) (ω (.inr (u, v))) ≠
        ((Real.toNNReal rate * Real.toNNReal t : ℝ≥0) : ℝ) := fun n ↦ by
      have h1 := (hω (.inr (u, v))).2.2 n
      rwa [streamClockRate_inr] at h1
    have h := futureRestartStream_arrivals_iff (hω (.inr (u, v))).2.1 hno (mul_nonneg hr.le hτ)
    simpa [NNReal.coe_mul, Real.coe_toNNReal rate hr.le, Real.coe_toNNReal t ht, mul_add] using h
  intro s₁ s₂ u v hs₁
  constructor
  · intro hp
    induction hp with
    | residence hle hf =>
      refine .residence (by linarith)
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
      have hτ' : 0 ≤ τ - t := by linarith [hτ.1]
      have hmem' : τ - t ∈ (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).recoveries _ :=
        (hrec _ hτ').mpr (by simpa [add_sub_cancel] using hmem)
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (τ - t)
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hmem'
    | arrowStep hsm hmt hf ha _ ih =>
      refine .arrowStep (by linarith) (by linarith)
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
        ((harr _ _ (hs₁.trans hsm)).mp ha) (ih (hs₁.trans hsm))
      have hτ' : 0 ≤ τ - t := by linarith [hτ.1]
      have hmem' : τ - t ∈ (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).recoveries _ :=
        (hrec _ hτ').mpr (by simpa [add_sub_cancel] using hmem)
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (τ - t)
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hmem'
  · intro hp
    have hgen : ∀ ⦃a b : ℝ⦄ ⦃x y : V⦄,
        (canonicalHarrisEnv rate ω).HasOpenPath G rate a x b y → t ≤ a →
          (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).HasOpenPath G rate
            (a - t) x (b - t) y := by
      intro a b x y hp' ha
      induction hp' with
      | residence hle hf =>
        refine .residence (by linarith)
          ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
        have hτ0 : 0 ≤ τ := by linarith [hτ.1]
        exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (t + τ)
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ ((hrec _ hτ0).mp hmem)
      | arrowStep hsm hmt hf ha' _ ih =>
        refine .arrowStep (by linarith) (by linarith)
          ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
          ((harr _ _ (by linarith)).mpr (by simpa [add_sub_cancel] using ha')) (ih (ha.trans hsm))
        have hτ0 : 0 ≤ τ := by linarith [hτ.1]
        exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (t + τ)
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ ((hrec _ hτ0).mp hmem)
    simpa [add_sub_cancel_left] using hgen hp (by linarith)

/-- Almost-sure Markov semigroup composition of `infectedSet` along `pastTruncSample` and
`bgmeShiftSample`. -/
theorem ae_infectedSet_add_eq_timeShiftSample {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (A : Set V) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (canonicalHarrisEnv rate ω).infectedSet G rate A (t + s) =
        (canonicalHarrisEnv rate (bgmeShiftSample rate t ω)).infectedSet G rate
          ((canonicalHarrisEnv rate (pastTruncSample rate t ω)).infectedSet G rate A t) s := by
  filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate ht,
    ae_timeShiftSample_hasOpenPath_iff G rate ht] with ω hpast hfut
  ext v
  simp only [HarrisEnv.mem_infectedSet]
  constructor
  · rintro ⟨u, huA, hp⟩
    obtain ⟨w, hp1, hp2⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid ht (by linarith)).mp hp
    exact ⟨w, ⟨u, huA, (hpast le_rfl).mpr hp1⟩,
      (hfut le_rfl).mpr (by simpa [add_zero] using hp2)⟩
  · rintro ⟨w, ⟨u, huA, hp1⟩, hp2⟩
    exact ⟨u, huA, ((hpast le_rfl).mp hp1).trans
      (by simpa [add_zero] using (hfut le_rfl).mp hp2)⟩

end PastFutureRestart

/-! ### Poisson void probabilities on single and finite disjoint interval unions -/

section PoissonVoidIntervals

/-- Probability that a rate-`rate` Poisson stream has no arrival in `(a, b]` ($0 \le a \le b$). -/
theorem poissonStreamMeasure_real_noArrival_Ioc {rate a b : ℝ} (hr : 0 < rate)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    poissonStreamMeasure.real
        {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b} =
      Real.exp (-rate * (b - a)) := by
  let u : ℝ≥0 := Real.toNNReal (rate * a)
  let s : ℝ≥0 := Real.toNNReal (rate * (b - a))
  have hs_coe : (s : ℝ) = rate * (b - a) :=
    Real.coe_toNNReal _ (mul_nonneg hr.le (sub_nonneg.mpr hab))
  have hu_coe : (u : ℝ) = rate * a := Real.coe_toNNReal _ (mul_nonneg hr.le ha)
  have hus : ((u + s : ℝ≥0) : ℝ) = rate * b := by
    rw [NNReal.coe_add, hu_coe, hs_coe]; ring
  have hlaw := hasLaw_renewalCountNat_sub_poissonMeasure measurable_streamGapNNReal
    iIndepFun_streamGapNNReal hasLaw_streamGapNNReal u s
  have hzero : poissonStreamMeasure.real
      {w | renewalCountNat streamGapNNReal (u + s) w - renewalCountNat streamGapNNReal u w = 0} =
      Real.exp (-rate * (b - a)) := by
    have h1 : poissonStreamMeasure
        {w | renewalCountNat streamGapNNReal (u + s) w - renewalCountNat streamGapNNReal u w = 0} =
        poissonMeasure (1 * s) {0} := by
      have hm : Measurable (fun w ↦ renewalCountNat streamGapNNReal (u + s) w -
          renewalCountNat streamGapNNReal u w) :=
        (measurable_renewalCountNat measurable_streamGapNNReal (u + s)).sub
          (measurable_renewalCountNat measurable_streamGapNNReal u)
      rw [← hlaw.map_eq, Measure.map_apply hm (measurableSet_singleton 0)]
      rfl
    rw [measureReal_def, h1, one_mul, poissonMeasure_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), hs_coe, neg_mul]
  have hae : {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b} =ᵐ[poissonStreamMeasure]
      {w | renewalCountNat streamGapNNReal (u + s) w -
        renewalCountNat streamGapNNReal u w = 0} := by
    filter_upwards [ae_stream_good u] with w ⟨_, hnonexp, _⟩
    rw [Nat.sub_eq_zero_iff_le]; constructor
    · intro hno
      by_contra hlt; push Not at hlt
      let k := renewalCountNat streamGapNNReal u w
      have hk_gt : (u : ℝ) < streamPartialSum (k + 1) w := by
        rw [← arrival_streamGapNNReal_coe]
        exact NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hnonexp u)
      have hk_le : streamPartialSum (k + 1) w ≤ ((u + s : ℝ≥0) : ℝ) := by
        have h1 : streamPartialSum (k + 1) w ≤
            streamPartialSum (renewalCountNat streamGapNNReal (u + s) w) w :=
          monotone_streamPartialSum w hlt
        have h2 : streamPartialSum (renewalCountNat streamGapNNReal (u + s) w) w ≤
            ((u + s : ℝ≥0) : ℝ) := by
          rw [← arrival_streamGapNNReal_coe]
          exact NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hnonexp (u + s))
        exact h1.trans h2
      rw [hu_coe] at hk_gt; rw [hus] at hk_le
      refine hno k ?_
      simp only [streamArrival_def, hr, ↓reduceIte, Set.mem_Ioc]
      exact ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
    · intro hle n hn
      simp only [streamArrival_def, hr, ↓reduceIte, Set.mem_Ioc] at hn
      have hgt : (u : ℝ) < streamPartialSum (n + 1) w := by
        rw [hu_coe]; have := (lt_div_iff₀ hr).mp hn.1; linarith
      have hle' : streamPartialSum (n + 1) w ≤ ((u + s : ℝ≥0) : ℝ) := by
        rw [hus]; have := (div_le_iff₀ hr).mp hn.2; linarith
      have hn1 : renewalCountNat streamGapNNReal u w < n + 1 := by
        by_contra hc
        have h1 : streamPartialSum (n + 1) w ≤
            streamPartialSum (renewalCountNat streamGapNNReal u w) w :=
          monotone_streamPartialSum w (not_lt.mp hc)
        have h2 : streamPartialSum (renewalCountNat streamGapNNReal u w) w ≤ (u : ℝ) := by
          rw [← arrival_streamGapNNReal_coe]
          exact NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hnonexp u)
        linarith
      have hn2 : n + 1 ≤ renewalCountNat streamGapNNReal (u + s) w := by
        by_contra hc
        have h1 : streamPartialSum (renewalCountNat streamGapNNReal (u + s) w + 1) w ≤
            streamPartialSum (n + 1) w :=
          monotone_streamPartialSum w (by omega)
        have h2 : ((u + s : ℝ≥0) : ℝ) <
            streamPartialSum (renewalCountNat streamGapNNReal (u + s) w + 1) w := by
          rw [← arrival_streamGapNNReal_coe]
          exact NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hnonexp (u + s))
        linarith
      omega
  rw [measureReal_congr hae, hzero]

/-- Probability that a rate-`rate` Poisson stream has no arrival in `[a, b]` ($0 \le a \le b$). -/
theorem poissonStreamMeasure_real_noArrival_Icc {rate a b : ℝ} (hr : 0 < rate)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    poissonStreamMeasure.real
        {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Icc a b} =
      Real.exp (-rate * (b - a)) := by
  have hae : {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Icc a b} =ᵐ[poissonStreamMeasure]
      {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b} := by
    have hno_a : ∀ᵐ w ∂poissonStreamMeasure, ∀ n : ℕ, streamArrival rate n w ≠ a :=
      ae_all_iff.mpr fun n ↦ by
        rw [ae_iff]
        simpa only [not_not] using poissonStreamMeasure_streamArrival_eq_zero hr n a
    filter_upwards [hno_a] with w hw
    simp only [Set.mem_Icc, Set.mem_Ioc]
    refine forall_congr' fun n ↦ not_congr
      ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm (hw n)), h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
  rw [measureReal_congr hae, poissonStreamMeasure_real_noArrival_Ioc hr ha hab]

/-- Probability that a rate-`rate` Poisson stream has at least one arrival in `(a, b]`. -/
theorem poissonStreamMeasure_real_existsArrival_Ioc {rate a b : ℝ} (hr : 0 < rate)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    poissonStreamMeasure.real
        {w | ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc a b} =
      1 - Real.exp (-rate * (b - a)) := by
  have hmeas : MeasurableSet {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b} := by
    rw [show {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b} =
        ⋂ n : ℕ, (streamArrival rate n ⁻¹' Set.Ioc a b)ᶜ from by ext; simp]
    exact MeasurableSet.iInter fun n ↦ ((measurable_streamArrival rate n) measurableSet_Ioc).compl
  have hcompl : {w | ∃ n : ℕ, streamArrival rate n w ∈ Set.Ioc a b} =
      {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b}ᶜ := by
    ext w; simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas, poissonStreamMeasure_real_noArrival_Ioc hr ha hab]

/-- Predicate that a finite list of real intervals `[(a₁, b₁), ..., (aₖ, bₖ)]` is sorted and
non-overlapping in `[lo, ∞)`: `lo ≤ a₁ ≤ b₁ ≤ a₂ ≤ b₂ ≤ ...`. -/
def IsSortedDisjointIntervals (lo : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (a, b) :: rest => lo ≤ a ∧ a ≤ b ∧ IsSortedDisjointIntervals b rest

/-- Definitional expansion of `IsSortedDisjointIntervals`. -/
@[simp] theorem isSortedDisjointIntervals_nil (lo : ℝ) :
    IsSortedDisjointIntervals lo [] ↔ True := Iff.rfl

/-- Cons characterization of `IsSortedDisjointIntervals`. -/
@[simp] theorem isSortedDisjointIntervals_cons (lo a b : ℝ) (rest : List (ℝ × ℝ)) :
    IsSortedDisjointIntervals lo ((a, b) :: rest) ↔
      lo ≤ a ∧ a ≤ b ∧ IsSortedDisjointIntervals b rest := Iff.rfl

/-- Probability that a rate-`rate` Poisson stream has no arrival in a sorted finite union of
disjoint half-open intervals `(aᵢ, bᵢ]` in `[0, ∞)` is `exp(-rate * ∑ (bᵢ - aᵢ))`. -/
theorem poissonStreamMeasure_real_noArrival_sortedIoc {rate : ℝ} (hr : 0 < rate)
    (L : List (ℝ × ℝ)) (hL : IsSortedDisjointIntervals 0 L) :
    poissonStreamMeasure.real
        {w | ∀ p ∈ L, ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc p.1 p.2} =
      Real.exp (-rate * (L.map fun p ↦ p.2 - p.1).sum) := by
  suffices hgen : ∀ (m : ℕ) (L : List (ℝ × ℝ)) (lo : ℝ),
      L.length = m → 0 ≤ lo → IsSortedDisjointIntervals lo L →
      poissonStreamMeasure.real
        {w | ∀ p ∈ L, ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc p.1 p.2} =
      Real.exp (-rate * (L.map fun p ↦ p.2 - p.1).sum) from hgen L.length L 0 rfl le_rfl hL
  intro m
  induction m with
  | zero =>
    intro L lo hlen _ _
    cases L with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro L lo hlen hlo hsort
    cases L with
    | nil => simp at hlen
    | cons p rest =>
      have hrest_len : rest.length = m := by simpa using hlen
      rcases p with ⟨a, b⟩
      rcases hsort with ⟨hloa, hab, hrest⟩
      have ha0 : 0 ≤ a := hlo.trans hloa
      have hb0 : 0 ≤ b := ha0.trans hab
      let u : ℝ≥0 := Real.toNNReal (rate * b)
      have hu_coe : (u : ℝ) = rate * b := Real.coe_toNNReal _ (mul_nonneg hr.le hb0)
      let A : Set (ℕ → ℝ) := {w | ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc a b}
      let B : Set (ℕ → ℝ) :=
        {w | ∀ q ∈ rest, ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc q.1 q.2}
      let B' : Set (ℕ → ℝ) :=
        {w | ∀ q ∈ rest, ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc (q.1 - b) (q.2 - b)}
      have hA_meas : MeasurableSet A := by
        rw [show A = ⋂ n, (streamArrival rate n ⁻¹' Set.Ioc a b)ᶜ from by ext; simp [A]]
        exact MeasurableSet.iInter fun n ↦
          ((measurable_streamArrival rate n) measurableSet_Ioc).compl
      have hB'_meas : MeasurableSet B' := by
        have heq : B' = ⋂ q : {q // q ∈ rest}, ⋂ n : ℕ,
            (streamArrival rate n ⁻¹' Set.Ioc (q.val.1 - b) (q.val.2 - b))ᶜ := by
          ext w; simp [B']
        rw [heq]
        exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun n ↦
          ((measurable_streamArrival rate n) measurableSet_Ioc).compl
      have hA_ae : A =ᵐ[poissonStreamMeasure] pastTruncStream u ⁻¹' A := by
        filter_upwards [ae_stream_good u] with w ⟨_, hnonexp, _⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
        have hiff : ∀ τ ≤ b, (∃ n : ℕ, streamArrival rate n (pastTruncStream u w) = τ) ↔
            (∃ n : ℕ, streamArrival rate n w = τ) := fun τ hτ ↦ by
          have hmul : ∀ w' : ℕ → ℝ, (∃ n : ℕ, streamArrival rate n w' = τ) ↔
              (∃ n : ℕ, streamPartialSum (n + 1) w' = rate * τ) := fun w' ↦
            exists_congr fun n ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
          rw [hmul, hmul]
          exact pastTruncStream_arrivals_iff hnonexp
            (by rw [hu_coe]; exact mul_le_mul_of_nonneg_left hτ hr.le)
        constructor
        · intro h n hn
          obtain ⟨k, hk⟩ := (hiff _ hn.2).mp ⟨n, rfl⟩
          exact h k (hk.symm ▸ hn)
        · intro h n hn
          obtain ⟨k, hk⟩ := (hiff _ hn.2).mpr ⟨n, rfl⟩
          exact h k (hk.symm ▸ hn)
      have hrest_ge : ∀ q ∈ rest, b ≤ q.1 := by
        clear ih B B' hB'_meas hrest_len
        have haux : ∀ (x : ℝ) (M : List (ℝ × ℝ)), IsSortedDisjointIntervals x M →
            ∀ q ∈ M, x ≤ q.1 := by
          intro x M hM
          induction M generalizing x with
          | nil => intro _ h; simp at h
          | cons r rs ihM =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hM.1
            · exact (hM.1.trans hM.2.1).trans (ihM r.2 hM.2.2 q hq')
        exact haux b rest hrest
      have hB_ae : B =ᵐ[poissonStreamMeasure] futureRestartStream u ⁻¹' B' := by
        filter_upwards [ae_stream_good u] with w ⟨_, hnonexp, hno_u⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, B']
        have hiff : ∀ τ ≥ 0,
            (∃ n : ℕ, streamArrival rate n (futureRestartStream u w) = τ) ↔
            (∃ n : ℕ, streamArrival rate n w = b + τ) := fun τ hτ ↦ by
          have hmul : ∀ (w' : ℕ → ℝ) (y : ℝ), (∃ n, streamArrival rate n w' = y) ↔
              (∃ n, streamPartialSum (n + 1) w' = rate * y) := fun w' y ↦
            exists_congr fun n ↦ by simp [streamArrival_def, hr, div_eq_iff hr.ne', mul_comm]
          rw [hmul, hmul]
          simpa [hu_coe, mul_add] using
            futureRestartStream_arrivals_iff hnonexp hno_u (mul_nonneg hr.le hτ)
        constructor
        · intro h q hq n hn
          have hqb : b ≤ q.1 := hrest_ge q hq
          have hτ0 : 0 ≤ streamArrival rate n (futureRestartStream u w) := by linarith [hn.1]
          obtain ⟨k, hk⟩ := (hiff _ hτ0).mp ⟨n, rfl⟩
          exact h q hq k (hk.symm ▸ ⟨by linarith [hn.1], by linarith [hn.2]⟩)
        · intro h q hq n hn
          have hqb : b ≤ q.1 := hrest_ge q hq
          have hτ0 : 0 ≤ streamArrival rate n w - b := by linarith [hn.1]
          obtain ⟨k, hk⟩ := (hiff _ hτ0).mpr ⟨n, by linarith⟩
          exact h q hq k (hk.symm ▸ ⟨by linarith [hn.1], by linarith [hn.2]⟩)
      have hset_eq :
          {w | ∀ p ∈ (a, b) :: rest, ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc p.1 p.2} =
          A ∩ B := by
        ext w; simp [A, B]
      have hind := (indepFun_pastTruncStream_futureRestartStream u).measure_inter_preimage_eq_mul
        _ _ hA_meas hB'_meas
      let shifted : List (ℝ × ℝ) := rest.map fun q ↦ (q.1 - b, q.2 - b)
      have hshift_sort : IsSortedDisjointIntervals 0 shifted := by
        have haux : ∀ (x : ℝ) (M : List (ℝ × ℝ)), IsSortedDisjointIntervals x M →
            IsSortedDisjointIntervals (x - b) (M.map fun q ↦ (q.1 - b, q.2 - b)) := by
          intro x M hM
          induction M generalizing x with
          | nil => simp
          | cons r rs ihM =>
            rcases hM with ⟨h1, h2, h3⟩
            exact ⟨by linarith, by linarith, ihM r.2 h3⟩
        simpa [sub_self, shifted] using haux b rest hrest
      have hB'_prob : poissonStreamMeasure.real B' =
          Real.exp (-rate * (rest.map fun q ↦ q.2 - q.1).sum) := by
        have hB'_eq : B' = {w | ∀ q ∈ shifted,
            ∀ n : ℕ, streamArrival rate n w ∉ Set.Ioc q.1 q.2} := by
          ext w
          simp only [B', shifted, Set.mem_ofPred_eq, List.mem_map, Prod.exists,
            forall_exists_index, and_imp]
          exact ⟨fun h _ x y hxy hEq n ↦ by rw [← hEq]; exact h (x, y) hxy n,
            fun h q hq n ↦ h (q.1 - b, q.2 - b) q.1 q.2 hq rfl n⟩
        have hlen_s : shifted.length = m := by simp [shifted, hrest_len]
        rw [hB'_eq, ih shifted 0 hlen_s le_rfl hshift_sort]
        congr 2
        simp only [shifted, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
        simp
      have hA_prob : poissonStreamMeasure.real A = Real.exp (-rate * (b - a)) :=
        poissonStreamMeasure_real_noArrival_Ioc hr ha0 hab
      rw [hset_eq, measureReal_congr (hA_ae.inter hB_ae), measureReal_def, hind, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, ← measureReal_congr hA_ae,
        (measurePreserving_futureRestartStream u).measureReal_preimage hB'_meas.nullMeasurableSet,
        hA_prob, hB'_prob, ← Real.exp_add]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      ring

end PoissonVoidIntervals

/-! ### Multi-time finite-graph semigroup, Harris–FKG inequality, and rate continuity -/

section MultiTimeSemigroup

variable {W : Type*} [Fintype W]

/-- Finite-graph infected configuration at time `t` in the canonical Poisson graphical
construction, matching the integrand of `integral_canonicalHarrisEnv_eq_contactSemigroup`. -/
def graphInfectedFinset (H : SimpleGraph W) (rate : ℝ) (ξ : Finset W) (t : ℝ)
    (ω : ContactGraphicalSample W) : Finset W :=
  Finset.univ.filter fun v ↦
    @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t)
      (Classical.propDecidable _)

/-- Membership characterization of `graphInfectedFinset`. -/
@[simp] theorem mem_graphInfectedFinset (H : SimpleGraph W) (rate : ℝ) (ξ : Finset W) (t : ℝ)
    (ω : ContactGraphicalSample W) (v : W) :
    v ∈ graphInfectedFinset H rate ξ t ω ↔
      v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t := by
  simp [graphInfectedFinset]

private lemma measurableSet_graphInfectedFinset_eq (H : SimpleGraph W) (rate : ℝ) (ξ : Finset W)
    (t : ℝ) (η : Finset W) :
    MeasurableSet {ω | graphInfectedFinset H rate ξ t ω = η} := by
  classical
  let S (v : W) := {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W) t}
  have hset : {ω | graphInfectedFinset H rate ξ t ω = η} =
      (⋂ v ∈ η, S v) ∩ (⋂ v ∈ ηᶜ, (S v)ᶜ) := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_compl, Finset.ext_iff, mem_graphInfectedFinset]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv hmem ↦ hv ((h v).mp hmem)⟩,
      fun ⟨h1, h2⟩ v ↦ ⟨fun hmem ↦ by_contra fun hv ↦ h2 v hv hmem, h1 v⟩⟩
  rw [hset]
  exact (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      measurableSet_mem_infectedSet H rate (ξ : Set W) v measurable_const).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      (measurableSet_mem_infectedSet H rate (ξ : Set W) v measurable_const).compl)

/-- Measurability of `ω ↦ graphInfectedFinset H rate ξ t ω`. -/
theorem measurable_graphInfectedFinset (H : SimpleGraph W) (rate : ℝ) (ξ : Finset W) (t : ℝ) :
    Measurable (graphInfectedFinset H rate ξ t) :=
  measurable_to_countable' fun η ↦ measurableSet_graphInfectedFinset_eq H rate ξ t η

/-- Iterated Markov expectation of a multi-time observable `F` on a finite graph `H` along a list
of nonnegative time increments `Δs`. -/
def contactMultiExpect (H : SimpleGraph W) (rate : ℝ) :
    (Δs : List ℝ) → ((Fin Δs.length → Finset W) → ℝ) → Finset W → ℝ
  | [], F, _ => F Fin.elim0
  | Δ :: rest, F, ξ =>
    contactSemigroup H rate Δ
      (fun η ↦ contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η) ξ

/-- Definitional evaluation of `contactMultiExpect` on an empty time list. -/
@[simp] theorem contactMultiExpect_nil (H : SimpleGraph W) (rate : ℝ)
    (F : (Fin 0 → Finset W) → ℝ) (ξ : Finset W) :
    contactMultiExpect H rate [] F ξ = F Fin.elim0 := rfl

/-- Definitional evaluation of `contactMultiExpect` on a cons time list. -/
@[simp] theorem contactMultiExpect_cons (H : SimpleGraph W) (rate Δ : ℝ) (rest : List ℝ)
    (F : (Fin (rest.length + 1) → Finset W) → ℝ) (ξ : Finset W) :
    contactMultiExpect H rate (Δ :: rest) F ξ =
      contactSemigroup H rate Δ
        (fun η ↦ contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η) ξ := rfl

/-- Cumulative time stamps `t_0 = Δ_0`, `t_1 = Δ_0 + Δ_1`, ..., for increment list `Δs`. -/
def cumulativeTimes : (Δs : List ℝ) → Fin Δs.length → ℝ
  | [] => Fin.elim0
  | Δ :: rest => Fin.cons Δ (fun i ↦ Δ + cumulativeTimes rest i)

/-- Definitional evaluation of `cumulativeTimes` on a cons list. -/
@[simp] theorem cumulativeTimes_cons (Δ : ℝ) (rest : List ℝ) :
    cumulativeTimes (Δ :: rest) = Fin.cons Δ (fun i ↦ Δ + cumulativeTimes rest i) := rfl

private lemma contactMultiExpect_mono_fun (H : SimpleGraph W) (rate : ℝ) :
    ∀ (L : List ℝ) (_ : ∀ d ∈ L, 0 ≤ d) {A B : (Fin L.length → Finset W) → ℝ},
      (∀ x, A x ≤ B x) → ∀ ζ,
        contactMultiExpect H rate L A ζ ≤ contactMultiExpect H rate L B ζ
  | [], _, _, _, hAB, _ => hAB Fin.elim0
  | d :: rs, hdL, _, _, hAB, ζ =>
    contactSemigroup_mono_fun H rate (hdL d (List.mem_cons_self ..))
      (fun η ↦ contactMultiExpect_mono_fun H rate rs
        (fun x hx ↦ hdL x (List.mem_cons_of_mem d hx))
        (fun tail ↦ hAB (Fin.cons η tail)) η) ζ

private lemma contactMultiExpect_nonneg (H : SimpleGraph W) (rate : ℝ) :
    ∀ (L : List ℝ) (_ : ∀ d ∈ L, 0 ≤ d) {A : (Fin L.length → Finset W) → ℝ},
      (∀ x, 0 ≤ A x) → ∀ ζ, 0 ≤ contactMultiExpect H rate L A ζ
  | [], _, _, hA, _ => hA Fin.elim0
  | d :: rs, hdL, _, hA, ζ =>
    contactSemigroup_nonneg H rate (hdL d (List.mem_cons_self ..))
      (fun η ↦ contactMultiExpect_nonneg H rate rs
        (fun x hx ↦ hdL x (List.mem_cons_of_mem d hx))
        (fun tail ↦ hA (Fin.cons η tail)) η) ζ

/-- Multi-time graphical expectation on a finite graph `H` equals `contactMultiExpect`. -/
theorem integral_contactMultiExpect_eq (H : SimpleGraph W) {rate : ℝ} (hr : 0 ≤ rate) :
    ∀ (Δs : List ℝ) (_ : ∀ Δ ∈ Δs, 0 ≤ Δ)
      (F : (Fin Δs.length → Finset W) → ℝ) (ξ : Finset W),
      ∫ ω, F (fun i ↦ graphInfectedFinset H rate ξ (cumulativeTimes Δs i) ω)
          ∂(contactGraphicalMeasure W) =
        contactMultiExpect H rate Δs F ξ
  | [], _, F, ξ => by
    have hfun : (fun ω ↦ F (fun i ↦ graphInfectedFinset H rate ξ (cumulativeTimes [] i) ω)) =
        fun _ ↦ F Fin.elim0 :=
      funext fun _ ↦ congrArg F (funext fun i ↦ i.elim0)
    rw [hfun, integral_const, probReal_univ, one_smul, contactMultiExpect_nil]
  | Δ :: rest, hΔs, F, ξ => by
    have hΔ : 0 ≤ Δ := hΔs Δ (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, 0 ≤ d := fun d hd ↦ hΔs d (List.mem_cons_of_mem Δ hd)
    have hcum_nonneg : ∀ i : Fin rest.length, 0 ≤ cumulativeTimes rest i := by
      have haux : ∀ (L : List ℝ), (∀ d ∈ L, 0 ≤ d) →
          ∀ i : Fin L.length, 0 ≤ cumulativeTimes L i := by
        intro L
        induction L with
        | nil => intro _ i; exact i.elim0
        | cons d rs ihr =>
          intro hL i
          refine Fin.cases (hL d (List.mem_cons_self ..)) (fun j ↦ ?_) i
          exact add_nonneg (hL d (List.mem_cons_self ..))
            (ihr (fun x hx ↦ hL x (List.mem_cons_of_mem d hx)) j)
      exact haux rest hrest
    let μ := contactGraphicalMeasure W
    let X₁ : ContactGraphicalSample W → Finset W := fun ω ↦
      graphInfectedFinset H rate ξ Δ (pastTruncSample rate Δ ω)
    let g : Finset W → ContactGraphicalSample W → ℝ := fun η ω' ↦
      F (Fin.cons η (fun i ↦ graphInfectedFinset H rate η (cumulativeTimes rest i) ω'))
    have hX₁_meas : Measurable X₁ :=
      (measurable_graphInfectedFinset H rate ξ Δ).comp (measurable_pastTruncSample rate Δ)
    have hmeas_g (η : Finset W) : Measurable (g η) := by
      let v : ContactGraphicalSample W → (Fin rest.length → Finset W) :=
        fun ω' i ↦ graphInfectedFinset H rate η (cumulativeTimes rest i) ω'
      have hv : Measurable v :=
        measurable_pi_iff.mpr fun i ↦
          measurable_graphInfectedFinset H rate η (cumulativeTimes rest i)
      exact (Measurable.of_discrete
        (f := fun tail : Fin rest.length → Finset W ↦ F (Fin.cons η tail))).comp hv
    have hae_eq : (fun ω ↦ F fun i ↦
        graphInfectedFinset H rate ξ (cumulativeTimes (Δ :: rest) i) ω) =ᵐ[μ]
        fun ω ↦ g (X₁ ω) (bgmeShiftSample rate Δ ω) := by
      have hpast := ae_pastTruncSample_hasOpenPath_iff H rate hΔ
      have hadd : ∀ᵐ ω ∂μ, ∀ i : Fin rest.length,
          (canonicalHarrisEnv rate ω).infectedSet H rate (ξ : Set W)
              (Δ + cumulativeTimes rest i) =
            (canonicalHarrisEnv rate (bgmeShiftSample rate Δ ω)).infectedSet H rate
              ((canonicalHarrisEnv rate (pastTruncSample rate Δ ω)).infectedSet H rate
                (ξ : Set W) Δ)
              (cumulativeTimes rest i) :=
        ae_all_iff.mpr fun i ↦ ae_infectedSet_add_eq_timeShiftSample H rate (ξ : Set W) hΔ
          (hcum_nonneg i)
      filter_upwards [hpast, hadd] with ω hp ha
      congr 1
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [cumulativeTimes_cons, Fin.cons_zero, X₁]
        ext v
        simp only [mem_graphInfectedFinset, HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦ (hp le_rfl).symm
      · simp only [cumulativeTimes_cons, Fin.cons_succ]
        ext v
        rw [mem_graphInfectedFinset, ha j, mem_graphInfectedFinset]
        have hX₁_coe : ((X₁ ω : Finset W) : Set W) =
            (canonicalHarrisEnv rate (pastTruncSample rate Δ ω)).infectedSet H rate
              (ξ : Set W) Δ := by
          ext u; simp [X₁, mem_graphInfectedFinset]
        rw [hX₁_coe]
    have hsplit : ∫ ω, g (X₁ ω) (bgmeShiftSample rate Δ ω) ∂μ =
        ∑ η : Finset W, (μ.real {ω | X₁ ω = η}) * ∫ ω', g η ω' ∂μ := by
      have hsum_fn : (fun ω ↦ g (X₁ ω) (bgmeShiftSample rate Δ ω)) =
          fun ω ↦ ∑ η : Finset W, Set.indicator {ω' | X₁ ω' = η}
            (fun ω' ↦ g η (bgmeShiftSample rate Δ ω')) ω := by
        funext ω
        rw [Finset.sum_eq_single (X₁ ω)]
        · simp
        · intro η _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hbdd (η : Finset W) : ∃ C : ℝ, ∀ ω, |g η ω| ≤ C := by
        let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
          (fun v : Fin (rest.length + 1) → Finset W ↦ |F v|)
        exact ⟨M, fun ω ↦ Finset.le_sup' (f := fun v ↦ |F v|) (Finset.mem_univ _)⟩
      have hint (η : Finset W) : Integrable (fun ω ↦
          Set.indicator {ω' | X₁ ω' = η}
            (fun ω' ↦ g η (bgmeShiftSample rate Δ ω')) ω) μ := by
        obtain ⟨C, hC⟩ := hbdd η
        refine (Integrable.of_bound
          ((hmeas_g η).comp (bgasurable_timeShiftSample rate Δ)).aestronglyMeasurable C
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using hC (bgmeShiftSample rate Δ ω))).indicator ?_
        exact hX₁_meas (measurableSet_singleton η)
      rw [hsum_fn, integral_finsetSum _ fun η _ ↦ hint η]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      let I_η : ContactGraphicalSample W → ℝ :=
        Set.indicator {ω' | X₁ ω' = η} (fun _ ↦ (1 : ℝ))
      have hrew : (fun ω ↦ Set.indicator {ω' | X₁ ω' = η}
          (fun ω' ↦ g η (bgmeShiftSample rate Δ ω')) ω) =
          fun ω ↦ I_η ω * g η (bgmeShiftSample rate Δ ω) := by
        funext ω
        by_cases h : X₁ ω = η <;> simp [I_η, h]
      rw [hrew]
      have hind_η : IndepFun I_η (fun ω ↦ g η (bgmeShiftSample rate Δ ω)) μ := by
        let φ : ContactGraphicalSample W → ℝ :=
          Set.indicator {ω' | graphInfectedFinset H rate ξ Δ ω' = η} (fun _ ↦ (1 : ℝ))
        have hφ : Measurable φ :=
          measurable_const.indicator (measurableSet_graphInfectedFinset_eq H rate ξ Δ η)
        have hI_eq : I_η = φ ∘ pastTruncSample rate Δ := by
          funext ω
          simp only [I_η, φ, X₁, Function.comp_apply]
          by_cases h : graphInfectedFinset H rate ξ Δ (pastTruncSample rate Δ ω) = η <;>
            simp [h]
        rw [hI_eq]
        exact (indepFun_pastTruncSample_timeShiftSample rate Δ).comp hφ (hmeas_g η)
      rw [hind_η.integral_fun_mul_eq_mul_integral
        (measurable_const.indicator (hX₁_meas (measurableSet_singleton η))).aestronglyMeasurable
        ((hmeas_g η).comp (bgasurable_timeShiftSample rate Δ)).aestronglyMeasurable]
      dsimp only [I_η]
      have hm₁ : MeasurableSet {ω' | X₁ ω' = η} := hX₁_meas (measurableSet_singleton η)
      have hmp := bgasurePreserving_timeShiftSample (V := W) rate Δ
      have hts : ∫ x, g η (bgmeShiftSample rate Δ x) ∂μ = ∫ ω', g η ω' ∂μ := by
        have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable
          (hmeas_g η).aestronglyMeasurable
        rw [hmp.map_eq] at h1; exact h1.symm
      rw [integral_indicator hm₁, setIntegral_const, smul_eq_mul, mul_one, hts]
    have hX₁_ae : X₁ =ᵐ[μ] fun ω ↦ graphInfectedFinset H rate ξ Δ ω := by
      filter_upwards [ae_pastTruncSample_hasOpenPath_iff H rate hΔ] with ω hp
      ext v
      simp only [X₁, mem_graphInfectedFinset, HarrisEnv.mem_infectedSet]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ hp le_rfl
    have hih (η : Finset W) : ∫ ω', g η ω' ∂μ =
        contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η :=
      integral_contactMultiExpect_eq H hr rest hrest (fun tail ↦ F (Fin.cons η tail)) η
    rw [integral_congr_ae hae_eq, hsplit]
    simp_rw [hih]
    let f₁ : Finset W → ℝ := fun η ↦
      contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η
    rw [contactMultiExpect_cons,
      ← integral_canonicalHarrisEnv_eq_contactSemigroup H rate f₁ ξ hΔ]
    let X₀ := graphInfectedFinset H rate ξ Δ
    have hsum_f₁ : (fun ω ↦ f₁ (X₀ ω)) = fun ω ↦
        ∑ η : Finset W, Set.indicator {ω' | X₀ ω' = η} (fun _ ↦ f₁ η) ω := by
      funext ω
      rw [Finset.sum_eq_single (X₀ ω)]
      · simp
      · intro η _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmeas_eq (η : Finset W) : MeasurableSet {ω' | X₀ ω' = η} :=
      measurableSet_graphInfectedFinset_eq H rate ξ Δ η
    change ∑ η : Finset W, μ.real {ω | X₁ ω = η} * f₁ η = ∫ ω, f₁ (X₀ ω) ∂μ
    rw [hsum_f₁, integral_finsetSum _ fun η _ ↦ (integrable_const _).indicator (hmeas_eq η)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [integral_indicator (hmeas_eq η), setIntegral_const, smul_eq_mul]
    congr 1
    exact measureReal_congr (hX₁_ae.mono fun ω hω ↦ by simp [hω, X₀])

private lemma fin_cons_le_cons {n : ℕ} {α : Type*} [LE α] {a b : α} {u v : Fin n → α}
    (hab : a ≤ b) (huv : u ≤ v) :
    Fin.cons (α := fun _ ↦ α) a u ≤ Fin.cons (α := fun _ ↦ α) b v := fun i ↦ by
  refine Fin.cases ?_ ?_ i
  · simpa using hab
  · intro j; simpa using huv j

/-- Monotonicity of `contactMultiExpect` in the initial configuration when the multi-time
observable `F` is componentwise monotone. -/
theorem contactMultiExpect_mono (H : SimpleGraph W) (rate : ℝ) :
    ∀ (Δs : List ℝ) (_ : ∀ Δ ∈ Δs, 0 ≤ Δ) {F : (Fin Δs.length → Finset W) → ℝ},
      Monotone F → Monotone (contactMultiExpect H rate Δs F)
  | [], _, _, _ => fun _ _ _ ↦ le_rfl
  | Δ :: rest, hΔs, F, hF => by
    have hΔ : 0 ≤ Δ := hΔs Δ (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, 0 ≤ d := fun d hd ↦ hΔs d (List.mem_cons_of_mem Δ hd)
    have hinner : Monotone (fun η ↦
        contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η) := by
      intro η₁ η₂ hη
      have hstep1 := contactMultiExpect_mono_fun H rate rest hrest
        (fun tail ↦ hF (fin_cons_le_cons hη (le_refl tail))) η₁
      have hstep2 := contactMultiExpect_mono H rate rest hrest
        (fun _ _ ht ↦ hF (fin_cons_le_cons (le_refl η₂) ht)) hη
      exact hstep1.trans hstep2
    exact hinner.contactSemigroup hΔ

/-- **Multi-time Harris–FKG correlation inequality**: on any finite graph `H`, for any list of
nonnegative increments `Δs` and any two componentwise monotone multi-time observables `F, G`,
`E[F] * E[G] ≤ E[F * G]`. -/
theorem contactMultiExpect_mul_ge_of_monotone (H : SimpleGraph W) (rate : ℝ) :
    ∀ (Δs : List ℝ) (_ : ∀ Δ ∈ Δs, 0 ≤ Δ)
      {F G : (Fin Δs.length → Finset W) → ℝ},
      Monotone F → Monotone G → ∀ ξ : Finset W,
        contactMultiExpect H rate Δs F ξ * contactMultiExpect H rate Δs G ξ ≤
          contactMultiExpect H rate Δs (fun x ↦ F x * G x) ξ
  | [], _, _, _, _, _, _ => le_rfl
  | Δ :: rest, hΔs, F, G, hF, hG, ξ => by
    have hΔ : 0 ≤ Δ := hΔs Δ (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, 0 ≤ d := fun d hd ↦ hΔs d (List.mem_cons_of_mem Δ hd)
    let f₁ : Finset W → ℝ := fun η ↦
      contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η
    let g₁ : Finset W → ℝ := fun η ↦
      contactMultiExpect H rate rest (fun tail ↦ G (Fin.cons η tail)) η
    have hf₁_mono : Monotone f₁ := fun η₁ η₂ hη ↦
      (contactMultiExpect_mono_fun H rate rest hrest
        (fun tail ↦ hF (fin_cons_le_cons hη (le_refl tail))) η₁).trans
      (contactMultiExpect_mono H rate rest hrest
        (fun _ _ ht ↦ hF (fin_cons_le_cons (le_refl η₂) ht)) hη)
    have hg₁_mono : Monotone g₁ := fun η₁ η₂ hη ↦
      (contactMultiExpect_mono_fun H rate rest hrest
        (fun tail ↦ hG (fin_cons_le_cons hη (le_refl tail))) η₁).trans
      (contactMultiExpect_mono H rate rest hrest
        (fun _ _ ht ↦ hG (fin_cons_le_cons (le_refl η₂) ht)) hη)
    have hstep1 : contactSemigroup H rate Δ f₁ ξ * contactSemigroup H rate Δ g₁ ξ ≤
        contactSemigroup H rate Δ (fun η ↦ f₁ η * g₁ η) ξ :=
      contactSemigroup_mul_ge_of_monotone hf₁_mono hg₁_mono hΔ ξ
    have hstep2 : contactSemigroup H rate Δ (fun η ↦ f₁ η * g₁ η) ξ ≤
        contactSemigroup H rate Δ
          (fun η ↦ contactMultiExpect H rate rest
            (fun tail ↦ F (Fin.cons η tail) * G (Fin.cons η tail)) η) ξ :=
      contactSemigroup_mono_fun H rate hΔ (fun η ↦
        contactMultiExpect_mul_ge_of_monotone H rate rest hrest
          (fun _ _ ht ↦ hF (fin_cons_le_cons (le_refl η) ht))
          (fun _ _ ht ↦ hG (fin_cons_le_cons (le_refl η) ht)) η) ξ
    exact hstep1.trans hstep2

/-- Multi-time FKG product bound for a finite family of decreasing (complement of increasing)
multi-time indicator observables. -/
theorem prod_one_sub_le_contactMultiExpect_prod_compl {ι : Type*} (H : SimpleGraph W) (rate : ℝ)
    (Δs : List ℝ) (hΔs : ∀ Δ ∈ Δs, 0 ≤ Δ) (s : Finset ι)
    (P : ι → (Fin Δs.length → Finset W) → Prop) [∀ i, DecidablePred (P i)]
    (hP : ∀ i ∈ s, ∀ ⦃x y⦄, x ≤ y → P i x → P i y) (ξ : Finset W) :
    ∏ i ∈ s, contactMultiExpect H rate Δs (fun x ↦ if P i x then 0 else 1) ξ ≤
      contactMultiExpect H rate Δs (fun x ↦ if ∀ i ∈ s, ¬ P i x then 1 else 0) ξ := by
  classical
  have hantitone_fkg : ∀ {F G : (Fin Δs.length → Finset W) → ℝ},
      Antitone F → Antitone G →
      contactMultiExpect H rate Δs F ξ * contactMultiExpect H rate Δs G ξ ≤
        contactMultiExpect H rate Δs (fun x ↦ F x * G x) ξ := by
    intro F G hF hG
    have hneg : ∀ (L : List ℝ) (A : (Fin L.length → Finset W) → ℝ) (ζ : Finset W),
        contactMultiExpect H rate L (fun x ↦ -A x) ζ = -contactMultiExpect H rate L A ζ := by
      intro L
      induction L with
      | nil => intro A ζ; rfl
      | cons d rs ihL =>
        intro A ζ
        simp only [contactMultiExpect_cons]
        have hfun : (fun η ↦
            contactMultiExpect H rate rs (fun tail ↦ -A (Fin.cons η tail)) η) =
            -(fun η ↦ contactMultiExpect H rate rs (fun tail ↦ A (Fin.cons η tail)) η) :=
          funext fun η ↦ ihL (fun tail ↦ A (Fin.cons η tail)) η
        rw [hfun, contactSemigroup_def, map_neg, Pi.neg_apply, ← contactSemigroup_def]
    have h1 := contactMultiExpect_mul_ge_of_monotone H rate Δs hΔs hF.neg hG.neg ξ
    rw [hneg Δs F ξ, hneg Δs G ξ, neg_mul_neg] at h1
    simpa only [neg_mul_neg] using h1
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      imp_true_iff, ↓reduceIte]
    have hconst : ∀ (L : List ℝ) (ζ : Finset W),
        contactMultiExpect H rate L (fun _ ↦ 1) ζ = 1 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons d rs ihL =>
        intro ζ
        simp only [contactMultiExpect_cons, ihL, contactSemigroup_const]
    rw [hconst]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hFa : Antitone (fun x ↦ if P a x then (0 : ℝ) else 1) := by
      intro x y hxy
      dsimp only
      by_cases hx : P a x <;> by_cases hy : P a y
      · simp [hx, hy]
      · exact absurd (hP a (Finset.mem_insert_self a s) hxy hx) hy
      · simp [hx, hy]
      · simp [hx, hy]
    have hFs : Antitone (fun x ↦ if ∀ i ∈ s, ¬ P i x then (1 : ℝ) else 0) := by
      intro x y hxy
      dsimp only
      split_ifs
      · exact le_rfl
      · exact absurd (fun i hi hix ↦ ‹∀ i ∈ s, ¬ P i y› i hi
          (hP i (Finset.mem_insert_of_mem hi) hxy hix)) ‹_›
      · exact zero_le_one
      · exact le_rfl
    have hnonneg : 0 ≤ contactMultiExpect H rate Δs (fun x ↦ if P a x then 0 else 1) ξ :=
      contactMultiExpect_nonneg H rate Δs hΔs (fun x ↦ by split_ifs <;> norm_num) ξ
    have hstep1 := mul_le_mul_of_nonneg_left
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) hnonneg
    have hstep2 := hantitone_fkg hFa hFs
    have hprod_eq : (fun x ↦ (if P a x then (0 : ℝ) else 1) *
        (if ∀ i ∈ s, ¬ P i x then (1 : ℝ) else 0)) =
        fun x ↦ if ∀ i ∈ insert a s, ¬ P i x then (1 : ℝ) else 0 := by
      funext x
      by_cases hax : P a x <;> by_cases hsx : ∀ i ∈ s, ¬ P i x <;> simp [hax, hsx]
    rw [hprod_eq] at hstep2
    exact hstep1.trans hstep2

/-- Continuity of the finite-graph contact semigroup operator `rate ↦ contactSemigroup H rate t`
with respect to the infection rate `rate : ℝ`. -/
theorem bgCont_cpSemi_rate (H : SimpleGraph W) (t : ℝ) :
    Continuous (fun rate : ℝ ↦ jumpSemigroup (contactJumpRate H rate) t) := by
  classical
  let Lrec : (Finset W → ℝ) →L[ℝ] (Finset W → ℝ) :=
    jumpGeneratorCLM (contactJumpRate H 0)
  let Larr : (Finset W → ℝ) →L[ℝ] (Finset W → ℝ) :=
    jumpGeneratorCLM (contactJumpRate H 1) - jumpGeneratorCLM (contactJumpRate H 0)
  have hgen (rate : ℝ) :
      jumpGeneratorCLM (contactJumpRate H rate) = Lrec + (max rate 0) • Larr := by
    ext f ξ
    change jumpGeneratorCLM (contactJumpRate H rate) f ξ =
      jumpGeneratorCLM (contactJumpRate H 0) f ξ +
        max rate 0 * (jumpGeneratorCLM (contactJumpRate H 1) f ξ -
          jumpGeneratorCLM (contactJumpRate H 0) f ξ)
    simp only [jumpGeneratorCLM_apply, ← contactGenerator_def, contactGenerator_apply,
      max_self, max_eq_left zero_le_one, zero_mul, add_zero, one_mul]
    ring
  have hcont_gen :
      Continuous (fun rate : ℝ ↦ t • jumpGeneratorCLM (contactJumpRate H rate)) := by
    simp_rw [hgen]
    exact (continuous_const.add
      ((continuous_id.max continuous_const).smul continuous_const)).const_smul t
  simp_rw [jumpSemigroup_def]
  exact (continuous_iff_continuousAt.mpr fun x ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp hcont_gen

/-- Continuity of `rate ↦ contactMultiExpect H rate Δs F ξ` in the infection rate `rate`. -/
theorem continuous_contactMultiExpect_rate (H : SimpleGraph W) :
    ∀ (Δs : List ℝ) (F : (Fin Δs.length → Finset W) → ℝ) (ξ : Finset W),
      Continuous (fun rate : ℝ ↦ contactMultiExpect H rate Δs F ξ)
  | [], F, _ => continuous_const
  | Δ :: rest, F, ξ => by
    have hinner : Continuous (fun (rate : ℝ) (η : Finset W) ↦
        contactMultiExpect H rate rest (fun tail ↦ F (Fin.cons η tail)) η) :=
      continuous_pi fun η ↦
        continuous_contactMultiExpect_rate H rest (fun tail ↦ F (Fin.cons η tail)) η
    have hop : Continuous (fun rate : ℝ ↦ jumpSemigroup (contactJumpRate H rate) Δ) :=
      bgCont_cpSemi_rate H Δ
    simpa only [contactMultiExpect_cons, contactSemigroup_def] using
      continuous_pi_iff.mp (hop.clm_apply hinner) ξ

end MultiTimeSemigroup

end ProbabilityTheory

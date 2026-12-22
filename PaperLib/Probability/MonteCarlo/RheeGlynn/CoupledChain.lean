module

public import TauCeti.Probability.MarkovChain.Coupling.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Coupled Markov Chain Unbiased Estimators and Lagged Path Laws

Reusable measure-theoretic theory of Glynn–Rhee (2014) single-time and Jacob–O'Leary–Atchadé (2020)
time-averaged coupled Markov chain unbiased estimators, one-step lagged coupled Markov chain path
laws, and unbiasedness and finite $L^2$ variance under geometric meeting tails.

## Main declarations

* `ProbabilityTheory.coupledMeetingTime`, `ProbabilityTheory.coupledMeetingTimeNat`: lag-1 meeting
  time `inf {n ≥ 1 | X n ω = Y n ω}` in `ℕ∞` and its `ℕ` extraction, with order, finiteness, and
  measurability characterizations.
* `ProbabilityTheory.IsPathwiseFaithful`, `ProbabilityTheory.IsFaithfulPair`: pathwise and
  almost-everywhere post-meeting coalescence predicates with one-step propagation criteria.
* `ProbabilityTheory.glynnRheeEstimator`, `ProbabilityTheory.glynnRheeTimeAvgEstimator`,
  `ProbabilityTheory.glynnRheeIncrementEstimator`,
  `ProbabilityTheory.glynnRheeTimeAvgIncrementEstimator`: single-time, time-averaged, and two-level
  coupled increment Glynn–Rhee estimators.
* `ProbabilityTheory.laggedCoupledInit`: one-step lagged initial coupling measure
  `(K ∥ₖ Kernel.id) ∘ₘ νCheck`, together with marginal and `markovChainLaw` lag identities and
  diagonal-preservation faithfulness
  (`ProbabilityTheory.isFaithfulPair_markovChainLaw_of_diagonalCoupling`).
* `ProbabilityTheory.glynnRheeTimeAvgEstimator_eq_cesaro`,
  `ProbabilityTheory.glynnRheeEstimator_eq_add_sum_Ico`,
  `ProbabilityTheory.hasSum_glynnRheeEstimator_sub`: exact Cesàro average and faithful truncation
  identities.
* `ProbabilityTheory.glynnRheeSecondMomentBound`,
  `ProbabilityTheory.integral_glynnRheeEstimator_eq`, `ProbabilityTheory.memLp_glynnRheeEstimator`,
  `ProbabilityTheory.integral_sq_glynnRheeEstimator_le`,
  `ProbabilityTheory.integral_glynnRheeTimeAvgEstimator_eq`,
  `ProbabilityTheory.memLp_glynnRheeTimeAvgEstimator`,
  `ProbabilityTheory.integral_sq_glynnRheeTimeAvgEstimator_le`: unbiasedness and quantitative $L^2$
  bounds under geometric meeting tails.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Lag-1 Meeting Time, Faithfulness, and Estimator Definitions -/

section MeetingTimeAndDefs

variable {Ω U : Type*}

/-- Lag-1 meeting time `τ(ω) = inf {n ≥ 1 | X n ω = Y n ω}` in `ℕ∞` of two discrete-time processes
`X, Y : ℕ → Ω → U`. -/
noncomputable def coupledMeetingTime (X Y : ℕ → Ω → U) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : X n ω = Y n ω), (n : ℕ∞)

lemma coupledMeetingTime_def (X Y : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTime X Y ω = ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : X n ω = Y n ω), (n : ℕ∞) := rfl

/-- Natural-number extraction `(coupledMeetingTime X Y ω).toNat` of the lag-1 meeting time. -/
noncomputable def coupledMeetingTimeNat (X Y : ℕ → Ω → U) (ω : Ω) : ℕ :=
  (coupledMeetingTime X Y ω).toNat

lemma coupledMeetingTimeNat_def (X Y : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTimeNat X Y ω = (coupledMeetingTime X Y ω).toNat := rfl

lemma le_coupledMeetingTime_iff {X Y : ℕ → Ω → U} {ω : Ω} {a : ℕ∞} :
    a ≤ coupledMeetingTime X Y ω ↔ ∀ n : ℕ, 1 ≤ n → X n ω = Y n ω → a ≤ (n : ℕ∞) := by
  simp only [coupledMeetingTime_def, le_iInf_iff]

lemma coupledMeetingTime_lt_iff {X Y : ℕ → Ω → U} {ω : Ω} {a : ℕ∞} :
    coupledMeetingTime X Y ω < a ↔ ∃ n : ℕ, 1 ≤ n ∧ X n ω = Y n ω ∧ (n : ℕ∞) < a := by
  simp only [coupledMeetingTime_def, iInf_lt_iff, exists_prop]

lemma coupledMeetingTime_eq_top_iff {X Y : ℕ → Ω → U} {ω : Ω} :
    coupledMeetingTime X Y ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → X n ω ≠ Y n ω := by
  simp only [coupledMeetingTime_def, iInf_eq_top, ENat.natCast_ne_top, imp_false]

lemma coupledMeetingTime_le_of_eq {X Y : ℕ → Ω → U} {ω : Ω} {n : ℕ} (hn : 1 ≤ n)
    (heq : X n ω = Y n ω) : coupledMeetingTime X Y ω ≤ (n : ℕ∞) :=
  le_coupledMeetingTime_iff.mp le_rfl n hn heq

/-- The lag-1 meeting time is always at least `1`. -/
theorem one_le_coupledMeetingTime (X Y : ℕ → Ω → U) (ω : Ω) :
    1 ≤ coupledMeetingTime X Y ω :=
  le_coupledMeetingTime_iff.mpr fun _ hn _ ↦ by exact_mod_cast hn

lemma coupledMeetingTime_ne_zero (X Y : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTime X Y ω ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_coupledMeetingTime X Y ω))

lemma coupledMeetingTime_le_natCast_iff {X Y : ℕ → Ω → U} {ω : Ω} {m : ℕ} :
    coupledMeetingTime X Y ω ≤ (m : ℕ∞) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ X n ω = Y n ω := by
  have hlt : coupledMeetingTime X Y ω ≤ (m : ℕ∞) ↔
      coupledMeetingTime X Y ω < ((m + 1 : ℕ) : ℕ∞) := by
    cases h : coupledMeetingTime X Y ω with
    | top => simp
    | coe k => simp only [Nat.cast_le, Nat.cast_lt]; omega
  rw [hlt, coupledMeetingTime_lt_iff]
  refine ⟨fun ⟨n, hn1, heq, hnm⟩ ↦ ⟨n, hn1, ?_, heq⟩,
    fun ⟨n, hn1, hnm, heq⟩ ↦ ⟨n, hn1, heq, ?_⟩⟩
  · exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnm)
  · exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hnm)

/-- Symmetry of `ProbabilityTheory.coupledMeetingTime` in the two processes. -/
theorem coupledMeetingTime_symm (X Y : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTime X Y ω = coupledMeetingTime Y X ω := by
  refine le_antisymm ?_ ?_ <;>
    exact le_coupledMeetingTime_iff.mpr fun _ hn heq ↦ coupledMeetingTime_le_of_eq hn heq.symm

/-- Symmetry of `ProbabilityTheory.coupledMeetingTimeNat` in the two processes. -/
theorem coupledMeetingTimeNat_symm (X Y : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTimeNat X Y ω = coupledMeetingTimeNat Y X ω := by
  rw [coupledMeetingTimeNat_def, coupledMeetingTime_symm, ← coupledMeetingTimeNat_def]

@[simp, grind =]
theorem coupledMeetingTime_self (X : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTime X X ω = 1 :=
  le_antisymm (coupledMeetingTime_le_of_eq (n := 1) le_rfl rfl) (one_le_coupledMeetingTime X X ω)

@[simp, grind =]
theorem coupledMeetingTimeNat_self (X : ℕ → Ω → U) (ω : Ω) :
    coupledMeetingTimeNat X X ω = 1 := by
  rw [coupledMeetingTimeNat_def, coupledMeetingTime_self, ENat.toNat_one]

/-- Extraction value when `coupledMeetingTime X Y ω = (n : ℕ∞)`. -/
theorem coupledMeetingTimeNat_coe {X Y : ℕ → Ω → U} {ω : Ω} {n : ℕ}
    (h : coupledMeetingTime X Y ω = (n : ℕ∞)) :
    coupledMeetingTimeNat X Y ω = n := by
  rw [coupledMeetingTimeNat_def, h, ENat.toNat_natCast]

/-- Coercion back to `ℕ∞` when `coupledMeetingTime X Y ω ≠ ⊤`. -/
theorem natCast_coupledMeetingTimeNat {X Y : ℕ → Ω → U} {ω : Ω}
    (h : coupledMeetingTime X Y ω ≠ ⊤) :
    (coupledMeetingTimeNat X Y ω : ℕ∞) = coupledMeetingTime X Y ω :=
  ENat.natCast_toNat h

@[simp, grind =]
theorem coupledMeetingTimeNat_eq_zero_iff {X Y : ℕ → Ω → U} {ω : Ω} :
    coupledMeetingTimeNat X Y ω = 0 ↔ coupledMeetingTime X Y ω = ⊤ := by
  rw [coupledMeetingTimeNat_def, ENat.toNat_eq_zero]
  exact or_iff_right (coupledMeetingTime_ne_zero X Y ω)

theorem coupledMeetingTimeNat_of_eq_top {X Y : ℕ → Ω → U} {ω : Ω}
    (h : coupledMeetingTime X Y ω = ⊤) : coupledMeetingTimeNat X Y ω = 0 :=
  coupledMeetingTimeNat_eq_zero_iff.mpr h

theorem one_le_coupledMeetingTimeNat {X Y : ℕ → Ω → U} {ω : Ω}
    (h : coupledMeetingTime X Y ω ≠ ⊤) : 1 ≤ coupledMeetingTimeNat X Y ω := by
  have hle := one_le_coupledMeetingTime X Y ω
  rw [← natCast_coupledMeetingTimeNat h] at hle
  exact_mod_cast hle

/-- Whenever `coupledMeetingTime X Y ω < ⊤`, the two processes agree at
`coupledMeetingTimeNat X Y ω`. -/
theorem eq_at_coupledMeetingTimeNat {X Y : ℕ → Ω → U} {ω : Ω}
    (h : coupledMeetingTime X Y ω < ⊤) :
    X (coupledMeetingTimeNat X Y ω) ω = Y (coupledMeetingTimeNat X Y ω) ω := by
  have hle : coupledMeetingTime X Y ω ≤ (coupledMeetingTimeNat X Y ω : ℕ∞) :=
    (natCast_coupledMeetingTimeNat h.ne).symm.le
  obtain ⟨n, hn1, hnm, heq⟩ := coupledMeetingTime_le_natCast_iff.mp hle
  have hmn : coupledMeetingTimeNat X Y ω ≤ n :=
    ENat.toNat_le_of_le_natCast (coupledMeetingTime_le_of_eq hn1 heq)
  obtain rfl : n = coupledMeetingTimeNat X Y ω := le_antisymm hnm hmn
  exact heq

section Measurability

variable [MeasurableSpace Ω]

/-- If `coupledMeetingTime X Y` is measurable, then its `ℕ` extraction `coupledMeetingTimeNat X Y`
is measurable. -/
theorem measurable_coupledMeetingTimeNat_of_measurable {X Y : ℕ → Ω → U}
    (hτ : Measurable (coupledMeetingTime X Y)) : Measurable (coupledMeetingTimeNat X Y) :=
  measurable_from_top.comp hτ

/-- Measurability of `{ω | coupledMeetingTime X Y ω ≤ m}` under `[MeasurableEq U]`. -/
theorem measurableSet_coupledMeetingTime_le_natCast [MeasurableSpace U] [MeasurableEq U]
    {X Y : ℕ → Ω → U} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (m : ℕ) :
    MeasurableSet {ω | coupledMeetingTime X Y ω ≤ (m : ℕ∞)} := by
  have hset : {ω | coupledMeetingTime X Y ω ≤ (m : ℕ∞)} =
      ⋃ n ∈ Finset.Icc 1 m, {ω | X n ω = Y n ω} := by
    ext ω
    simp [coupledMeetingTime_le_natCast_iff, and_assoc]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_eq_fun (hX n) (hY n)

/-- Measurability of `{ω | (n : ℕ∞) < coupledMeetingTime X Y ω}` from measurable
`coupledMeetingTime X Y`. -/
theorem measurableSet_natCast_lt_coupledMeetingTime {X Y : ℕ → Ω → U}
    (hτ : Measurable (coupledMeetingTime X Y)) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} := by
  have hset : {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} =
      (coupledMeetingTime X Y ⁻¹' ((Finset.Iic n).image (Nat.cast : ℕ → ℕ∞) : Set ℕ∞))ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, Finset.mem_coe, Finset.mem_image,
      Finset.mem_Iic, not_exists, not_and]
    cases h : coupledMeetingTime X Y ω with
    | top => simp [ENat.natCast_ne_top]
    | coe j =>
      simp only [Nat.cast_inj, Nat.cast_lt]
      exact ⟨fun hnj k hkn hkj ↦ by omega, fun hle ↦ not_le.mp fun hjn ↦ hle j hjn rfl⟩
  rw [hset]
  exact (hτ MeasurableSet.of_discrete).compl

/-- Measurability of `ProbabilityTheory.coupledMeetingTime` when `U` has measurable diagonal and
each coordinate `X n`, `Y n` is measurable. -/
theorem measurable_coupledMeetingTime [MeasurableSpace U] [MeasurableEq U]
    {X Y : ℕ → Ω → U} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) :
    Measurable (coupledMeetingTime X Y) := by
  rw [ENat.measurable_iff]
  intro m
  rcases m with _ | k
  · have hemp : coupledMeetingTime X Y ⁻¹' {(0 : ℕ∞)} = ∅ := by
      ext ω
      simp [coupledMeetingTime_ne_zero X Y ω]
    have h0 : ((0 : ℕ) : ℕ∞) = 0 := rfl
    rw [h0, hemp]
    exact MeasurableSet.empty
  · have hdiff : coupledMeetingTime X Y ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
        {ω | coupledMeetingTime X Y ω ≤ ((k + 1 : ℕ) : ℕ∞)} \
          {ω | coupledMeetingTime X Y ω ≤ (k : ℕ∞)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
      by_cases htop : coupledMeetingTime X Y ω = ⊤
      · have hne : ¬ (⊤ : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := fun h ↦
          ENat.natCast_ne_top (k + 1) h.symm
        have hle1 : ¬ (⊤ : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by simp
        rw [htop]
        exact ⟨fun h ↦ False.elim (hne h), fun h ↦ False.elim (hle1 h.1)⟩
      · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hj]
        change ((j : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) ↔
          ((j : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) ∧ ¬ ((j : ℕ) : ℕ∞) ≤ (k : ℕ∞)
        rw [Nat.cast_inj, Nat.cast_le, Nat.cast_le]
        omega
    change MeasurableSet (coupledMeetingTime X Y ⁻¹' {((k + 1 : ℕ) : ℕ∞)})
    rw [hdiff]
    exact (measurableSet_coupledMeetingTime_le_natCast hX hY (k + 1)).diff
      (measurableSet_coupledMeetingTime_le_natCast hX hY k)

/-- Measurability of `ProbabilityTheory.coupledMeetingTimeNat` under `[MeasurableEq U]`. -/
theorem measurable_coupledMeetingTimeNat [MeasurableSpace U] [MeasurableEq U]
    {X Y : ℕ → Ω → U} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) :
    Measurable (coupledMeetingTimeNat X Y) :=
  measurable_coupledMeetingTimeNat_of_measurable (measurable_coupledMeetingTime hX hY)

end Measurability

/-- Pathwise faithfulness: once `X` and `Y` have met at `coupledMeetingTime X Y ω`, they remain
equal at all subsequent times `n ≥ coupledMeetingTime X Y ω`. -/
def IsPathwiseFaithful (X Y : ℕ → Ω → U) : Prop :=
  ∀ ω (n : ℕ), coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω

lemma isPathwiseFaithful_def (X Y : ℕ → Ω → U) :
    IsPathwiseFaithful X Y =
      ∀ ω (n : ℕ), coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω := rfl

lemma isPathwiseFaithful_iff {X Y : ℕ → Ω → U} :
    IsPathwiseFaithful X Y ↔
      ∀ ω (n : ℕ), coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω := Iff.rfl

/-- Almost-everywhere faithfulness of a coupled pair `(X, Y)` under `μ : Measure Ω`. -/
def IsFaithfulPair [MeasurableSpace Ω] (X Y : ℕ → Ω → U) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω

lemma isFaithfulPair_def [MeasurableSpace Ω] (X Y : ℕ → Ω → U) (μ : Measure Ω) :
    IsFaithfulPair X Y μ =
      (∀ᵐ ω ∂μ, ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω) := rfl

lemma isFaithfulPair_iff [MeasurableSpace Ω] {X Y : ℕ → Ω → U} {μ : Measure Ω} :
    IsFaithfulPair X Y μ ↔
      ∀ᵐ ω ∂μ, ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω := Iff.rfl

/-- One-step propagation criterion for faithfulness at a sample point `ω`. -/
theorem eq_of_coupledMeetingTime_le_of_step {X Y : ℕ → Ω → U} {ω : Ω}
    (hstep : ∀ n ≥ 1, X n ω = Y n ω → X (n + 1) ω = Y (n + 1) ω) :
    ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω := by
  intro m hm
  obtain ⟨n, hn1, hnm, heq⟩ := coupledMeetingTime_le_natCast_iff.mp hm
  exact Nat.le_induction heq (fun k hnk ih ↦ hstep k (hn1.trans hnk) ih) m hnm

/-- Pathwise faithfulness follows from one-step equality propagation for `n ≥ 1`. -/
theorem isPathwiseFaithful_of_step {X Y : ℕ → Ω → U}
    (hstep : ∀ ω, ∀ n ≥ 1, X n ω = Y n ω → X (n + 1) ω = Y (n + 1) ω) :
    IsPathwiseFaithful X Y :=
  fun ω ↦ eq_of_coupledMeetingTime_le_of_step (hstep ω)

theorem IsPathwiseFaithful.symm {X Y : ℕ → Ω → U} (h : IsPathwiseFaithful X Y) :
    IsPathwiseFaithful Y X :=
  fun ω n hn ↦ (h ω n (by rwa [coupledMeetingTime_symm])).symm

theorem isPathwiseFaithful_self (X : ℕ → Ω → U) : IsPathwiseFaithful X X :=
  fun _ _ _ ↦ rfl

theorem IsPathwiseFaithful.isFaithfulPair [MeasurableSpace Ω] {X Y : ℕ → Ω → U}
    (h : IsPathwiseFaithful X Y) (μ : Measure Ω) : IsFaithfulPair X Y μ :=
  Eventually.of_forall h

/-- Almost-everywhere faithfulness follows from almost-everywhere one-step equality propagation. -/
theorem isFaithfulPair_of_ae_step [MeasurableSpace Ω] {X Y : ℕ → Ω → U} {μ : Measure Ω}
    (hstep : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω = Y n ω → X (n + 1) ω = Y (n + 1) ω) :
    IsFaithfulPair X Y μ :=
  hstep.mono fun _ hω ↦ eq_of_coupledMeetingTime_le_of_step hω

theorem IsFaithfulPair.symm [MeasurableSpace Ω] {X Y : ℕ → Ω → U} {μ : Measure Ω}
    (h : IsFaithfulPair X Y μ) : IsFaithfulPair Y X μ :=
  h.mono fun ω hω n hn ↦ (hω n (by rwa [coupledMeetingTime_symm])).symm

theorem isFaithfulPair_self [MeasurableSpace Ω] (X : ℕ → Ω → U) (μ : Measure Ω) :
    IsFaithfulPair X X μ :=
  (isPathwiseFaithful_self X).isFaithfulPair μ

/-- Standard Glynn–Rhee single-time coupled Markov chain estimator at burn-in index `k`. -/
noncomputable def glynnRheeEstimator (φ : U → ℝ) (k : ℕ) (X Y : ℕ → Ω → U) (ω : Ω) : ℝ :=
  φ (X k ω) +
    ∑ n ∈ Finset.Ico (k + 1) (coupledMeetingTimeNat X Y ω), (φ (X n ω) - φ (Y n ω))

lemma glynnRheeEstimator_def (φ : U → ℝ) (k : ℕ) (X Y : ℕ → Ω → U) (ω : Ω) :
    glynnRheeEstimator φ k X Y ω =
      φ (X k ω) +
        ∑ n ∈ Finset.Ico (k + 1) (coupledMeetingTimeNat X Y ω), (φ (X n ω) - φ (Y n ω)) := rfl

/-- When `coupledMeetingTimeNat X Y ω ≤ k + 1`, `glynnRheeEstimator φ k X Y ω = φ (X k ω)`. -/
theorem glynnRheeEstimator_of_coupledMeetingTimeNat_le {φ : U → ℝ} {k : ℕ} {X Y : ℕ → Ω → U}
    {ω : Ω} (h : coupledMeetingTimeNat X Y ω ≤ k + 1) :
    glynnRheeEstimator φ k X Y ω = φ (X k ω) := by
  rw [glynnRheeEstimator_def, Finset.Ico_eq_empty_of_le h, Finset.sum_empty, add_zero]

/-- When `coupledMeetingTime X Y ω ≤ k + 1`, `glynnRheeEstimator φ k X Y ω = φ (X k ω)`. -/
theorem glynnRheeEstimator_of_coupledMeetingTime_le {φ : U → ℝ} {k : ℕ} {X Y : ℕ → Ω → U}
    {ω : Ω} (h : coupledMeetingTime X Y ω ≤ ((k + 1 : ℕ) : ℕ∞)) :
    glynnRheeEstimator φ k X Y ω = φ (X k ω) :=
  glynnRheeEstimator_of_coupledMeetingTimeNat_le (ENat.toNat_le_of_le_natCast h)

theorem glynnRheeEstimator_of_coupledMeetingTime_eq_top {φ : U → ℝ} {k : ℕ} {X Y : ℕ → Ω → U}
    {ω : Ω} (h : coupledMeetingTime X Y ω = ⊤) :
    glynnRheeEstimator φ k X Y ω = φ (X k ω) :=
  glynnRheeEstimator_of_coupledMeetingTimeNat_le (by simp [coupledMeetingTimeNat_of_eq_top h])

/-- Jacob–O'Leary–Atchadé time-averaged coupled Markov chain estimator over window `[k, m]`. -/
noncomputable def glynnRheeTimeAvgEstimator (φ : U → ℝ) (k m : ℕ) (X Y : ℕ → Ω → U)
    (ω : Ω) : ℝ :=
  if k ≤ m then
    ((m - k + 1 : ℕ) : ℝ)⁻¹ * (∑ n ∈ Finset.Icc k m, φ (X n ω)) +
      ∑ n ∈ Finset.Ico (k + 1) (coupledMeetingTimeNat X Y ω),
        min 1 (((n - k : ℕ) : ℝ) / ((m - k + 1 : ℕ) : ℝ)) * (φ (X n ω) - φ (Y n ω))
  else 0

lemma glynnRheeTimeAvgEstimator_def (φ : U → ℝ) (k m : ℕ) (X Y : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgEstimator φ k m X Y ω =
      if k ≤ m then
        ((m - k + 1 : ℕ) : ℝ)⁻¹ * (∑ n ∈ Finset.Icc k m, φ (X n ω)) +
          ∑ n ∈ Finset.Ico (k + 1) (coupledMeetingTimeNat X Y ω),
            min 1 (((n - k : ℕ) : ℝ) / ((m - k + 1 : ℕ) : ℝ)) * (φ (X n ω) - φ (Y n ω))
      else 0 := rfl

@[simp, grind =]
theorem glynnRheeTimeAvgEstimator_of_gt {φ : U → ℝ} {k m : ℕ} (h : m < k)
    (X Y : ℕ → Ω → U) (ω : Ω) : glynnRheeTimeAvgEstimator φ k m X Y ω = 0 := by
  have hnot : ¬ k ≤ m := not_le.mpr h
  simp [glynnRheeTimeAvgEstimator_def, hnot]

/-- Two-level coupled Glynn–Rhee single-time increment estimator between fine chains `(XF, YF)`
and coarse chains `(XC, YC)`. -/
noncomputable def glynnRheeIncrementEstimator (φ : U → ℝ) (k : ℕ)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) : ℝ :=
  glynnRheeEstimator φ k XF YF ω - glynnRheeEstimator φ k XC YC ω

lemma glynnRheeIncrementEstimator_def (φ : U → ℝ) (k : ℕ) (XF YF XC YC : ℕ → Ω → U) (ω : Ω) :
    glynnRheeIncrementEstimator φ k XF YF XC YC ω =
      glynnRheeEstimator φ k XF YF ω - glynnRheeEstimator φ k XC YC ω := rfl

/-- Two-level coupled Jacob–O'Leary–Atchadé time-averaged increment estimator over `[k, m]`. -/
noncomputable def glynnRheeTimeAvgIncrementEstimator (φ : U → ℝ) (k m : ℕ)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) : ℝ :=
  glynnRheeTimeAvgEstimator φ k m XF YF ω - glynnRheeTimeAvgEstimator φ k m XC YC ω

lemma glynnRheeTimeAvgIncrementEstimator_def (φ : U → ℝ) (k m : ℕ)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ω =
      glynnRheeTimeAvgEstimator φ k m XF YF ω - glynnRheeTimeAvgEstimator φ k m XC YC ω := rfl

@[simp, grind =]
theorem glynnRheeTimeAvgIncrementEstimator_of_gt {φ : U → ℝ} {k m : ℕ} (h : m < k)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ω = 0 := by
  simp [glynnRheeTimeAvgIncrementEstimator_def, h]

section EstimatorMeasurability

variable [MeasurableSpace Ω]

private lemma measurable_nat_index {F : ℕ → Ω → ℝ} {N : Ω → ℕ}
    (hF : ∀ m, Measurable (F m)) (hN : Measurable N) :
    Measurable (fun ω ↦ F (N ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ F (N ω) ω) ⁻¹' s = ⋃ m : ℕ, N ⁻¹' {m} ∩ F m ⁻¹' s := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hN (measurableSet_singleton m)).inter (hF m hs)

private lemma aestronglyMeasurable_nat_index {μ : Measure Ω} {F : ℕ → Ω → ℝ} {N : Ω → ℕ}
    (hF : ∀ m, AEStronglyMeasurable (F m) μ) (hN : Measurable N) :
    AEStronglyMeasurable (fun ω ↦ F (N ω) ω) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun M ω ↦ ∑ m ∈ Finset.range M, (N ⁻¹' {m}).indicator (F m) ω)
    (fun M ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      (hF m).indicator (hN (measurableSet_singleton m)))
    (Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := N ω + 1) fun M hM ↦ ?_)
  have hmem : N ω ∈ Finset.range M := Finset.mem_range.mpr hM
  rw [Finset.sum_eq_single (N ω)]
  · simp
  · intro b _ hb
    exact indicator_of_notMem (by simpa [eq_comm] using hb) _
  · intro habs
    exact absurd hmem habs

/-- Measurability of `ProbabilityTheory.glynnRheeEstimator`. -/
theorem measurable_glynnRheeEstimator {φ : U → ℝ} {k : ℕ} {X Y : ℕ → Ω → U}
    (hφX : ∀ n, Measurable (fun ω ↦ φ (X n ω)))
    (hφY : ∀ n, Measurable (fun ω ↦ φ (Y n ω)))
    (hτ : Measurable (coupledMeetingTime X Y)) :
    Measurable (glynnRheeEstimator φ k X Y) :=
  measurable_nat_index
    (fun m ↦ (hφX k).add (Finset.measurable_sum (Finset.Ico (k + 1) m) fun n _ ↦
      (hφX n).sub (hφY n)))
    (measurable_coupledMeetingTimeNat_of_measurable hτ)

/-- `AEStronglyMeasurable` of `ProbabilityTheory.glynnRheeEstimator`. -/
theorem aestronglyMeasurable_glynnRheeEstimator {μ : Measure Ω} {φ : U → ℝ} {k : ℕ}
    {X Y : ℕ → Ω → U} (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) :
    AEStronglyMeasurable (glynnRheeEstimator φ k X Y) μ :=
  aestronglyMeasurable_nat_index
    (F := fun m ω ↦ φ (X k ω) + ∑ n ∈ Finset.Ico (k + 1) m, (φ (X n ω) - φ (Y n ω)))
    (fun m ↦ (hφX k).add (Finset.aestronglyMeasurable_fun_sum (Finset.Ico (k + 1) m) fun n _ ↦
      (hφX n).sub (hφY n)))
    (measurable_coupledMeetingTimeNat_of_measurable hτ)

end EstimatorMeasurability

/-- One-step lagged initial coupling measure `(K ∥ₖ Kernel.id) ∘ₘ νCheck` on `U × U`: draws a
pair `(u, u') ∼ νCheck`, advances the first coordinate by one step of `K`, and leaves the second
coordinate at `u'`. -/
noncomputable def laggedCoupledInit [MeasurableSpace U] (νCheck : Measure (U × U))
    (K : Kernel U U) : Measure (U × U) :=
  (K ∥ₖ Kernel.id) ∘ₘ νCheck

lemma laggedCoupledInit_def [MeasurableSpace U] (νCheck : Measure (U × U)) (K : Kernel U U) :
    laggedCoupledInit νCheck K = (K ∥ₖ Kernel.id) ∘ₘ νCheck := rfl

instance instSFiniteLaggedCoupledInit [MeasurableSpace U] (νCheck : Measure (U × U))
    [SFinite νCheck] (K : Kernel U U) :
    SFinite (laggedCoupledInit νCheck K) := by
  rw [laggedCoupledInit_def]; infer_instance

instance instIsFiniteMeasureLaggedCoupledInit [MeasurableSpace U] (νCheck : Measure (U × U))
    [IsFiniteMeasure νCheck] (K : Kernel U U) [IsFiniteKernel K] :
    IsFiniteMeasure (laggedCoupledInit νCheck K) := by
  rw [laggedCoupledInit_def]; infer_instance

instance instIsProbabilityMeasureLaggedCoupledInit [MeasurableSpace U] (νCheck : Measure (U × U))
    [IsProbabilityMeasure νCheck] (K : Kernel U U) [IsMarkovKernel K] :
    IsProbabilityMeasure (laggedCoupledInit νCheck K) := by
  rw [laggedCoupledInit_def]; infer_instance

end MeetingTimeAndDefs

/-! ### 2. Algebraic, Cesàro & Lagged Markov Chain Law Properties -/

section CesaroAndLaggedLaw

variable {Ω U : Type*}

/-- At `m = k`, `ProbabilityTheory.glynnRheeTimeAvgEstimator` reduces to
`ProbabilityTheory.glynnRheeEstimator`. -/
@[simp, grind =]
theorem glynnRheeTimeAvgEstimator_self (φ : U → ℝ) (k : ℕ) (X Y : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgEstimator φ k k X Y ω = glynnRheeEstimator φ k X Y ω := by
  have hk : k ≤ k := le_rfl
  simp only [glynnRheeTimeAvgEstimator_def, hk, ↓reduceIte, Nat.sub_self, zero_add, Nat.cast_one,
    inv_one, one_mul, Finset.Icc_self, Finset.sum_singleton, glynnRheeEstimator_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : 1 ≤ n - k := by
    have := (Finset.mem_Ico.mp hn).1
    omega
  have h1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) / 1 := by
    rw [div_one]
    exact_mod_cast hnk
  rw [min_eq_left h1, one_mul]

@[simp, grind =]
theorem glynnRheeTimeAvgIncrementEstimator_self (φ : U → ℝ) (k : ℕ)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgIncrementEstimator φ k k XF YF XC YC ω =
      glynnRheeIncrementEstimator φ k XF YF XC YC ω := by
  simp [glynnRheeTimeAvgIncrementEstimator_def, glynnRheeIncrementEstimator_def]

/-- **Exact Cesàro Average Identity**: for `k ≤ m`, the Jacob–O'Leary–Atchadé time-averaged
estimator is the exact arithmetic average of `glynnRheeEstimator φ j X Y ω` over
`j ∈ Finset.Icc k m`. -/
theorem glynnRheeTimeAvgEstimator_eq_cesaro {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m)
    (X Y : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgEstimator φ k m X Y ω =
      ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω := by
  classical
  simp only [glynnRheeTimeAvgEstimator_def, hk, ↓reduceIte]
  set L : ℕ := m - k + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set τ : ℕ := coupledMeetingTimeNat X Y ω
  set Δ : ℕ → ℝ := fun n ↦ φ (X n ω) - φ (Y n ω)
  have hsplit : (∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) =
      (∑ j ∈ Finset.Icc k m, φ (X j ω)) +
        ∑ j ∈ Finset.Icc k m, ∑ n ∈ Finset.Ico (j + 1) τ, Δ n := by
    simp_rw [glynnRheeEstimator_def, Finset.sum_add_distrib]
    rfl
  have hdouble : (∑ j ∈ Finset.Icc k m, ∑ n ∈ Finset.Ico (j + 1) τ, Δ n) =
      ∑ n ∈ Finset.Ico (k + 1) τ,
        (((Finset.Icc k m).filter (fun j ↦ j + 1 ≤ n)).card : ℝ) * Δ n := by
    have hinner : ∀ j ∈ Finset.Icc k m, (∑ n ∈ Finset.Ico (j + 1) τ, Δ n) =
        ∑ n ∈ Finset.Ico (k + 1) τ, if j + 1 ≤ n then Δ n else 0 := by
      intro j hj
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_Ico, Finset.mem_filter]
      have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, mul_add, hdouble, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hkn : k + 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hfilt : (Finset.Icc k m).filter (fun j ↦ j + 1 ≤ n) = Finset.Icc k (min m (n - 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  have hcard : ((Finset.Icc k (min m (n - 1))).card : ℝ) = (min L (n - k) : ℕ) := by
    rw [Nat.card_Icc]
    congr 1
    dsimp only [L]
    omega
  rw [hfilt, hcard, ← mul_assoc]
  congr 1
  by_cases hLn : L ≤ n - k
  · have hmin_nat : min L (n - k) = L := min_eq_left hLn
    have hge1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL_pos).mpr (by rw [one_mul]; exact_mod_cast hLn)
    rw [hmin_nat, min_eq_left hge1, inv_mul_cancel₀ hL_pos.ne']
  · have hlt : n - k < L := not_le.mp hLn
    have hmin_nat : min L (n - k) = n - k := min_eq_right hlt.le
    have hle1 : ((n - k : ℕ) : ℝ) / (L : ℝ) ≤ 1 :=
      (div_le_iff₀ hL_pos).mpr (by rw [one_mul]; exact_mod_cast hlt.le)
    rw [hmin_nat, min_eq_right hle1, div_eq_inv_mul]

/-- Exact Cesàro average identity for the two-level time-averaged increment estimator. -/
theorem glynnRheeTimeAvgIncrementEstimator_eq_cesaro {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m)
    (XF YF XC YC : ℕ → Ω → U) (ω : Ω) :
    glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ω =
      ((m - k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC ω := by
  rw [glynnRheeTimeAvgIncrementEstimator_def, glynnRheeTimeAvgEstimator_eq_cesaro hk,
    glynnRheeTimeAvgEstimator_eq_cesaro hk, ← mul_sub, ← Finset.sum_sub_distrib]
  rfl

/-- Measurability of `ProbabilityTheory.glynnRheeTimeAvgEstimator`. -/
theorem measurable_glynnRheeTimeAvgEstimator [MeasurableSpace Ω] {φ : U → ℝ} {k m : ℕ}
    {X Y : ℕ → Ω → U} (hφX : ∀ n, Measurable (fun ω ↦ φ (X n ω)))
    (hφY : ∀ n, Measurable (fun ω ↦ φ (Y n ω)))
    (hτ : Measurable (coupledMeetingTime X Y)) :
    Measurable (glynnRheeTimeAvgEstimator φ k m X Y) := by
  by_cases hk : k ≤ m
  · have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun ω ↦
        ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω :=
      funext (glynnRheeTimeAvgEstimator_eq_cesaro hk X Y)
    rw [heq]
    exact (Finset.measurable_sum _ fun j _ ↦ measurable_glynnRheeEstimator hφX hφY hτ).const_mul _
  · have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun _ ↦ 0 :=
      funext (glynnRheeTimeAvgEstimator_of_gt (not_le.mp hk) X Y)
    rw [heq]
    exact measurable_const

/-- `AEStronglyMeasurable` of `ProbabilityTheory.glynnRheeTimeAvgEstimator`. -/
theorem aestronglyMeasurable_glynnRheeTimeAvgEstimator [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : U → ℝ} {k m : ℕ} {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) :
    AEStronglyMeasurable (glynnRheeTimeAvgEstimator φ k m X Y) μ := by
  by_cases hk : k ≤ m
  · have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun ω ↦
        ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω :=
      funext (glynnRheeTimeAvgEstimator_eq_cesaro hk X Y)
    rw [heq]
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.Icc k m) fun j _ ↦
      aestronglyMeasurable_glynnRheeEstimator hφX hφY hτ).const_mul _
  · have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun _ ↦ 0 :=
      funext (glynnRheeTimeAvgEstimator_of_gt (not_le.mp hk) X Y)
    rw [heq]
    exact aestronglyMeasurable_const

/-- **Faithful Truncation Identity**: if `coupledMeetingTime X Y ω < ⊤` and `(X, Y)` is faithful
at `ω`, then extending the telescoping horizon to any
`N ≥ max (k + 1) (coupledMeetingTimeNat X Y ω)` leaves `glynnRheeEstimator φ k X Y ω` unchanged. -/
theorem glynnRheeEstimator_eq_add_sum_Ico {φ : U → ℝ} {k N : ℕ} {X Y : ℕ → Ω → U} {ω : Ω}
    (hfin : coupledMeetingTime X Y ω < ⊤)
    (hfaith : ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω)
    (hN : max (k + 1) (coupledMeetingTimeNat X Y ω) ≤ N) :
    glynnRheeEstimator φ k X Y ω =
      φ (X k ω) + ∑ n ∈ Finset.Ico (k + 1) N, (φ (X n ω) - φ (Y n ω)) := by
  set τ := coupledMeetingTimeNat X Y ω
  set M := max (k + 1) τ
  have hkM : k + 1 ≤ M := le_max_left _ _
  have hτM : τ ≤ M := le_max_right _ _
  have hIco_eq : Finset.Ico (k + 1) τ = Finset.Ico (k + 1) M := by
    by_cases h : τ ≤ k + 1
    · have hM : M = k + 1 := max_eq_left h
      rw [hM, Finset.Ico_eq_empty_of_le h, Finset.Ico_self]
    · have hM : M = τ := max_eq_right (le_of_not_ge h)
      rw [hM]
  have htail : ∑ n ∈ Finset.Ico M N, (φ (X n ω) - φ (Y n ω)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hτn : coupledMeetingTime X Y ω ≤ (n : ℕ∞) := by
      rw [← natCast_coupledMeetingTimeNat hfin.ne]
      exact_mod_cast hτM.trans (Finset.mem_Ico.mp hn).1
    rw [hfaith n hτn, sub_self]
  rw [glynnRheeEstimator_def, hIco_eq, ← Finset.sum_Ico_consecutive _ hkM hN, htail, add_zero]

/-- **Faithful Series Identity**: if `coupledMeetingTime X Y ω < ⊤` and `(X, Y)` is faithful at
`ω`, the infinite series `∑_{m ≥ 0} (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω))` converges to
`glynnRheeEstimator φ k X Y ω - φ (X k ω)`. -/
theorem hasSum_glynnRheeEstimator_sub {φ : U → ℝ} {k : ℕ} {X Y : ℕ → Ω → U} {ω : Ω}
    (hfin : coupledMeetingTime X Y ω < ⊤)
    (hfaith : ∀ n : ℕ, coupledMeetingTime X Y ω ≤ (n : ℕ∞) → X n ω = Y n ω) :
    HasSum (fun m ↦ φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω))
      (glynnRheeEstimator φ k X Y ω - φ (X k ω)) := by
  set τ := coupledMeetingTimeNat X Y ω
  have hsum : ∑ m ∈ Finset.range (τ - (k + 1)), (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω)) =
      glynnRheeEstimator φ k X Y ω - φ (X k ω) := by
    rw [glynnRheeEstimator_def, add_sub_cancel_left]
    exact (Finset.sum_Ico_eq_sum_range (fun n ↦ φ (X n ω) - φ (Y n ω)) (k + 1) τ).symm
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  have hge : τ ≤ k + 1 + m := by
    simp only [Finset.mem_range, not_lt] at hm
    omega
  have hτn : coupledMeetingTime X Y ω ≤ ((k + 1 + m : ℕ) : ℕ∞) := by
    rw [← natCast_coupledMeetingTimeNat hfin.ne]
    exact_mod_cast hge
  rw [hfaith (k + 1 + m) hτn, sub_self]

section LaggedMarkovChain

variable [MeasurableSpace U]

/-- First marginal of `ProbabilityTheory.laggedCoupledInit`: for any s-finite kernel `K`,
`(laggedCoupledInit νCheck K).fst = K ∘ₘ νCheck.fst`. -/
@[simp]
theorem fst_laggedCoupledInit (νCheck : Measure (U × U)) (K : Kernel U U) [IsSFiniteKernel K] :
    (laggedCoupledInit νCheck K).fst = K ∘ₘ νCheck.fst := by
  ext s hs
  rw [laggedCoupledInit_def, Measure.fst_apply hs,
    Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
    Measure.bind_apply hs K.aemeasurable, Measure.fst,
    lintegral_map (K.measurable_coe hs) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.parallelComp_apply, Kernel.id_apply, ← Measure.fst_apply hs, Measure.fst_prod]

/-- Second marginal of `ProbabilityTheory.laggedCoupledInit`: for any Markov kernel `K`,
`(laggedCoupledInit νCheck K).snd = νCheck.snd`. -/
@[simp]
theorem snd_laggedCoupledInit (νCheck : Measure (U × U)) (K : Kernel U U) [IsMarkovKernel K] :
    (laggedCoupledInit νCheck K).snd = νCheck.snd := by
  ext s hs
  rw [laggedCoupledInit_def, Measure.snd_apply hs,
    Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _), Measure.snd_apply hs]
  have hcongr : ∀ p : U × U, (K ∥ₖ (Kernel.id : Kernel U U)) p (Prod.snd ⁻¹' s) =
      (Prod.snd ⁻¹' s : Set (U × U)).indicator 1 p := by
    intro p
    rw [Kernel.parallelComp_apply, Kernel.id_apply, ← Measure.snd_apply hs, Measure.snd_prod,
      Measure.dirac_apply' _ hs]
    by_cases hp : p.2 ∈ s <;> simp [hp]
  rw [lintegral_congr hcongr, lintegral_indicator_one (measurable_snd hs)]

theorem fst_laggedCoupledInit_of_isCoupling {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) (K : Kernel U U) [IsMarkovKernel K] :
    (laggedCoupledInit νCheck K).fst = K ∘ₘ ν := by
  rw [fst_laggedCoupledInit, hν.fst_eq]

theorem snd_laggedCoupledInit_of_isCoupling {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) (K : Kernel U U) [IsMarkovKernel K] :
    (laggedCoupledInit νCheck K).snd = ν := by
  rw [snd_laggedCoupledInit, hν.snd_eq]

theorem isCoupling_laggedCoupledInit {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) (K : Kernel U U) [IsMarkovKernel K] :
    IsCoupling (laggedCoupledInit νCheck K) (K ∘ₘ ν) ν :=
  ⟨fst_laggedCoupledInit_of_isCoupling hν K, snd_laggedCoupledInit_of_isCoupling hν K⟩

private lemma map_fst_comp_of_isCoupling {μ : Measure (U × U)} {K : Kernel U U}
    {KCheck : Kernel (U × U) (U × U)} (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) :
    (KCheck ∘ₘ μ).fst = K ∘ₘ μ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) KCheck.aemeasurable,
    Measure.bind_apply hs K.aemeasurable, Measure.fst,
    lintegral_map (K.measurable_coe hs) measurable_fst]
  refine lintegral_congr fun p ↦ ?_
  rw [← Measure.fst_apply hs, (hK p).fst_eq]

private lemma map_snd_comp_of_isCoupling {μ : Measure (U × U)} {K : Kernel U U}
    {KCheck : Kernel (U × U) (U × U)} (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) :
    (KCheck ∘ₘ μ).snd = K ∘ₘ μ.snd := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs) KCheck.aemeasurable,
    Measure.bind_apply hs K.aemeasurable, Measure.snd,
    lintegral_map (K.measurable_coe hs) measurable_snd]
  refine lintegral_congr fun p ↦ ?_
  rw [← Measure.snd_apply hs, (hK p).snd_eq]

private lemma markovChainLaw_eval_fst_of_isCoupling (ρ : Measure (U × U)) {K : Kernel U U}
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) (n : ℕ) :
    (markovChainLaw ρ KCheck).map (fun ω ↦ (ω n).1) = (K ^ n : Kernel U U) ∘ₘ ρ.fst := by
  induction n with
  | zero =>
    have hcomp : (fun ω : ℕ → U × U ↦ (ω 0).1) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, pow_zero, Kernel.one_def, Measure.id_comp, Measure.fst]
  | succ n ih =>
    have hcomp : (fun ω : ℕ → U × U ↦ (ω (n + 1)).1) = Prod.fst ∘ fun ω ↦ ω (n + 1) := rfl
    have hcomp_n : (fun ω : ℕ → U × U ↦ (ω n).1) = Prod.fst ∘ fun ω ↦ ω n := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (n + 1)),
      markovChainLaw_map_eval_succ, ← Measure.fst, map_fst_comp_of_isCoupling hK, Measure.fst,
      Measure.map_map measurable_fst (measurable_pi_apply n), ← hcomp_n, ih, Measure.comp_assoc,
      add_comm, Kernel.pow_add, pow_one]

private lemma markovChainLaw_eval_snd_of_isCoupling (ρ : Measure (U × U)) {K : Kernel U U}
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) (n : ℕ) :
    (markovChainLaw ρ KCheck).map (fun ω ↦ (ω n).2) = (K ^ n : Kernel U U) ∘ₘ ρ.snd := by
  induction n with
  | zero =>
    have hcomp : (fun ω : ℕ → U × U ↦ (ω 0).2) = Prod.snd ∘ fun ω ↦ ω 0 := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, pow_zero, Kernel.one_def, Measure.id_comp, Measure.snd]
  | succ n ih =>
    have hcomp : (fun ω : ℕ → U × U ↦ (ω (n + 1)).2) = Prod.snd ∘ fun ω ↦ ω (n + 1) := rfl
    have hcomp_n : (fun ω : ℕ → U × U ↦ (ω n).2) = Prod.snd ∘ fun ω ↦ ω n := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply (n + 1)),
      markovChainLaw_map_eval_succ, ← Measure.snd, map_snd_comp_of_isCoupling hK, Measure.snd,
      Measure.map_map measurable_snd (measurable_pi_apply n), ← hcomp_n, ih, Measure.comp_assoc,
      add_comm, Kernel.pow_add, pow_one]

/-- Under `P := markovChainLaw (laggedCoupledInit νCheck K) KCheck`, the first coordinate at time
`n` has law `(K ^ (n + 1)) ∘ₘ ν`. -/
theorem markovChainLaw_laggedCoupledInit_map_fst {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) {K : Kernel U U} [IsMarkovKernel K]
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) (n : ℕ) :
    (markovChainLaw (laggedCoupledInit νCheck K) KCheck).map (fun ω ↦ (ω n).1) =
      (K ^ (n + 1) : Kernel U U) ∘ₘ ν := by
  rw [markovChainLaw_eval_fst_of_isCoupling _ hK, fst_laggedCoupledInit_of_isCoupling hν K,
    Measure.comp_assoc, Kernel.pow_add, pow_one]

/-- Under `P := markovChainLaw (laggedCoupledInit νCheck K) KCheck`, the second coordinate at time
`n` has law `(K ^ n) ∘ₘ ν`. -/
theorem markovChainLaw_laggedCoupledInit_map_snd {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) {K : Kernel U U} [IsMarkovKernel K]
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) (n : ℕ) :
    (markovChainLaw (laggedCoupledInit νCheck K) KCheck).map (fun ω ↦ (ω n).2) =
      (K ^ n : Kernel U U) ∘ₘ ν := by
  rw [markovChainLaw_eval_snd_of_isCoupling _ hK, snd_laggedCoupledInit_of_isCoupling hν K]

/-- **One-step lag marginal identity**: under `markovChainLaw (laggedCoupledInit νCheck K) KCheck`,
for every `n ≥ 1`, the second coordinate at time `n` has the same marginal distribution as the
first coordinate at time `n - 1`. -/
theorem markovChainLaw_laggedCoupledInit_lag_eq {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) {K : Kernel U U} [IsMarkovKernel K]
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) {n : ℕ} (hn : 1 ≤ n) :
    (markovChainLaw (laggedCoupledInit νCheck K) KCheck).map (fun ω ↦ (ω n).2) =
      (markovChainLaw (laggedCoupledInit νCheck K) KCheck).map (fun ω ↦ (ω (n - 1)).1) := by
  rw [markovChainLaw_laggedCoupledInit_map_snd hν hK,
    markovChainLaw_laggedCoupledInit_map_fst hν hK, Nat.sub_add_cancel hn]

/-- **Lagged expectation identity**: under
`P := markovChainLaw (laggedCoupledInit νCheck K) KCheck`, every measurable observable
`φ : U → ℝ` satisfies `∫ ω, φ ((ω n).2) ∂P = ∫ ω, φ ((ω (n - 1)).1) ∂P` for all `n ≥ 1`. -/
theorem integral_markovChainLaw_laggedCoupledInit_snd_eq {νCheck : Measure (U × U)} {ν : Measure U}
    (hν : IsCoupling νCheck ν ν) {K : Kernel U U} [IsMarkovKernel K]
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hK : ∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) {φ : U → ℝ} (hφ : Measurable φ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, φ ((ω n).2) ∂markovChainLaw (laggedCoupledInit νCheck K) KCheck =
      ∫ ω, φ ((ω (n - 1)).1) ∂markovChainLaw (laggedCoupledInit νCheck K) KCheck := by
  have hm2 : Measurable (fun ω : ℕ → U × U ↦ (ω n).2) :=
    measurable_snd.comp (measurable_pi_apply n)
  have hm1 : Measurable (fun ω : ℕ → U × U ↦ (ω (n - 1)).1) :=
    measurable_fst.comp (measurable_pi_apply (n - 1))
  rw [← integral_map hm2.aemeasurable hφ.aestronglyMeasurable,
    markovChainLaw_laggedCoupledInit_lag_eq hν hK hn,
    integral_map hm1.aemeasurable hφ.aestronglyMeasurable]

/-- **Diagonal preservation implies `IsFaithfulPair`**: if `KCheck (u, u)` assigns measure zero to
the off-diagonal `{p | p.1 ≠ p.2}` for every `u : U`, then the coordinate processes under
`markovChainLaw ρ KCheck` form a faithful pair for any s-finite initial measure `ρ`. -/
theorem isFaithfulPair_markovChainLaw_of_offDiag_eq_zero [MeasurableEq U]
    (ρ : Measure (U × U)) [SFinite ρ] {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hdiag : ∀ u : U, KCheck (u, u) {p | p.1 ≠ p.2} = 0) :
    IsFaithfulPair (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) (markovChainLaw ρ KCheck) := by
  refine isFaithfulPair_of_ae_step ?_
  set P := markovChainLaw ρ KCheck
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂P, (ω n).1 = (ω n).2 → (ω (n + 1)).1 = (ω (n + 1)).2 := by
    intro n
    rw [ae_iff]
    set B : Set (ℕ → U × U) := {ω | (ω n).1 = (ω n).2}
    set C : Set (U × U) := {p | p.1 ≠ p.2}
    have hdiag_set : MeasurableSet {p : U × U | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hC : MeasurableSet C := hdiag_set.compl
    have hBn : MeasurableSet[Filtration.piLE n] B :=
      hdiag_set.preimage (Filtration.adapted_piLE n)
    have hB : MeasurableSet B := Filtration.le _ n _ hBn
    have hev : {ω : ℕ → U × U | ¬ ((ω n).1 = (ω n).2 → (ω (n + 1)).1 = (ω (n + 1)).2)} =
        B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' C := by
      ext ω
      simp [B, C, not_imp]
    rw [hev, Measure.markovChainLaw_inter_preimage_eval_add ρ KCheck n 1 hBn hC, pow_one]
    have hzero : EqOn (fun ω : ℕ → U × U ↦ KCheck (ω n) C) (fun _ ↦ 0) B := fun ω hω ↦ by
      have hp : ω n = ((ω n).1, (ω n).1) := Prod.ext rfl hω.symm
      dsimp only
      rw [hp]
      exact hdiag (ω n).1
    rw [setLIntegral_congr_fun hB hzero, lintegral_zero]
  exact (ae_all_iff.mpr hall).mono fun ω hω n _ heq ↦ hω n heq

/-- **Diagonal coupling implies `IsFaithfulPair`**: if `KCheck (u, u) = (K u).diagonalCoupling` for
every `u : U`, then the coordinate processes under `markovChainLaw ρ KCheck` form a faithful pair
for any s-finite initial measure `ρ`. -/
theorem isFaithfulPair_markovChainLaw_of_diagonalCoupling [MeasurableEq U]
    (ρ : Measure (U × U)) [SFinite ρ] {K : Kernel U U}
    {KCheck : Kernel (U × U) (U × U)} [IsMarkovKernel KCheck]
    (hdiag : ∀ u : U, KCheck (u, u) = (K u).diagonalCoupling) :
    IsFaithfulPair (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) (markovChainLaw ρ KCheck) := by
  refine isFaithfulPair_markovChainLaw_of_offDiag_eq_zero ρ fun u ↦ ?_
  have hC : MeasurableSet {p : U × U | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [hdiag u, Measure.diagonalCoupling_apply _ hC]
  simp

end LaggedMarkovChain

end CesaroAndLaggedLaw

/-! ### 3. Unbiasedness and Finite Variance of Single-Time and Time-Averaged Estimators -/

section UnbiasedAndL2

variable {Ω U : Type*} [MeasurableSpace Ω]

/-- Quantitative $L^2$ upper bound constant `(B + 2 * B * √C * (√ρ) ^ (k + 1) / (1 - √ρ)) ^ 2`
for `glynnRheeEstimator` and `glynnRheeTimeAvgEstimator`. -/
noncomputable def glynnRheeSecondMomentBound (B C ρ : ℝ) (k : ℕ) : ℝ :=
  (B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)) ^ 2

lemma glynnRheeSecondMomentBound_def (B C ρ : ℝ) (k : ℕ) :
    glynnRheeSecondMomentBound B C ρ k =
      (B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)) ^ 2 := rfl

/-- Geometric meeting tails `∀ n ≥ 1, μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n`
with `0 ≤ ρ < 1` imply almost-sure finiteness of `coupledMeetingTime X Y`. -/
theorem ae_coupledMeetingTime_lt_top_of_geom_tail {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → U} (hτ : Measurable (coupledMeetingTime X Y))
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    ∀ᵐ ω ∂μ, coupledMeetingTime X Y ω < ⊤ := by
  have hzero : μ {ω | coupledMeetingTime X Y ω = ⊤} = 0 := by
    have hinter : {ω | coupledMeetingTime X Y ω = ⊤} =
        ⋂ n : ℕ, {ω | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h n ↦ h ▸ ENat.natCast_lt_top _, fun h ↦ ?_⟩
      cases hval : coupledMeetingTime X Y ω with
      | top => rfl
      | coe j =>
        have hj := h j
        rw [hval, Nat.cast_lt] at hj
        omega
    have hmeas : ∀ n : ℕ, MeasurableSet {ω | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y ω} :=
      fun n ↦ measurableSet_natCast_lt_coupledMeetingTime hτ (n + 1)
    have hanti : Antitone (fun n : ℕ ↦ {ω | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y ω}) := by
      intro m n hmn ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hmn 1) hω
    have htend : Tendsto (fun n : ℕ ↦ μ {ω | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y ω})
        atTop (𝓝 (μ {ω | coupledMeetingTime X Y ω = ⊤})) := by
      rw [hinter]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ _⟩
    have htend_real : Tendsto (fun n : ℕ ↦
          μ.real {ω | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y ω})
        atTop (𝓝 (μ.real {ω | coupledMeetingTime X Y ω = ⊤})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
    have hCρ_tend : Tendsto (fun n : ℕ ↦ C * ρ ^ (n + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 1))
    have hle_zero : μ.real {ω | coupledMeetingTime X Y ω = ⊤} ≤ 0 :=
      le_of_tendsto_of_tendsto' htend_real hCρ_tend fun n ↦ htail (n + 1) (by omega)
    have hreal_zero : μ.real {ω | coupledMeetingTime X Y ω = ⊤} = 0 :=
      le_antisymm hle_zero measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal_zero
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [lt_top_iff_ne_top]

/-- Private helper: Minkowski $L^p$ series bound for `p : ℝ≥0`, `1 ≤ p`. -/
private lemma eLpNorm_tsum_le {μ : Measure Ω} {f : ℕ → Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : ∑' j : ℕ, eLpNorm (f j) q μ ≠ ⊤) :
    eLpNorm (fun ω ↦ ∑' j : ℕ, f j ω) q μ ≤ ∑' j : ℕ, eLpNorm (f j) q μ := by
  have : Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hmem : ∀ j, MemLp (f j) q μ := fun j ↦
    memLp_iff.mpr ((inhmgELpNorm_eq_eLpNorm (by exact_mod_cast hq)).trans_lt
      ((le_tsum (fun i ↦ eLpNorm (f i) q μ) j).trans_lt hf.lt_top))
  let g : ℕ → Lp ℝ q μ := fun j ↦ (hmem j).toLp (f j)
  have hg : ∀ j, ‖g j‖ₑ = eLpNorm (f j) q μ := fun j ↦
    (MeasureTheory.Lp.eNorm_def _).trans (eLpNorm_congr_ae (hmem j).coeFn_toLp)
  have hcoe : (⇑(∑' j : ℕ, g j) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑' j : ℕ, f j ω := by
    filter_upwards [Lp.coeFn_tsum (f := g) (by simpa only [hg] using hf),
      ae_all_iff.mpr fun j ↦ (hmem j).coeFn_toLp] with ω h1 h2
    rw [h1]
    exact tsum_congr h2
  rw [eLpNorm_congr_ae hcoe.symm, ← MeasureTheory.Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (by simp only [hg])

private lemma glynnRhee_term_eLpNorm_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : U → ℝ}
    {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y))
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n)
    {n : ℕ} (hn : 1 ≤ n) :
    eLpNorm ({ω | (n : ℕ∞) < coupledMeetingTime X Y ω}.indicator
      (fun ω ↦ φ (X n ω) - φ (Y n ω))) 2 μ ≤
      ENNReal.ofReal (2 * B * Real.sqrt C * (Real.sqrt ρ) ^ n) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (abs_nonneg (φ (X 0 ω₀))).trans (hφB _)
  set S : Set Ω := {ω | (n : ℕ∞) < coupledMeetingTime X Y ω}
  have hS : MeasurableSet S := measurableSet_natCast_lt_coupledMeetingTime hτ n
  have hf_meas : AEStronglyMeasurable (S.indicator (fun ω ↦ φ (X n ω) - φ (Y n ω))) μ :=
    ((hφX n).sub (hφY n)).indicator hS
  have hpt : ∀ ω, ‖S.indicator (fun ω ↦ φ (X n ω) - φ (Y n ω)) ω‖ ≤
      ‖S.indicator (fun _ : Ω ↦ (2 * B : ℝ)) ω‖ := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [indicator_of_mem hω, Real.norm_eq_abs]
      calc |φ (X n ω) - φ (Y n ω)| ≤ |φ (X n ω)| + |φ (Y n ω)| := abs_sub _ _
        _ ≤ B + B := add_le_add (hφB _) (hφB _)
        _ = |2 * B| := by rw [abs_of_nonneg (by positivity)]; ring
    · simp [indicator_of_notMem hω]
  have hmono : eLpNorm (S.indicator (fun ω ↦ φ (X n ω) - φ (Y n ω))) 2 μ ≤
      eLpNorm (S.indicator (fun _ : Ω ↦ (2 * B : ℝ))) 2 μ :=
    eLpNorm_mono hf_meas hpt
  have hind : eLpNorm (S.indicator (fun _ : Ω ↦ (2 * B : ℝ))) 2 μ =
      ENNReal.ofReal (2 * B) * ENNReal.ofReal ((μ.real S) ^ (1 / (2 : ℝ))) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * B), one_div]
    rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  rw [hind, ← ENNReal.ofReal_mul (by positivity)] at hmono
  refine hmono.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt_le : (μ.real S) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C * (Real.sqrt ρ) ^ n := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (μ.real S) ≤ Real.sqrt (C * ρ ^ n) := Real.sqrt_le_sqrt (htail n hn)
      _ = Real.sqrt C * Real.sqrt (ρ ^ n) := Real.sqrt_mul hC _
      _ = Real.sqrt C * (Real.sqrt ρ) ^ n := by
          rw [Real.sqrt_eq_rpow (ρ ^ n), Real.sqrt_eq_rpow ρ, ← Real.rpow_natCast ρ n,
            ← Real.rpow_natCast (ρ ^ (1 / (2 : ℝ))) n, ← Real.rpow_mul hρ0,
            ← Real.rpow_mul hρ0]
          ring_nf
  calc 2 * B * (μ.real S) ^ (1 / (2 : ℝ))
      ≤ 2 * B * (Real.sqrt C * (Real.sqrt ρ) ^ n) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ n := by ring

/-- Exact a.e. series representation of `glynnRheeEstimator φ k X Y` under faithfulness and
a.e. finiteness of `coupledMeetingTime X Y`. -/
theorem ae_hasSum_glynnRheeEstimator {μ : Measure Ω} {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hfaith : IsFaithfulPair X Y μ) (hfin : ∀ᵐ ω ∂μ, coupledMeetingTime X Y ω < ⊤) :
    ∀ᵐ ω ∂μ, HasSum
      (fun m ↦ {ω' | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}.indicator
        (fun ω' ↦ φ (X (k + 1 + m) ω') - φ (Y (k + 1 + m) ω')) ω)
      (glynnRheeEstimator φ k X Y ω - φ (X k ω)) := by
  filter_upwards [hfaith, hfin] with ω hω_faith hω_fin
  have hsum := hasSum_glynnRheeEstimator_sub (φ := φ) (k := k) hω_fin hω_faith
  refine hsum.congr_fun fun m ↦ ?_
  by_cases hlt : ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω
  · rw [indicator_of_mem hlt]
  · rw [indicator_of_notMem hlt]
    have hle : coupledMeetingTime X Y ω ≤ ((k + 1 + m : ℕ) : ℕ∞) := le_of_not_gt hlt
    rw [hω_faith (k + 1 + m) hle, sub_self]

private lemma integral_sq_eq_lpNorm_sq {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, f ω ^ 2 ∂μ = (lpNorm f 2 μ) ^ 2 := by
  have hnorm := lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hnorm
  have hint_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs_sq : (fun ω ↦ |f ω| ^ (2 : ℝ)) = fun ω ↦ f ω ^ 2 := by
    ext ω
    norm_cast
    exact sq_abs (f ω)
  rw [habs_sq] at hnorm
  rw [hnorm, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hint_nn,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- **Quantitative $L^2$ bound for `glynnRheeEstimator`** under geometric meeting tails and bounded
observable `|φ u| ≤ B`. -/
theorem memLp_glynnRheeEstimator_and_integral_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y))
    (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    MemLp (glynnRheeEstimator φ k X Y) 2 μ ∧
      ∫ ω, (glynnRheeEstimator φ k X Y ω) ^ 2 ∂μ ≤ glynnRheeSecondMomentBound B C ρ k := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (abs_nonneg (φ (X 0 ω₀))).trans (hφB _)
  have hfin := ae_coupledMeetingTime_lt_top_of_geom_tail hτ hρ0 hρ1 htail
  let f : ℕ → Ω → ℝ := fun m ω ↦
    {ω' | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}.indicator
      (fun ω' ↦ φ (X (k + 1 + m) ω') - φ (Y (k + 1 + m) ω')) ω
  have hterm : ∀ m : ℕ, eLpNorm (f m) 2 μ ≤
      ENNReal.ofReal (2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) * (Real.sqrt ρ) ^ m) := by
    intro m
    have hle := glynnRhee_term_eLpNorm_two_le hφX hφY hτ hφB hC hρ0 htail
      (n := k + 1 + m) (by omega)
    simpa only [pow_add, mul_assoc] using hle
  have hsr_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hsr_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt hρ0 zero_le_one).mpr (by simpa using hρ1)
  have hgeom : Summable (fun m : ℕ ↦ (Real.sqrt ρ) ^ m) :=
    summable_geometric_of_lt_one hsr_nn hsr_lt
  have htsum_real :
      (∑' m : ℕ, 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) * (Real.sqrt ρ) ^ m) =
        2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hsr_nn hsr_lt, div_eq_mul_inv]
  have htsum_eLp : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≤
      ENNReal.ofReal (2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)) := by
    have hsum_le : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≤
        ∑' m : ℕ, ENNReal.ofReal (2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) *
          (Real.sqrt ρ) ^ m) :=
      tsum_le_tsum hterm
    refine hsum_le.trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgeom.mul_left _), htsum_real]
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≠ ⊤ :=
    (htsum_eLp.trans_lt ENNReal.ofReal_lt_top).ne
  have hmink : eLpNorm (fun ω ↦ ∑' m : ℕ, f m ω) 2 μ ≤
      ENNReal.ofReal (2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)) :=
    (eLpNorm_tsum_le (by norm_num : (1 : ℝ≥0) ≤ 2) htsum_ne_top).trans htsum_eLp
  have hhead : eLpNorm (fun ω ↦ φ (X k ω)) 2 μ ≤ ENNReal.ofReal B := by
    have hle := eLpNorm_le_of_ae_bound (p := 2) (hφX k) (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hφB (X k ω))
    simpa [measure_univ, ENNReal.one_rpow, one_mul] using hle
  have hae_eq : glynnRheeEstimator φ k X Y =ᵐ[μ] fun ω ↦ φ (X k ω) + ∑' m : ℕ, f m ω := by
    filter_upwards [ae_hasSum_glynnRheeEstimator k hfaith hfin] with ω hω
    linarith [hω.tsum_eq]
  have h1m_pos : 0 < 1 - Real.sqrt ρ := sub_pos.mpr hsr_lt
  have heLp_est : eLpNorm (glynnRheeEstimator φ k X Y) 2 μ ≤
      ENNReal.ofReal (B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)) := by
    rw [eLpNorm_congr_ae hae_eq]
    have hadd : eLpNorm (fun ω ↦ φ (X k ω) + ∑' m : ℕ, f m ω) 2 μ ≤
        eLpNorm (fun ω ↦ φ (X k ω)) 2 μ + eLpNorm (fun ω ↦ ∑' m : ℕ, f m ω) 2 μ :=
      eLpNorm_add_le one_le_two
    refine hadd.trans ?_
    refine (add_le_add hhead hmink).trans_eq ?_
    rw [← ENNReal.ofReal_add hB (by positivity)]
  have hmem : MemLp (glynnRheeEstimator φ k X Y) 2 μ :=
    memLp_iff.mpr ((inhmgELpNorm_eq_eLpNorm one_le_two).trans_lt
      (heLp_est.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hmem, ?_⟩
  rw [integral_sq_eq_lpNorm_sq hmem, glynnRheeSecondMomentBound_def]
  have hlp_le : lpNorm (glynnRheeEstimator φ k X Y) 2 μ ≤
      B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ) := by
    rw [lpNorm, ← ENNReal.toReal_ofReal (by positivity :
      0 ≤ B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ))]
    exact (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr heLp_est
  exact pow_le_pow_left₀ lpNorm_nonneg hlp_le 2

/-- $L^2$ membership of `ProbabilityTheory.glynnRheeEstimator` under geometric meeting tails. -/
theorem memLp_glynnRheeEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    MemLp (glynnRheeEstimator φ k X Y) 2 μ :=
  (memLp_glynnRheeEstimator_and_integral_sq_le k hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail).1

/-- Integrability of `ProbabilityTheory.glynnRheeEstimator` under geometric meeting tails. -/
theorem integrable_glynnRheeEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    Integrable (glynnRheeEstimator φ k X Y) μ :=
  (memLp_glynnRheeEstimator k hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail).integrable one_le_two

/-- Quantitative second-moment upper bound for `ProbabilityTheory.glynnRheeEstimator`. -/
theorem integral_sq_glynnRheeEstimator_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    ∫ ω, (glynnRheeEstimator φ k X Y ω) ^ 2 ∂μ ≤ glynnRheeSecondMomentBound B C ρ k :=
  (memLp_glynnRheeEstimator_and_integral_sq_le k hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail).2

/-- **Unbiasedness of `ProbabilityTheory.glynnRheeEstimator`**: under faithfulness, geometric
meeting tails, lagged expectation equality `∫ φ(Y n) = ∫ φ(X (n - 1))` for `n ≥ 1`, and ergodic
convergence `∫ φ(X n) → q`, we have `∫ ω, glynnRheeEstimator φ k X Y ω ∂μ = q`. -/
theorem integral_glynnRheeEstimator_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n)
    (hlag : ∀ n : ℕ, 1 ≤ n → ∫ ω, φ (Y n ω) ∂μ = ∫ ω, φ (X (n - 1) ω) ∂μ)
    {q : ℝ} (hlim : Tendsto (fun n ↦ ∫ ω, φ (X n ω) ∂μ) atTop (𝓝 q)) :
    ∫ ω, glynnRheeEstimator φ k X Y ω ∂μ = q := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (abs_nonneg (φ (X 0 ω₀))).trans (hφB _)
  have hfin := ae_coupledMeetingTime_lt_top_of_geom_tail hτ hρ0 hρ1 htail
  have hint_X : ∀ n, Integrable (fun ω ↦ φ (X n ω)) μ := fun n ↦
    (MemLp.of_bound (hφX n) B (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hφB (X n ω))).integrable one_le_two
  have hint_Y : ∀ n, Integrable (fun ω ↦ φ (Y n ω)) μ := fun n ↦
    (MemLp.of_bound (hφY n) B (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hφB (Y n ω))).integrable one_le_two
  let S : ℕ → Ω → ℝ := fun N ω ↦
    φ (X k ω) + ∑ n ∈ Finset.Ico (k + 1) (k + 1 + N), (φ (X n ω) - φ (Y n ω))
  have hS_meas : ∀ N, AEStronglyMeasurable (S N) μ := fun N ↦
    (hφX k).add (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hφX n).sub (hφY n))
  have hS_exp : ∀ N : ℕ, ∫ ω, S N ω ∂μ = ∫ ω, φ (X (k + N) ω) ∂μ := by
    intro N
    dsimp only [S]
    have hsum_int : Integrable (fun ω ↦ ∑ n ∈ Finset.Ico (k + 1) (k + 1 + N),
        (φ (X n ω) - φ (Y n ω))) μ :=
      integrable_finsetSum _ fun n _ ↦ (hint_X n).sub (hint_Y n)
    rw [integral_add (hint_X k) hsum_int]
    have hsum_int_eq : (∫ ω, ∑ n ∈ Finset.Ico (k + 1) (k + 1 + N), (φ (X n ω) - φ (Y n ω)) ∂μ) =
        ∑ n ∈ Finset.Ico (k + 1) (k + 1 + N), ∫ ω, φ (X n ω) - φ (Y n ω) ∂μ :=
      integral_finsetSum (Finset.Ico (k + 1) (k + 1 + N)) fun n _ ↦ (hint_X n).sub (hint_Y n)
    rw [hsum_int_eq]
    have hterm : ∀ n ∈ Finset.Ico (k + 1) (k + 1 + N),
        (∫ ω, φ (X n ω) - φ (Y n ω) ∂μ) =
          (∫ ω, φ (X n ω) ∂μ) - ∫ ω, φ (X (n - 1) ω) ∂μ := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ico.mp hn).1
        omega
      rw [integral_sub (hint_X n) (hint_Y n), hlag n hn1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sum_range,
      show k + 1 + N - (k + 1) = N by omega]
    have hshift : ∀ m ∈ Finset.range N,
        (∫ ω, φ (X (k + 1 + m) ω) ∂μ) - ∫ ω, φ (X (k + 1 + m - 1) ω) ∂μ =
          (∫ ω, φ (X (k + (m + 1)) ω) ∂μ) - ∫ ω, φ (X (k + m) ω) ∂μ := by
      intro m _
      rw [show k + 1 + m = k + (m + 1) by omega, show k + (m + 1) - 1 = k + m by omega]
    rw [Finset.sum_congr rfl hshift, Finset.sum_range_sub (fun m ↦ ∫ ω, φ (X (k + m) ω) ∂μ) N]
    simp only [add_zero]
    ring
  let tailBound : ℕ → Ω → ℝ := fun m ω ↦
    {ω' | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'}.indicator (fun _ ↦ 2 * B) ω
  have htb_meas : ∀ m : ℕ,
      MeasurableSet {ω' | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'} :=
    fun m ↦ measurableSet_natCast_lt_coupledMeetingTime hτ (k + 1 + m)
  have htb_int : ∀ m : ℕ, Integrable (tailBound m) μ := fun m ↦
    (integrable_const (2 * B)).indicator (htb_meas m)
  have htb_norm : ∀ m : ℕ, ∫ ω, ‖tailBound m ω‖ ∂μ ≤ 2 * B * C * ρ ^ (k + 1) * ρ ^ m := by
    intro m
    have hnn : ∀ ω, 0 ≤ tailBound m ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ by positivity) ω
    have heq : (fun ω ↦ ‖tailBound m ω‖) = tailBound m := funext fun ω ↦ Real.norm_of_nonneg (hnn ω)
    rw [heq]
    dsimp only [tailBound]
    rw [integral_indicator (htb_meas m), setIntegral_const, smul_eq_mul, mul_comm]
    calc 2 * B * μ.real {ω | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω}
        ≤ 2 * B * (C * ρ ^ (k + 1 + m)) :=
          mul_le_mul_of_nonneg_left (htail (k + 1 + m) (by omega)) (by positivity)
      _ = 2 * B * C * ρ ^ (k + 1) * ρ ^ m := by rw [pow_add]; ring
  have htb_sum : Summable fun m : ℕ ↦ ∫ ω, ‖tailBound m ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htb_norm
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  have heLp_ne : (∑' m : ℕ, eLpNorm (tailBound m) (1 : ℝ≥0) μ) ≠ ⊤ := by
    have hcongr : ∀ m : ℕ, eLpNorm (tailBound m) (1 : ℝ≥0) μ =
        ENNReal.ofReal (∫ a, ‖tailBound m a‖ ∂μ) := fun m ↦ by
      rw [ENNReal.coe_one, eLpNorm_one_eq_lintegral_eNorm (htb_int m).aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm (htb_int m)]
    simp_rw [hcongr]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htb_sum]
    exact ENNReal.ofReal_ne_top
  have hdom_int : Integrable (fun ω ↦ B + ∑' m : ℕ, tailBound m ω) μ := by
    refine (integrable_const B).add ?_
    rw [← memLp_one_iff_integrable]
    have hle := eLpNorm_tsum_le (by norm_num : (1 : ℝ≥0) ≤ 1) heLp_ne
    rw [ENNReal.coe_one] at hle
    exact memLp_iff.mpr ((inhmgELpNorm_eq_eLpNorm le_rfl).trans_lt
      (hle.trans_lt (by simpa using heLp_ne.lt_top)))
  have hS_bound : ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖S N ω‖ ≤ B + ∑' m : ℕ, tailBound m ω := by
    intro N
    filter_upwards [hfaith, hfin] with ω hω_faith hω_fin
    have hsum_tb : Summable (fun m ↦ tailBound m ω) := by
      refine summable_of_ne_finset_zero (s := Finset.range (coupledMeetingTimeNat X Y ω))
        fun m hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      have hnot : ¬ ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω := by
        rw [← natCast_coupledMeetingTimeNat hω_fin.ne, Nat.cast_lt]
        omega
      exact indicator_of_notMem hnot _
    have hsum_eq : ∑ n ∈ Finset.Ico (k + 1) (k + 1 + N), (φ (X n ω) - φ (Y n ω)) =
        ∑ m ∈ Finset.range N, (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω)) := by
      rw [Finset.sum_Ico_eq_sum_range, show k + 1 + N - (k + 1) = N by omega]
    dsimp only [S]
    rw [hsum_eq, Real.norm_eq_abs]
    have htri1 : |φ (X k ω) + ∑ m ∈ Finset.range N, (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω))| ≤
        |φ (X k ω)| + |∑ m ∈ Finset.range N, (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω))| :=
      abs_add_le _ _
    have htri2 : |∑ m ∈ Finset.range N, (φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω))| ≤
        ∑ m ∈ Finset.range N, |φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_bd : ∑ m ∈ Finset.range N, |φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω)| ≤
        ∑ m ∈ Finset.range N, tailBound m ω := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hlt : ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω
      · have hmem : ω ∈ {ω' | ((k + 1 + m : ℕ) : ℕ∞) < coupledMeetingTime X Y ω'} := hlt
        dsimp only [tailBound]
        rw [indicator_of_mem hmem]
        calc |φ (X (k + 1 + m) ω) - φ (Y (k + 1 + m) ω)|
            ≤ |φ (X (k + 1 + m) ω)| + |φ (Y (k + 1 + m) ω)| := abs_sub _ _
          _ ≤ B + B := add_le_add (hφB _) (hφB _)
          _ = 2 * B := by ring
      · have hle : coupledMeetingTime X Y ω ≤ ((k + 1 + m : ℕ) : ℕ∞) := le_of_not_gt hlt
        rw [hω_faith (k + 1 + m) hle, sub_self, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) ω
    have htsum_bd : ∑ m ∈ Finset.range N, tailBound m ω ≤ ∑' m : ℕ, tailBound m ω :=
      hsum_tb.sum_le_tsum (Finset.range N) fun m _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) ω
    linarith [htri1, htri2, hterm_bd, htsum_bd, hφB (X k ω)]
  have hS_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ S N ω) atTop (𝓝 (glynnRheeEstimator φ k X Y ω)) := by
    filter_upwards [hfaith, hfin] with ω hω_faith hω_fin
    refine tendsto_atTop_of_eventually_const (i₀ := coupledMeetingTimeNat X Y ω) fun N hN ↦ ?_
    have hle : max (k + 1) (coupledMeetingTimeNat X Y ω) ≤ k + 1 + N := by omega
    exact (glynnRheeEstimator_eq_add_sum_Ico hω_fin hω_faith hle).symm
  have hdom_conv : Tendsto (fun N ↦ ∫ ω, S N ω ∂μ) atTop
      (𝓝 (∫ ω, glynnRheeEstimator φ k X Y ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ B + ∑' m : ℕ, tailBound m ω)
      hS_meas hdom_int hS_bound hS_lim
  have hX_shift : Tendsto (fun N ↦ ∫ ω, φ (X (k + N) ω) ∂μ) atTop (𝓝 q) := by
    have hcomp := hlim.comp (tendsto_add_atTop_nat k)
    refine hcomp.congr fun N ↦ ?_
    simp only [Function.comp_apply, Nat.add_comm N k]
  have hS_lim_q : Tendsto (fun N ↦ ∫ ω, S N ω ∂μ) atTop (𝓝 q) := by
    simpa [hS_exp] using hX_shift
  exact tendsto_nhds_unique hdom_conv hS_lim_q

/-- $L^2$ membership of `ProbabilityTheory.glynnRheeTimeAvgEstimator` for `k ≤ m`. -/
theorem memLp_glynnRheeTimeAvgEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    MemLp (glynnRheeTimeAvgEstimator φ k m X Y) 2 μ := by
  have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun ω ↦
      ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω :=
    funext (glynnRheeTimeAvgEstimator_eq_cesaro hk X Y)
  rw [heq]
  have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) 2 μ :=
    memLp_finsetSum (Finset.Icc k m) fun j _ ↦
      memLp_glynnRheeEstimator j hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail
  exact hsum.const_mul (((m - k + 1 : ℕ) : ℝ)⁻¹)

/-- Integrability of `ProbabilityTheory.glynnRheeTimeAvgEstimator` for `k ≤ m`. -/
theorem integrable_glynnRheeTimeAvgEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    Integrable (glynnRheeTimeAvgEstimator φ k m X Y) μ :=
  (memLp_glynnRheeTimeAvgEstimator hk hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail).integrable one_le_two

/-- **Unbiasedness of `ProbabilityTheory.glynnRheeTimeAvgEstimator`** for `k ≤ m`. -/
theorem integral_glynnRheeTimeAvgEstimator_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n)
    (hlag : ∀ n : ℕ, 1 ≤ n → ∫ ω, φ (Y n ω) ∂μ = ∫ ω, φ (X (n - 1) ω) ∂μ)
    {q : ℝ} (hlim : Tendsto (fun n ↦ ∫ ω, φ (X n ω) ∂μ) atTop (𝓝 q)) :
    ∫ ω, glynnRheeTimeAvgEstimator φ k m X Y ω ∂μ = q := by
  have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun ω ↦
      ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω :=
    funext (glynnRheeTimeAvgEstimator_eq_cesaro hk X Y)
  rw [heq, integral_const_mul, integral_finsetSum (Finset.Icc k m) fun j _ ↦
    integrable_glynnRheeEstimator j hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail]
  have hj_eq : ∀ j ∈ Finset.Icc k m, ∫ ω, glynnRheeEstimator φ j X Y ω ∂μ = q := fun j _ ↦
    integral_glynnRheeEstimator_eq j hφX hφY hτ hfaith hφB hρ0 hρ1 htail hlag hlim
  rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hmk : m - k + 1 = m + 1 - k := by omega
  have hL : (0 : ℝ) < ((m + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hmk, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- **Quantitative $L^2$ bound for `ProbabilityTheory.glynnRheeTimeAvgEstimator`** for `k ≤ m`. -/
theorem integral_sq_glynnRheeTimeAvgEstimator_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {X Y : ℕ → Ω → U}
    (hφX : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω)) μ)
    (hφY : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (Y n ω)) μ)
    (hτ : Measurable (coupledMeetingTime X Y)) (hfaith : IsFaithfulPair X Y μ)
    {B C ρ : ℝ} (hφB : ∀ u, |φ u| ≤ B) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ C * ρ ^ n) :
    ∫ ω, (glynnRheeTimeAvgEstimator φ k m X Y ω) ^ 2 ∂μ ≤
      glynnRheeSecondMomentBound B C ρ k := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (abs_nonneg (φ (X 0 ω₀))).trans (hφB _)
  have hsr_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hsr_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt hρ0 zero_le_one).mpr (by simpa using hρ1)
  have hsr_le_one : Real.sqrt ρ ≤ 1 := hsr_lt.le
  set M_k : ℝ := B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (k + 1) / (1 - Real.sqrt ρ)
  have h1m_pos : 0 < 1 - Real.sqrt ρ := sub_pos.mpr hsr_lt
  have hM_nn : 0 ≤ M_k := by positivity
  have hmem_ta : MemLp (glynnRheeTimeAvgEstimator φ k m X Y) 2 μ :=
    memLp_glynnRheeTimeAvgEstimator hk hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail
  have heq : glynnRheeTimeAvgEstimator φ k m X Y = fun ω ↦
      ((m - k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω :=
    funext (glynnRheeTimeAvgEstimator_eq_cesaro hk X Y)
  have hterm_lp : ∀ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ ≤ M_k := by
    intro j hj
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hmem_j := memLp_glynnRheeEstimator j hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail
    have hsq_j := integral_sq_glynnRheeEstimator_le j hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail
    have hM_j_nn : 0 ≤ B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (j + 1) / (1 - Real.sqrt ρ) := by
      positivity
    have hM_j_le : B + 2 * B * Real.sqrt C * (Real.sqrt ρ) ^ (j + 1) / (1 - Real.sqrt ρ) ≤ M_k := by
      dsimp only [M_k]
      refine add_le_add_right (div_le_div_of_nonneg_right ?_ h1m_pos.le) B
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hsr_nn hsr_le_one (Nat.add_le_add_right hkj 1)) (by positivity)
    have hsq_le : (lpNorm (glynnRheeEstimator φ j X Y) 2 μ) ^ 2 ≤ M_k ^ 2 := by
      rw [integral_sq_eq_lpNorm_sq hmem_j] at hsq_j
      exact hsq_j.trans (pow_le_pow_left₀ hM_j_nn hM_j_le 2)
    have habs : |lpNorm (glynnRheeEstimator φ j X Y) 2 μ| ≤ |M_k| := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg lpNorm_nonneg, abs_of_nonneg hM_nn] at habs
  have hlp_ta : lpNorm (glynnRheeTimeAvgEstimator φ k m X Y) 2 μ ≤ M_k := by
    rw [heq]
    have hsmul : lpNorm (fun ω ↦ ((m - k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) 2 μ =
        ‖((m - k + 1 : ℕ) : ℝ)⁻¹‖₊ *
          lpNorm (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) 2 μ := by
      simpa [Pi.smul_def, smul_eq_mul] using lpNorm_const_smul (((m - k + 1 : ℕ) : ℝ)⁻¹)
        (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) (p := 2) μ
    rw [hsmul]
    have hnnnorm : (‖((m - k + 1 : ℕ) : ℝ)⁻¹‖₊ : ℝ) = ((m - k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hnnnorm]
    have hsum_le : lpNorm (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) 2 μ ≤
        ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ := by
      have hsum_fun : (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y ω) =
          ∑ j ∈ Finset.Icc k m, glynnRheeEstimator φ j X Y := by
        ext ω; simp
      rw [hsum_fun]
      exact lpNorm_sum_le (fun j _ ↦
        memLp_glynnRheeEstimator j hφX hφY hτ hfaith hφB hC hρ0 hρ1 htail) one_le_two
    have havg_le : ((m - k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ ≤ M_k := by
      have hcard : ((Finset.Icc k m).card : ℝ) = ((m - k + 1 : ℕ) : ℝ) := by
        rw [Nat.card_Icc]; congr 1; omega
      have hsum_bd : ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ ≤
          ((m - k + 1 : ℕ) : ℝ) * M_k := by
        calc ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ
            ≤ ∑ _ ∈ Finset.Icc k m, M_k := Finset.sum_le_sum hterm_lp
          _ = ((Finset.Icc k m).card : ℝ) * M_k := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((m - k + 1 : ℕ) : ℝ) * M_k := by rw [hcard]
      have hL_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
      calc ((m - k + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeEstimator φ j X Y) 2 μ
          ≤ ((m - k + 1 : ℕ) : ℝ)⁻¹ * (((m - k + 1 : ℕ) : ℝ) * M_k) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = M_k := by rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans havg_le
  rw [integral_sq_eq_lpNorm_sq hmem_ta, glynnRheeSecondMomentBound_def]
  exact pow_le_pow_left₀ lpNorm_nonneg hlp_ta 2

end UnbiasedAndL2

end ProbabilityTheory

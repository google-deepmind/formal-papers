module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.ENat

import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Random Walks with a Barrier on `ℕ`

Reusable pathwise and measure-theoretic foundations for discrete-time random walks on `ℕ` with an
absorbing/rejecting upper barrier `n : ℕ`. Given a sequence of `ℕ`-valued steps
`ξ : ℕ → Ω → ℕ`, `ProbabilityTheory.barrierWalk ξ n` starts at `0` and accepts step `ξ i ω` if
and only if adding it stays strictly below `n`, while `ProbabilityTheory.barrierJumpCount ξ n`
counts the total number of accepted jumps across all discrete times. All results in this module
are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.stepPartialSum`, `ProbabilityTheory.barrierWalk`,
  `ProbabilityTheory.barrierJumpCount`, `ProbabilityTheory.walkExceedTime`,
  `ProbabilityTheory.walkUndershoot`, `ProbabilityTheory.renewalWeight`,
  `ProbabilityTheory.renewalSum`: core definitions, congruence and precomposition lemmas,
  `@[simp]` evaluation API, and Borel measurability.
* `ProbabilityTheory.barrierWalk_lt`, `ProbabilityTheory.finite_barrierJumpSet`,
  `ProbabilityTheory.barrierJumpCount_eq_ncard`, `ProbabilityTheory.barrierJumpCount_lt`,
  `ProbabilityTheory.barrierJumpCount_le`, `ProbabilityTheory.walkExceedTime_pos`,
  `ProbabilityTheory.walkExceedTime_le`, `ProbabilityTheory.walkUndershoot_pos`: pathwise bounds
  for strictly positive integer steps (`∀ i, 1 ≤ ξ i ω`).
* `ProbabilityTheory.barrierJumpCount_eq_walkExceedTime_sub_one_add`,
  `ProbabilityTheory.barrierJumpCount_eq_zero_of_forall_le`,
  `ProbabilityTheory.barrierJumpCount_eq_one_add_of_first_lt`: exact pathwise decomposition
  identities splitting the barrier walk at the first exceedance time of the unstopped partial sums
  and at the first accepted step.
* `ProbabilityTheory.stepPartialSum_const_two`, `ProbabilityTheory.walkExceedTime_const_two`,
  `ProbabilityTheory.barrierJumpCount_const_two`,
  `ProbabilityTheory.barrierWalk_const_zero_witness`,
  `ProbabilityTheory.not_barrierJumpCount_le_two_zeros_one_witness`: deterministic (`ξ ≡ 2`) and
  sharpness (`ξ ≡ 0` and finite-zero-prefix) pathwise witnesses.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley, 1971.
* A. Iksanov and M. Möhle, *On the number of jumps of random walks with a barrier*, Advances in
  Applied Probability **40** (2008), 206–228.
* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Core Definitions and Measurability -/

section CoreDefs

variable {Ω : Type*}

/-- Partial sum `S_k(ω) = ∑_{i < k} ξ i ω` of `ℕ`-valued steps `ξ : ℕ → Ω → ℕ`. -/
def stepPartialSum (ξ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ := ∑ i ∈ Finset.range k, ξ i ω

lemma stepPartialSum_def (ξ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    stepPartialSum ξ k ω = ∑ i ∈ Finset.range k, ξ i ω := by rfl

@[simp, grind =] lemma stepPartialSum_zero (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    stepPartialSum ξ 0 ω = 0 := by simp [stepPartialSum_def]

@[simp, grind =] lemma stepPartialSum_succ (ξ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    stepPartialSum ξ (k + 1) ω = stepPartialSum ξ k ω + ξ k ω := by
  simp [stepPartialSum_def, Finset.sum_range_succ]

@[grind =] lemma stepPartialSum_one (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    stepPartialSum ξ 1 ω = ξ 0 ω := by simp [stepPartialSum_def]

/-- Additive shift decomposition `S_{m + k}(ω) = S_m(ω) + ∑_{i < k} ξ (m + i) ω`. -/
lemma stepPartialSum_add (ξ : ℕ → Ω → ℕ) (m k : ℕ) (ω : Ω) :
    stepPartialSum ξ (m + k) ω =
      stepPartialSum ξ m ω + stepPartialSum (fun i ω' ↦ ξ (m + i) ω') k ω := by
  simp [stepPartialSum_def, Finset.sum_range_add]

/-- Pathwise congruence of `stepPartialSum` at a fixed sample point `ω` and horizon `k`. -/
lemma stepPartialSum_congr {ξ₁ ξ₂ : ℕ → Ω → ℕ} {k : ℕ} {ω : Ω}
    (h : ∀ i < k, ξ₁ i ω = ξ₂ i ω) : stepPartialSum ξ₁ k ω = stepPartialSum ξ₂ k ω := by
  simp only [stepPartialSum_def]
  exact Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- Precomposition of `stepPartialSum` with a sample-space map `f : Ω' → Ω`. -/
lemma stepPartialSum_comp {Ω' : Type*} (ξ : ℕ → Ω → ℕ) (f : Ω' → Ω) (k : ℕ) (ω' : Ω') :
    stepPartialSum (fun i x ↦ ξ i (f x)) k ω' = stepPartialSum ξ k (f ω') := by
  simp [stepPartialSum_def]

/-- `k ↦ stepPartialSum ξ k ω` is nondecreasing for `ℕ`-valued steps. -/
lemma monotone_stepPartialSum (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    Monotone (fun k ↦ stepPartialSum ξ k ω) := monotone_nat_of_le_succ fun k ↦ by simp

/-- Measurability of `stepPartialSum ξ k` assuming measurability only for indices `< k`. -/
theorem measurable_stepPartialSum_of_lt [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ} {k : ℕ}
    (hξ : ∀ i < k, Measurable (ξ i)) : Measurable (stepPartialSum ξ k) := by
  simp only [funext (stepPartialSum_def ξ k)]
  exact Finset.measurable_fun_sum (Finset.range k) fun i hi ↦ hξ i (Finset.mem_range.mp hi)

/-- Unconditional measurability of `stepPartialSum ξ k` when all steps `ξ i` are measurable. -/
@[fun_prop] theorem measurable_stepPartialSum [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) : Measurable (stepPartialSum ξ k) :=
  measurable_stepPartialSum_of_lt fun i _ ↦ hξ i

/-- Random walk on `ℕ` with barrier `n`: starts at `0` and adds step `ξ i ω` at time `i` if and
only if `barrierWalk ξ n i ω + ξ i ω < n`, remaining unchanged otherwise. -/
def barrierWalk (ξ : ℕ → Ω → ℕ) (n : ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ ↦ 0
  | i + 1 => fun ω ↦ let r := barrierWalk ξ n i ω; if r + ξ i ω < n then r + ξ i ω else r

lemma barrierWalk_def (ξ : ℕ → Ω → ℕ) (n : ℕ) :
    barrierWalk ξ n = Nat.rec (motive := fun _ ↦ Ω → ℕ) (fun _ ↦ 0)
      (fun i r ω ↦ if r ω + ξ i ω < n then r ω + ξ i ω else r ω) := by
  funext i ω; induction i with | zero => rfl | succ i ih => simp [barrierWalk, ih]

@[simp, grind =] lemma barrierWalk_zero (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    barrierWalk ξ n 0 ω = 0 := by rfl

@[simp, grind =] lemma barrierWalk_succ (ξ : ℕ → Ω → ℕ) (n i : ℕ) (ω : Ω) :
    barrierWalk ξ n (i + 1) ω =
      if barrierWalk ξ n i ω + ξ i ω < n then barrierWalk ξ n i ω + ξ i ω
      else barrierWalk ξ n i ω := by rfl

@[simp, grind =] lemma barrierWalk_barrier_zero (ξ : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    barrierWalk ξ 0 i ω = 0 := by induction i with | zero => rfl | succ i ih => simp [ih]

/-- Pathwise congruence of `barrierWalk` at sample point `ω` and time `i`. -/
lemma barrierWalk_congr {ξ₁ ξ₂ : ℕ → Ω → ℕ} {n i : ℕ} {ω : Ω}
    (h : ∀ j < i, ξ₁ j ω = ξ₂ j ω) : barrierWalk ξ₁ n i ω = barrierWalk ξ₂ n i ω := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp [ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self i))), h i (Nat.lt_succ_self i)]

/-- Precomposition of `barrierWalk` with a sample-space map `f : Ω' → Ω`. -/
lemma barrierWalk_comp {Ω' : Type*} (ξ : ℕ → Ω → ℕ) (f : Ω' → Ω) (n i : ℕ) (ω' : Ω') :
    barrierWalk (fun j x ↦ ξ j (f x)) n i ω' = barrierWalk ξ n i (f ω') := by
  induction i with | zero => simp | succ i ih => simp [ih]

/-- Unconditional measurability of `barrierWalk ξ n i` when all steps `ξ j` are measurable. -/
@[fun_prop] theorem measurable_barrierWalk [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i, Measurable (ξ i)) (n i : ℕ) : Measurable (barrierWalk ξ n i) := by
  induction i with
  | zero => rw [funext (barrierWalk_zero ξ n)]; exact measurable_const
  | succ i ih =>
    rw [funext (barrierWalk_succ ξ n i)]
    exact Measurable.ite (measurableSet_lt (ih.add (hξ i)) measurable_const)
      (ih.add (hξ i)) ih

/-- Total number of accepted jumps of `barrierWalk ξ n`, defined as `ENat.toNat` of the
`ℕ∞`-valued series of jump indicators. -/
noncomputable def barrierJumpCount (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ENat.toNat (∑' i : ℕ, if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0)

lemma barrierJumpCount_def (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    barrierJumpCount ξ n ω =
      ENat.toNat (∑' i : ℕ, if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) := by rfl

@[simp, grind =] lemma barrierJumpCount_zero (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    barrierJumpCount ξ 0 ω = 0 := by simp [barrierJumpCount_def]

/-- Pathwise congruence of `barrierJumpCount` at sample point `ω`. -/
lemma barrierJumpCount_congr {ξ₁ ξ₂ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (h : ∀ i, ξ₁ i ω = ξ₂ i ω) : barrierJumpCount ξ₁ n ω = barrierJumpCount ξ₂ n ω := by
  have hbw : ∀ i, barrierWalk ξ₁ n i ω = barrierWalk ξ₂ n i ω :=
    fun i ↦ barrierWalk_congr fun j _ ↦ h j
  simp only [barrierJumpCount_def]; congr 2; ext i; rw [hbw i, h i]

/-- Precomposition of `barrierJumpCount` with a sample-space map `f : Ω' → Ω`. -/
lemma barrierJumpCount_comp {Ω' : Type*} (ξ : ℕ → Ω → ℕ) (f : Ω' → Ω) (n : ℕ) (ω' : Ω') :
    barrierJumpCount (fun i x ↦ ξ i (f x)) n ω' = barrierJumpCount ξ n (f ω') := by
  simp only [barrierJumpCount_def]; congr 2; ext i; rw [barrierWalk_comp]

/-- Unconditional measurability of `barrierJumpCount ξ n` when all steps `ξ i` are measurable. -/
@[fun_prop] theorem measurable_barrierJumpCount [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) : Measurable (barrierJumpCount ξ n) := by
  let f : ℕ → Ω → ℕ∞ := fun i ω ↦ if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0
  let g : ℕ → Ω → ℕ∞ := fun N ω ↦ ∑ i ∈ Finset.range N, f i ω
  have hf : ∀ i, Measurable (f i) := fun i ↦ Measurable.ite
    (measurableSet_lt ((measurable_barrierWalk hξ n i).add (hξ i)) measurable_const)
    measurable_const measurable_const
  have hg : ∀ N, Measurable (g N) := fun N ↦ Finset.measurable_fun_sum _ fun i _ ↦ hf i
  have hsup : ∀ ω, (∑' i : ℕ, f i ω) = ⨆ N : ℕ, g N ω := fun _ ↦
    tsum_eq_iSup_sum' Finset.range Finset.exists_nat_subset_range
  refine measurable_from_top.comp ?_; rw [ENat.measurable_iff]; intro k
  have heq : (fun ω ↦ ∑' i : ℕ, f i ω) ⁻¹' {↑k} =
      (⋃ N : ℕ, {ω | g N ω = (k : ℕ∞)}) ∩ (⋂ N : ℕ, {ω | g N ω ≤ (k : ℕ∞)}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iUnion, mem_iInter,
      mem_ofPred_eq, hsup ω]
    refine ⟨fun hk ↦ ⟨?_, fun N ↦ hk ▸ le_iSup (fun M ↦ g M ω) N⟩,
      fun ⟨⟨N, hN⟩, hle⟩ ↦ le_antisymm (iSup_le hle) (hN ▸ le_iSup (fun M ↦ g M ω) N)⟩
    by_contra! hne
    have hlt := fun N ↦ lt_of_le_of_ne (hk ▸ le_iSup (fun M ↦ g M ω) N) (hne N)
    rcases k with _ | k
    · exact not_lt_bot (hlt 0)
    · have hle' : ∀ N, g N ω ≤ (k : ℕ∞) := fun N ↦ by
        have hN := hlt N
        cases hval : g N ω with
        | top => simp [hval] at hN
        | coe m => simp only [hval, Nat.cast_lt] at hN; simp only [Nat.cast_le]; omega
      have hbad : (⨆ N, g N ω) ≤ (k : ℕ∞) := iSup_le hle'
      rw [hk] at hbad
      exact absurd (WithTop.coe_le_coe.mp hbad) (Nat.not_succ_le_self k)
  rw [heq]
  exact (MeasurableSet.iUnion fun N ↦ hg N (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun N ↦ hg N (MeasurableSet.of_discrete (s := Set.Iic (k : ℕ∞))))

/-- First exceedance time `inf {i ≥ 1 | n ≤ S_i(ω)}` of the unstopped partial sums at level `n`
(taking the value `0` when `n = 0` or when `S_i(ω) < n` for all `i ≥ 1`). -/
noncomputable def walkExceedTime (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  if n = 0 then 0 else sInf {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω}

lemma walkExceedTime_def (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    walkExceedTime ξ n ω =
      if n = 0 then 0 else sInf {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω} := by rfl

@[simp, grind =] lemma walkExceedTime_zero (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    walkExceedTime ξ 0 ω = 0 := by simp [walkExceedTime_def]

/-- Pathwise congruence of `walkExceedTime` at sample point `ω`. -/
lemma walkExceedTime_congr {ξ₁ ξ₂ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (h : ∀ i, ξ₁ i ω = ξ₂ i ω) : walkExceedTime ξ₁ n ω = walkExceedTime ξ₂ n ω := by
  have hps : ∀ i, stepPartialSum ξ₁ i ω = stepPartialSum ξ₂ i ω :=
    fun i ↦ stepPartialSum_congr fun j _ ↦ h j
  simp only [walkExceedTime_def, hps]

/-- Precomposition of `walkExceedTime` with a sample-space map `f : Ω' → Ω`. -/
lemma walkExceedTime_comp {Ω' : Type*} (ξ : ℕ → Ω → ℕ) (f : Ω' → Ω) (n : ℕ) (ω' : Ω') :
    walkExceedTime (fun i x ↦ ξ i (f x)) n ω' = walkExceedTime ξ n (f ω') := by
  simp only [walkExceedTime_def, stepPartialSum_comp]

/-- Characterization of `walkExceedTime ξ n ω = 0` when `1 ≤ n`. -/
lemma walkExceedTime_eq_zero_iff {ξ : ℕ → Ω → ℕ} {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    walkExceedTime ξ n ω = 0 ↔ ∀ i ≥ 1, stepPartialSum ξ i ω < n := by
  have hn0 : n ≠ 0 := by omega
  simp only [walkExceedTime_def, hn0, ↓reduceIte, Nat.sInf_eq_zero, mem_ofPred_eq,
    eq_empty_iff_forall_notMem]
  refine ⟨fun h i hi ↦ not_le.mp fun hle ↦ ?_,
    fun h ↦ Or.inr fun i ⟨hi, hle⟩ ↦ (h i hi).not_ge hle⟩
  rcases h with h0 | h0
  · omega
  · exact h0 i ⟨hi, hle⟩

/-- Characterization of `walkExceedTime ξ n ω = k + 1` when `1 ≤ n`. -/
lemma walkExceedTime_eq_succ_iff {ξ : ℕ → Ω → ℕ} {n k : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    walkExceedTime ξ n ω = k + 1 ↔
      (∀ i ∈ Finset.Icc 1 k, stepPartialSum ξ i ω < n) ∧ n ≤ stepPartialSum ξ (k + 1) ω := by
  classical
  have hn0 : n ≠ 0 := by omega
  simp only [walkExceedTime_def, hn0, ↓reduceIte]
  let S : Set ℕ := {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω}
  refine ⟨fun h ↦ ?_, fun ⟨hlt, hge⟩ ↦ le_antisymm (Nat.sInf_le ⟨Nat.succ_pos k, hge⟩)
      (le_csInf ⟨k + 1, ⟨Nat.succ_pos k, hge⟩⟩ fun i hi ↦ ?_)⟩
  · have hmem : k + 1 ∈ S :=
      h ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf (h.symm ▸ Nat.succ_pos k))
    refine ⟨fun i hi ↦ not_le.mp fun hle ↦ ?_, hmem.2⟩
    have hle_sInf : k + 1 ≤ i := h ▸ Nat.sInf_le ⟨(Finset.mem_Icc.mp hi).1, hle⟩
    have := (Finset.mem_Icc.mp hi).2; omega
  · by_contra! hik
    exact (hlt i (Finset.mem_Icc.mpr ⟨hi.1, Nat.lt_succ_iff.mp hik⟩)).not_ge hi.2

/-- Unconditional measurability of `walkExceedTime ξ n` when all steps `ξ i` are measurable. -/
@[fun_prop] theorem measurable_walkExceedTime [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) : Measurable (walkExceedTime ξ n) := by
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hpre : walkExceedTime ξ 0 ⁻¹' {k} = if k = 0 then Set.univ else ∅ := by
      ext ω; simp [eq_comm]
    rw [hpre]; split_ifs <;> simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rcases k with _ | k
    · have hpre : walkExceedTime ξ n ⁻¹' {0} = ⋂ i ≥ 1, {ω | stepPartialSum ξ i ω < n} := by
        ext ω; simp [walkExceedTime_eq_zero_iff hn1]
      rw [hpre]
      exact MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
        measurableSet_lt (measurable_stepPartialSum hξ i) measurable_const
    · have hpre : walkExceedTime ξ n ⁻¹' {k + 1} = (⋂ i ∈ Finset.Icc 1 k,
          {ω | stepPartialSum ξ i ω < n}) ∩ {ω | n ≤ stepPartialSum ξ (k + 1) ω} := by
        ext ω; simp [walkExceedTime_eq_succ_iff hn1]
      rw [hpre]
      exact (Finset.measurableSet_biInter (Finset.Icc 1 k) fun i _ ↦
        measurableSet_lt (measurable_stepPartialSum hξ i) measurable_const).inter
        (measurableSet_le measurable_const (measurable_stepPartialSum hξ (k + 1)))

/-- Walk undershoot `n - S_{walkExceedTime ξ n ω - 1}(ω)` strictly prior to crossing level `n`. -/
noncomputable def walkUndershoot (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  n - stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω

lemma walkUndershoot_def (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    walkUndershoot ξ n ω = n - stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω := by rfl

@[simp, grind =] lemma walkUndershoot_zero (ξ : ℕ → Ω → ℕ) (ω : Ω) :
    walkUndershoot ξ 0 ω = 0 := by simp [walkUndershoot_def]

/-- Pathwise congruence of `walkUndershoot` at sample point `ω`. -/
lemma walkUndershoot_congr {ξ₁ ξ₂ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (h : ∀ i, ξ₁ i ω = ξ₂ i ω) : walkUndershoot ξ₁ n ω = walkUndershoot ξ₂ n ω := by
  rw [walkUndershoot_def, walkUndershoot_def, walkExceedTime_congr h,
    stepPartialSum_congr fun i _ ↦ h i]

/-- Precomposition of `walkUndershoot` with a sample-space map `f : Ω' → Ω`. -/
lemma walkUndershoot_comp {Ω' : Type*} (ξ : ℕ → Ω → ℕ) (f : Ω' → Ω) (n : ℕ) (ω' : Ω') :
    walkUndershoot (fun i x ↦ ξ i (f x)) n ω' = walkUndershoot ξ n (f ω') := by
  rw [walkUndershoot_def, walkUndershoot_def, walkExceedTime_comp, stepPartialSum_comp]

/-- Unconditional measurability of `walkUndershoot ξ n` when all steps `ξ i` are measurable. -/
@[fun_prop] theorem measurable_walkUndershoot [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) : Measurable (walkUndershoot ξ n) := by
  intro s _
  have hpre : walkUndershoot ξ n ⁻¹' s =
      ⋃ k : ℕ, ({ω | walkExceedTime ξ n ω = k} ∩ {ω | n - stepPartialSum ξ (k - 1) ω ∈ s}) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, walkUndershoot_def]
    exact ⟨fun h ↦ ⟨walkExceedTime ξ n ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_walkExceedTime hξ n (measurableSet_singleton k)).inter
      ((measurable_const.sub (measurable_stepPartialSum hξ (k - 1))) MeasurableSet.of_discrete)

/-- Renewal weight `∑' m, P.real {ω | S_m(ω) = k}` of state `k : ℕ` under measure `P`. -/
noncomputable def renewalWeight [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → ℕ) (k : ℕ) : ℝ := ∑' m : ℕ, P.real {ω | stepPartialSum ξ m ω = k}

lemma renewalWeight_def [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) (k : ℕ) :
    renewalWeight P ξ k = ∑' m : ℕ, P.real {ω | stepPartialSum ξ m ω = k} := by rfl

/-- Renewal weights are nonnegative. -/
lemma renewalWeight_nonneg [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) (k : ℕ) :
    0 ≤ renewalWeight P ξ k := tsum_nonneg fun _ ↦ measureReal_nonneg

/-- Cumulative renewal function `U(n) = ∑_{k < n} renewalWeight P ξ k`. -/
noncomputable def renewalSum [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → ℕ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, renewalWeight P ξ k

lemma renewalSum_def [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) (n : ℕ) :
    renewalSum P ξ n = ∑ k ∈ Finset.range n, renewalWeight P ξ k := by rfl

@[simp, grind =] lemma renewalSum_zero [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) :
    renewalSum P ξ 0 = 0 := by simp [renewalSum_def]

@[simp, grind =] lemma renewalSum_succ [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ)
    (n : ℕ) : renewalSum P ξ (n + 1) = renewalSum P ξ n + renewalWeight P ξ n := by
  simp [renewalSum_def, Finset.sum_range_succ]

/-- Cumulative renewal sums are nonnegative. -/
lemma renewalSum_nonneg [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) (n : ℕ) :
    0 ≤ renewalSum P ξ n := Finset.sum_nonneg fun _ _ ↦ renewalWeight_nonneg P ξ _

/-- `n ↦ renewalSum P ξ n` is nondecreasing. -/
lemma monotone_renewalSum [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℕ) :
    Monotone (renewalSum P ξ) := monotone_nat_of_le_succ fun _ ↦ by simp [renewalWeight_nonneg]

end CoreDefs

/-! ### 2. Pathwise Bounds and Exact Coupling Identities -/

section PathwiseAndCoupling

variable {Ω : Type*}

/-- For `0 < n`, `barrierWalk ξ n i ω` remains strictly below the barrier `n` at all times `i`. -/
theorem barrierWalk_lt (ξ : ℕ → Ω → ℕ) {n : ℕ} (hn : 0 < n) (i : ℕ) (ω : Ω) :
    barrierWalk ξ n i ω < n := by
  induction i with
  | zero =>
    rw [barrierWalk_zero]
    exact hn
  | succ i ih =>
    rw [barrierWalk_succ]
    split_ifs <;> assumption

/-- `i ↦ barrierWalk ξ n i ω` is nondecreasing in discrete time. -/
theorem monotone_barrierWalk (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Monotone (fun i ↦ barrierWalk ξ n i ω) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [barrierWalk_succ]
    split_ifs <;> omega

/-- When every step is at least `1`, a barrier at `n = 1` never permits an accepted jump. -/
theorem barrierJumpCount_one {ξ : ℕ → Ω → ℕ} {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) :
    barrierJumpCount ξ 1 ω = 0 := by
  have hno : ∀ i, (if barrierWalk ξ 1 i ω + ξ i ω < 1 then (1 : ℕ∞) else 0) = 0 := fun i ↦
    ite_eq_right_iff.mpr fun h ↦ by
      have := hpos i
      omega
  rw [barrierJumpCount_def]
  simp only [hno, tsum_zero, ENat.toNat_zero]

private lemma sum_jump_indicator_le_barrierWalk {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (N : ℕ) :
    (∑ i ∈ Finset.range N, if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0) ≤
      barrierWalk ξ n N ω := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, barrierWalk_succ]
    split_ifs <;> have := hpos N <;> omega

private lemma card_finset_subset_barrierJumpSet_lt {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 0 < n) {s : Finset ℕ}
    (hs : ∀ i ∈ s, barrierWalk ξ n i ω + ξ i ω < n) : s.card < n := by
  let N : ℕ := s.sup id + 1
  have hSN : s ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hsum : s.card ≤ ∑ i ∈ Finset.range N, if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0 :=
    calc s.card
        = ∑ i ∈ s, if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0 := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hs i hi]
      _ ≤ _ := Finset.sum_le_sum_of_subset hSN
  exact (hsum.trans (sum_jump_indicator_le_barrierWalk hpos N)).trans_lt (barrierWalk_lt ξ hn N ω)

/-- Under `∀ i, 1 ≤ ξ i ω`, the set of accepted jump times `{i | barrierWalk ξ n i ω + ξ i ω < n}`
is finite. -/
theorem finite_barrierJumpSet {ξ : ℕ → Ω → ℕ} (n : ℕ) {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) :
    {i : ℕ | barrierWalk ξ n i ω + ξ i ω < n}.Finite := by
  by_cases hn : n = 0
  · subst hn
    simp
  · by_contra hinf
    have hinf' : {i : ℕ | barrierWalk ξ n i ω + ξ i ω < n}.Infinite := hinf
    obtain ⟨s, hs, hcard⟩ := hinf'.exists_subset_card_eq n
    have hlt := card_finset_subset_barrierJumpSet_lt hpos (Nat.pos_of_ne_zero hn) fun i hi ↦ hs hi
    omega

/-- `barrierJumpCount ξ n ω` agrees with `Set.ncard` of the accepted jump-time set
`{i | barrierWalk ξ n i ω + ξ i ω < n}`. -/
theorem barrierJumpCount_eq_ncard (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    barrierJumpCount ξ n ω = {i : ℕ | barrierWalk ξ n i ω + ξ i ω < n}.ncard := by
  classical
  let J : Set ℕ := {i : ℕ | barrierWalk ξ n i ω + ξ i ω < n}
  let f : ℕ → ℕ∞ := fun i ↦ if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0
  change ENat.toNat (∑' i : ℕ, f i) = J.ncard
  by_cases hfin : J.Finite
  · let S := hfin.toFinset
    have htsum : ∑' i : ℕ, f i = ∑ i ∈ S, f i := tsum_eq_sum fun i hi ↦ by
      have hiJ : ¬ (barrierWalk ξ n i ω + ξ i ω < n) := by
        simp only [S, Finite.mem_toFinset, J, mem_ofPred_eq] at hi
        exact hi
      simp [f, hiJ]
    have hsum : ∑ i ∈ S, f i = (S.card : ℕ∞) := calc
      _ = ∑ _i ∈ S, (1 : ℕ∞) := Finset.sum_congr rfl fun i hi ↦ by
        have hmem : barrierWalk ξ n i ω + ξ i ω < n := (hfin.mem_toFinset).mp hi
        simp [f, hmem]
      _ = (S.card : ℕ∞) := by simp
    rw [htsum, hsum, ENat.toNat_natCast, ← Set.ncard_coe_finset S]
    simp [S, hfin.coe_toFinset]
  · have hinf : J.Infinite := hfin
    have htop : ∑' i : ℕ, f i = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt fun a ha ↦ ?_
      lift a to ℕ using ha.ne
      obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (a + 1)
      have hle : ((a + 1 : ℕ) : ℕ∞) ≤ ∑' i : ℕ, f i := calc
        ((a + 1 : ℕ) : ℕ∞) = (s.card : ℕ∞) := by rw [hcard]
        _ = ∑ _i ∈ s, (1 : ℕ∞) := by simp
        _ = ∑ i ∈ s, f i := Finset.sum_congr rfl fun i hi ↦ by
          have hmem : barrierWalk ξ n i ω + ξ i ω < n := hs hi
          simp [f, hmem]
        _ ≤ ∑' i : ℕ, f i := by
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun t ↦ ∑ i ∈ t, f i) s
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self a)) hle
    rw [htop, ENat.toNat_top, hinf.ncard]

/-- Under `∀ i, 1 ≤ ξ i ω`, `barrierJumpCount ξ n ω < n` whenever `0 < n`. -/
theorem barrierJumpCount_lt {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 0 < n) : barrierJumpCount ξ n ω < n := by
  have hfin := finite_barrierJumpSet n hpos
  rw [barrierJumpCount_eq_ncard, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact card_finset_subset_barrierJumpSet_lt hpos hn fun i hi ↦ (hfin.mem_toFinset).mp hi

/-- Under `∀ i, 1 ≤ ξ i ω`, `barrierJumpCount ξ n ω ≤ n`. -/
theorem barrierJumpCount_le {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) :
    barrierJumpCount ξ n ω ≤ n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · exact (barrierJumpCount_lt hpos (Nat.pos_of_ne_zero hn)).le

/-- Under `∀ i, 1 ≤ ξ i ω`, the `k`-th partial sum satisfies `k ≤ stepPartialSum ξ k ω`. -/
lemma le_stepPartialSum_of_pos {ξ : ℕ → Ω → ℕ} {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) (k : ℕ) :
    k ≤ stepPartialSum ξ k ω :=
  calc k = ∑ _i ∈ Finset.range k, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range k, ξ i ω := Finset.sum_le_sum fun i _ ↦ hpos i

/-- Under `∀ i, 1 ≤ ξ i ω`, `k ↦ stepPartialSum ξ k ω` is strictly increasing. -/
lemma strictMono_stepPartialSum {ξ : ℕ → Ω → ℕ} {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) :
    StrictMono (fun k ↦ stepPartialSum ξ k ω) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [stepPartialSum_succ]
    have := hpos k
    omega

/-- Under `∀ i, 1 ≤ ξ i ω` and `1 ≤ n`, `1 ≤ walkExceedTime ξ n ω`. -/
theorem walkExceedTime_pos {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) : 1 ≤ walkExceedTime ξ n ω := by
  have hn0 : n ≠ 0 := by omega
  simp only [walkExceedTime_def, hn0, ↓reduceIte]
  exact (Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω})
    ⟨n, hn, le_stepPartialSum_of_pos hpos n⟩).1

/-- Under `∀ i, 1 ≤ ξ i ω`, `walkExceedTime ξ n ω ≤ n`. -/
theorem walkExceedTime_le {ξ : ℕ → Ω → ℕ} (n : ℕ) {ω : Ω} (hpos : ∀ i, 1 ≤ ξ i ω) :
    walkExceedTime ξ n ω ≤ n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [walkExceedTime_def, hn, ↓reduceIte]
    exact Nat.sInf_le ⟨Nat.pos_of_ne_zero hn, le_stepPartialSum_of_pos hpos n⟩

/-- Under `∀ i, 1 ≤ ξ i ω`, `1 ≤ n`, and `1 ≤ k`, `walkExceedTime ξ n ω ≤ k` holds if and only if
`n ≤ stepPartialSum ξ k ω`. -/
theorem walkExceedTime_le_iff {ξ : ℕ → Ω → ℕ} {n k : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    walkExceedTime ξ n ω ≤ k ↔ n ≤ stepPartialSum ξ k ω := by
  have hn0 : n ≠ 0 := by omega
  simp only [walkExceedTime_def, hn0, ↓reduceIte]
  exact ⟨fun hle ↦ (Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω})
      ⟨n, hn, le_stepPartialSum_of_pos hpos n⟩).2.trans (monotone_stepPartialSum ξ ω hle),
    fun hge ↦ Nat.sInf_le ⟨hk, hge⟩⟩

/-- Under `∀ i, 1 ≤ ξ i ω`, `n ≤ stepPartialSum ξ (walkExceedTime ξ n ω) ω`. -/
theorem le_stepPartialSum_walkExceedTime {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) : n ≤ stepPartialSum ξ (walkExceedTime ξ n ω) ω := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [walkExceedTime_def, hn, ↓reduceIte]
    exact (Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ n ≤ stepPartialSum ξ i ω})
      ⟨n, Nat.pos_of_ne_zero hn, le_stepPartialSum_of_pos hpos n⟩).2

/-- Under `∀ i, 1 ≤ ξ i ω` and `1 ≤ n`, `stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω < n`. -/
theorem stepPartialSum_pred_walkExceedTime_lt {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) :
    stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω < n := by
  rcases eq_or_lt_of_le (walkExceedTime_pos hpos hn) with h1 | hgt
  · rw [← h1, Nat.sub_self, stepPartialSum_zero]
    omega
  · by_contra! hge
    have := (walkExceedTime_le_iff hpos hn (by omega)).mpr hge
    omega

/-- Under `∀ i, 1 ≤ ξ i ω` and `1 ≤ n`, the walk undershoot satisfies
`1 ≤ walkUndershoot ξ n ω`. -/
theorem walkUndershoot_pos {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) : 1 ≤ walkUndershoot ξ n ω := by
  have hlt := stepPartialSum_pred_walkExceedTime_lt hpos hn
  rw [walkUndershoot_def]
  omega

/-- `walkUndershoot ξ n ω ≤ n` holds unconditionally. -/
theorem walkUndershoot_le (ξ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    walkUndershoot ξ n ω ≤ n :=
  Nat.sub_le _ _

/-- Prior to `walkExceedTime ξ n ω`, `barrierWalk ξ n` coincides with `stepPartialSum ξ`. -/
lemma barrierWalk_eq_stepPartialSum_of_le {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ walkExceedTime ξ n ω - 1) :
    barrierWalk ξ n i ω = stepPartialSum ξ i ω := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt_n : stepPartialSum ξ (i + 1) ω < n :=
      (monotone_stepPartialSum ξ ω hi).trans_lt (stepPartialSum_pred_walkExceedTime_lt hpos hn)
    rw [barrierWalk_succ, ih (Nat.le_of_succ_le hi), ← stepPartialSum_succ]
    exact ite_eq_left_iff.mpr fun hbad ↦ (hbad hlt_n).elim

/-- At `walkExceedTime ξ n ω`, `barrierWalk ξ n` rejects the crossing step and equals
`stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω`. -/
lemma barrierWalk_walkExceedTime_eq {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) :
    barrierWalk ξ n (walkExceedTime ξ n ω) ω =
      stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω := by
  have hτpos := walkExceedTime_pos hpos hn
  obtain ⟨k, hk⟩ : ∃ k, walkExceedTime ξ n ω = k + 1 := ⟨walkExceedTime ξ n ω - 1, by omega⟩
  have hbw := barrierWalk_eq_stepPartialSum_of_le hpos hn (i := k) (by omega)
  have hge : n ≤ stepPartialSum ξ (k + 1) ω := hk ▸ le_stepPartialSum_walkExceedTime hpos
  rw [hk, barrierWalk_succ, hbw, ← stepPartialSum_succ, Nat.add_sub_cancel]
  exact ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hge).elim

/-- Trajectory decomposition of `barrierWalk ξ n` after `walkExceedTime ξ n ω` in terms of a
shifted barrier walk with residual barrier `walkUndershoot ξ n ω`. -/
lemma barrierWalk_walkExceedTime_add {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) (m : ℕ) :
    barrierWalk ξ n (walkExceedTime ξ n ω + m) ω =
      stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω +
        barrierWalk (fun i ω' ↦ ξ (walkExceedTime ξ n ω' + i) ω')
          (walkUndershoot ξ n ω) m ω := by
  have hlt := stepPartialSum_pred_walkExceedTime_lt hpos hn
  have hu : stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω + walkUndershoot ξ n ω = n := by
    rw [walkUndershoot_def]
    omega
  induction m with
  | zero => simp [barrierWalk_walkExceedTime_eq hpos hn]
  | succ m ih =>
    rw [← add_assoc, barrierWalk_succ, ih, barrierWalk_succ]
    split_ifs <;> omega

private lemma barrierJumpCount_eq_toNat_tsum_of_lt {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) :
    (∑' i : ℕ, if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) =
      (barrierJumpCount ξ n ω : ℕ∞) := by
  have hfin : (∑' i : ℕ, if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) ≠ ⊤ := by
    let f : ℕ → ℕ∞ := fun i ↦ if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0
    have hsup : ∑' i : ℕ, f i = ⨆ N : ℕ, ∑ i ∈ Finset.range N, f i :=
      tsum_eq_iSup_sum' Finset.range Finset.exists_nat_subset_range
    have hbd : ∀ N : ℕ, ∑ i ∈ Finset.range N, f i ≤ (n : ℕ∞) := fun N ↦ by
      by_cases hn : n = 0
      · subst hn
        simp [f]
      · have h1 := (sum_jump_indicator_le_barrierWalk hpos N).trans
          (barrierWalk_lt ξ (Nat.pos_of_ne_zero hn) N ω).le
        have hcast : ∑ i ∈ Finset.range N, f i =
            ((∑ i ∈ Finset.range N, if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0 : ℕ) :
              ℕ∞) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [f]
          split_ifs <;> rfl
        exact hcast ▸ Nat.cast_le.mpr h1
    exact ((hsup ▸ iSup_le hbd).trans_lt (ENat.natCast_lt_top n)).ne
  exact (ENat.natCast_toNat hfin).symm

private lemma barrierJumpCount_split_at (ξ ξ' : ℕ → Ω → ℕ) (n u m : ℕ) {ω : Ω}
    (hpos' : ∀ j, 1 ≤ ξ' j ω) (c : ℕ)
    (hpre : (∑ i ∈ Finset.range m,
      if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) = c)
    (htail : ∀ k, barrierWalk ξ n (m + k) ω + ξ (m + k) ω < n ↔
      barrierWalk ξ' u k ω + ξ' k ω < u) :
    barrierJumpCount ξ n ω = c + barrierJumpCount ξ' u ω := by
  let f : ℕ → ℕ∞ := fun i ↦ if barrierWalk ξ n i ω + ξ i ω < n then 1 else 0
  let g : ℕ → ℕ∞ := fun k ↦ if barrierWalk ξ' u k ω + ξ' k ω < u then 1 else 0
  have hsplit : (∑' i : ℕ, f i) = (∑ i ∈ Finset.range m, f i) + ∑' k : ℕ, f (k + m) :=
    ((CompleteLattice.summable (f := fun i ↦ f (i + m))).sum_add_tsum_nat_add').symm
  have htl : (∑' k : ℕ, f (k + m)) = ∑' k : ℕ, g k :=
    tsum_congr fun k ↦ by
      rw [add_comm k m]
      simp [f, g, htail k]
  rw [barrierJumpCount_def]
  change ENat.toNat (∑' i : ℕ, f i) = c + barrierJumpCount ξ' u ω
  rw [hsplit, hpre, htl, barrierJumpCount_eq_toNat_tsum_of_lt hpos', ← Nat.cast_add,
    ENat.toNat_natCast]

/-- **Exact pathwise coupling identity**: for `1 ≤ n` and `∀ i, 1 ≤ ξ i ω`, the total jump count
of `barrierWalk ξ n` equals `(walkExceedTime ξ n ω - 1)` plus the jump count of the restarted
barrier walk shifted by `walkExceedTime ξ n ω` with residual barrier `walkUndershoot ξ n ω`. -/
theorem barrierJumpCount_eq_walkExceedTime_sub_one_add {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hpos : ∀ i, 1 ≤ ξ i ω) (hn : 1 ≤ n) :
    barrierJumpCount ξ n ω =
      (walkExceedTime ξ n ω - 1) +
        barrierJumpCount (fun i ω' ↦ ξ (walkExceedTime ξ n ω' + i) ω')
          (walkUndershoot ξ n ω) ω := by
  have hk₀_succ : (walkExceedTime ξ n ω - 1) + 1 = walkExceedTime ξ n ω :=
    Nat.sub_add_cancel (walkExceedTime_pos hpos hn)
  have hlt := stepPartialSum_pred_walkExceedTime_lt hpos hn
  have hu : stepPartialSum ξ (walkExceedTime ξ n ω - 1) ω + walkUndershoot ξ n ω = n := by
    rw [walkUndershoot_def]
    omega
  refine barrierJumpCount_split_at ξ (fun i ω' ↦ ξ (walkExceedTime ξ n ω' + i) ω') n
      (walkUndershoot ξ n ω) (walkExceedTime ξ n ω)
      (fun j ↦ hpos (walkExceedTime ξ n ω + j)) (walkExceedTime ξ n ω - 1) ?_ fun m ↦ ?_
  · conv_lhs => rw [← hk₀_succ]
    rw [Finset.sum_range_succ]
    have h1 : (∑ i ∈ Finset.range (walkExceedTime ξ n ω - 1),
        if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) =
        ((walkExceedTime ξ n ω - 1 : ℕ) : ℕ∞) := calc
      _ = ∑ _i ∈ Finset.range (walkExceedTime ξ n ω - 1), (1 : ℕ∞) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik := Finset.mem_range.mp hi
          have hlt_n : barrierWalk ξ n i ω + ξ i ω < n := by
            rw [barrierWalk_eq_stepPartialSum_of_le hpos hn hik.le, ← stepPartialSum_succ]
            exact (monotone_stepPartialSum ξ ω hik).trans_lt hlt
          simp [hlt_n]
      _ = _ := by simp
    have h2 : (if barrierWalk ξ n (walkExceedTime ξ n ω - 1) ω +
        ξ (walkExceedTime ξ n ω - 1) ω < n then (1 : ℕ∞) else 0) = 0 := by
      have hge : n ≤ barrierWalk ξ n (walkExceedTime ξ n ω - 1) ω +
          ξ (walkExceedTime ξ n ω - 1) ω := by
        rw [barrierWalk_eq_stepPartialSum_of_le hpos hn le_rfl, ← stepPartialSum_succ, hk₀_succ]
        exact le_stepPartialSum_walkExceedTime hpos
      simp [not_lt.mpr hge]
    rw [h1, h2, add_zero]
  · rw [barrierWalk_walkExceedTime_add hpos hn m]
    omega

/-- When every proposed step is at least the barrier `n`, no step is ever accepted and
`barrierJumpCount ξ n ω = 0`. -/
theorem barrierJumpCount_eq_zero_of_forall_le {ξ : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω}
    (hall : ∀ i, n ≤ ξ i ω) : barrierJumpCount ξ n ω = 0 := by
  have hzero : ∀ i, barrierWalk ξ n i ω = 0 := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [barrierWalk_succ, ih]
      split_ifs with h <;> first | rfl | (have := hall i; omega)
  have hno : ∀ i, (if barrierWalk ξ n i ω + ξ i ω < n then (1 : ℕ∞) else 0) = 0 := fun i ↦
    ite_eq_right_iff.mpr fun h ↦ by
      rw [hzero i] at h
      have := hall i
      omega
  rw [barrierJumpCount_def]
  simp only [hno, tsum_zero, ENat.toNat_zero]

/-- **First-accepted-jump decomposition**: if `∀ m, 1 ≤ ξ m ω` and `i` is the first index with
`ξ i ω < n` (so `n ≤ ξ t ω` for all `t < i`), then `barrierJumpCount ξ n ω` equals `1` plus the
jump count of the post-`i` shifted walk with reduced barrier `n - ξ i ω`. -/
theorem barrierJumpCount_eq_one_add_of_first_lt {ξ : ℕ → Ω → ℕ} {n i : ℕ} {ω : Ω}
    (hpos : ∀ m, 1 ≤ ξ m ω) (hpre : ∀ t < i, n ≤ ξ t ω) (hlt : ξ i ω < n) :
    barrierJumpCount ξ n ω =
      1 + barrierJumpCount (fun m ω' ↦ ξ (i + 1 + m) ω') (n - ξ i ω) ω := by
  let ξ' : ℕ → Ω → ℕ := fun m ω' ↦ ξ (i + 1 + m) ω'
  have hbw_pre : ∀ t ≤ i, barrierWalk ξ n t ω = 0 := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [barrierWalk_succ, ih (Nat.le_of_succ_le ht)]
      split_ifs with h <;> first | rfl | (have := hpre t ht; omega)
  have hbw_tail : ∀ m, barrierWalk ξ n (i + 1 + m) ω = ξ i ω + barrierWalk ξ' (n - ξ i ω) m ω := by
    intro m; induction m with
    | zero =>
      rw [add_zero, barrierWalk_succ, hbw_pre i le_rfl, zero_add, barrierWalk_zero, add_zero]
      exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    | succ m ih =>
      rw [← add_assoc, barrierWalk_succ, ih, barrierWalk_succ]
      change (if ξ i ω + barrierWalk ξ' (n - ξ i ω) m ω + ξ (i + 1 + m) ω < n then _ else _) = _
      dsimp only [ξ']; split_ifs <;> omega
  refine barrierJumpCount_split_at ξ ξ' n (n - ξ i ω) (i + 1) (fun m ↦ hpos (i + 1 + m)) 1 ?_ ?_
  · rw [Finset.sum_range_succ]
    have h0 : (∑ t ∈ Finset.range i,
        if barrierWalk ξ n t ω + ξ t ω < n then (1 : ℕ∞) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp [hbw_pre t (Finset.mem_range.mp ht).le, not_lt.mpr (hpre t (Finset.mem_range.mp ht))]
    simp [h0, hbw_pre i le_rfl, hlt]
  · intro m; rw [hbw_tail m]
    change ξ i ω + barrierWalk ξ' (n - ξ i ω) m ω + ξ (i + 1 + m) ω < n ↔
      barrierWalk ξ' (n - ξ i ω) m ω + ξ (i + 1 + m) ω < n - ξ i ω
    omega

end PathwiseAndCoupling

/-! ### 3. Deterministic Evaluations and Positivity Sharpness Witnesses -/

section ConcreteWitnesses

/-- Partial sums of the constant-`2` step sequence satisfy `S_k = 2 * k`. -/
@[simp] theorem stepPartialSum_const_two {Ω : Type*} (k : ℕ) (ω : Ω) :
    stepPartialSum (fun (_ : ℕ) (_ : Ω) ↦ 2) k ω = 2 * k := by simp [stepPartialSum_def, mul_comm]

/-- First exceedance time for deterministic step size `2`:
`walkExceedTime (fun _ _ ↦ 2) n ω = (n + 1) / 2`. -/
theorem walkExceedTime_const_two {Ω : Type*} (n : ℕ) (ω : Ω) :
    walkExceedTime (fun (_ : ℕ) (_ : Ω) ↦ 2) n ω = (n + 1) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hk1 : 1 ≤ (n + 1) / 2 := Nat.div_pos (by omega) (by decide)
    have hge_n : n ≤ 2 * ((n + 1) / 2) := by
      have hlt : n + 1 < 2 * ((n + 1) / 2 + 1) := Nat.lt_mul_div_succ (n + 1) (by decide)
      omega
    have hpos : ∀ i : ℕ, 1 ≤ (fun (_ : ℕ) (_ : Ω) ↦ 2) i ω := fun _ ↦ Nat.le_succ 1
    refine le_antisymm ?_ ?_
    · rw [walkExceedTime_le_iff (ξ := fun _ _ ↦ 2) hpos hn1 hk1, stepPartialSum_const_two]
      exact hge_n
    · by_contra! hlt
      have hge := le_stepPartialSum_walkExceedTime
        (ξ := fun (_ : ℕ) (_ : Ω) ↦ 2) (ω := ω) (n := n) hpos
      rw [stepPartialSum_const_two] at hge; omega

private lemma barrierWalk_const_two_eq {Ω : Type*} (n i : ℕ) (ω : Ω) :
    barrierWalk (fun (_ : ℕ) (_ : Ω) ↦ 2) n i ω = 2 * min i ((n - 1) / 2) := by
  have hdiv : 2 * ((n - 1) / 2) + (n - 1) % 2 = n - 1 := Nat.div_add_mod (n - 1) 2
  have hmod : (n - 1) % 2 < 2 := Nat.mod_lt (n - 1) (by decide)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [barrierWalk_succ, ih]
    by_cases hi : i < (n - 1) / 2
    · rw [min_eq_left hi.le, min_eq_left hi,
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]; omega
    · rw [min_eq_right (not_lt.mp hi), min_eq_right ((not_lt.mp hi).trans (Nat.le_succ i)),
        ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Barrier jump count for deterministic step size `2`:
`barrierJumpCount (fun _ _ ↦ 2) n ω = (n - 1) / 2`. -/
theorem barrierJumpCount_const_two {Ω : Type*} (n : ℕ) (ω : Ω) :
    barrierJumpCount (fun (_ : ℕ) (_ : Ω) ↦ 2) n ω = (n - 1) / 2 := by
  let ξ : ℕ → Ω → ℕ := fun _ _ ↦ 2
  have hdiv : 2 * ((n - 1) / 2) + (n - 1) % 2 = n - 1 := Nat.div_add_mod (n - 1) 2
  have hmod : (n - 1) % 2 < 2 := Nat.mod_lt (n - 1) (by decide)
  have heqv : ∀ i : ℕ, barrierWalk ξ n i ω + ξ i ω < n ↔ i < (n - 1) / 2 := fun i ↦ by
    rw [barrierWalk_const_two_eq n i ω]; dsimp only [ξ]
    by_cases hi : i < (n - 1) / 2
    · rw [min_eq_left hi.le]; omega
    · rw [min_eq_right (not_lt.mp hi)]; omega
  rw [barrierJumpCount_eq_ncard]
  have hset : {i : ℕ | barrierWalk ξ n i ω + ξ i ω < n} = ↑(Finset.range ((n - 1) / 2)) := by
    ext i; simp [heqv]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Sharpness witness (`ξ ≡ 0`): without `1 ≤ ξ`, the `ℕ∞`-valued jump count of `barrierWalk ξ 1`
diverges to `⊤` and `walkExceedTime (fun _ _ ↦ 0) 1 ω = 0`, whereas `ENat.toNat ⊤ = 0`. -/
theorem barrierWalk_const_zero_witness {Ω : Type*} (ω : Ω) :
    (∑' i : ℕ, if barrierWalk (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 i ω + 0 < 1 then (1 : ℕ∞) else 0) = ⊤ ∧
      walkExceedTime (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 ω = 0 ∧
      barrierJumpCount (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 ω = 0 := by
  have hbw : ∀ i : ℕ, barrierWalk (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 i ω = 0 := fun i ↦ by
    induction i with | zero => simp | succ i ih => simp [ih]
  have htsum : (∑' i : ℕ,
      if barrierWalk (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 i ω + 0 < 1 then (1 : ℕ∞) else 0) = ⊤ := by
    simp only [hbw, zero_add, Nat.zero_lt_one, ↓reduceIte]
    rw [eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_; lift a to ℕ using ha.ne
    have hle : ((a + 1 : ℕ) : ℕ∞) ≤ ∑' _i : ℕ, (1 : ℕ∞) := calc
      ((a + 1 : ℕ) : ℕ∞) = ∑ _i ∈ Finset.range (a + 1), (1 : ℕ∞) := by simp
      _ ≤ ∑' _i : ℕ, (1 : ℕ∞) := by
        rw [tsum_eq_iSup_sum]
        exact le_iSup (fun s : Finset ℕ ↦ ∑ _i ∈ s, (1 : ℕ∞)) (Finset.range (a + 1))
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self a)) hle
  have hfet : walkExceedTime (fun (_ : ℕ) (_ : Ω) ↦ 0) 1 ω = 0 := by
    rw [walkExceedTime_eq_zero_iff le_rfl]; intro i _; simp [stepPartialSum_def]
  exact ⟨htsum, hfet, by simpa [barrierJumpCount_def] using congrArg ENat.toNat htsum⟩

/-- Sharpness witness showing `barrierJumpCount_le` fails without `1 ≤ ξ`: taking
`ξ i ω = if i < 2 then 0 else 1` gives `barrierJumpCount ξ 1 ω = 2 > 1`. -/
theorem not_barrierJumpCount_le_two_zeros_one_witness {Ω : Type*} (ω : Ω) :
    let ξ : ℕ → Ω → ℕ := fun i _ ↦ if i < 2 then 0 else 1
    barrierJumpCount ξ 1 ω = 2 ∧ ¬ (barrierJumpCount ξ 1 ω ≤ 1) := by
  intro ξ
  have hbw : ∀ i : ℕ, barrierWalk ξ 1 i ω = 0 := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [barrierWalk_succ, ih, zero_add]; by_cases hi : i < 2 <;> simp [ξ]
  have hset : {i : ℕ | barrierWalk ξ 1 i ω + ξ i ω < 1} = ↑({0, 1} : Finset ℕ) := by
    ext i
    simp only [mem_ofPred_eq, hbw i, zero_add, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, ξ]
    split_ifs with hi <;> omega
  have hcnt : barrierJumpCount ξ 1 ω = 2 := by
    rw [barrierJumpCount_eq_ncard, hset, Set.ncard_coe_finset]; decide
  exact ⟨hcnt, by omega⟩

end ConcreteWitnesses

end ProbabilityTheory

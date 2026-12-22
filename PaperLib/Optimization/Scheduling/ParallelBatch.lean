module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-Length Bounded Parallel-Batch Scheduling

Reusable Layer 3 optimization and scheduling infrastructure for single-machine equal-processing-time
bounded parallel-batch scheduling ($1 \mid p\text{-batch},\, b \le N,\, r_j,\, p_j = \delta \mid
\dots$):

- **Batch schedules and feasibility predicates**: `Scheduling.BatchSchedule`, start/end times
  (`BatchSchedule.jobStart`, `BatchSchedule.jobEnd`), batch loads (`BatchSchedule.batchLoad`),
  non-overlapping capacity/release feasibility (`Scheduling.IsBatchFeasible`), and deadline
  feasibility (`Scheduling.IsDeadlineFeasible`).
- **Canonical ordering and left-shift grid reduction**: reindexing arbitrary disjoint non-empty
  batches chronologically (`Scheduling.exists_ordered_nonempty_of_disjoint`), canonical grid
  $\mathcal{T}(r, \delta) = \{ r_j + k \delta \mid j \in J,\, 0 \le k < |J| \}$
  (`Scheduling.canonicalGrid`), and left-shift grid reduction
  (`Scheduling.exists_isDeadlineFeasible_mem_canonicalGrid`) preserving all deadlines without
  increasing any job start time.
- **Greedy Earliest-Deadline-First (EDF) assignment**: priority queue step `Scheduling.takeReady`,
  multi-batch assignment `Scheduling.edfAssignBatches`, and exact assignability equivalence for
  fixed sorted batch start times (`Scheduling.exists_listAssign_iff_edfAssignBatches`).
- **Big-$M$ MILP correspondence**: `Scheduling.SatisfiesBatchMILP`, exact forward and backward
  correspondence with fixed-batch-count schedules (`Scheduling.IsBatchFeasible.toSatisfiesBatchMILP`
  and `Scheduling.SatisfiesBatchMILP.toBatchSchedule`).
- **Discrete binary search minimization**: `Scheduling.binarySearchMin` and
  `Scheduling.binarySearchMinSteps`, exact minimality under monotone feasibility
  (`Scheduling.binarySearchMin_isMin`), and logarithmic iteration bound
  (`Scheduling.binarySearchMinSteps_le_clog`).
- **Non-vacuity and sharpness witnesses**: positive and negative witnesses on `Fin 3` separating
  capacity $N = 2$ from $N = 1$, plus discrete binary search evaluation.

## Main declarations

- `Scheduling.BatchSchedule`, `Scheduling.BatchSchedule.jobStart`,
  `Scheduling.BatchSchedule.jobEnd`, `Scheduling.BatchSchedule.batchLoad`,
  `Scheduling.BatchSchedule.totalJobEnd`, `Scheduling.IsBatchFeasible`,
  `Scheduling.IsDeadlineFeasible`.
- `Scheduling.exists_ordered_nonempty_of_disjoint`, `Scheduling.canonicalGrid`,
  `Scheduling.card_canonicalGrid_le`, `Scheduling.exists_isDeadlineFeasible_mem_canonicalGrid`.
- `Scheduling.takeReady`, `Scheduling.edfAssignBatches`,
  `Scheduling.exists_listAssign_iff_edfAssignBatches`.
- `Scheduling.SatisfiesBatchMILP`, `Scheduling.IsBatchFeasible.toSatisfiesBatchMILP`,
  `Scheduling.SatisfiesBatchMILP.toBatchSchedule`.
- `Scheduling.binarySearchMin`, `Scheduling.binarySearchMinSteps`,
  `Scheduling.binarySearchMin_isMin`, `Scheduling.binarySearchMinSteps_le_clog`.

## References

* Antonin Novak, Andrzej Gnatowski, Premysl Sucha, *Urgent Samples in Clinical Laboratories:
  Stochastic Batching to Minimize Patient Turnaround Time*, arXiv:2512.06820 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

open Optimization (IsBinary)

/-! ### Batch schedules and feasibility predicates -/

section BatchScheduleDefs

/-- A parallel-batch schedule for job index type `J` consists of `numBatches` batches with batch
start times `start` and job-to-batch assignment `assign`. -/
@[ext]
structure BatchSchedule (J : Type*) where
  /-- Number of batches. -/
  numBatches : ℕ
  /-- Start time of each batch. -/
  start : Fin numBatches → ℝ
  /-- Assigned batch index for each job. -/
  assign : J → Fin numBatches

variable {J : Type*}

/-- Start time of job `j` under batch schedule `sched`. -/
def BatchSchedule.jobStart (sched : BatchSchedule J) (j : J) : ℝ :=
  sched.start (sched.assign j)

lemma BatchSchedule.jobStart_def (sched : BatchSchedule J) (j : J) :
    sched.jobStart j = sched.start (sched.assign j) := rfl

@[simp, grind =]
lemma BatchSchedule.jobStart_apply (sched : BatchSchedule J) (j : J) :
    sched.jobStart j = sched.start (sched.assign j) := rfl

/-- Batch completion (exit) time `sched.jobStart j + δ` of job `j` with uniform batch cycle
duration `δ`. -/
def BatchSchedule.jobEnd (sched : BatchSchedule J) (δ : ℝ) (j : J) : ℝ :=
  sched.jobStart j + δ

lemma BatchSchedule.jobEnd_def (sched : BatchSchedule J) (δ : ℝ) (j : J) :
    sched.jobEnd δ j = sched.jobStart j + δ := rfl

@[simp, grind =]
lemma BatchSchedule.jobEnd_apply (sched : BatchSchedule J) (δ : ℝ) (j : J) :
    sched.jobEnd δ j = sched.jobStart j + δ := rfl

/-- Number of jobs assigned to batch `b` in `sched`. -/
def BatchSchedule.batchLoad [Fintype J]
    (sched : BatchSchedule J) (b : Fin sched.numBatches) : ℕ :=
  (Finset.univ.filter fun j ↦ sched.assign j = b).card

lemma BatchSchedule.batchLoad_def [Fintype J]
    (sched : BatchSchedule J) (b : Fin sched.numBatches) :
    sched.batchLoad b = (Finset.univ.filter fun j ↦ sched.assign j = b).card := rfl

/-- Sum of batch completion times `∑ j, (sched.jobStart j + δ)` over all jobs in `J`. -/
def BatchSchedule.totalJobEnd [Fintype J] (sched : BatchSchedule J) (δ : ℝ) : ℝ :=
  ∑ j : J, sched.jobEnd δ j

lemma BatchSchedule.totalJobEnd_def [Fintype J] (sched : BatchSchedule J) (δ : ℝ) :
    sched.totalJobEnd δ = ∑ j : J, sched.jobEnd δ j := rfl

/-- Feasibility of `sched` for release times `r`, cycle duration `δ`, and batch capacity `cap`:
batches are non-overlapping in increasing index order (`start i + δ ≤ start j` for `i < j`),
every job starts at or after its release time, and every batch holds at most `cap` jobs. -/
def IsBatchFeasible [Fintype J]
    (r : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) : Prop :=
  (∀ i j : Fin sched.numBatches, i < j → sched.start i + δ ≤ sched.start j) ∧
    (∀ j : J, r j ≤ sched.jobStart j) ∧
    (∀ b : Fin sched.numBatches, sched.batchLoad b ≤ cap)

lemma isBatchFeasible_def [Fintype J]
    (r : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) :
    IsBatchFeasible r δ cap sched =
      ((∀ i j : Fin sched.numBatches, i < j → sched.start i + δ ≤ sched.start j) ∧
        (∀ j : J, r j ≤ sched.jobStart j) ∧
        (∀ b : Fin sched.numBatches, sched.batchLoad b ≤ cap)) := rfl

@[simp, grind =]
lemma isBatchFeasible_iff [Fintype J]
    (r : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) :
    IsBatchFeasible r δ cap sched ↔
      ((∀ i j : Fin sched.numBatches, i < j → sched.start i + δ ≤ sched.start j) ∧
        (∀ j : J, r j ≤ sched.jobStart j) ∧
        (∀ b : Fin sched.numBatches, sched.batchLoad b ≤ cap)) := Iff.rfl

/-- Feasibility of `sched` with respect to release times `r`, cycle duration `δ`, batch capacity
`cap`, and batch-exit deadlines `d`. -/
def IsDeadlineFeasible [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) : Prop :=
  IsBatchFeasible r δ cap sched ∧ ∀ j : J, sched.jobEnd δ j ≤ d j

lemma isDeadlineFeasible_def [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) :
    IsDeadlineFeasible r d δ cap sched =
      (IsBatchFeasible r δ cap sched ∧ ∀ j : J, sched.jobEnd δ j ≤ d j) := rfl

@[simp, grind =]
lemma isDeadlineFeasible_iff [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (sched : BatchSchedule J) :
    IsDeadlineFeasible r d δ cap sched ↔
      (IsBatchFeasible r δ cap sched ∧ ∀ j : J, sched.jobEnd δ j ≤ d j) := Iff.rfl

/-- Every job's batch has strictly positive `batchLoad`. -/
theorem BatchSchedule.batchLoad_assign_pos [Fintype J] (sched : BatchSchedule J) (j : J) :
    0 < sched.batchLoad (sched.assign j) := by
  rw [BatchSchedule.batchLoad_def]
  exact Finset.card_pos.mpr ⟨j, by simp⟩

/-- The sum of `batchLoad` over all batches equals `Fintype.card J`. -/
theorem BatchSchedule.sum_batchLoad [Fintype J] (sched : BatchSchedule J) :
    ∑ b : Fin sched.numBatches, sched.batchLoad b = Fintype.card J := by
  simp only [BatchSchedule.batchLoad_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := sched.assign)
    (fun j _ ↦ Finset.mem_univ _)).symm.trans Finset.card_univ

/-- If every batch is non-empty, `sched.numBatches ≤ Fintype.card J`. -/
theorem BatchSchedule.numBatches_le_card_of_pos [Fintype J] (sched : BatchSchedule J)
    (hpos : ∀ b : Fin sched.numBatches, 0 < sched.batchLoad b) :
    sched.numBatches ≤ Fintype.card J := by
  calc
    sched.numBatches = ∑ _b : Fin sched.numBatches, 1 := by simp
    _ ≤ ∑ b : Fin sched.numBatches, sched.batchLoad b :=
        Finset.sum_le_sum fun b _ ↦ Nat.succ_le_of_lt (hpos b)
    _ = Fintype.card J := sched.sum_batchLoad

end BatchScheduleDefs

/-! ### Canonical chronological reduction and left-shift onto the arrival grid -/

section CanonicalReduction

variable {J : Type*} [Fintype J]

private def shiftStartAux (rMax : ℕ → ℝ) (δ : ℝ) : ℕ → ℝ
  | 0 => rMax 0
  | k + 1 => max (shiftStartAux rMax δ k + δ) (rMax (k + 1))

private lemma shiftStartAux_sep (rMax : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (d i : ℕ), shiftStartAux rMax δ i + δ ≤ shiftStartAux rMax δ (i + d + 1)
  | 0, i => le_max_left _ _
  | d + 1, i => by
    have h1 := shiftStartAux_sep rMax hδ d i
    have h2 : shiftStartAux rMax δ (i + d + 1) + δ ≤ shiftStartAux rMax δ (i + d + 2) :=
      le_max_left _ _
    have hk : i + (d + 1) + 1 = i + d + 2 := by omega
    rw [hk]
    linarith

/-- Any schedule whose distinct non-empty batches are pairwise time-disjoint by at least `δ > 0`,
respects release times `r`, and respects capacity `cap` admits an ordered non-empty schedule
with identical job start times and at most `Fintype.card J` batches. -/
theorem exists_ordered_nonempty_of_disjoint
    {r : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} (sched : BatchSchedule J)
    (hdisj : ∀ i j : Fin sched.numBatches, i ≠ j →
      0 < sched.batchLoad i → 0 < sched.batchLoad j →
      sched.start i + δ ≤ sched.start j ∨ sched.start j + δ ≤ sched.start i)
    (hrel : ∀ j : J, r j ≤ sched.jobStart j)
    (hcap : ∀ b : Fin sched.numBatches, sched.batchLoad b ≤ cap) :
    ∃ sched' : BatchSchedule J,
      IsBatchFeasible r δ cap sched' ∧
        (∀ b : Fin sched'.numBatches, 0 < sched'.batchLoad b) ∧
        (∀ j : J, sched'.jobStart j = sched.jobStart j) ∧
        sched'.numBatches ≤ Fintype.card J := by
  classical
  let active : Finset (Fin sched.numBatches) :=
    Finset.univ.filter fun b ↦ 0 < sched.batchLoad b
  let leKey : Fin sched.numBatches → Fin sched.numBatches → Bool :=
    fun a b ↦ decide (sched.start a ≤ sched.start b)
  let L : List (Fin sched.numBatches) := active.toList.mergeSort leKey
  have hperm : L.Perm active.toList := List.mergeSort_perm active.toList leKey
  have hnodup : L.Nodup := hperm.nodup_iff.mpr active.nodup_toList
  have hmem : ∀ b, b ∈ L ↔ 0 < sched.batchLoad b := fun b ↦ by
    simp [L, hperm.mem_iff, active]
  have hsorted : L.Pairwise (fun a b ↦ sched.start a ≤ sched.start b) := by
    have hp := List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc ↦ by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (sched.start a) (sched.start b))
      active.toList
    exact hp.imp (by simp only [leKey, decide_eq_true_eq]; exact fun h ↦ h)
  have hassignMem : ∀ j : J, sched.assign j ∈ L :=
    fun j ↦ (hmem _).mpr (sched.batchLoad_assign_pos j)
  let sched' : BatchSchedule J :=
    { numBatches := L.length
      start := fun b ↦ sched.start L[b]
      assign := fun j ↦ ⟨L.idxOf (sched.assign j), List.idxOf_lt_length_iff.mpr (hassignMem j)⟩ }
  have hstart_eq : ∀ j : J, sched'.jobStart j = sched.jobStart j := fun j ↦ by
    dsimp [sched', BatchSchedule.jobStart]
    rw [List.getElem_idxOf]
  have hassign_iff : ∀ j (b : Fin sched'.numBatches), sched'.assign j = b ↔ sched.assign j = L[b] :=
    fun j b ↦ by
      constructor
      · intro h
        have hidx := congrArg Fin.val h
        dsimp [sched'] at hidx
        have hlt : L.idxOf (sched.assign j) < L.length :=
          List.idxOf_lt_length_iff.mpr (hassignMem j)
        have hget : L[L.idxOf (sched.assign j)] = sched.assign j := List.getElem_idxOf hlt
        rw [← hget]
        simp_rw [hidx]
        rfl
      · intro h
        apply Fin.ext
        dsimp [sched']
        rw [h]
        exact hnodup.idxOf_getElem _ b.isLt
  have hload_eq : ∀ b : Fin sched'.numBatches, sched'.batchLoad b = sched.batchLoad L[b] :=
    fun b ↦ by
      rw [BatchSchedule.batchLoad_def, BatchSchedule.batchLoad_def]
      congr 1
      ext j
      simp [hassign_iff j b]
  have hpos' : ∀ b : Fin sched'.numBatches, 0 < sched'.batchLoad b := fun b ↦ by
    rw [hload_eq b]
    exact (hmem L[b]).mp (List.getElem_mem b.isLt)
  have hsep : ∀ i j : Fin sched'.numBatches, i < j → sched'.start i + δ ≤ sched'.start j := by
    intro i j hij
    have hle : sched.start L[i] ≤ sched.start L[j] :=
      (List.pairwise_iff_getElem.mp hsorted) i.val j.val i.isLt j.isLt hij
    have hne : L[i] ≠ L[j] :=
      fun heq ↦ (ne_of_lt hij) (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
    have hLi : 0 < sched.batchLoad L[i] := (hmem _).mp (List.getElem_mem i.isLt)
    have hLj : 0 < sched.batchLoad L[j] := (hmem _).mp (List.getElem_mem j.isLt)
    rcases hdisj L[i] L[j] hne hLi hLj with h1 | h2
    · exact h1
    · exfalso; linarith
  have hfeas : IsBatchFeasible r δ cap sched' := by
    refine ⟨hsep, fun j ↦ ?_, fun b ↦ ?_⟩
    · rw [hstart_eq j]; exact hrel j
    · rw [hload_eq b]; exact hcap L[b]
  exact ⟨sched', hfeas, hpos', hstart_eq, sched'.numBatches_le_card_of_pos hpos'⟩

/-- Canonical arrival-plus-shift grid `{ r j + k * δ | j ∈ J, k < |J| }` for equal-length
parallel-batch scheduling. -/
noncomputable def canonicalGrid (r : J → ℝ) (δ : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset J) ×ˢ Finset.range (Fintype.card J)).image
    fun p ↦ r p.1 + (p.2 : ℝ) * δ

lemma canonicalGrid_def (r : J → ℝ) (δ : ℝ) :
    canonicalGrid r δ =
      ((Finset.univ : Finset J) ×ˢ Finset.range (Fintype.card J)).image
        fun p ↦ r p.1 + (p.2 : ℝ) * δ := rfl

lemma mem_canonicalGrid_iff {r : J → ℝ} {δ t : ℝ} :
    t ∈ canonicalGrid r δ ↔ ∃ j : J, ∃ k < Fintype.card J, r j + (k : ℝ) * δ = t := by
  classical
  simp [canonicalGrid]

/-- Cardinality of `canonicalGrid r δ` is at most `(Fintype.card J) ^ 2`. -/
theorem card_canonicalGrid_le (r : J → ℝ) (δ : ℝ) :
    (canonicalGrid r δ).card ≤ (Fintype.card J) ^ 2 := by
  classical
  calc
    (canonicalGrid r δ).card ≤ ((Finset.univ : Finset J) ×ˢ Finset.range (Fintype.card J)).card :=
      Finset.card_image_le
    _ = Fintype.card J * Fintype.card J := by simp [Finset.card_product]
    _ = (Fintype.card J) ^ 2 := (sq _).symm

/-- Left-shift canonical grid theorem: if `0 < δ` and a deadline-feasible schedule exists, then a
non-empty deadline-feasible schedule exists with all batch starts in `canonicalGrid r δ` and no job
starting later than in the original schedule. -/
theorem exists_isDeadlineFeasible_mem_canonicalGrid
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} {sched : BatchSchedule J}
    (hsched : IsDeadlineFeasible r d δ cap sched) :
    ∃ sched' : BatchSchedule J,
      IsDeadlineFeasible r d δ cap sched' ∧
        (∀ b : Fin sched'.numBatches, 0 < sched'.batchLoad b) ∧
        (∀ j : J, sched'.jobStart j ≤ sched.jobStart j) ∧
        (∀ b : Fin sched'.numBatches, sched'.start b ∈ canonicalGrid r δ) := by
  classical
  have hdisj : ∀ i j : Fin sched.numBatches, i ≠ j →
      0 < sched.batchLoad i → 0 < sched.batchLoad j →
      sched.start i + δ ≤ sched.start j ∨ sched.start j + δ ≤ sched.start i := by
    intro i j hij _ _
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hsched.1.1 i j h)
    · exact Or.inr (hsched.1.1 j i h)
  obtain ⟨sched₀, hfeas₀, hpos₀, hjob₀, hcard₀⟩ :=
    exists_ordered_nonempty_of_disjoint hδ sched hdisj hsched.1.2.1 hsched.1.2.2
  let m := sched₀.numBatches
  let fiber : ℕ → Finset J := fun b ↦
    if hb : b < m then Finset.univ.filter fun j ↦ sched₀.assign j = ⟨b, hb⟩ else ∅
  have hfiber_ne : ∀ b (hb : b < m), (fiber b).Nonempty := fun b hb ↦ by
    have hpb : 0 < sched₀.batchLoad ⟨b, hb⟩ := hpos₀ ⟨b, hb⟩
    rw [BatchSchedule.batchLoad_def] at hpb
    simpa [fiber, hb] using Finset.card_pos.mp hpb
  let rMax : ℕ → ℝ := fun b ↦
    if hb : b < m then (fiber b).sup' (hfiber_ne b hb) r else 0
  have hrMax_spec : ∀ b (hb : b < m),
      (∃ j : J, sched₀.assign j = ⟨b, hb⟩ ∧ rMax b = r j) ∧
      (∀ j : J, sched₀.assign j = ⟨b, hb⟩ → r j ≤ rMax b) ∧
      rMax b ≤ sched₀.start ⟨b, hb⟩ := by
    intro b hb
    obtain ⟨j₀, hj₀, hrj₀⟩ := Finset.exists_mem_eq_sup' (hfiber_ne b hb) r
    have hj₀_eq : sched₀.assign j₀ = ⟨b, hb⟩ := by
      simpa [fiber, hb] using hj₀
    have hrMax_eq : rMax b = r j₀ := by
      dsimp only [rMax]
      simp only [hb, ↓reduceDIte]
      exact hrj₀
    refine ⟨⟨j₀, hj₀_eq, hrMax_eq⟩, fun j hj ↦ ?_, ?_⟩
    · dsimp only [rMax]
      simp only [hb, ↓reduceDIte]
      exact Finset.le_sup' r (by simp [fiber, hb, hj])
    · rw [hrMax_eq, ← hj₀_eq]
      exact hfeas₀.2.1 j₀
  let shiftStart := shiftStartAux rMax δ
  have hshift_le : ∀ b (hb : b < m), shiftStart b ≤ sched₀.start ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero =>
      intro hb
      exact (hrMax_spec 0 hb).2.2
    | succ k ih =>
      intro hk
      have hk_prev : k < m := Nat.lt_of_succ_lt hk
      have hstep : sched₀.start ⟨k, hk_prev⟩ + δ ≤ sched₀.start ⟨k + 1, hk⟩ :=
        hfeas₀.1 ⟨k, hk_prev⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hk_le : shiftStart k + δ ≤ sched₀.start ⟨k + 1, hk⟩ :=
        (add_le_add (ih hk_prev) le_rfl).trans hstep
      change max (shiftStart k + δ) (rMax (k + 1)) ≤ sched₀.start ⟨k + 1, hk⟩
      exact max_le hk_le (hrMax_spec (k + 1) hk).2.2
  have hrMax_le_shift : ∀ b (hb : b < m), rMax b ≤ shiftStart b := by
    intro b _
    cases b with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hshift_sep : ∀ i j : ℕ, i < j → shiftStart i + δ ≤ shiftStart j := by
    intro i j hij
    have hj : j = i + (j - i - 1) + 1 := by omega
    rw [hj]
    exact shiftStartAux_sep rMax hδ.le (j - i - 1) i
  have hshift_grid : ∀ b (hb : b < m),
      ∃ j : J, ∃ k : ℕ, k ≤ b ∧ shiftStart b = r j + (k : ℝ) * δ := by
    intro b
    induction b with
    | zero =>
      intro hb
      rcases (hrMax_spec 0 hb).1 with ⟨j, _, hj⟩
      exact ⟨j, 0, le_rfl, by simpa [shiftStart, shiftStartAux] using hj⟩
    | succ k ih =>
      intro hk
      rcases max_choice (shiftStart k + δ) (rMax (k + 1)) with hL | hR
      · obtain ⟨j, t, ht, hEq⟩ := ih (Nat.lt_of_succ_lt hk)
        refine ⟨j, t + 1, Nat.succ_le_succ ht, ?_⟩
        change max (shiftStart k + δ) (rMax (k + 1)) = _
        rw [hL, hEq, Nat.cast_add, Nat.cast_one]
        ring
      · rcases (hrMax_spec (k + 1) hk).1 with ⟨j, _, hj⟩
        refine ⟨j, 0, Nat.zero_le _, ?_⟩
        change max (shiftStart k + δ) (rMax (k + 1)) = _
        rw [hR, hj]
        simp
  let sched' : BatchSchedule J :=
    { numBatches := m
      start := fun b ↦ shiftStart b.val
      assign := sched₀.assign }
  have hload_eq' : ∀ b, sched'.batchLoad b = sched₀.batchLoad b := fun _ ↦ rfl
  have hjob_le : ∀ j : J, sched'.jobStart j ≤ sched.jobStart j := fun j ↦ by
    have h1 := hshift_le (sched₀.assign j).val (sched₀.assign j).isLt
    simp only [Fin.eta] at h1
    have h2 : sched₀.jobStart j = sched.jobStart j := hjob₀ j
    dsimp [BatchSchedule.jobStart, sched'] at h2 ⊢
    linarith
  have hfeas' : IsDeadlineFeasible r d δ cap sched' := by
    refine ⟨⟨fun i j hij ↦ hshift_sep i.val j.val hij, fun j ↦ ?_, fun b ↦ ?_⟩, fun j ↦ ?_⟩
    · exact (hrMax_spec (sched₀.assign j).val (sched₀.assign j).isLt).2.1 j rfl |>.trans
        (hrMax_le_shift _ (sched₀.assign j).isLt)
    · rw [hload_eq']; exact hfeas₀.2.2 b
    · have hj_le := hjob_le j
      have hd_orig := hsched.2 j
      simp only [BatchSchedule.jobEnd_apply] at hd_orig ⊢
      exact (add_le_add hj_le le_rfl).trans hd_orig
  refine ⟨sched', hfeas', fun b ↦ ?_, hjob_le, fun b ↦ ?_⟩
  · rw [hload_eq']; exact hpos₀ b
  · obtain ⟨j, k, hkb, hEq⟩ := hshift_grid b.val b.isLt
    rw [mem_canonicalGrid_iff]
    exact ⟨j, k, lt_of_le_of_lt hkb (lt_of_lt_of_le b.isLt hcard₀), hEq.symm⟩

end CanonicalReduction

/-! ### Greedy Earliest-Deadline-First (EDF) list assignment -/

section EDFAssignment

variable {J : Type*}

/-- Extracts up to `k` elements `x` from `xs` satisfying `r x ≤ s`, preserving list order in both
the selected prefix and the remaining suffix. -/
noncomputable def takeReady (r : J → ℝ) (s : ℝ) : ℕ → List J → List J × List J
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs' =>
    @ite _ (r x ≤ s) (Classical.propDecidable _)
      (let p := takeReady r s k xs'; (x :: p.1, p.2))
      (let p := takeReady r s (k + 1) xs'; (p.1, x :: p.2))

@[simp] lemma takeReady_zero (r : J → ℝ) (s : ℝ) (xs : List J) :
    takeReady r s 0 xs = ([], xs) := by
  cases xs <;> rfl

@[simp] lemma takeReady_succ_nil (r : J → ℝ) (s : ℝ) (k : ℕ) :
    takeReady (J := J) r s (k + 1) [] = ([], []) := rfl

/-- The selected prefix from `takeReady` is a sublist of `xs`. -/
lemma takeReady_sublist_fst (r : J → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (xs : List J), (takeReady r s k xs).1.Sublist xs
  | 0, xs => by cases xs <;> exact List.nil_sublist _
  | _ + 1, [] => List.Sublist.refl _
  | k + 1, x :: xs => by
    classical
    dsimp [takeReady]
    split_ifs
    · exact List.Sublist.cons_cons x (takeReady_sublist_fst r s k xs)
    · exact List.Sublist.cons x (takeReady_sublist_fst r s (k + 1) xs)

/-- The unscheduled suffix from `takeReady` is a sublist of `xs`. -/
lemma takeReady_sublist_snd (r : J → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (xs : List J), (takeReady r s k xs).2.Sublist xs
  | 0, xs => by cases xs <;> exact List.Sublist.refl _
  | _ + 1, [] => List.Sublist.refl _
  | k + 1, x :: xs => by
    classical
    dsimp [takeReady]
    split_ifs
    · exact List.Sublist.cons x (takeReady_sublist_snd r s k xs)
    · exact List.Sublist.cons_cons x (takeReady_sublist_snd r s (k + 1) xs)

/-- Concatenating the selected prefix and remaining suffix of `takeReady` yields a permutation of
`xs`. -/
lemma takeReady_perm (r : J → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (xs : List J),
      ((takeReady r s k xs).1 ++ (takeReady r s k xs).2).Perm xs
  | 0, xs => by simp
  | _ + 1, [] => by simp
  | k + 1, x :: xs => by
    classical
    dsimp [takeReady]
    split_ifs
    · simpa using (takeReady_perm r s k xs).cons x
    · exact List.Perm.trans List.perm_middle (List.Perm.cons x (takeReady_perm r s (k + 1) xs))

/-- The selected prefix from `takeReady` has length at most `k`. -/
lemma takeReady_length_fst_le (r : J → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (xs : List J), (takeReady r s k xs).1.length ≤ k
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | k + 1, x :: xs => by
    classical
    dsimp [takeReady]
    split_ifs
    · exact Nat.succ_le_succ (takeReady_length_fst_le r s k xs)
    · exact takeReady_length_fst_le r s (k + 1) xs

/-- Every job selected by `takeReady` has release time at most `s`. -/
lemma mem_takeReady_fst_rel {r : J → ℝ} {s : ℝ} :
    ∀ (k : ℕ) (xs : List J) {x : J}, x ∈ (takeReady r s k xs).1 → r x ≤ s
  | 0, _, _, hx => by simp at hx
  | _ + 1, [], _, hx => by simp at hx
  | k + 1, a :: xs, x, hx => by
    classical
    dsimp [takeReady] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact mem_takeReady_fst_rel k xs hx'
    · exact mem_takeReady_fst_rel (k + 1) xs hx

/-- If `takeReady` selects strictly fewer than `k` jobs, all unscheduled jobs have `s < r y`. -/
lemma takeReady_snd_lt_of_length_lt {r : J → ℝ} {s : ℝ} :
    ∀ (k : ℕ) (xs : List J), (takeReady r s k xs).1.length < k →
      ∀ y ∈ (takeReady r s k xs).2, s < r y
  | 0, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, [], _, _, hy => by simp at hy
  | k + 1, x :: xs, hlt, y, hy => by
    classical
    dsimp [takeReady] at hlt hy
    split_ifs at hlt hy with hx
    · exact takeReady_snd_lt_of_length_lt k xs (Nat.lt_of_succ_lt_succ (by simpa using hlt)) y hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact not_le.mp hx
      · exact takeReady_snd_lt_of_length_lt (k + 1) xs hlt y hy'

/-- Under `dbar`-sorted `xs`, every ready job selected by `takeReady` has `dbar x ≤ dbar y` for
every ready job `y` left in the suffix. -/
lemma takeReady_ordered {r dbar : J → ℝ} {s : ℝ} :
    ∀ (k : ℕ) (xs : List J), xs.Pairwise (fun a b ↦ dbar a ≤ dbar b) →
      ∀ x ∈ (takeReady r s k xs).1, ∀ y ∈ (takeReady r s k xs).2, r y ≤ s → dbar x ≤ dbar y
  | 0, _, _, _, hx, _, _, _ => by simp at hx
  | _ + 1, [], _, _, hx, _, _, _ => by simp at hx
  | k + 1, a :: xs, hpw, x, hx, y, hy, hry => by
    classical
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    dsimp [takeReady] at hx hy
    split_ifs at hx hy with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hhead y ((takeReady_sublist_snd r s k xs).subset hy)
      · exact takeReady_ordered k xs htail x hx' y hy hry
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hry ha
      · exact takeReady_ordered (k + 1) xs htail x hx y hy' hry

/-- Greedily assigns jobs in `xs` across a sequence of batch start times `starts`, picking at most
`cap` available jobs per batch, and returning `(batches, unscheduled)`. -/
noncomputable def edfAssignBatches (r : J → ℝ) (cap : ℕ) :
    List ℝ → List J → List (List J) × List J
  | [], xs => ([], xs)
  | s :: ss, xs =>
    let p := takeReady r s cap xs
    let recRes := edfAssignBatches r cap ss p.2
    (p.1 :: recRes.1, recRes.2)

@[simp] lemma edfAssignBatches_nil (r : J → ℝ) (cap : ℕ) (xs : List J) :
    edfAssignBatches r cap [] xs = ([], xs) := rfl

/-- The number of batches produced by `edfAssignBatches` equals `starts.length`. -/
lemma edfAssignBatches_length (r : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J) :
    (edfAssignBatches r cap starts xs).1.length = starts.length := by
  induction starts generalizing xs with
  | nil => rfl
  | cons s ss ih => simp [edfAssignBatches, ih]

/-- Each batch produced by `edfAssignBatches` is a sublist of `xs`. -/
lemma edfAssignBatches_fst_sublist (r : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J)
    {i : ℕ} (hi : i < (edfAssignBatches r cap starts xs).1.length) :
    (edfAssignBatches r cap starts xs).1[i].Sublist xs := by
  induction starts generalizing xs i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => exact takeReady_sublist_fst r s cap xs
    | succ i' => exact (ih _ (Nat.lt_of_succ_lt_succ hi)).trans (takeReady_sublist_snd r s cap xs)

/-- The unscheduled tail from `edfAssignBatches` is a sublist of `xs`. -/
lemma edfAssignBatches_snd_sublist (r : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J) :
    (edfAssignBatches r cap starts xs).2.Sublist xs := by
  induction starts generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons s ss ih => exact (ih _).trans (takeReady_sublist_snd r s cap xs)

/-- Flattening all scheduled batches together with the unscheduled tail yields a permutation of
`xs`. -/
lemma edfAssignBatches_perm (r : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J) :
    ((edfAssignBatches r cap starts xs).1.flatten ++
      (edfAssignBatches r cap starts xs).2).Perm xs := by
  induction starts generalizing xs with
  | nil => simp
  | cons s ss ih =>
    dsimp [edfAssignBatches]
    rw [List.append_assoc]
    exact (List.Perm.append_left _ (ih _)).trans (takeReady_perm r s cap xs)

/-- Every batch produced by `edfAssignBatches` contains at most `cap` jobs. -/
lemma edfAssignBatches_batch_length_le (r : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J)
    {i : ℕ} (hi : i < (edfAssignBatches r cap starts xs).1.length) :
    (edfAssignBatches r cap starts xs).1[i].length ≤ cap := by
  induction starts generalizing xs i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => exact takeReady_length_fst_le r s cap xs
    | succ i' => exact ih _ (Nat.lt_of_succ_lt_succ hi)

/-- Every job assigned to batch `i` by `edfAssignBatches` has release time at most `starts[i]`. -/
lemma edfAssignBatches_mem_rel {r : J → ℝ} {cap : ℕ} {starts : List ℝ} {xs : List J}
    {i : ℕ} (hi : i < starts.length) {x : J}
    (hx : x ∈ (edfAssignBatches r cap starts xs).1[i]'(by
      rw [edfAssignBatches_length]; exact hi)) :
    r x ≤ starts[i] := by
  induction starts generalizing xs i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => exact mem_takeReady_fst_rel cap xs hx
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi) hx

/-- Valid assignment of distinct jobs in `xs` into `starts.length` batches with capacities `cap`,
release times `r`, and start-deadlines `dbar`. -/
def IsListBatchAssigned (r dbar : J → ℝ) (cap : ℕ) (starts : List ℝ) (xs : List J)
    (bOf : J → ℕ) : Prop :=
  (∀ j ∈ xs, ∃ hb : bOf j < starts.length, r j ≤ starts[bOf j] ∧ starts[bOf j] ≤ dbar j) ∧
    (∀ b : Fin starts.length, (xs.filter fun j ↦ decide (bOf j = b.val)).length ≤ cap)

/-- Exchange argument: if `starts` is monotone and `xs` is duplicate-free and sorted by `dbar`, a
valid assignment to `starts` exists if and only if `edfAssignBatches` schedules all of `xs` within
their start-deadlines `dbar`. -/
theorem exists_listAssign_iff_edfAssignBatches
    {r dbar : J → ℝ} {cap : ℕ} {starts : List ℝ} (hmono : starts.Pairwise (· ≤ ·))
    {xs : List J} (hnodup : xs.Nodup) (hsort : xs.Pairwise (fun a b ↦ dbar a ≤ dbar b)) :
    (∃ bOf : J → ℕ, IsListBatchAssigned r dbar cap starts xs bOf) ↔
      (edfAssignBatches r cap starts xs).2 = [] ∧
        ∀ (i : ℕ) (hi : i < starts.length),
          ∀ x ∈ (edfAssignBatches r cap starts xs).1[i]'(by
            rw [edfAssignBatches_length]; exact hi), starts[i] ≤ dbar x := by
  classical
  constructor
  · rintro ⟨bOf, hfeas, hcap⟩
    induction starts generalizing xs bOf with
    | nil =>
      cases xs with
      | nil => exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      | cons a _ =>
        obtain ⟨hlt, _⟩ := hfeas a (by simp)
        exact absurd hlt (Nat.not_lt_zero _)
    | cons s ss ih =>
      let p := takeReady r s cap xs
      have hperm := takeReady_perm r s cap xs
      have hp_nodup : (p.1 ++ p.2).Nodup := hperm.nodup_iff.mpr hnodup
      have hp1_nodup : p.1.Nodup := (List.nodup_append.mp hp_nodup).1
      have hp2_nodup : p.2.Nodup := (List.nodup_append.mp hp_nodup).2.1
      have hp2_sort : p.2.Pairwise (fun a b ↦ dbar a ≤ dbar b) :=
        hsort.sublist (takeReady_sublist_snd r s cap xs)
      have hp1_dead : ∀ x ∈ p.1, s ≤ dbar x := fun x hx ↦ by
        have hx_xs : x ∈ xs := (takeReady_sublist_fst r s cap xs).subset hx
        obtain ⟨hb_lt, _, h1⟩ := hfeas x hx_xs
        have hs_le : s ≤ (s :: ss)[bOf x] := by
          rcases Nat.eq_zero_or_pos (bOf x) with h0 | hpos
          · simp [h0]
          · exact (List.pairwise_iff_getElem.mp hmono) 0 (bOf x) (Nat.zero_lt_succ _)
              hb_lt hpos
        exact hs_le.trans h1
      by_cases hp2_empty : p.2 = []
      · refine ⟨?_, fun i hi x hx ↦ ?_⟩
        · change (edfAssignBatches r cap ss p.2).2 = []
          rw [hp2_empty]
          exact List.eq_nil_of_sublist_nil (edfAssignBatches_snd_sublist r cap ss [])
        · cases i with
          | zero => exact hp1_dead x hx
          | succ i' =>
            have hlt : i' < (edfAssignBatches r cap ss p.2).1.length := by
              rw [edfAssignBatches_length]; exact Nat.lt_of_succ_lt_succ hi
            change x ∈ (edfAssignBatches r cap ss p.2).1[i']'hlt at hx
            have hsub := edfAssignBatches_fst_sublist r cap ss p.2 (i := i') hlt
            have hx_p2 : x ∈ p.2 := hsub.subset hx
            rw [hp2_empty] at hx_p2
            simp at hx_p2
      · let S₀ := xs.filter fun j ↦ decide (bOf j = 0)
        have hS₀_le : S₀.length ≤ cap := hcap 0
        let A := p.1.filter fun x ↦ decide (bOf x ≠ 0)
        let B := p.2.filter fun y ↦ decide (bOf y = 0)
        have hcount_p1_0 :
            (p.1.filter fun x ↦ decide (bOf x = 0)).length + A.length = p.1.length := by
          simpa [A, decide_eq_true_eq] using
            (p.1.length_eq_length_filter_add (fun x ↦ decide (bOf x = 0))).symm
        have hcount_S₀ :
            (p.1.filter fun x ↦ decide (bOf x = 0)).length + B.length = S₀.length := by
          have hp_len := (List.Perm.filter (fun j ↦ decide (bOf j = 0)) hperm).length_eq
          rw [List.filter_append, List.length_append] at hp_len
          simpa [B, S₀] using hp_len
        have hB_le_A : B.length ≤ A.length := by
          by_cases hp1_full : p.1.length = cap
          · omega
          · have hp1_lt : p.1.length < cap :=
              lt_of_le_of_ne (takeReady_length_fst_le r s cap xs) hp1_full
            have hB_empty : B = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy hy0
              have hy_xs : y ∈ xs := (takeReady_sublist_snd r s cap xs).subset hy
              have h0 : bOf y = 0 := of_decide_eq_true hy0
              obtain ⟨_, hy_r, _⟩ := hfeas y hy_xs
              have hy_r' : r y ≤ s := by simpa [h0] using hy_r
              exact not_lt_of_ge hy_r' (takeReady_snd_lt_of_length_lt cap xs hp1_lt y hy)
            simp [hB_empty]
        have hA_idx : ∀ k < B.length, k < A.length := fun k hk ↦ lt_of_lt_of_le hk hB_le_A
        let mapBtoA : J → J := fun y ↦
          if hy : y ∈ B then A[B.idxOf y]'(hA_idx _ (List.idxOf_lt_length_iff.mpr hy)) else y
        have hB_inj : ∀ y₁ ∈ B, ∀ y₂ ∈ B, mapBtoA y₁ = mapBtoA y₂ → y₁ = y₂ := by
          intro y₁ hy₁ y₂ hy₂ heq
          dsimp [mapBtoA] at heq
          simp only [hy₁, hy₂, ↓reduceDIte] at heq
          have hA_nodup : A.Nodup := hp1_nodup.filter _
          have hidx := (List.Nodup.getElem_inj_iff hA_nodup).mp heq
          have hlt₁ : B.idxOf y₁ < B.length := List.idxOf_lt_length_iff.mpr hy₁
          have hlt₂ : B.idxOf y₂ < B.length := List.idxOf_lt_length_iff.mpr hy₂
          have h1 : B[B.idxOf y₁] = y₁ := List.getElem_idxOf hlt₁
          have h2 : B[B.idxOf y₂] = y₂ := List.getElem_idxOf hlt₂
          rw [← h1, ← h2]
          congr 1
        have hmap_pos : ∀ y ∈ p.2, bOf y = 0 → bOf (mapBtoA y) ≠ 0 := fun y hy hy0 ↦ by
          have hyB : y ∈ B := List.mem_filter.mpr ⟨hy, decide_eq_true hy0⟩
          dsimp [mapBtoA]
          simp only [hyB, ↓reduceDIte]
          have hm := List.getElem_mem (hA_idx _ (List.idxOf_lt_length_iff.mpr hyB))
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hbOf'_pos : ∀ y ∈ p.2, 0 < (if bOf y = 0 then bOf (mapBtoA y) else bOf y) := by
          intro y hy
          split_ifs with hy0
          · exact Nat.pos_of_ne_zero (hmap_pos y hy hy0)
          · exact Nat.pos_of_ne_zero hy0
        let bOf2 : J → ℕ := fun y ↦
          (if bOf y = 0 then bOf (mapBtoA y) else bOf y) - 1
        have hbOf2_eq : ∀ y ∈ p.2,
            bOf2 y + 1 = if bOf y = 0 then bOf (mapBtoA y) else bOf y := fun y hy ↦
          Nat.sub_add_cancel (Nat.succ_le_of_lt (hbOf'_pos y hy))
        have hfeas2 : IsListBatchAssigned r dbar cap ss p.2 bOf2 := by
          refine ⟨fun y hy ↦ ?_, fun b ↦ ?_⟩
          · have hy_xs : y ∈ xs := (takeReady_sublist_snd r s cap xs).subset hy
            by_cases hy0 : bOf y = 0
            · have hyB : y ∈ B := List.mem_filter.mpr ⟨hy, decide_eq_true hy0⟩
              let x := mapBtoA y
              have hxA : x ∈ A := by
                dsimp [x, mapBtoA]
                simp only [hyB, ↓reduceDIte]
                exact List.getElem_mem _
              have hx_p1 : x ∈ p.1 := (List.mem_filter.mp hxA).1
              have hx_xs : x ∈ xs := (takeReady_sublist_fst r s cap xs).subset hx_p1
              obtain ⟨_, hy_r, _⟩ := hfeas y hy_xs
              have hry_le : r y ≤ s := by simpa [hy0] using hy_r
              have hdx_dy : dbar x ≤ dbar y := takeReady_ordered cap xs hsort x hx_p1 y hy hry_le
              have hbx : bOf2 y + 1 = bOf x := by
                rw [hbOf2_eq y hy]
                simp [hy0, x]
              obtain ⟨hbx_lt, _, hdx⟩ := hfeas x hx_xs
              have hby2_lt : bOf2 y < ss.length := by
                change bOf x < ss.length + 1 at hbx_lt
                omega
              have hbx_gt : 0 < bOf x := Nat.pos_of_ne_zero
                (of_decide_eq_true (List.mem_filter.mp hxA).2)
              have hs_bx : s ≤ (s :: ss)[bOf x] := (List.pairwise_iff_getElem.mp hmono)
                0 (bOf x) (Nat.zero_lt_succ _) hbx_lt hbx_gt
              have hget : ss[bOf2 y]'hby2_lt = (s :: ss)[bOf x]'hbx_lt := by simp [← hbx]
              refine ⟨hby2_lt, ?_, ?_⟩
              · rw [hget]; exact hry_le.trans hs_bx
              · rw [hget]; exact hdx.trans hdx_dy
            · have hby : bOf2 y + 1 = bOf y := by
                rw [hbOf2_eq y hy]
                simp [hy0]
              obtain ⟨hby_lt, hry, hdy⟩ := hfeas y hy_xs
              have hby2_lt : bOf2 y < ss.length := by
                change bOf y < ss.length + 1 at hby_lt
                omega
              have hget : ss[bOf2 y]'hby2_lt = (s :: ss)[bOf y]'hby_lt := by simp [← hby]
              refine ⟨hby2_lt, ?_, ?_⟩ <;> rw [hget] <;> assumption
          · let b' : Fin (s :: ss).length := b.succ
            let g : J → J := fun y ↦ if bOf y = 0 then mapBtoA y else y
            have hinj : ∀ y₁ ∈ p.2.filter (fun y ↦ decide (bOf2 y = b.val)),
                ∀ y₂ ∈ p.2.filter (fun y ↦ decide (bOf2 y = b.val)), g y₁ = g y₂ → y₁ = y₂ := by
              intro y₁ hy₁ y₂ hy₂ heq
              have hy₁p := (List.mem_filter.mp hy₁).1
              have hy₂p := (List.mem_filter.mp hy₂).1
              by_cases h1 : bOf y₁ = 0 <;> by_cases h2 : bOf y₂ = 0
              · simp only [g, h1, h2, ↓reduceIte] at heq
                exact hB_inj y₁ (List.mem_filter.mpr ⟨hy₁p, decide_eq_true h1⟩)
                  y₂ (List.mem_filter.mpr ⟨hy₂p, decide_eq_true h2⟩) heq
              · exfalso
                simp only [g, h1, h2, ↓reduceIte] at heq
                have hy₁B : y₁ ∈ B := List.mem_filter.mpr ⟨hy₁p, decide_eq_true h1⟩
                have hm1 : mapBtoA y₁ ∈ p.1 := by
                  dsimp [mapBtoA]; simp only [hy₁B, ↓reduceDIte]
                  exact (List.mem_filter.mp (List.getElem_mem _)).1
                rw [heq] at hm1
                exact (List.nodup_append.mp hp_nodup).2.2 _ hm1 _ hy₂p rfl
              · exfalso
                simp only [g, h1, h2, ↓reduceIte] at heq
                have hy₂B : y₂ ∈ B := List.mem_filter.mpr ⟨hy₂p, decide_eq_true h2⟩
                have hm2 : mapBtoA y₂ ∈ p.1 := by
                  dsimp [mapBtoA]; simp only [hy₂B, ↓reduceDIte]
                  exact (List.mem_filter.mp (List.getElem_mem _)).1
                rw [← heq] at hm2
                exact (List.nodup_append.mp hp_nodup).2.2 _ hm2 _ hy₁p rfl
              · simp only [g, h1, h2, ↓reduceIte] at heq
                exact heq
            have hsub : ∀ y ∈ p.2.filter (fun y ↦ decide (bOf2 y = b.val)),
                g y ∈ xs.filter (fun j ↦ decide (bOf j = b'.val)) := by
              intro y hy
              have hyp := (List.mem_filter.mp hy).1
              have hyb : bOf2 y = b.val := of_decide_eq_true (List.mem_filter.mp hy).2
              have hgb : (if bOf y = 0 then bOf (mapBtoA y) else bOf y) = b'.val := by
                change _ = b.val + 1
                rw [← hbOf2_eq y hyp, hyb]
              have hgb' : bOf (g y) = b'.val := by
                dsimp [g]
                split_ifs with hy0 <;> simpa [hy0] using hgb
              have hgxs : g y ∈ xs := by
                dsimp [g]
                split_ifs with hy0
                · have hyB : y ∈ B := List.mem_filter.mpr ⟨hyp, decide_eq_true hy0⟩
                  dsimp [mapBtoA]; simp only [hyB, ↓reduceDIte]
                  exact (takeReady_sublist_fst r s cap xs).subset
                    (List.mem_filter.mp (List.getElem_mem _)).1
                · exact (takeReady_sublist_snd r s cap xs).subset hyp
              exact List.mem_filter.mpr ⟨hgxs, decide_eq_true hgb'⟩
            calc
              (p.2.filter fun y ↦ decide (bOf2 y = b.val)).length
                  = ((p.2.filter fun y ↦ decide (bOf2 y = b.val)).map g).length := by simp
              _ ≤ (xs.filter fun j ↦ decide (bOf j = b'.val)).length := by
                  have hnd_map : ((p.2.filter fun y ↦ decide (bOf2 y = b.val)).map g).Nodup :=
                    (hp2_nodup.filter _).map_on hinj
                  have hsub' : ((p.2.filter fun y ↦ decide (bOf2 y = b.val)).map g) ⊆
                      xs.filter fun j ↦ decide (bOf j = b'.val) := by
                    intro z hz
                    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
                    exact hsub y hy
                  exact (hnd_map.subperm hsub').length_le
              _ ≤ cap := hcap b'
        obtain ⟨hnil2, hdead2⟩ := ih (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
          (List.pairwise_iff_getElem.mp hmono) (i + 1) (j + 1)
            (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
          hp2_nodup hp2_sort bOf2 hfeas2.1 hfeas2.2
        refine ⟨hnil2, fun i hi x hx ↦ ?_⟩
        cases i with
        | zero => exact hp1_dead x hx
        | succ i' => exact hdead2 i' (Nat.lt_of_succ_lt_succ hi) x hx
  · rintro ⟨hrem, hdead⟩
    have hperm := edfAssignBatches_perm r cap starts xs
    rw [hrem, List.append_nil] at hperm
    have hlen : (edfAssignBatches r cap starts xs).1.length = starts.length :=
      edfAssignBatches_length r cap starts xs
    have hfind : ∀ j ∈ xs, ∃ i : Fin starts.length,
        j ∈ (edfAssignBatches r cap starts xs).1[i.val]'(by rw [hlen]; exact i.isLt) := by
      intro j hj
      rw [← hperm.mem_iff, List.mem_flatten] at hj
      rcases hj with ⟨l, hl, hjl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      exact ⟨⟨i, hlen ▸ hi⟩, hjl⟩
    choose bOf hbOf using hfind
    let bFun : J → ℕ := fun j ↦ if hj : j ∈ xs then (bOf j hj).val else 0
    have hbFun_lt : ∀ j (hj : j ∈ xs), bFun j < starts.length := fun j hj ↦ by
      dsimp [bFun]; simp only [hj, ↓reduceDIte]; exact (bOf j hj).isLt
    have hbFun_mem : ∀ j (hj : j ∈ xs),
        j ∈ (edfAssignBatches r cap starts xs).1[bFun j]'(by
          rw [hlen]; exact hbFun_lt j hj) := fun j hj ↦ by
      dsimp [bFun]; simp only [hj, ↓reduceDIte]; exact hbOf j hj
    refine ⟨bFun, fun j hj ↦ ?_, fun b ↦ ?_⟩
    · exact ⟨hbFun_lt j hj,
        edfAssignBatches_mem_rel (hbFun_lt j hj) (hbFun_mem j hj),
        hdead (bFun j) (hbFun_lt j hj) j (hbFun_mem j hj)⟩
    · have hsub : (xs.filter fun j ↦ decide (bFun j = b.val)).Subperm
          ((edfAssignBatches r cap starts xs).1[b.val]'(by rw [hlen]; exact b.isLt)) := by
        refine (hnodup.filter _).subperm fun j hj ↦ ?_
        have hjxs := (List.mem_filter.mp hj).1
        have hjb : bFun j = b.val := of_decide_eq_true (List.mem_filter.mp hj).2
        have hm := hbFun_mem j hjxs
        simp_rw [hjb] at hm
        exact hm
      exact hsub.length_le.trans (edfAssignBatches_batch_length_le r cap starts xs
        (by rw [hlen]; exact b.isLt))

end EDFAssignment

/-! ### Big-M batch MILP correspondence -/

section BatchMILP

/-- Mixed-integer linear program feasibility predicate for parallel-batch scheduling of jobs `J`
with cycle duration `δ`, capacity `cap`, fixed maximum batch count `B`, release times `r`,
post-batch processing times `p`, and Big-$M$ constant `M`. -/
def SatisfiesBatchMILP {J : Type*} [Fintype J]
    (r p : J → ℝ) (δ M : ℝ) (cap B : ℕ)
    (y : J → Fin B → ℝ) (C : J → ℝ) (S : Fin B → ℝ) : Prop :=
  (∀ j b, IsBinary (y j b)) ∧
    (∀ j, r j + δ + p j ≤ C j) ∧
    (∀ i j : Fin B, i.val + 1 = j.val → S i + δ ≤ S j) ∧
    (∀ j, ∑ b : Fin B, y j b = 1) ∧
    (∀ b : Fin B, ∑ j : J, y j b ≤ (cap : ℝ)) ∧
    (∀ j b, C j ≤ S b + δ + p j + M * (1 - y j b)) ∧
    (∀ j b, S b + δ + p j - M * (1 - y j b) ≤ C j)

lemma satisfiesBatchMILP_def {J : Type*} [Fintype J]
    (r p : J → ℝ) (δ M : ℝ) (cap B : ℕ)
    (y : J → Fin B → ℝ) (C : J → ℝ) (S : Fin B → ℝ) :
    SatisfiesBatchMILP r p δ M cap B y C S =
      ((∀ j b, IsBinary (y j b)) ∧
        (∀ j, r j + δ + p j ≤ C j) ∧
        (∀ i j : Fin B, i.val + 1 = j.val → S i + δ ≤ S j) ∧
        (∀ j, ∑ b : Fin B, y j b = 1) ∧
        (∀ b : Fin B, ∑ j : J, y j b ≤ (cap : ℝ)) ∧
        (∀ j b, C j ≤ S b + δ + p j + M * (1 - y j b)) ∧
        (∀ j b, S b + δ + p j - M * (1 - y j b) ≤ C j)) := rfl

@[simp, grind =]
lemma satisfiesBatchMILP_iff {J : Type*} [Fintype J]
    (r p : J → ℝ) (δ M : ℝ) (cap B : ℕ)
    (y : J → Fin B → ℝ) (C : J → ℝ) (S : Fin B → ℝ) :
    SatisfiesBatchMILP r p δ M cap B y C S ↔
      ((∀ j b, IsBinary (y j b)) ∧
        (∀ j, r j + δ + p j ≤ C j) ∧
        (∀ i j : Fin B, i.val + 1 = j.val → S i + δ ≤ S j) ∧
        (∀ j, ∑ b : Fin B, y j b = 1) ∧
        (∀ b : Fin B, ∑ j : J, y j b ≤ (cap : ℝ)) ∧
        (∀ j b, C j ≤ S b + δ + p j + M * (1 - y j b)) ∧
        (∀ j b, S b + δ + p j - M * (1 - y j b) ≤ C j)) := Iff.rfl

private lemma step_sep_of_succ_sep_diff {B : ℕ} {S : Fin B → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ i j : Fin B, i.val + 1 = j.val → S i + δ ≤ S j) :
    ∀ (d : ℕ) (i j : Fin B), i < j → j.val - i.val = d + 1 → S i + δ ≤ S j
  | 0, i, j, hij, hd => hstep i j (by omega)
  | d + 1, i, j, hij, hd => by
    let k : Fin B := ⟨j.val - 1, by omega⟩
    have hik : i < k := Fin.mk_lt_mk.mpr (by omega)
    have hkj : k.val + 1 = j.val := by dsimp [k]; omega
    have hkd : k.val - i.val = d + 1 := by dsimp [k]; omega
    have h1 := step_sep_of_succ_sep_diff hδ hstep d i k hik hkd
    have h2 := hstep k j hkj
    linarith

private lemma step_sep_of_succ_sep {B : ℕ} {S : Fin B → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ i j : Fin B, i.val + 1 = j.val → S i + δ ≤ S j)
    {i j : Fin B} (hij : i < j) : S i + δ ≤ S j :=
  step_sep_of_succ_sep_diff hδ hstep (j.val - i.val - 1) i j hij (by omega)

private lemma binary_sum_one_unique {B : ℕ} {f : Fin B → ℝ}
    (hbin : ∀ b, IsBinary (f b)) (hsum : ∑ b : Fin B, f b = 1) :
    ∃! b : Fin B, f b = 1 := by
  have hmem : ∃ b : Fin B, f b = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ b : Fin B, f b = 0 := fun b ↦ (hbin b).eq_zero_of_ne_one (hnone b)
    simp [hzero] at hsum
  rcases hmem with ⟨b₀, hb₀⟩
  refine ⟨b₀, hb₀, fun b₁ hb₁ ↦ ?_⟩
  by_contra hne
  have hnonneg : ∀ b ∈ Finset.univ, 0 ≤ f b := fun b _ ↦ (hbin b).nonneg
  have htwo : f b₀ + f b₁ ≤ ∑ b : Fin B, f b :=
    Finset.add_le_sum hnonneg (Finset.mem_univ b₀) (Finset.mem_univ b₁) (Ne.symm hne)
  linarith

/-- Forward MILP embedding: any feasible `BatchSchedule J` with `B := sched.numBatches` induces
a solution to `SatisfiesBatchMILP` with the exact same batch starts `sched.start`, completion times
`C j = sched.jobEnd δ j + p j`, and identical objective sum whenever `M` dominates every pairwise
batch-start gap `|sched.jobStart j - sched.start b|`. -/
theorem IsBatchFeasible.toSatisfiesBatchMILP {J : Type*} [Fintype J]
    {r p : J → ℝ} {δ M : ℝ} {cap : ℕ} {sched : BatchSchedule J}
    (hfeas : IsBatchFeasible r δ cap sched)
    (hM : ∀ j b, |sched.jobStart j - sched.start b| ≤ M) :
    let y : J → Fin sched.numBatches → ℝ := fun j b ↦ if sched.assign j = b then 1 else 0
    let C : J → ℝ := fun j ↦ sched.jobEnd δ j + p j
    SatisfiesBatchMILP r p δ M cap sched.numBatches y C sched.start := by
  intro y C
  refine ⟨fun j b ↦ Optimization.isBinary_ite _, fun j ↦ ?_, fun i j hij ↦ ?_,
    fun j ↦ ?_, fun b ↦ ?_, fun j b ↦ ?_, fun j b ↦ ?_⟩
  · have hr := hfeas.2.1 j
    simp only [C, BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply] at hr ⊢
    linarith
  · exact hfeas.1 i j (Fin.mk_lt_mk.mpr (by omega))
  · simp [y]
  · simp only [y, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : J ↦ sched.assign j = b).card = sched.batchLoad b := by
      rw [BatchSchedule.batchLoad_def]
    simpa [hcard] using show ((sched.batchLoad b : ℕ) : ℝ) ≤ (cap : ℝ) from
      by exact_mod_cast hfeas.2.2 b
  · simp only [y, C, BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply]
    split_ifs with hjb
    · rw [hjb]; linarith
    · have := (abs_le.mp (hM j b)).2
      rw [BatchSchedule.jobStart_apply] at this
      linarith
  · simp only [y, C, BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply]
    split_ifs with hjb
    · rw [hjb]; linarith
    · have := (abs_le.mp (hM j b)).1
      rw [BatchSchedule.jobStart_apply] at this
      linarith

/-- Backward MILP extraction: any solution `(y, C, S)` to `SatisfiesBatchMILP` with `0 ≤ δ` yields a
feasible `BatchSchedule J` with `numBatches = B`, matching batch starts `S`,
`sched.jobEnd δ j + p j = C j`, and identical objective sum
`sched.totalJobEnd δ + ∑ j, p j = ∑ j, C j`. -/
theorem SatisfiesBatchMILP.toBatchSchedule {J : Type*} [Fintype J]
    {r p : J → ℝ} {δ M : ℝ} (hδ : 0 ≤ δ) {cap B : ℕ}
    {y : J → Fin B → ℝ} {C : J → ℝ} {S : Fin B → ℝ}
    (hmilp : SatisfiesBatchMILP r p δ M cap B y C S) :
    ∃ sched : BatchSchedule J,
      sched.numBatches = B ∧
        (∀ (b : Fin B) (hb : b.val < sched.numBatches), sched.start ⟨b.val, hb⟩ = S b) ∧
        IsBatchFeasible r δ cap sched ∧
        (∀ j : J, sched.jobEnd δ j + p j = C j) ∧
        sched.totalJobEnd δ + ∑ j : J, p j = ∑ j : J, C j := by
  have huniq : ∀ j : J, ∃! b : Fin B, y j b = 1 :=
    fun j ↦ binary_sum_one_unique (hmilp.1 j) (hmilp.2.2.2.1 j)
  choose bOf hbOf_eq _ using huniq
  let sched : BatchSchedule J :=
    { numBatches := B
      start := S
      assign := bOf }
  have hC_eq : ∀ j : J, sched.jobEnd δ j + p j = C j := fun j ↦ by
    have hup := hmilp.2.2.2.2.2.1 j (bOf j)
    have hlo := hmilp.2.2.2.2.2.2 j (bOf j)
    rw [hbOf_eq j] at hup hlo
    dsimp [sched, BatchSchedule.jobEnd, BatchSchedule.jobStart]
    linarith
  have hfeas : IsBatchFeasible r δ cap sched := by
    refine ⟨fun i j hij ↦ step_sep_of_succ_sep hδ hmilp.2.2.1 hij, fun j ↦ ?_, fun b ↦ ?_⟩
    · have hr := hmilp.2.1 j
      have hc := hC_eq j
      simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply] at hc ⊢
      linarith
    · have hy_eq : ∀ j : J, y j b = if sched.assign j = b then 1 else 0 := fun j ↦ by
        split_ifs with hjb
        · rw [← hjb]; exact hbOf_eq j
        · refine (hmilp.1 j b).eq_zero_of_ne_one fun h1 ↦ ?_
          have hu := binary_sum_one_unique (hmilp.1 j) (hmilp.2.2.2.1 j)
          exact hjb (hu.unique (hbOf_eq j) h1)
      have hcard : (sched.batchLoad b : ℝ) = ∑ j : J, y j b := by
        rw [BatchSchedule.batchLoad_def]
        have hsum : ∑ j : J, y j b =
            ∑ j : J, (if sched.assign j = b then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hy_eq j
        rw [hsum, Finset.sum_boole]
      exact_mod_cast hcard.symm ▸ hmilp.2.2.2.2.1 b
  refine ⟨sched, rfl, fun b _ ↦ rfl, hfeas, hC_eq, ?_⟩
  calc
    sched.totalJobEnd δ + ∑ j : J, p j
        = ∑ j : J, (sched.jobEnd δ j + p j) := by
          rw [BatchSchedule.totalJobEnd_def, Finset.sum_add_distrib]
    _ = ∑ j : J, C j := Finset.sum_congr rfl fun j _ ↦ hC_eq j

end BatchMILP

/-! ### Discrete binary search minimization and logarithmic step bound -/

section BinarySearch

/-- Discrete binary search over `[lo, hi]` returning an index in `[lo, hi]` under a Boolean
feasibility oracle `P : ℕ → Bool`. -/
def binarySearchMin (P : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if P mid then binarySearchMin P lo mid
    else binarySearchMin P (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Number of feasibility tests `P mid` evaluated by `binarySearchMin P lo hi`. -/
def binarySearchMinSteps (P : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    1 + if P mid then binarySearchMinSteps P lo mid
        else binarySearchMinSteps P (mid + 1) hi
  else 0
termination_by hi - lo
decreasing_by all_goals omega

/-- `binarySearchMin P lo hi` always lies inside `[lo, hi]` when `lo ≤ hi`. -/
theorem binarySearchMin_mem_Icc (P : ℕ → Bool) {lo hi : ℕ} (hle : lo ≤ hi) :
    lo ≤ binarySearchMin P lo hi ∧ binarySearchMin P lo hi ≤ hi := by
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold binarySearchMin
    split_ifs with hlt
    · dsimp only
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte]
        have hih := ih ((lo + hi) / 2 - lo) (by omega) (lo := lo) (hi := (lo + hi) / 2)
          (by omega) rfl
        exact ⟨hih.1, hih.2.trans (by omega)⟩
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (hi - ((lo + hi) / 2 + 1)) (by omega)
          (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) rfl
        exact ⟨le_trans (by omega) hih.1, hih.2⟩
    · exact ⟨le_rfl, hle⟩

/-- If `lo ≤ hi` and `P hi = true`, then `P (binarySearchMin P lo hi) = true`. -/
theorem binarySearchMin_spec_true (P : ℕ → Bool) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : P hi = true) :
    P (binarySearchMin P lo hi) = true := by
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold binarySearchMin
    split_ifs with hlt
    · dsimp only
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte]
        exact ih ((lo + hi) / 2 - lo) (by omega) (lo := lo) (hi := (lo + hi) / 2)
          (by omega) hP rfl
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        exact ih (hi - ((lo + hi) / 2 + 1)) (by omega)
          (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) hhi rfl
    · have heq : lo = hi := le_antisymm hle (not_lt.mp hlt)
      rwa [heq]

/-- Optimality of `binarySearchMin`: if `P` is upward-monotone on `[lo, hi]` and `P hi = true`,
then `binarySearchMin P lo hi` is the smallest `c ∈ [lo, hi]` with `P c = true`. -/
theorem binarySearchMin_isMin (P : ℕ → Bool) {lo hi : ℕ} (hle : lo ≤ hi) (hhi : P hi = true)
    (hmono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → P a = true → P b = true) :
    lo ≤ binarySearchMin P lo hi ∧
      binarySearchMin P lo hi ≤ hi ∧
      P (binarySearchMin P lo hi) = true ∧
      ∀ c, lo ≤ c → c < binarySearchMin P lo hi → P c = false := by
  refine ⟨(binarySearchMin_mem_Icc P hle).1, (binarySearchMin_mem_Icc P hle).2,
    binarySearchMin_spec_true P hle hhi, ?_⟩
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    intro c hc_lo hc_lt
    unfold binarySearchMin at hc_lt
    split_ifs at hc_lt with hlt
    · dsimp only at hc_lt
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte] at hc_lt
        refine ih ((lo + hi) / 2 - lo) (by omega) (lo := lo) (hi := (lo + hi) / 2)
          (by omega) hP ?_ rfl c hc_lo hc_lt
        exact fun a b ha hab hb ↦ hmono a b ha hab (hb.trans (by omega))
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hc_lt
        by_cases hc_mid : c ≤ (lo + hi) / 2
        · by_contra hct
          have hct' : P c = true := Bool.eq_true_of_not_eq_false hct
          exact absurd (hmono c ((lo + hi) / 2) hc_lo hc_mid (by omega) hct') hP
        · refine ih (hi - ((lo + hi) / 2 + 1)) (by omega)
            (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) hhi ?_ rfl c (by omega) hc_lt
          exact fun a b ha hab hb ↦ hmono a b (le_trans (by omega) ha) hab hb
    · omega

private lemma binarySearchMinSteps_clog_step {lo hi m : ℕ} (hlt : lo < hi)
    (hm : m ≤ (hi - lo + 2) / 2) :
    1 + Nat.clog 2 m ≤ Nat.clog 2 (hi - lo + 1) := by
  have hmono : Nat.clog 2 m ≤ Nat.clog 2 ((hi - lo + 2) / 2) := Nat.clog_mono_right 2 hm
  have hgt : 1 < hi - lo + 1 := by omega
  have hdiv : (hi - lo + 1 + 2 - 1) / 2 = (hi - lo + 2) / 2 := by
    rw [show hi - lo + 1 + 2 - 1 = hi - lo + 2 by omega]
  have hstep : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 2) / 2) + 1 := by
    rw [Nat.clog_of_one_lt Nat.one_lt_two hgt, hdiv]
  omega

/-- Exact logarithmic step bound: `binarySearchMinSteps P lo hi ≤ Nat.clog 2 (hi - lo + 1)`. -/
theorem binarySearchMinSteps_le_clog (P : ℕ → Bool) {lo hi : ℕ} (hle : lo ≤ hi) :
    binarySearchMinSteps P lo hi ≤ Nat.clog 2 (hi - lo + 1) := by
  induction n : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind n ih =>
    unfold binarySearchMinSteps
    split_ifs with hlt
    · dsimp only
      by_cases hP : P ((lo + hi) / 2) = true
      · simp only [hP, ↓reduceIte]
        have hih := ih ((lo + hi) / 2 - lo) (by omega) (lo := lo) (hi := (lo + hi) / 2)
          (by omega) rfl
        calc
          1 + binarySearchMinSteps P lo ((lo + hi) / 2)
              ≤ 1 + Nat.clog 2 ((lo + hi) / 2 - lo + 1) := Nat.add_le_add_left hih 1
          _ ≤ Nat.clog 2 (hi - lo + 1) := binarySearchMinSteps_clog_step hlt (by omega)
          _ = Nat.clog 2 (_ + 1) := congrArg (fun k ↦ Nat.clog 2 (k + 1)) n
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (hi - ((lo + hi) / 2 + 1)) (by omega)
          (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) rfl
        calc
          1 + binarySearchMinSteps P ((lo + hi) / 2 + 1) hi
              ≤ 1 + Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) := Nat.add_le_add_left hih 1
          _ ≤ Nat.clog 2 (hi - lo + 1) := binarySearchMinSteps_clog_step hlt (by omega)
          _ = Nat.clog 2 (_ + 1) := congrArg (fun k ↦ Nat.clog 2 (k + 1)) n
    · simp

end BinarySearch

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive and negative feasibility witnesses on `Fin 3` separating capacity `2` from
unit capacity `1`: jobs arriving at `0, 2, 10` with cycle duration `10` and deadlines `12, 12, 22`
admit a capacity-2 schedule starting at `2, 12`, whereas no capacity-1 schedule exists. -/
theorem parallelBatch_capacity_witness :
    let r : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 10
    let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 12 else if i = 1 then 12 else 22
    (∃ sched : BatchSchedule (Fin 3), IsDeadlineFeasible r d 10 2 sched) ∧
      ¬ (∃ sched : BatchSchedule (Fin 3), IsDeadlineFeasible r d 10 1 sched) := by
  intro r d
  constructor
  · let sched : BatchSchedule (Fin 3) :=
      { numBatches := 2
        start := fun b ↦ if b = 0 then 2 else 12
        assign := fun j ↦ if j = 2 then 1 else 0 }
    refine ⟨sched, ⟨⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩, fun j ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp_all [sched]; norm_num
    · fin_cases j <;> simp [sched, r, BatchSchedule.jobStart_apply]; norm_num
    · rw [BatchSchedule.batchLoad_def]
      fin_cases b <;> decide
    · fin_cases j <;> simp [sched, d, BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply] <;>
        norm_num
  · rintro ⟨sched, ⟨hsep, hrel, hcap⟩, hdead⟩
    have ha01 : sched.assign 0 ≠ sched.assign 1 := by
      intro heq
      have hcard2 : 2 ≤ sched.batchLoad (sched.assign 0) := by
        rw [BatchSchedule.batchLoad_def]
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j ↦ sched.assign j = sched.assign 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [heq]
        exact le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card)
          (Finset.card_le_card hsub)
      exact absurd (hcard2.trans (hcap (sched.assign 0))) (by decide)
    have hr0 : 0 ≤ sched.jobStart 0 := by simpa [r] using hrel 0
    have hr1 : 2 ≤ sched.jobStart 1 := by simpa [r] using hrel 1
    have hd0 : sched.jobStart 0 + 10 ≤ 12 := by simpa [d] using hdead 0
    have hd1 : sched.jobStart 1 + 10 ≤ 12 := by simpa [d] using hdead 1
    rw [BatchSchedule.jobStart_apply] at hr0 hr1 hd0 hd1
    rcases lt_or_gt_of_ne ha01 with hlt | hgt
    · have hs := hsep _ _ hlt; linarith
    · have hs := hsep _ _ hgt; linarith

/-- Concrete non-vacuity witness for `binarySearchMin` and `binarySearchMinSteps`. -/
theorem binarySearchMin_witness :
    let P : ℕ → Bool := fun c ↦ decide (17 ≤ c)
    binarySearchMin P 0 100 = 17 ∧ binarySearchMinSteps P 0 100 ≤ 7 := by
  intro P
  have hmem := binarySearchMin_isMin P (by decide : 0 ≤ 100) (by decide : P 100 = true)
    (fun a b _ hab _ ha ↦ by simp only [P, decide_eq_true_eq] at ha ⊢; omega)
  have hsteps := binarySearchMinSteps_le_clog P (by decide : 0 ≤ 100)
  have hclog : Nat.clog 2 (100 - 0 + 1) = 7 := by decide
  have hge17 : 17 ≤ binarySearchMin P 0 100 := by
    have hpt := hmem.2.2.1
    simpa [P] using hpt
  have hle17 : binarySearchMin P 0 100 ≤ 17 := by
    by_contra hgt
    have hlt : 17 < binarySearchMin P 0 100 := not_le.mp hgt
    have hf := hmem.2.2.2 17 (Nat.zero_le _) hlt
    simp [P] at hf
  exact ⟨le_antisymm hle17 hge17, hsteps.trans hclog.le⟩

end Witnesses

end Scheduling


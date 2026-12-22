module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Sequential Fixed-Order Slot Scheduling and MILP Equivalence

Foundational theory for deterministic single-server sequential fixed-order slot scheduling over
discrete time slots `{0, ..., m - 1}` of duration `τ : ℝ` with earliest allowable slots
`a : Fin n → ℕ`, service durations `d : Fin n → ℝ`, and session horizon `H : ℝ`. Given a strictly
increasing slot assignment `x : Fin n → ℕ`, jobs execute in index order `0, 1, ..., n - 1` without
preemption, starting at the maximum of their scheduled slot time `τ * x p` and the previous job's
completion time.

## Main declarations

- **Feasible slot schedules & slot times**: `Scheduling.IsSlotScheduleFeasible`,
  `Scheduling.isSlotScheduleFeasible_iff_succ_le`, `Scheduling.isSlotScheduleFeasible_succ_iff`,
  `Scheduling.card_le_of_isSlotScheduleFeasible`, `Scheduling.finite_isSlotScheduleFeasible`,
  `Scheduling.slotTime`, `Scheduling.slotTime_nonneg`, `Scheduling.slotTime_mono`, and
  `Scheduling.slotTime_strictMono`.
- **Recursive schedule dynamics**: `Scheduling.seqStartTime`, `Scheduling.seqWaitTime`,
  `Scheduling.seqIdleTime`, `Scheduling.seqCompletionTime`, `Scheduling.seqMakespan`, and
  `Scheduling.seqOvertime`, with boundary/step equations, nonnegativity, and start-time
  monotonicity (`Scheduling.seqStartTime_mono`).
- **Telescopic & conservation identities**: `Scheduling.seqCompletionTime_eq_sum_Iic`,
  `Scheduling.seqStartTime_last_add_eq`, `Scheduling.sum_seqIdleTime_eq`,
  `Scheduling.sum_seqIdleTime_succ_eq`, and `Scheduling.seqOvertime_eq_max_sum_idle`.
- **LP / MILP epigraph equivalence**: `Scheduling.IsSlotScheduleLP`,
  `Scheduling.isSlotScheduleLP_seqStartTime`, `Scheduling.seqStartTime_le_of_isSlotScheduleLP`,
  `Scheduling.seqOvertime_le_of_isSlotScheduleLP`,
  `Scheduling.sum_seqWaitTime_le_of_isSlotScheduleLP`,
  `Scheduling.sum_seqIdleTime_le_of_isSlotScheduleLP`,
  `Scheduling.seqWeightedObj`, `Scheduling.seqLPWeightedObj`,
  `Scheduling.isGLB_seqWeightedObj_iff_milp`, `Scheduling.sInf_seqWeightedObj_eq_milp`,
  `Scheduling.exists_min_seqWeightedObj_and_milp_eq`, `Scheduling.seqWorstCaseObj`,
  `Scheduling.IsSlotScheduleRobustEpigraph`, `Scheduling.isGLB_seqWorstCaseObj_iff_epigraph`,
  `Scheduling.sInf_seqWorstCaseObj_eq_epigraph`, and
  `Scheduling.exists_min_seqWorstCaseObj_and_epigraph_eq`.
- **Non-vacuity & sharpness witnesses**: positive and negative witnesses on `n = 2, m = 3` for
  `Scheduling.IsSlotScheduleFeasible`, `Scheduling.IsSlotScheduleLP` (with strict LP slack and
  simultaneously positive wait, idle, and overtime), and `Scheduling.IsSlotScheduleRobustEpigraph`.

## References

* Soheyl Khalilpourazari, Hossein Hashemi Doulabi, *Stochastic Appointment Scheduling with
  Patient-and-Time-Dependent Probability Distributions*, arXiv:2609.27016 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

/-! ### Feasible fixed-order slot schedules and slot times -/

section SlotSchedule

/-- A fixed-order slot assignment `x : Fin n → ℕ` is feasible for `m` slots and earliest allowable
slots `a` if `a p ≤ x p < m` for every `p` and `x` is strictly increasing. -/
def IsSlotScheduleFeasible (m : ℕ) {n : ℕ} (a x : Fin n → ℕ) : Prop :=
  (∀ p, a p ≤ x p ∧ x p < m) ∧ StrictMono x

lemma isSlotScheduleFeasible_def (m : ℕ) {n : ℕ} (a x : Fin n → ℕ) :
    IsSlotScheduleFeasible m a x ↔ (∀ p, a p ≤ x p ∧ x p < m) ∧ StrictMono x := Iff.rfl

@[simp, grind =] lemma isSlotScheduleFeasible_iff (m : ℕ) {n : ℕ} (a x : Fin n → ℕ) :
    IsSlotScheduleFeasible m a x ↔ (∀ p, a p ≤ x p ∧ x p < m) ∧ StrictMono x := Iff.rfl

/-- Strict monotonicity of `x : Fin n → ℕ` is equivalent to adjacent slot separation
`x k + 1 ≤ x (k + 1)`. -/
theorem isSlotScheduleFeasible_iff_succ_le {m n : ℕ} {a x : Fin n → ℕ} :
    IsSlotScheduleFeasible m a x ↔
      (∀ p, a p ≤ x p ∧ x p < m) ∧
        ∀ (k : ℕ) (hk : k + 1 < n), x ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 ≤ x ⟨k + 1, hk⟩ := by
  rw [isSlotScheduleFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ Nat.succ_le_of_lt
    (h (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))), fun h p q hpq ↦ ?_⟩
  have hstep : ∀ d : ℕ, ∀ (hd : p.val + d + 1 < n), x p < x ⟨p.val + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact Nat.lt_of_succ_le (h p.val hd)
    | succ d ih =>
      intro hd
      exact (ih (Nat.lt_of_succ_lt hd)).trans (Nat.lt_of_succ_le (h (p.val + d + 1) hd))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hpq
  have hq : q = ⟨p.val + d + 1, by omega⟩ := Fin.ext (by omega)
  rw [hq]; exact hstep d (by omega)

/-- For `n + 1` jobs, slot feasibility is equivalent to bounds `a p ≤ x p < m` together with
adjacent separation `x p.castSucc + 1 ≤ x p.succ`. -/
theorem isSlotScheduleFeasible_succ_iff {m n : ℕ} {a x : Fin (n + 1) → ℕ} :
    IsSlotScheduleFeasible m a x ↔
      (∀ p, a p ≤ x p ∧ x p < m) ∧ ∀ p : Fin n, x p.castSucc + 1 ≤ x p.succ := by
  rw [isSlotScheduleFeasible_iff, Fin.strictMono_iff_lt_succ]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ Nat.succ_le_iff.symm

/-- Every feasible fixed-order slot schedule requires at least as many slots `m` as jobs `n`. -/
theorem card_le_of_isSlotScheduleFeasible {m n : ℕ} {a x : Fin n → ℕ}
    (hx : IsSlotScheduleFeasible m a x) : n ≤ m := by
  let f : Fin n → Fin m := fun p ↦ ⟨x p, (hx.1 p).2⟩
  have hf : Function.Injective f := fun _ _ hpq ↦ hx.2.injective (congrArg Fin.val hpq)
  simpa using Fintype.card_le_of_injective f hf

/-- The set of feasible slot assignments for `n` jobs in `m` slots is finite. -/
theorem finite_isSlotScheduleFeasible (m : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    {x : Fin n → ℕ | IsSlotScheduleFeasible m a x}.Finite :=
  (Set.Finite.pi fun _ : Fin n ↦ Set.finite_lt_nat m).subset fun _ hx p _ ↦ (hx.1 p).2

/-- Scheduled arrival time `τ * x p` of job `p` under slot duration `τ` and slot index `x p`. -/
def slotTime (τ : ℝ) {n : ℕ} (x : Fin n → ℕ) (p : Fin n) : ℝ := τ * (x p : ℝ)

lemma slotTime_def (τ : ℝ) {n : ℕ} (x : Fin n → ℕ) (p : Fin n) :
    slotTime τ x p = τ * (x p : ℝ) := rfl

@[simp, grind =] lemma slotTime_apply (τ : ℝ) {n : ℕ} (x : Fin n → ℕ) (p : Fin n) :
    slotTime τ x p = τ * (x p : ℝ) := rfl

/-- Scheduled slot times are nonnegative when `0 ≤ τ`. -/
theorem slotTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (x : Fin n → ℕ) (p : Fin n) :
    0 ≤ slotTime τ x p := mul_nonneg hτ (Nat.cast_nonneg (x p))

/-- Scheduled slot times are monotone in job index when `0 ≤ τ` and `x` is monotone. -/
theorem slotTime_mono {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {x : Fin n → ℕ} (hx : Monotone x) :
    Monotone (slotTime τ x) := fun _ _ hpq ↦
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hx hpq)) hτ

/-- Scheduled slot times are strictly increasing when `0 < τ` and `x` is strictly increasing. -/
theorem slotTime_strictMono {τ : ℝ} (hτ : 0 < τ) {n : ℕ} {x : Fin n → ℕ} (hx : StrictMono x) :
    StrictMono (slotTime τ x) := fun _ _ hpq ↦
  mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hx hpq)) hτ

end SlotSchedule

/-! ### Recursive service start times, waiting times, idle times, makespan, and overtime -/

section Dynamics

variable {n : ℕ}

/-- Recursive service start time of job `p` under slot duration `τ`, slot assignment `x`, and
service durations `d`: position `0` begins at `slotTime τ x 0`, and position `k + 1` begins at
`max (slotTime τ x (k + 1)) (seqStartTime τ x d k + d k)`. -/
def seqStartTime (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) : Fin n → ℝ
  | ⟨0, hk⟩ => slotTime τ x ⟨0, hk⟩
  | ⟨k + 1, hk⟩ =>
      max (slotTime τ x ⟨k + 1, hk⟩)
        (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩)
termination_by p => p.val

lemma seqStartTime_def (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqStartTime τ x d p =
      match p with
      | ⟨0, hk⟩ => slotTime τ x ⟨0, hk⟩
      | ⟨k + 1, hk⟩ =>
          max (slotTime τ x ⟨k + 1, hk⟩)
            (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  cases p with | mk k hk => cases k <;> simp [seqStartTime]

@[simp, grind =] lemma seqStartTime_zero [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqStartTime τ x d 0 = slotTime τ x 0 := by
  have h0 : (0 : Fin n) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := rfl
  rw [h0, seqStartTime]

@[simp, grind =] lemma seqStartTime_succ (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    seqStartTime τ x d ⟨k + 1, hk⟩ =
      max (slotTime τ x ⟨k + 1, hk⟩)
        (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [seqStartTime]

/-- Recurrence for `seqStartTime` indexed by `Fin (n + 1)` using `Fin.succ` and `Fin.castSucc`. -/
theorem seqStartTime_fin_succ (τ : ℝ) (x : Fin (n + 1) → ℕ) (d : Fin (n + 1) → ℝ) (p : Fin n) :
    seqStartTime τ x d p.succ =
      max (slotTime τ x p.succ) (seqStartTime τ x d p.castSucc + d p.castSucc) :=
  seqStartTime_succ τ x d p.val (Nat.succ_lt_succ p.isLt)

/-- Every job starts no earlier than its scheduled slot time. -/
theorem slotTime_le_seqStartTime (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    slotTime τ x p ≤ seqStartTime τ x d p := by
  cases p with
  | mk k hk =>
    cases k with
    | zero => rw [seqStartTime]
    | succ k => rw [seqStartTime_succ]; exact le_max_left _ _

/-- Each job starts no earlier than the preceding job's completion time. -/
theorem seqStartTime_add_le_seqStartTime_succ (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
      seqStartTime τ x d ⟨k + 1, hk⟩ := by
  rw [seqStartTime_succ]; exact le_max_right _ _

/-- Under nonnegative service durations, service start times are monotone in job index. -/
theorem seqStartTime_mono (τ : ℝ) (x : Fin n → ℕ) {d : Fin n → ℝ} (hd : ∀ p, 0 ≤ d p) :
    Monotone (seqStartTime τ x d) := by
  intro p q hpq
  have hstep : ∀ t : ℕ, ∀ (ht : p.val + t < n),
      seqStartTime τ x d p ≤ seqStartTime τ x d ⟨p.val + t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hp : (⟨p.val + 0, ht⟩ : Fin n) = p := Fin.ext (Nat.add_zero p.val)
      rw [hp]
    | succ t ih =>
      intro ht
      have ht' : p.val + t < n := Nat.lt_of_succ_lt ht
      exact (ih ht').trans <| (le_add_of_nonneg_right (hd ⟨p.val + t, ht'⟩)).trans
        (seqStartTime_add_le_seqStartTime_succ τ x d (p.val + t) ht)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpq
  have hq : q = ⟨p.val + t, by omega⟩ := Fin.ext (by omega)
  rw [hq]; exact hstep t (by omega)

/-- Waiting time `seqStartTime τ x d p - slotTime τ x p` of job `p`. -/
def seqWaitTime (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) : ℝ :=
  seqStartTime τ x d p - slotTime τ x p

lemma seqWaitTime_def (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqWaitTime τ x d p = seqStartTime τ x d p - slotTime τ x p := rfl

@[simp, grind =] lemma seqWaitTime_apply (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqWaitTime τ x d p = seqStartTime τ x d p - slotTime τ x p := rfl

/-- Waiting time is always nonnegative. -/
theorem seqWaitTime_nonneg (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    0 ≤ seqWaitTime τ x d p := sub_nonneg.mpr (slotTime_le_seqStartTime τ x d p)

/-- The first job incurs zero waiting time. -/
theorem seqWaitTime_zero [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqWaitTime τ x d 0 = 0 := by rw [seqWaitTime_apply, seqStartTime_zero, sub_self]

/-- Server idle time immediately preceding job `p`: at position `0` it equals `slotTime τ x 0`,
and at position `k + 1` it equals `seqStartTime τ x d (k + 1) - (seqStartTime τ x d k + d k)`. -/
def seqIdleTime (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) : Fin n → ℝ
  | ⟨0, hk⟩ => slotTime τ x ⟨0, hk⟩
  | ⟨k + 1, hk⟩ =>
      seqStartTime τ x d ⟨k + 1, hk⟩ -
        (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩)

lemma seqIdleTime_def (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqIdleTime τ x d p =
      match p with
      | ⟨0, hk⟩ => slotTime τ x ⟨0, hk⟩
      | ⟨k + 1, hk⟩ =>
          seqStartTime τ x d ⟨k + 1, hk⟩ -
            (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  cases p with | mk k hk => cases k <;> rfl

@[simp, grind =] lemma seqIdleTime_zero [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqIdleTime τ x d 0 = slotTime τ x 0 := by
  have h0 : (0 : Fin n) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := rfl
  rw [h0, seqIdleTime]

@[simp, grind =] lemma seqIdleTime_succ (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    seqIdleTime τ x d ⟨k + 1, hk⟩ =
      seqStartTime τ x d ⟨k + 1, hk⟩ -
        (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩) := rfl

/-- Server idle time at `p.succ` in `Fin (n + 1)` expressed via `Fin.castSucc`. -/
theorem seqIdleTime_fin_succ (τ : ℝ) (x : Fin (n + 1) → ℕ) (d : Fin (n + 1) → ℝ) (p : Fin n) :
    seqIdleTime τ x d p.succ =
      seqStartTime τ x d p.succ - (seqStartTime τ x d p.castSucc + d p.castSucc) := rfl

/-- Inter-job idle time equals the positive part of `slotTime (k + 1) - (start k + d k)`. -/
theorem seqIdleTime_succ_eq_max_sub (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    seqIdleTime τ x d ⟨k + 1, hk⟩ =
      max 0 (slotTime τ x ⟨k + 1, hk⟩ -
        (seqStartTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rw [seqIdleTime_succ, seqStartTime_succ, ← max_sub_sub_right, sub_self, max_comm]

/-- Every server idle interval is nonnegative whenever the slot duration `τ` is nonnegative. -/
theorem seqIdleTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    0 ≤ seqIdleTime τ x d p := by
  cases p with
  | mk k hk =>
    cases k with
    | zero => exact slotTime_nonneg hτ x ⟨0, hk⟩
    | succ k => exact sub_nonneg.mpr (seqStartTime_add_le_seqStartTime_succ τ x d k hk)

/-- Service completion time `seqStartTime τ x d p + d p` of job `p`. -/
def seqCompletionTime (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) : ℝ :=
  seqStartTime τ x d p + d p

lemma seqCompletionTime_def (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqCompletionTime τ x d p = seqStartTime τ x d p + d p := rfl

@[simp, grind =] lemma seqCompletionTime_apply (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqCompletionTime τ x d p = seqStartTime τ x d p + d p := rfl

/-- Each job's completion time precedes or equals the next job's start time. -/
theorem seqCompletionTime_le_seqStartTime_succ (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    seqCompletionTime τ x d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ seqStartTime τ x d ⟨k + 1, hk⟩ :=
  seqStartTime_add_le_seqStartTime_succ τ x d k hk

/-- Session makespan of a nonempty sequential slot schedule: completion time of `⊤ : Fin n`. -/
def seqMakespan [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) : ℝ :=
  seqCompletionTime τ x d ⊤

lemma seqMakespan_def [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqMakespan τ x d = seqCompletionTime τ x d ⊤ := rfl

@[simp, grind =] lemma seqMakespan_eq [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqMakespan τ x d = seqStartTime τ x d ⊤ + d ⊤ := rfl

/-- For `n + 1` jobs, makespan equals the completion time at `Fin.last n`. -/
theorem seqMakespan_eq_last (τ : ℝ) (x : Fin (n + 1) → ℕ) (d : Fin (n + 1) → ℝ) :
    seqMakespan τ x d = seqStartTime τ x d (Fin.last n) + d (Fin.last n) := rfl

/-- Session overtime `max 0 (seqMakespan τ x d - H)` beyond a real horizon `H`. -/
def seqOvertime [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) : ℝ :=
  max 0 (seqMakespan τ x d - H)

lemma seqOvertime_def [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqOvertime τ H x d = max 0 (seqMakespan τ x d - H) := rfl

@[simp, grind =] lemma seqOvertime_eq [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqOvertime τ H x d = max 0 (seqMakespan τ x d - H) := rfl

/-- Overtime is always nonnegative. -/
theorem seqOvertime_nonneg [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    0 ≤ seqOvertime τ H x d := le_max_left 0 _

/-- Excess makespan `seqMakespan τ x d - H` is bounded above by overtime. -/
theorem sub_le_seqOvertime [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqMakespan τ x d - H ≤ seqOvertime τ H x d := le_max_right 0 _

end Dynamics

/-! ### Exact telescopic and conservation identities -/

section Conservation

/-- Prefix time-conservation identity: `seqCompletionTime τ x d p` equals the cumulative service
duration plus cumulative server idle time through position `p`. -/
theorem seqCompletionTime_eq_sum_Iic {n : ℕ} (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) (p : Fin n) :
    seqCompletionTime τ x d p =
      ∑ j ∈ Finset.Iic p, d j + ∑ j ∈ Finset.Iic p, seqIdleTime τ x d j := by
  cases p with
  | mk k hk =>
    induction k with
    | zero =>
      have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
        ext j; simp [Fin.le_def, Fin.ext_iff]
      rw [hIic, Finset.sum_singleton, Finset.sum_singleton, seqCompletionTime_apply, seqStartTime,
        seqIdleTime]; ring
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hIic : Finset.Iic (⟨k + 1, hk⟩ : Fin n) = insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, hk'⟩) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.Iic (⟨k, hk'⟩ : Fin n) := by simp [Fin.le_def]
      rw [hIic, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, seqIdleTime_succ,
        seqCompletionTime_apply]
      have hprev := ih hk'; rw [seqCompletionTime_apply] at hprev; linarith

/-- Global time-conservation identity: makespan equals total service plus total idle time. -/
theorem seqStartTime_last_add_eq {n : ℕ} [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqMakespan τ x d = ∑ p, d p + ∑ p, seqIdleTime τ x d p := by
  simpa [seqMakespan_def, Finset.Iic_top] using seqCompletionTime_eq_sum_Iic τ x d ⊤

/-- Exact telescopic formula for total server idle time in terms of `seqStartTime τ x d ⊤`. -/
theorem sum_seqIdleTime_eq {n : ℕ} [NeZero n] (τ : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    ∑ p, seqIdleTime τ x d p = seqStartTime τ x d ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p := by
  have hcons := seqStartTime_last_add_eq τ x d; rw [seqMakespan_eq] at hcons
  have hsum : d ⊤ + ∑ p ∈ Finset.univ.erase ⊤, d p = ∑ p, d p :=
    Finset.add_sum_erase Finset.univ d (Finset.mem_univ ⊤)
  linarith

/-- Equivalent `Fin (n + 1)` telescopic formula for total server idle time via `Fin.last`. -/
theorem sum_seqIdleTime_succ_eq {n : ℕ} (τ : ℝ) (x : Fin (n + 1) → ℕ) (d : Fin (n + 1) → ℝ) :
    ∑ p, seqIdleTime τ x d p = seqStartTime τ x d (Fin.last n) - ∑ p : Fin n, d p.castSucc := by
  have hcons := seqStartTime_last_add_eq τ x d
  rw [seqMakespan_eq_last, Fin.sum_univ_castSucc] at hcons; linarith

/-- Overtime expressed directly in terms of total server idle time and slack `H - ∑ p, d p`. -/
theorem seqOvertime_eq_max_sum_idle {n : ℕ} [NeZero n] (τ H : ℝ) (x : Fin n → ℕ) (d : Fin n → ℝ) :
    seqOvertime τ H x d = max 0 (∑ p, seqIdleTime τ x d p - (H - ∑ p, d p)) := by
  rw [seqOvertime_eq, seqStartTime_last_add_eq]; congr 1; ring

end Conservation

/-! ### LP / MILP epigraph equivalence -/

section MILPEquivalence

private lemma isGLB_iff_and_sInf_eq_of_subset_of_dom {S T : Set ℝ} (hST : S ⊆ T)
    (hdom : ∀ y ∈ T, ∃ x ∈ S, x ≤ y) : (∀ v, IsGLB S v ↔ IsGLB T v) ∧ sInf S = sInf T := by
  have hglb : ∀ v, IsGLB S v ↔ IsGLB T v := fun _ ↦
    ⟨fun hS ↦ ⟨fun y hy ↦ by obtain ⟨x, hx, hxy⟩ := hdom y hy; exact (hS.1 hx).trans hxy,
        fun _ hz ↦ hS.2 fun _ hx ↦ hz (hST hx)⟩,
      fun hT ↦ ⟨fun _ hx ↦ hT.1 (hST hx),
        fun _ hz ↦ hT.2 fun y hy ↦ by obtain ⟨x, hx, hxy⟩ := hdom y hy; exact (hz hx).trans hxy⟩⟩
  refine ⟨hglb, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain ⟨_, hx, _⟩ := hdom y hy; exact hx
    rw [hT]
  · by_cases hSbdd : BddBelow S
    · exact (((hglb _).mp (isGLB_csInf hSne hSbdd)).sInf_eq).symm
    · rw [Real.sInf_of_not_bddBelow hSbdd, Real.sInf_of_not_bddBelow fun hT ↦ hSbdd (hT.mono hST)]

private lemma exists_min_of_finite_nonempty {α : Type*} {X : Set α} (hXfin : X.Finite)
    (hXne : X.Nonempty) (f : α → ℝ) :
    ∃ x₀ ∈ X, (∀ x ∈ X, f x₀ ≤ f x) ∧ sInf (f '' X) = f x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := hXfin.toFinset.exists_min_image f (hXfin.toFinset_nonempty.mpr hXne)
  have hx₀' : x₀ ∈ X := hXfin.mem_toFinset.mp hx₀
  have hmin' : ∀ x ∈ X, f x₀ ≤ f x := fun x hx ↦ hmin x (hXfin.mem_toFinset.mpr hx)
  have hglb : IsGLB (f '' X) (f x₀) :=
    ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ hmin' x hx, fun _ hz ↦ hz ⟨x₀, hx₀', rfl⟩⟩
  exact ⟨x₀, hx₀', hmin', hglb.sInf_eq⟩

section NeZeroLP

variable {n : ℕ} [NeZero n]

/-- Linear-programming feasibility of service start times `b : Fin n → ℝ` and overtime epigraph
`O : ℝ` for slot duration `τ`, service durations `d`, horizon `H`, and slot assignment `x`. -/
def IsSlotScheduleLP (τ : ℝ) (d : Fin n → ℝ) (H : ℝ)
    (x : Fin n → ℕ) (b : Fin n → ℝ) (O : ℝ) : Prop :=
  (∀ p, slotTime τ x p ≤ b p) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      b ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ b ⟨k + 1, hk⟩) ∧
    b ⊤ + d ⊤ - H ≤ O ∧ 0 ≤ O

lemma isSlotScheduleLP_def (τ : ℝ) (d : Fin n → ℝ) (H : ℝ) (x : Fin n → ℕ) (b : Fin n → ℝ)
    (O : ℝ) :
    IsSlotScheduleLP τ d H x b O ↔
      (∀ p, slotTime τ x p ≤ b p) ∧
        (∀ (k : ℕ) (hk : k + 1 < n),
          b ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ b ⟨k + 1, hk⟩) ∧
        b ⊤ + d ⊤ - H ≤ O ∧ 0 ≤ O := Iff.rfl

@[simp, grind =] lemma isSlotScheduleLP_iff (τ : ℝ) (d : Fin n → ℝ) (H : ℝ) (x : Fin n → ℕ)
    (b : Fin n → ℝ) (O : ℝ) :
    IsSlotScheduleLP τ d H x b O ↔
      (∀ p, slotTime τ x p ≤ b p) ∧
        (∀ (k : ℕ) (hk : k + 1 < n),
          b ⟨k, Nat.lt_of_succ_lt hk⟩ + d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ b ⟨k + 1, hk⟩) ∧
        b ⊤ + d ⊤ - H ≤ O ∧ 0 ≤ O := Iff.rfl

/-- The recursive schedule `(seqStartTime τ x d, seqOvertime τ H x d)` is always LP-feasible. -/
theorem isSlotScheduleLP_seqStartTime (τ : ℝ) (d : Fin n → ℝ) (H : ℝ) (x : Fin n → ℕ) :
    IsSlotScheduleLP τ d H x (seqStartTime τ x d) (seqOvertime τ H x d) :=
  ⟨slotTime_le_seqStartTime τ x d, seqStartTime_add_le_seqStartTime_succ τ x d,
    sub_le_seqOvertime τ H x d, seqOvertime_nonneg τ H x d⟩

/-- Componentwise minimality of `seqStartTime`: every LP-feasible start-time vector `b` dominates
`seqStartTime τ x d` pointwise. -/
theorem seqStartTime_le_of_isSlotScheduleLP {τ : ℝ} {d : Fin n → ℝ} {H : ℝ}
    {x : Fin n → ℕ} {b : Fin n → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) (p : Fin n) :
    seqStartTime τ x d p ≤ b p := by
  cases p with
  | mk k hk =>
    induction k with
    | zero => rw [seqStartTime]; exact h.1 ⟨0, hk⟩
    | succ k ih =>
      rw [seqStartTime_succ]
      exact max_le (h.1 ⟨k + 1, hk⟩) ((add_le_add (ih (Nat.lt_of_succ_lt hk)) le_rfl).trans
        (h.2.1 k hk))

/-- Every LP-feasible overtime variable `O` dominates the exact overtime `seqOvertime τ H x d`. -/
theorem seqOvertime_le_of_isSlotScheduleLP {τ : ℝ} {d : Fin n → ℝ} {H : ℝ}
    {x : Fin n → ℕ} {b : Fin n → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) :
    seqOvertime τ H x d ≤ O := by
  rw [seqOvertime_eq, seqMakespan_eq]
  exact max_le h.2.2.2 <|
    (sub_le_sub_right (add_le_add (seqStartTime_le_of_isSlotScheduleLP h ⊤) le_rfl) H).trans
      h.2.2.1

/-- Total exact waiting time is bounded above by the LP linear expression `∑ p, (b p - τ * x p)`.
-/
theorem sum_seqWaitTime_le_of_isSlotScheduleLP {τ : ℝ} {d : Fin n → ℝ} {H : ℝ}
    {x : Fin n → ℕ} {b : Fin n → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) :
    ∑ p, seqWaitTime τ x d p ≤ ∑ p, (b p - slotTime τ x p) :=
  Finset.sum_le_sum fun p _ ↦ sub_le_sub_right (seqStartTime_le_of_isSlotScheduleLP h p) _

/-- Total exact server idle time is bounded above by `b ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p`. -/
theorem sum_seqIdleTime_le_of_isSlotScheduleLP {τ : ℝ} {d : Fin n → ℝ} {H : ℝ}
    {x : Fin n → ℕ} {b : Fin n → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) :
    ∑ p, seqIdleTime τ x d p ≤ b ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p := by
  rw [sum_seqIdleTime_eq]
  exact sub_le_sub_right (seqStartTime_le_of_isSlotScheduleLP h ⊤) _

/-- Weighted normalized three-criteria objective `(total wait, total idle, overtime)` evaluated on
the exact recursive schedule of slot assignment `x`. -/
noncomputable def seqWeightedObj (τ H : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ)
    (x : Fin n → ℕ) : ℝ :=
  w 0 * ((∑ p, seqWaitTime τ x d p) / ν 0) +
    w 1 * ((∑ p, seqIdleTime τ x d p) / ν 1) +
    w 2 * (seqOvertime τ H x d / ν 2)

lemma seqWeightedObj_def (τ H : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ) (x : Fin n → ℕ) :
    seqWeightedObj τ H d ν w x =
      w 0 * ((∑ p, seqWaitTime τ x d p) / ν 0) +
        w 1 * ((∑ p, seqIdleTime τ x d p) / ν 1) +
        w 2 * (seqOvertime τ H x d / ν 2) := rfl

@[simp, grind =] lemma seqWeightedObj_apply (τ H : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ)
    (x : Fin n → ℕ) :
    seqWeightedObj τ H d ν w x =
      w 0 * ((∑ p, seqWaitTime τ x d p) / ν 0) +
        w 1 * ((∑ p, seqIdleTime τ x d p) / ν 1) +
        w 2 * (seqOvertime τ H x d / ν 2) := rfl

/-- Linearized LP / MILP weighted normalized three-criteria objective evaluated on `(x, b, O)`. -/
noncomputable def seqLPWeightedObj (τ : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ)
    (x : Fin n → ℕ) (b : Fin n → ℝ) (O : ℝ) : ℝ :=
  w 0 * ((∑ p, (b p - slotTime τ x p)) / ν 0) +
    w 1 * ((b ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p) / ν 1) +
    w 2 * (O / ν 2)

lemma seqLPWeightedObj_def (τ : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ)
    (x : Fin n → ℕ) (b : Fin n → ℝ) (O : ℝ) :
    seqLPWeightedObj τ d ν w x b O =
      w 0 * ((∑ p, (b p - slotTime τ x p)) / ν 0) +
        w 1 * ((b ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p) / ν 1) +
        w 2 * (O / ν 2) := rfl

@[simp, grind =] lemma seqLPWeightedObj_apply (τ : ℝ) (d : Fin n → ℝ) (ν w : Fin 3 → ℝ)
    (x : Fin n → ℕ) (b : Fin n → ℝ) (O : ℝ) :
    seqLPWeightedObj τ d ν w x b O =
      w 0 * ((∑ p, (b p - slotTime τ x p)) / ν 0) +
        w 1 * ((b ⊤ - ∑ p ∈ Finset.univ.erase ⊤, d p) / ν 1) +
        w 2 * (O / ν 2) := rfl

/-- On `(seqStartTime τ x d, seqOvertime τ H x d)`, `seqLPWeightedObj` equals `seqWeightedObj`. -/
theorem seqLPWeightedObj_seqStartTime (τ H : ℝ) (d : Fin n → ℝ)
    (ν w : Fin 3 → ℝ) (x : Fin n → ℕ) :
    seqLPWeightedObj τ d ν w x (seqStartTime τ x d) (seqOvertime τ H x d) =
      seqWeightedObj τ H d ν w x := by
  simp [seqLPWeightedObj_apply, seqWeightedObj_apply, sum_seqIdleTime_eq]

/-- For nonnegative weights `w` and positive scaling constants `ν`, every LP-feasible triple
`(x, b, O)` has LP objective at least the exact objective of `x`. -/
theorem seqWeightedObj_le_seqLPWeightedObj {τ H : ℝ} {d : Fin n → ℝ}
    {ν w : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) (hw : ∀ c, 0 ≤ w c)
    {x : Fin n → ℕ} {b : Fin n → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) :
    seqWeightedObj τ H d ν w x ≤ seqLPWeightedObj τ d ν w x b O := by
  rw [seqWeightedObj_apply, seqLPWeightedObj_apply]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_seqWaitTime_le_of_isSlotScheduleLP h) (hν 0).le) (hw 0))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_seqIdleTime_le_of_isSlotScheduleLP h) (hν 1).le) (hw 1)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (seqOvertime_le_of_isSlotScheduleLP h) (hν 2).le) (hw 2))

private lemma seqWeightedObj_milp_equiv {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} {d : Fin n → ℝ}
    {ν w : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) (hw : ∀ c, 0 ≤ w c) :
    (∀ v, IsGLB ((fun x ↦ seqWeightedObj τ H d ν w x) '' {x | IsSlotScheduleFeasible m a x}) v ↔
      IsGLB ((fun q : (Fin n → ℕ) × (Fin n → ℝ) × ℝ ↦ seqLPWeightedObj τ d ν w q.1 q.2.1 q.2.2) ''
        {q | IsSlotScheduleFeasible m a q.1 ∧ IsSlotScheduleLP τ d H q.1 q.2.1 q.2.2}) v) ∧
    sInf ((fun x ↦ seqWeightedObj τ H d ν w x) '' {x | IsSlotScheduleFeasible m a x}) =
      sInf ((fun q : (Fin n → ℕ) × (Fin n → ℝ) × ℝ ↦ seqLPWeightedObj τ d ν w q.1 q.2.1 q.2.2) ''
        {q | IsSlotScheduleFeasible m a q.1 ∧ IsSlotScheduleLP τ d H q.1 q.2.1 q.2.2}) :=
  isGLB_iff_and_sInf_eq_of_subset_of_dom
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(x, seqStartTime τ x d, seqOvertime τ H x d),
      ⟨hx, isSlotScheduleLP_seqStartTime τ d H x⟩, seqLPWeightedObj_seqStartTime τ H d ν w x⟩)
    (by rintro _ ⟨⟨x, _, _⟩, ⟨hx, hlp⟩, rfl⟩; exact ⟨seqWeightedObj τ H d ν w x, ⟨x, hx, rfl⟩,
      seqWeightedObj_le_seqLPWeightedObj hν hw hlp⟩)

/-- Exact greatest-lower-bound equivalence between minimizing `seqWeightedObj` over feasible slot
assignments and minimizing `seqLPWeightedObj` over feasible MILP triples `(x, b, O)`. -/
theorem isGLB_seqWeightedObj_iff_milp {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} {d : Fin n → ℝ}
    {ν w : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) (hw : ∀ c, 0 ≤ w c) {v : ℝ} :
    IsGLB ((fun x ↦ seqWeightedObj τ H d ν w x) '' {x | IsSlotScheduleFeasible m a x}) v ↔
      IsGLB ((fun q : (Fin n → ℕ) × (Fin n → ℝ) × ℝ ↦ seqLPWeightedObj τ d ν w q.1 q.2.1 q.2.2) ''
        {q | IsSlotScheduleFeasible m a q.1 ∧ IsSlotScheduleLP τ d H q.1 q.2.1 q.2.2}) v :=
  (seqWeightedObj_milp_equiv hν hw).1 v

/-- Exact infimum equality between `seqWeightedObj` and its MILP relaxation over `(x, b, O)`. -/
theorem sInf_seqWeightedObj_eq_milp {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} {d : Fin n → ℝ}
    {ν w : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) (hw : ∀ c, 0 ≤ w c) :
    sInf ((fun x ↦ seqWeightedObj τ H d ν w x) '' {x | IsSlotScheduleFeasible m a x}) =
      sInf ((fun q : (Fin n → ℕ) × (Fin n → ℝ) × ℝ ↦ seqLPWeightedObj τ d ν w q.1 q.2.1 q.2.2) ''
        {q | IsSlotScheduleFeasible m a q.1 ∧ IsSlotScheduleLP τ d H q.1 q.2.1 q.2.2}) :=
  (seqWeightedObj_milp_equiv hν hw).2

/-- When at least one feasible slot assignment exists, `seqWeightedObj` attains its exact global
minimum over both feasible slot assignments and feasible MILP triples `(x, b, O)`. -/
theorem exists_min_seqWeightedObj_and_milp_eq {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} {d : Fin n → ℝ}
    {ν w : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) (hw : ∀ c, 0 ≤ w c)
    (hX : ∃ x, IsSlotScheduleFeasible m a x) :
    ∃ x₀, IsSlotScheduleFeasible m a x₀ ∧
      (∀ x, IsSlotScheduleFeasible m a x →
        seqWeightedObj τ H d ν w x₀ ≤ seqWeightedObj τ H d ν w x) ∧
      (∀ x b O, IsSlotScheduleFeasible m a x → IsSlotScheduleLP τ d H x b O →
        seqWeightedObj τ H d ν w x₀ ≤ seqLPWeightedObj τ d ν w x b O) ∧
      sInf ((fun x ↦ seqWeightedObj τ H d ν w x) '' {x | IsSlotScheduleFeasible m a x}) =
        seqWeightedObj τ H d ν w x₀ ∧
      sInf ((fun q : (Fin n → ℕ) × (Fin n → ℝ) × ℝ ↦ seqLPWeightedObj τ d ν w q.1 q.2.1 q.2.2) ''
        {q | IsSlotScheduleFeasible m a q.1 ∧ IsSlotScheduleLP τ d H q.1 q.2.1 q.2.2}) =
        seqWeightedObj τ H d ν w x₀ := by
  obtain ⟨x₀, hx₀, hmin, hsInf⟩ := exists_min_of_finite_nonempty
    (finite_isSlotScheduleFeasible m a) hX (seqWeightedObj τ H d ν w)
  exact ⟨x₀, hx₀, hmin, fun x b O hx hlp ↦
    (hmin x hx).trans (seqWeightedObj_le_seqLPWeightedObj hν hw hlp), hsInf,
    by rw [← sInf_seqWeightedObj_eq_milp hν hw, hsInf]⟩

/-- Worst-case supremum of `seqWeightedObj` over a weight family `𝒱 ⊆ (Fin 3 → ℝ)`. -/
noncomputable def seqWorstCaseObj (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ)
    (𝒱 : Set (Fin 3 → ℝ)) (x : Fin n → ℕ) : ℝ :=
  sSup ((fun w ↦ seqWeightedObj τ H d ν w x) '' 𝒱)

lemma seqWorstCaseObj_def (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ) (𝒱 : Set (Fin 3 → ℝ))
    (x : Fin n → ℕ) :
    seqWorstCaseObj τ H d ν 𝒱 x = sSup ((fun w ↦ seqWeightedObj τ H d ν w x) '' 𝒱) := rfl

@[simp, grind =] lemma seqWorstCaseObj_apply (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ)
    (𝒱 : Set (Fin 3 → ℝ)) (x : Fin n → ℕ) :
    seqWorstCaseObj τ H d ν 𝒱 x = sSup ((fun w ↦ seqWeightedObj τ H d ν w x) '' 𝒱) := rfl

/-- Under `0 ≤ τ`, `0 < ν c`, and coordinatewise upper bounds on `𝒱`, `seqWeightedObj` is
bounded above on `𝒱`. -/
theorem bddAbove_seqWeightedObj_image {τ H : ℝ} (hτ : 0 ≤ τ) {d : Fin n → ℝ}
    {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱)) (x : Fin n → ℕ) :
    BddAbove ((fun w ↦ seqWeightedObj τ H d ν w x) '' 𝒱) := by
  obtain ⟨M0, hM0⟩ := h𝒱_bdd 0; obtain ⟨M1, hM1⟩ := h𝒱_bdd 1; obtain ⟨M2, hM2⟩ := h𝒱_bdd 2
  refine ⟨M0 * ((∑ p, seqWaitTime τ x d p) / ν 0) +
      M1 * ((∑ p, seqIdleTime τ x d p) / ν 1) + M2 * (seqOvertime τ H x d / ν 2), ?_⟩
  rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [seqWeightedObj_apply]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hM0 ⟨w, hw, rfl⟩)
      (div_nonneg (Finset.sum_nonneg fun p _ ↦ seqWaitTime_nonneg τ x d p) (hν 0).le))
    (mul_le_mul_of_nonneg_right (hM1 ⟨w, hw, rfl⟩)
      (div_nonneg (Finset.sum_nonneg fun p _ ↦ seqIdleTime_nonneg hτ x d p) (hν 1).le)))
    (mul_le_mul_of_nonneg_right (hM2 ⟨w, hw, rfl⟩)
      (div_nonneg (seqOvertime_nonneg τ H x d) (hν 2).le))

/-- Feasibility of an epigraph quadruple `(x, b, O, ζ)` for worst-case robust MILP minimization
over weight family `𝒱`: `(b, O)` is LP-feasible for `x` and `ζ` dominates the LP weighted
objective for every `w ∈ 𝒱`. -/
def IsSlotScheduleRobustEpigraph (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ)
    (𝒱 : Set (Fin 3 → ℝ)) (x : Fin n → ℕ) (b : Fin n → ℝ) (O ζ : ℝ) : Prop :=
  IsSlotScheduleLP τ d H x b O ∧ ∀ w ∈ 𝒱, seqLPWeightedObj τ d ν w x b O ≤ ζ

lemma isSlotScheduleRobustEpigraph_def (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ)
    (𝒱 : Set (Fin 3 → ℝ)) (x : Fin n → ℕ) (b : Fin n → ℝ) (O ζ : ℝ) :
    IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ ↔
      IsSlotScheduleLP τ d H x b O ∧ ∀ w ∈ 𝒱, seqLPWeightedObj τ d ν w x b O ≤ ζ := Iff.rfl

@[simp, grind =] lemma isSlotScheduleRobustEpigraph_iff (τ H : ℝ) (d : Fin n → ℝ) (ν : Fin 3 → ℝ)
    (𝒱 : Set (Fin 3 → ℝ)) (x : Fin n → ℕ) (b : Fin n → ℝ) (O ζ : ℝ) :
    IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ ↔
      IsSlotScheduleLP τ d H x b O ∧ ∀ w ∈ 𝒱, seqLPWeightedObj τ d ν w x b O ≤ ζ := Iff.rfl

/-- The tight recursive schedule paired with `seqWorstCaseObj τ H d ν 𝒱 x` is feasible for the
robust MILP epigraph constraints. -/
theorem isSlotScheduleRobustEpigraph_seqStartTime {τ H : ℝ} (hτ : 0 ≤ τ) {d : Fin n → ℝ}
    {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱)) (x : Fin n → ℕ) :
    IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x (seqStartTime τ x d) (seqOvertime τ H x d)
      (seqWorstCaseObj τ H d ν 𝒱 x) :=
  ⟨isSlotScheduleLP_seqStartTime τ d H x, fun w hw ↦ by
    rw [seqLPWeightedObj_seqStartTime, seqWorstCaseObj_apply]
    exact le_csSup (bddAbove_seqWeightedObj_image hτ hν h𝒱_bdd x) ⟨w, hw, rfl⟩⟩

/-- Every robust MILP epigraph value `ζ` bounds the exact worst-case objective from above. -/
theorem seqWorstCaseObj_le_of_isSlotScheduleRobustEpigraph {τ H : ℝ} {d : Fin n → ℝ}
    {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)} (h𝒱_ne : 𝒱.Nonempty)
    (h𝒱_nonneg : ∀ w ∈ 𝒱, ∀ c, 0 ≤ w c) {x : Fin n → ℕ} {b : Fin n → ℝ} {O ζ : ℝ}
    (h : IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ) :
    seqWorstCaseObj τ H d ν 𝒱 x ≤ ζ := by
  rw [seqWorstCaseObj_apply]
  exact csSup_le (h𝒱_ne.image _) fun _ ⟨w, hw, hw'⟩ ↦
    hw' ▸ (seqWeightedObj_le_seqLPWeightedObj hν (h𝒱_nonneg w hw) h.1).trans (h.2 w hw)

private lemma seqWorstCaseObj_epigraph_equiv {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} (hτ : 0 ≤ τ)
    {d : Fin n → ℝ} {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_ne : 𝒱.Nonempty) (h𝒱_nonneg : ∀ w ∈ 𝒱, ∀ c, 0 ≤ w c)
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱)) :
    (∀ v, IsGLB ((fun x ↦ seqWorstCaseObj τ H d ν 𝒱 x) '' {x | IsSlotScheduleFeasible m a x}) v ↔
      IsGLB {ζ : ℝ | ∃ x b O, IsSlotScheduleFeasible m a x ∧
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ} v) ∧
    sInf ((fun x ↦ seqWorstCaseObj τ H d ν 𝒱 x) '' {x | IsSlotScheduleFeasible m a x}) =
      sInf {ζ : ℝ | ∃ x b O, IsSlotScheduleFeasible m a x ∧
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ} :=
  isGLB_iff_and_sInf_eq_of_subset_of_dom
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, seqStartTime τ x d, seqOvertime τ H x d, hx,
      isSlotScheduleRobustEpigraph_seqStartTime hτ hν h𝒱_bdd x⟩)
    (by rintro _ ⟨x, _, _, hx, hepi⟩; exact ⟨seqWorstCaseObj τ H d ν 𝒱 x, ⟨x, hx, rfl⟩,
      seqWorstCaseObj_le_of_isSlotScheduleRobustEpigraph hν h𝒱_ne h𝒱_nonneg hepi⟩)

/-- Exact greatest-lower-bound equivalence between minimizing `seqWorstCaseObj` over feasible slot
schedules and minimizing the robust MILP epigraph `ζ`. -/
theorem isGLB_seqWorstCaseObj_iff_epigraph {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} (hτ : 0 ≤ τ)
    {d : Fin n → ℝ} {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_ne : 𝒱.Nonempty) (h𝒱_nonneg : ∀ w ∈ 𝒱, ∀ c, 0 ≤ w c)
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱)) {v : ℝ} :
    IsGLB ((fun x ↦ seqWorstCaseObj τ H d ν 𝒱 x) '' {x | IsSlotScheduleFeasible m a x}) v ↔
      IsGLB {ζ : ℝ | ∃ x b O, IsSlotScheduleFeasible m a x ∧
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ} v :=
  (seqWorstCaseObj_epigraph_equiv hτ hν h𝒱_ne h𝒱_nonneg h𝒱_bdd).1 v

/-- Exact infimum equality between worst-case minimization and its robust MILP epigraph. -/
theorem sInf_seqWorstCaseObj_eq_epigraph {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} (hτ : 0 ≤ τ)
    {d : Fin n → ℝ} {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_ne : 𝒱.Nonempty) (h𝒱_nonneg : ∀ w ∈ 𝒱, ∀ c, 0 ≤ w c)
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱)) :
    sInf ((fun x ↦ seqWorstCaseObj τ H d ν 𝒱 x) '' {x | IsSlotScheduleFeasible m a x}) =
      sInf {ζ : ℝ | ∃ x b O, IsSlotScheduleFeasible m a x ∧
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ} :=
  (seqWorstCaseObj_epigraph_equiv hτ hν h𝒱_ne h𝒱_nonneg h𝒱_bdd).2

/-- When at least one feasible slot assignment exists, `seqWorstCaseObj` attains its exact global
minimum over both feasible slot schedules and robust MILP epigraph quadruples `(x, b, O, ζ)`. -/
theorem exists_min_seqWorstCaseObj_and_epigraph_eq {m : ℕ} {a : Fin n → ℕ} {τ H : ℝ} (hτ : 0 ≤ τ)
    {d : Fin n → ℝ} {ν : Fin 3 → ℝ} (hν : ∀ c, 0 < ν c) {𝒱 : Set (Fin 3 → ℝ)}
    (h𝒱_ne : 𝒱.Nonempty) (h𝒱_nonneg : ∀ w ∈ 𝒱, ∀ c, 0 ≤ w c)
    (h𝒱_bdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' 𝒱))
    (hX : ∃ x, IsSlotScheduleFeasible m a x) :
    ∃ x₀, IsSlotScheduleFeasible m a x₀ ∧
      (∀ x, IsSlotScheduleFeasible m a x →
        seqWorstCaseObj τ H d ν 𝒱 x₀ ≤ seqWorstCaseObj τ H d ν 𝒱 x) ∧
      (∀ x b O ζ, IsSlotScheduleFeasible m a x →
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ →
        seqWorstCaseObj τ H d ν 𝒱 x₀ ≤ ζ) ∧
      sInf ((fun x ↦ seqWorstCaseObj τ H d ν 𝒱 x) '' {x | IsSlotScheduleFeasible m a x}) =
        seqWorstCaseObj τ H d ν 𝒱 x₀ ∧
      sInf {ζ : ℝ | ∃ x b O, IsSlotScheduleFeasible m a x ∧
        IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ} =
        seqWorstCaseObj τ H d ν 𝒱 x₀ := by
  obtain ⟨x₀, hx₀, hmin, hsInf⟩ := exists_min_of_finite_nonempty
    (finite_isSlotScheduleFeasible m a) hX (seqWorstCaseObj τ H d ν 𝒱)
  exact ⟨x₀, hx₀, hmin, fun x b O ζ hx hepi ↦
    (hmin x hx).trans (seqWorstCaseObj_le_of_isSlotScheduleRobustEpigraph hν h𝒱_ne h𝒱_nonneg hepi),
    hsInf, by rw [← sInf_seqWorstCaseObj_eq_epigraph hτ hν h𝒱_ne h𝒱_nonneg h𝒱_bdd, hsInf]⟩

end NeZeroLP

/-- For `n + 1` jobs, LP feasibility written via `Fin.castSucc`, `Fin.succ`, and `Fin.last`. -/
theorem isSlotScheduleLP_succ_iff {n : ℕ} (τ : ℝ) (d : Fin (n + 1) → ℝ) (H : ℝ)
    (x : Fin (n + 1) → ℕ) (b : Fin (n + 1) → ℝ) (O : ℝ) :
    IsSlotScheduleLP τ d H x b O ↔
      (∀ p, slotTime τ x p ≤ b p) ∧
        (∀ p : Fin n, b p.castSucc + d p.castSucc ≤ b p.succ) ∧
        b (Fin.last n) + d (Fin.last n) - H ≤ O ∧ 0 ≤ O := by
  rw [isSlotScheduleLP_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h p ↦ h p.val (Nat.succ_lt_succ p.isLt), fun h k hk ↦ h ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩

/-- `Fin (n + 1)` form of the LP upper bound on total server idle time. -/
theorem sum_seqIdleTime_le_of_isSlotScheduleLP_succ {n : ℕ} {τ : ℝ} {d : Fin (n + 1) → ℝ} {H : ℝ}
    {x : Fin (n + 1) → ℕ} {b : Fin (n + 1) → ℝ} {O : ℝ} (h : IsSlotScheduleLP τ d H x b O) :
    ∑ p, seqIdleTime τ x d p ≤ b (Fin.last n) - ∑ p : Fin n, d p.castSucc := by
  rw [sum_seqIdleTime_succ_eq]
  exact sub_le_sub_right (seqStartTime_le_of_isSlotScheduleLP h (Fin.last n)) _

end MILPEquivalence

/-! ### Non-vacuity and sharpness witnesses on `n = 2, m = 3` -/

section Witnesses

private def witnessX : Fin 2 → ℕ := fun p ↦ if p = 0 then 1 else 2

private def witnessD : Fin 2 → ℝ := fun p ↦ if p = 0 then 3 else 2

private lemma witness_fin2_eval :
    seqStartTime 2 witnessX witnessD 0 = 2 ∧ seqStartTime 2 witnessX witnessD 1 = 5 ∧
      ∑ p, seqWaitTime 2 witnessX witnessD p = 1 ∧ ∑ p, seqIdleTime 2 witnessX witnessD p = 2 ∧
      seqOvertime 2 6 witnessX witnessD = 1 := by
  have hs0 : seqStartTime 2 witnessX witnessD 0 = 2 := by simp [witnessX]
  have hs1 : seqStartTime 2 witnessX witnessD 1 = 5 := by
    change seqStartTime 2 witnessX witnessD ⟨1, by decide⟩ = 5; rw [seqStartTime_succ]
    have h0 : seqStartTime 2 witnessX witnessD ⟨0, by decide⟩ = 2 := hs0
    rw [h0]; norm_num [witnessX, witnessD]
  refine ⟨hs0, hs1, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp only [seqWaitTime_apply, hs0, hs1]; norm_num [witnessX]
  · rw [Fin.sum_univ_two, seqIdleTime_zero]
    change slotTime 2 witnessX 0 + seqIdleTime 2 witnessX witnessD ⟨1, by decide⟩ = 2
    rw [seqIdleTime_succ]
    have h0 : seqStartTime 2 witnessX witnessD ⟨0, by decide⟩ = 2 := hs0
    have h1 : seqStartTime 2 witnessX witnessD ⟨1, by decide⟩ = 5 := hs1
    rw [h0, h1]; norm_num [witnessX, witnessD]
  · rw [seqOvertime_eq, seqMakespan_eq_last]
    have h1 : seqStartTime 2 witnessX witnessD (Fin.last 1) = 5 := hs1
    rw [h1]; norm_num [witnessD]

/-- Positive witness for `Scheduling.IsSlotScheduleFeasible` on `n = 2` jobs and `m = 3` slots. -/
theorem exists_isSlotScheduleFeasible_fin2 : ∃ (a x : Fin 2 → ℕ), IsSlotScheduleFeasible 3 a x :=
  ⟨fun p ↦ if p = 0 then 0 else 1, witnessX, fun p ↦ by fin_cases p <;> simp [witnessX],
    fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all [witnessX]⟩

/-- Negative witness for `Scheduling.IsSlotScheduleFeasible` on `n = 2` jobs and `m = 3` slots:
a slot assignment respecting `a p ≤ x p < 3` that violates strict monotonicity. -/
theorem exists_not_isSlotScheduleFeasible_fin2 :
    ∃ (a x : Fin 2 → ℕ), (∀ p, a p ≤ x p ∧ x p < 3) ∧ ¬ IsSlotScheduleFeasible 3 a x :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp, fun h ↦ lt_irrefl 1 (h.2 (by decide : (0 : Fin 2) < 1))⟩

/-- Positive witness for `Scheduling.IsSlotScheduleLP` on `n = 2, m = 3` exhibiting simultaneously
strictly positive total wait, total idle, and overtime, with strict slack `seqStartTime < b` and
`seqOvertime < O`. -/
theorem exists_isSlotScheduleLP_strict_slack_fin2 :
    ∃ (a x : Fin 2 → ℕ) (d b : Fin 2 → ℝ) (τ H O : ℝ),
      IsSlotScheduleFeasible 3 a x ∧ IsSlotScheduleLP τ d H x b O ∧
      0 < ∑ p, seqWaitTime τ x d p ∧ 0 < ∑ p, seqIdleTime τ x d p ∧
      0 < seqOvertime τ H x d ∧ (∀ p, seqStartTime τ x d p < b p) ∧
      seqOvertime τ H x d < O := by
  let a : Fin 2 → ℕ := fun p ↦ if p = 0 then 0 else 1
  let b : Fin 2 → ℝ := fun p ↦ if p = 0 then 3 else 6
  obtain ⟨hs0, hs1, hwait, hidle, hover⟩ := witness_fin2_eval
  have hx : IsSlotScheduleFeasible 3 a witnessX :=
    ⟨fun p ↦ by fin_cases p <;> simp [a, witnessX],
      fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all [witnessX]⟩
  have hlp : IsSlotScheduleLP 2 witnessD 6 witnessX b 3 := by
    rw [isSlotScheduleLP_succ_iff]
    exact ⟨fun p ↦ by fin_cases p <;> norm_num [witnessX, b],
      fun p ↦ by fin_cases p; norm_num [witnessD, b], by norm_num [witnessD, b], by norm_num⟩
  refine ⟨a, witnessX, witnessD, b, 2, 6, 3, hx, hlp, by linarith, by linarith, by linarith,
    fun p ↦ ?_, by linarith⟩
  fin_cases p
  · change seqStartTime 2 witnessX witnessD 0 < b 0; rw [hs0]; norm_num [b]
  · change seqStartTime 2 witnessX witnessD 1 < b 1; rw [hs1]; norm_num [b]

/-- Negative witness for `Scheduling.IsSlotScheduleLP` on `n = 2` jobs violating `b 0 + d 0 ≤ b 1`.
-/
theorem exists_not_isSlotScheduleLP_fin2 :
    ∃ (x : Fin 2 → ℕ) (d b : Fin 2 → ℝ) (τ H O : ℝ),
      (∀ p, slotTime τ x p ≤ b p) ∧ 0 ≤ O ∧ ¬ IsSlotScheduleLP τ d H x b O := by
  let b : Fin 2 → ℝ := fun p ↦ if p = 0 then 2 else 4
  refine ⟨witnessX, witnessD, b, 2, 6, 1, fun p ↦ by fin_cases p <;> norm_num [witnessX, b],
    by norm_num, fun h ↦ ?_⟩
  have hprec := h.2.1 0 (by decide); norm_num [witnessD, b] at hprec

/-- Positive witness for `Scheduling.IsSlotScheduleRobustEpigraph` on `n = 2` jobs. -/
theorem exists_isSlotScheduleRobustEpigraph_fin2 :
    ∃ (x : Fin 2 → ℕ) (d b : Fin 2 → ℝ) (ν : Fin 3 → ℝ) (𝒱 : Set (Fin 3 → ℝ)) (τ H O ζ : ℝ),
      𝒱.Nonempty ∧ (∀ c, 0 < ν c) ∧ IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ := by
  have hν : ∀ c : Fin 3, 0 < (1 : ℝ) := fun _ ↦ by norm_num
  have hbdd : ∀ c, BddAbove ((fun w : Fin 3 → ℝ ↦ w c) '' ({fun _ ↦ 1} : Set (Fin 3 → ℝ))) :=
    fun _ ↦ ⟨1, by rintro _ ⟨_, rfl, rfl⟩; exact le_rfl⟩
  exact ⟨witnessX, witnessD, seqStartTime 2 witnessX witnessD, fun _ ↦ 1, {fun _ ↦ 1}, 2, 6,
    seqOvertime 2 6 witnessX witnessD, seqWorstCaseObj 2 6 witnessD (fun _ ↦ 1) {fun _ ↦ 1}
      witnessX, ⟨fun _ ↦ 1, rfl⟩, hν,
    isSlotScheduleRobustEpigraph_seqStartTime (by norm_num) hν hbdd witnessX⟩

/-- Negative witness for `Scheduling.IsSlotScheduleRobustEpigraph` on `n = 2` jobs: an LP-feasible
triple `(x, b, O)` paired with an epigraph bound `ζ` strictly smaller than the LP objective. -/
theorem exists_not_isSlotScheduleRobustEpigraph_fin2 :
    ∃ (x : Fin 2 → ℕ) (d b : Fin 2 → ℝ) (ν : Fin 3 → ℝ) (𝒱 : Set (Fin 3 → ℝ)) (τ H O ζ : ℝ),
      𝒱.Nonempty ∧ IsSlotScheduleLP τ d H x b O ∧
      ¬ IsSlotScheduleRobustEpigraph τ H d ν 𝒱 x b O ζ := by
  refine ⟨witnessX, witnessD, seqStartTime 2 witnessX witnessD, fun _ ↦ 1, {fun _ ↦ 1}, 2, 6,
    seqOvertime 2 6 witnessX witnessD, 0, ⟨fun _ ↦ 1, rfl⟩,
    isSlotScheduleLP_seqStartTime 2 witnessD 6 witnessX, fun h ↦ ?_⟩
  obtain ⟨_, _, hwait, hidle, hover⟩ := witness_fin2_eval
  have hle := h.2 (fun _ ↦ 1) rfl
  rw [seqLPWeightedObj_seqStartTime, seqWeightedObj_apply, hwait, hidle, hover] at hle
  norm_num at hle

end Witnesses

end Scheduling

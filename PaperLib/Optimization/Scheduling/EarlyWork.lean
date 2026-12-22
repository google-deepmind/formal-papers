module

public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs

/-!
# Parallel-Machine Early Work Scheduling with a Common Due Date

Foundational theory for non-preemptive early work maximization on parallel machines with a common
due date `d` (`P \mid d_j = d \mid \max(X)`): single-job early work
`Scheduling.earlyWork d C p = min p (max 0 (d - (C - p)))`, cumulative early work along a
non-preemptive single-machine job sequence without idle time, equivalence between the sum of
per-job early works on a machine and the capped machine load `min (makespan p π) d`, total early
work `Scheduling.parallelEarlyWork` across a finite parallel machine system, and the fundamental
upper bound `min (∑ j, p j) (Fintype.card M • d)`.

## Main declarations

- **Single-job early work**: `Scheduling.earlyWork`, `Scheduling.earlyWork_def`,
  `Scheduling.earlyWork_apply`, `Scheduling.earlyWork_eq_proc_of_le`,
  `Scheduling.earlyWork_eq_sub_of_lt_of_lt`, `Scheduling.earlyWork_eq_zero_of_le`,
  `Scheduling.earlyWork_nonneg`, `Scheduling.earlyWork_le_proc`, and
  `Scheduling.earlyWork_le_max_sub`.
- **Single-machine sequence early work**: `Scheduling.sequenceEarlyWorkAux`,
  `Scheduling.sequenceEarlyWork`, `Scheduling.sequenceEarlyWorkAux_nil`,
  `Scheduling.sequenceEarlyWorkAux_cons`, `Scheduling.sequenceEarlyWork_def`,
  `Scheduling.sequenceEarlyWork_nil`, `Scheduling.sequenceEarlyWork_cons`,
  `Scheduling.sequenceEarlyWorkAux_eq_min_makespanAux_sub`, and
  `Scheduling.sequenceEarlyWork_eq_min_makespan`.
- **Parallel-machine total early work**: `Scheduling.parallelEarlyWork`,
  `Scheduling.parallelEarlyWork_def`, `Scheduling.parallelEarlyWork_apply`,
  `Scheduling.parallelEarlyWork_nonneg`, `Scheduling.parallelEarlyWork_le_sum`,
  `Scheduling.parallelEarlyWork_le_card_nsmul`, and
  `Scheduling.parallelEarlyWork_le_min_sum_card_nsmul`.

## References

* Man Xiao, Xiaoqiao Liu, Weidong Li, Xin Chen, Malgorzata Sterna, et al., *Online and
  semi-online scheduling on two hierarchical machines with a common due date to maximize the
  total early work*, arXiv:2209.08704 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Scheduling

/-! ### Single-job early work -/

section SingleJob

variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- The early work `min p (max 0 (d - (C - p)))` of a job with processing requirement `p`,
completion time `C`, and common due date `d`. -/
def earlyWork (d C p : R) : R :=
  min p (max 0 (d - (C - p)))

lemma earlyWork_def (d C p : R) : earlyWork d C p = min p (max 0 (d - (C - p))) := by
  simp [earlyWork]

lemma earlyWork_apply (d C p : R) : earlyWork d C p = min p (max 0 (d - (C - p))) := by
  simp [earlyWork]

/-- Single-job early work is nonnegative whenever `0 ≤ p`. -/
theorem earlyWork_nonneg {d C p : R} (hp : 0 ≤ p) : 0 ≤ earlyWork d C p := by
  rw [earlyWork_apply]
  exact le_min hp (le_max_left 0 _)

/-- Single-job early work never exceeds the job's processing requirement `p`. -/
theorem earlyWork_le_proc (d C p : R) : earlyWork d C p ≤ p := by
  rw [earlyWork_apply]
  exact min_le_left p _

/-- Single-job early work never exceeds `max 0 (d - (C - p))`. -/
theorem earlyWork_le_max_sub (d C p : R) : earlyWork d C p ≤ max 0 (d - (C - p)) := by
  rw [earlyWork_apply]
  exact min_le_right p _

section Ordered

variable [IsOrderedAddMonoid R]

/-- A job completing on or before the due date `d` (`C ≤ d`) is totally early, so its early work
equals `p`. -/
theorem earlyWork_eq_proc_of_le {d C p : R} (hC : C ≤ d) :
    earlyWork d C p = p := by
  rw [earlyWork_apply]
  have h1 : p ≤ d - (C - p) := by
    have : C - p ≤ d - p := sub_le_sub_right hC p
    have h2 := sub_le_sub_left this d
    simpa [sub_sub_cancel] using h2
  exact min_eq_left (h1.trans (le_max_right 0 _))

/-- A job starting before `d` (`C - p < d`) and finishing after `d` (`d < C`) is partially early
with early work `d - (C - p)`. -/
theorem earlyWork_eq_sub_of_lt_of_lt {d C p : R} (hstart : C - p < d) (hend : d < C) :
    earlyWork d C p = d - (C - p) := by
  rw [earlyWork_apply]
  have hpos : 0 ≤ d - (C - p) := sub_nonneg.mpr hstart.le
  have hle : d - (C - p) ≤ p := by
    have h1 := sub_lt_sub_right hend p
    have h2 := sub_lt_sub_left h1 d
    simpa [sub_sub_cancel] using h2.le
  rw [max_eq_right hpos, min_eq_right hle]

/-- A job starting at or after the due date (`d ≤ C - p`) with `0 ≤ p` is totally late, so its
early work is `0`. -/
theorem earlyWork_eq_zero_of_le {d C p : R} (hstart : d ≤ C - p) (hp : 0 ≤ p) :
    earlyWork d C p = 0 := by
  rw [earlyWork_apply, max_eq_left (sub_nonpos.mpr hstart), min_eq_right hp]

end Ordered

end SingleJob

/-! ### Single-machine sequence early work -/

section Sequence

variable {J R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Cumulative early work of a job list `π` scheduled non-preemptively without idle time starting
at time `t` under common due date `d`. -/
def sequenceEarlyWorkAux (d : R) (p : J → R) (t : R) : List J → R
  | [] => 0
  | j :: js => earlyWork d (t + p j) (p j) + sequenceEarlyWorkAux d p (t + p j) js

/-- Total early work of a job list `π` scheduled non-preemptively without idle time starting at
time `0` under common due date `d`. -/
def sequenceEarlyWork (d : R) (p : J → R) (π : List J) : R :=
  sequenceEarlyWorkAux d p 0 π

@[simp, grind =]
lemma sequenceEarlyWorkAux_nil (d : R) (p : J → R) (t : R) :
    sequenceEarlyWorkAux d p t [] = 0 := by
  simp [sequenceEarlyWorkAux]

@[simp, grind =]
lemma sequenceEarlyWorkAux_cons (d : R) (p : J → R) (t : R) (j : J) (js : List J) :
    sequenceEarlyWorkAux d p t (j :: js) =
      earlyWork d (t + p j) (p j) + sequenceEarlyWorkAux d p (t + p j) js := by
  simp [sequenceEarlyWorkAux]

lemma sequenceEarlyWork_def (d : R) (p : J → R) (π : List J) :
    sequenceEarlyWork d p π = sequenceEarlyWorkAux d p 0 π := by
  simp [sequenceEarlyWork]

@[simp, grind =]
lemma sequenceEarlyWork_nil (d : R) (p : J → R) :
    sequenceEarlyWork d p [] = 0 := by
  simp [sequenceEarlyWork]

@[simp, grind =]
lemma sequenceEarlyWork_cons (d : R) (p : J → R) (j : J) (js : List J) :
    sequenceEarlyWork d p (j :: js) =
      earlyWork d (p j) (p j) + sequenceEarlyWorkAux d p (p j) js := by
  simp [sequenceEarlyWork]

section Ordered

variable [IsOrderedAddMonoid R]

private lemma earlyWork_step_eq_min_sub {d t q : R} (hq : 0 ≤ q) :
    earlyWork d (t + q) q = min (t + q) d - min t d := by
  by_cases h1 : t + q ≤ d
  · have ht : t ≤ d := (le_add_of_nonneg_right hq).trans h1
    rw [earlyWork_eq_proc_of_le h1, min_eq_left h1, min_eq_left ht, add_sub_cancel_left]
  · rw [not_le] at h1
    by_cases h2 : t < d
    · have hstart : (t + q) - q < d := by simpa [add_sub_cancel_right] using h2
      rw [earlyWork_eq_sub_of_lt_of_lt hstart h1, add_sub_cancel_right,
        min_eq_right h1.le, min_eq_left h2.le]
    · rw [not_lt] at h2
      have hstart : d ≤ (t + q) - q := by simpa [add_sub_cancel_right] using h2
      have htq : d ≤ t + q := h1.le
      rw [earlyWork_eq_zero_of_le hstart hq, min_eq_right htq, min_eq_right h2, sub_self]

/-- Cumulative early work starting at `t` telescopes to the difference of capped makespans. -/
theorem sequenceEarlyWorkAux_eq_min_makespanAux_sub (d : R) (p : J → R) (t : R) (π : List J)
    (hp : ∀ j ∈ π, 0 ≤ p j) :
    sequenceEarlyWorkAux d p t π = min (makespanAux p t π) d - min t d := by
  induction π generalizing t with
  | nil =>
    rw [sequenceEarlyWorkAux_nil, makespanAux_nil, sub_self]
  | cons j js ih =>
    have hj : 0 ≤ p j := hp j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ p k := fun k hk ↦ hp k (List.mem_cons_of_mem j hk)
    rw [sequenceEarlyWorkAux_cons, makespanAux_cons, earlyWork_step_eq_min_sub hj, ih _ hjs,
      sub_add_sub_cancel']

/-- On a single machine without idle time starting at `0` (`0 ≤ d`), the sum of per-job early
works equals `min (makespan p π) d`. -/
theorem sequenceEarlyWork_eq_min_makespan {d : R} (hd : 0 ≤ d) (p : J → R) (π : List J)
    (hp : ∀ j ∈ π, 0 ≤ p j) :
    sequenceEarlyWork d p π = min (makespan p π) d := by
  rw [sequenceEarlyWork_def, makespan_def, sequenceEarlyWorkAux_eq_min_makespanAux_sub d p 0 π hp,
    min_eq_left hd, sub_zero]

end Ordered

end Sequence

/-! ### Parallel-machine total early work -/

section Parallel

variable {J M R : Type*} [AddCommMonoid R] [LinearOrder R] [Fintype M] [Fintype J]
  [DecidableEq M]

/-- Total early work of a job-to-machine assignment `φ : J → M` under common due date `d`,
expressed as the sum of capped machine loads `∑ i : M, min (∑ j with φ j = i, p j) d`. -/
def parallelEarlyWork (d : R) (p : J → R) (φ : J → M) : R :=
  ∑ i : M, min (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) d

lemma parallelEarlyWork_def (d : R) (p : J → R) (φ : J → M) :
    parallelEarlyWork d p φ =
      ∑ i : M, min (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) d := by
  simp [parallelEarlyWork]

lemma parallelEarlyWork_apply (d : R) (p : J → R) (φ : J → M) :
    parallelEarlyWork d p φ =
      ∑ i : M, min (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) d := by
  simp [parallelEarlyWork]

section Ordered

variable [IsOrderedAddMonoid R]

/-- Total parallel-machine early work is nonnegative when `0 ≤ d` and `0 ≤ p j` for all `j`. -/
theorem parallelEarlyWork_nonneg {d : R} (hd : 0 ≤ d) {p : J → R} (hp : ∀ j, 0 ≤ p j)
    (φ : J → M) : 0 ≤ parallelEarlyWork d p φ := by
  rw [parallelEarlyWork_apply]
  refine Finset.sum_nonneg fun i _ ↦ le_min ?_ hd
  exact Finset.sum_nonneg fun j _ ↦ hp j

/-- Total parallel-machine early work never exceeds total processing time `∑ j, p j`. -/
theorem parallelEarlyWork_le_sum (d : R) (p : J → R) (φ : J → M) :
    parallelEarlyWork d p φ ≤ ∑ j : J, p j := by
  rw [parallelEarlyWork_apply]
  calc
    ∑ i : M, min (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) d
      ≤ ∑ i : M, ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j := by
        refine Finset.sum_le_sum fun i _ ↦ min_le_left _ _
    _ = ∑ j : J, p j := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]

/-- Total parallel-machine early work never exceeds `Fintype.card M • d`. -/
theorem parallelEarlyWork_le_card_nsmul (d : R) (p : J → R) (φ : J → M) :
    parallelEarlyWork d p φ ≤ Fintype.card M • d := by
  rw [parallelEarlyWork_apply]
  calc
    ∑ i : M, min (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) d
      ≤ ∑ _i : M, d := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = Fintype.card M • d := by simp

/-- Fundamental upper bound: total parallel-machine early work is bounded above by
`min (∑ j, p j) (Fintype.card M • d)`. -/
theorem parallelEarlyWork_le_min_sum_card_nsmul (d : R) (p : J → R) (φ : J → M) :
    parallelEarlyWork d p φ ≤ min (∑ j : J, p j) (Fintype.card M • d) :=
  le_min (parallelEarlyWork_le_sum d p φ) (parallelEarlyWork_le_card_nsmul d p φ)

end Ordered

end Parallel

end Scheduling

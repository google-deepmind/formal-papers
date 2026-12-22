module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Continuous-Time Preemptive Single-Machine Schedules and Non-Intersecting Optima

Reusable foundation for deterministic preemptive single-machine scheduling
($1 \mid \mathrm{pmtn}; r_j; p_j \mid \gamma$):

- **Piecewise-constant preemptive schedules**: `PreemptiveSlot`, `PreemptiveSchedule` (finite
  ordered list of pairwise non-overlapping half-open execution intervals `[start, stop)`),
  `activeJob`, `procTime`, `completionTime`, `IsPreemptiveFeasible`, `OnlyIntegerPreemptions`,
  `Intersects`, `AreIntersecting`, and `IsOptimalPreemptiveSchedule`.
- **No-intersecting-jobs theorem and nested-interval corollary**: for any componentwise strictly
  increasing completion-time objective, every optimal schedule has no pair of intersecting jobs
  (`not_areIntersecting_of_isOptimalPreemptiveSchedule`), and any job executed between two points of
  another is executed entirely between them (`fully_processed_between_of_intersects`).
- **Discrete unit-slot schedules**: conversion `ofUnitList` from `List (Option J)` (and `Fin T → J`)
  to `PreemptiveSchedule J`, preserving feasibility, processing times, completion times, and
  intersections, with automatic `OnlyIntegerPreemptions`.
- **Non-vacuity and sharpness witnesses**: concrete schedules on `Fin 3` exhibiting feasibility,
  intersection, and unit-time preemption.

## Main declarations

- `PreemptiveScheduling.PreemptiveSlot`, `PreemptiveScheduling.PreemptiveSchedule`.
- `PreemptiveScheduling.PreemptiveSchedule.activeJob`,
  `PreemptiveScheduling.PreemptiveSchedule.procTime`,
  `PreemptiveScheduling.PreemptiveSchedule.completionTime`.
- `PreemptiveScheduling.IsPreemptiveFeasible`, `PreemptiveScheduling.OnlyIntegerPreemptions`,
  `PreemptiveScheduling.Intersects`, `PreemptiveScheduling.AreIntersecting`,
  `PreemptiveScheduling.StrictMonoCoord`, `PreemptiveScheduling.IsOptimalPreemptiveSchedule`.
- `PreemptiveScheduling.not_areIntersecting_of_isOptimalPreemptiveSchedule`,
  `PreemptiveScheduling.fully_processed_between_of_intersects`.
- `PreemptiveScheduling.ofUnitList`, `PreemptiveScheduling.ofNoIdleMap`,
  `PreemptiveScheduling.unitCompletionSlot`.

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PreemptiveScheduling

/-! ### Continuous-time preemptive schedules -/

section ScheduleDefs

/-- A single contiguous execution slot `[start, stop)` assigned to job `job`. -/
@[ext]
structure PreemptiveSlot (J : Type*) where
  /-- Left endpoint (inclusive) of the execution interval. -/
  start : ℝ
  /-- Right endpoint (exclusive) of the execution interval. -/
  stop : ℝ
  /-- Job executing during `[start, stop)`. -/
  job : J
  /-- Strict positivity of slot duration. -/
  lt : start < stop

/-- Duration `s.stop - s.start` of a preemptive execution slot. -/
def PreemptiveSlot.duration {J : Type*} (s : PreemptiveSlot J) : ℝ :=
  s.stop - s.start

lemma PreemptiveSlot.duration_def {J : Type*} (s : PreemptiveSlot J) :
    s.duration = s.stop - s.start := rfl

@[simp, grind =]
lemma PreemptiveSlot.duration_apply {J : Type*} (s : PreemptiveSlot J) :
    s.duration = s.stop - s.start := rfl

/-- Strict positivity of a slot's duration. -/
theorem PreemptiveSlot.duration_pos {J : Type*} (s : PreemptiveSlot J) :
    0 < s.duration :=
  sub_pos.mpr s.lt

/-- A piecewise-constant preemptive single-machine schedule represented as a chronologically
ordered list of pairwise non-overlapping half-open execution slots. -/
@[ext]
structure PreemptiveSchedule (J : Type*) where
  /-- Ordered list of execution slots. -/
  slots : List (PreemptiveSlot J)
  /-- Chronological non-overlapping invariant `s₁.stop ≤ s₂.start`. -/
  pairwise_disjoint : slots.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)

variable {J : Type*}

/-- Active job executing at time `t : ℝ` in `S`, or `none` if the machine is idle at `t`. -/
noncomputable def PreemptiveSchedule.activeJob (S : PreemptiveSchedule J) (t : ℝ) : Option J :=
  (S.slots.find? fun s ↦ @decide (s.start ≤ t ∧ t < s.stop) (Classical.propDecidable _)).map
    PreemptiveSlot.job

lemma PreemptiveSchedule.activeJob_def (S : PreemptiveSchedule J) (t : ℝ) :
    S.activeJob t =
      (S.slots.find? fun s ↦ @decide (s.start ≤ t ∧ t < s.stop) (Classical.propDecidable _)).map
        PreemptiveSlot.job := rfl

private lemma pairwise_rel_of_mem_of_ne {α : Type*} {R : α → α → Prop} {L : List α}
    (hpw : L.Pairwise R) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hpw.1 b hb')
    · exact Or.inr (hpw.1 a ha')
    · exact ih hpw.2 ha' hb'

private lemma activeJob_eq_some_iff_aux {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) (t : ℝ) (j : J) :
    ((L.find? fun s ↦ @decide (s.start ≤ t ∧ t < s.stop) (Classical.propDecidable _)).map
        PreemptiveSlot.job = some j) ↔
      ∃ s ∈ L, s.job = j ∧ s.start ≤ t ∧ t < s.stop := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.find?_cons]
    by_cases ha : a.start ≤ t ∧ t < a.stop
    · have hd : @decide (a.start ≤ t ∧ t < a.stop) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ha
      rw [hd]
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro h; exact ⟨a, List.mem_cons_self, h, ha⟩
      · rintro ⟨s, hs, hjob, hst, hsp⟩
        rcases List.mem_cons.mp hs with rfl | hsL
        · exact hjob
        · exfalso; have := hpw.1 s hsL; linarith
    · have hd : @decide (a.start ≤ t ∧ t < a.stop) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) ha
      rw [hd]
      rw [ih hpw.2]
      constructor
      · rintro ⟨s, hs, hjob, hst, hsp⟩; exact ⟨s, List.mem_cons_of_mem a hs, hjob, hst, hsp⟩
      · rintro ⟨s, hs, hjob, hst, hsp⟩
        rcases List.mem_cons.mp hs with rfl | hsL
        · exact absurd ⟨hst, hsp⟩ ha
        · exact ⟨s, hsL, hjob, hst, hsp⟩

/-- Characterization of `S.activeJob t = some j`: `t` lies in `[s.start, s.stop)` for a slot
`s ∈ S.slots` with `s.job = j`. -/
@[simp, grind =]
theorem PreemptiveSchedule.activeJob_eq_some_iff (S : PreemptiveSchedule J) (t : ℝ) (j : J) :
    S.activeJob t = some j ↔ ∃ s ∈ S.slots, s.job = j ∧ s.start ≤ t ∧ t < s.stop :=
  activeJob_eq_some_iff_aux S.pairwise_disjoint t j

/-- Characterization of idle time `S.activeJob t = none`: no slot of `S` covers `t`. -/
@[simp, grind =]
theorem PreemptiveSchedule.activeJob_eq_none_iff (S : PreemptiveSchedule J) (t : ℝ) :
    S.activeJob t = none ↔ ∀ s ∈ S.slots, ¬ (s.start ≤ t ∧ t < s.stop) := by
  constructor
  · intro hnone s hs hcov
    have hsome : S.activeJob t = some s.job :=
      (S.activeJob_eq_some_iff t s.job).mpr ⟨s, hs, rfl, hcov⟩
    rw [hnone] at hsome
    simp at hsome
  · intro hnocov
    cases h : S.activeJob t with
    | none => rfl
    | some j =>
      obtain ⟨s, hs, _, hcov⟩ := (S.activeJob_eq_some_iff t j).mp h
      exact absurd hcov (hnocov s hs)

/-- Any two slots covering the same time `t` in `S` must be equal. -/
theorem PreemptiveSchedule.eq_of_mem_of_le_lt (S : PreemptiveSchedule J)
    {s₁ s₂ : PreemptiveSlot J} (h₁ : s₁ ∈ S.slots) (h₂ : s₂ ∈ S.slots)
    {t : ℝ} (ht₁ : s₁.start ≤ t ∧ t < s₁.stop) (ht₂ : s₂.start ≤ t ∧ t < s₂.stop) :
    s₁ = s₂ := by
  by_contra hne
  rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint h₁ h₂ hne with h12 | h21 <;> linarith

/-- Total processing time allocated to job `j` by `S`. -/
noncomputable def PreemptiveSchedule.procTime (S : PreemptiveSchedule J) (j : J) : ℝ :=
  (S.slots.map fun s ↦ @ite _ (s.job = j) (Classical.propDecidable _) s.duration 0).sum

lemma PreemptiveSchedule.procTime_def (S : PreemptiveSchedule J) (j : J) :
    S.procTime j =
      (S.slots.map fun s ↦ @ite _ (s.job = j) (Classical.propDecidable _) s.duration 0).sum :=
  rfl

/-- Total processing time is always nonnegative. -/
theorem PreemptiveSchedule.procTime_nonneg (S : PreemptiveSchedule J) (j : J) :
    0 ≤ S.procTime j := by
  classical
  rw [PreemptiveSchedule.procTime_def]
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  split_ifs
  · exact s.duration_pos.le
  · exact le_rfl

/-- If `0 < S.procTime j`, then `S.slots` contains at least one slot assigned to `j`. -/
theorem PreemptiveSchedule.exists_slot_of_procTime_pos {S : PreemptiveSchedule J} {j : J}
    (hpos : 0 < S.procTime j) : ∃ s ∈ S.slots, s.job = j := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : S.procTime j = 0 := by
    rw [PreemptiveSchedule.procTime_def]
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    simp [hnone s hs]
  linarith

/-- Completion time of job `j` under `S`, defined as the right endpoint of the final slot
assigned to `j` (or `0` if `j` never executes). -/
noncomputable def PreemptiveSchedule.completionTime (S : PreemptiveSchedule J) (j : J) : ℝ :=
  ((S.slots.filter fun s ↦ @decide (s.job = j) (Classical.propDecidable _)).getLast?).elim 0
    PreemptiveSlot.stop

lemma PreemptiveSchedule.completionTime_def (S : PreemptiveSchedule J) (j : J) :
    S.completionTime j =
      ((S.slots.filter fun s ↦ @decide (s.job = j) (Classical.propDecidable _)).getLast?).elim 0
        PreemptiveSlot.stop := rfl

private lemma getLast?_filter_spec {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) (j : J)
    (hex : ∃ s ∈ L, s.job = j) :
    ∃ s_last ∈ L, s_last.job = j ∧
      ((L.filter fun s ↦ @decide (s.job = j) (Classical.propDecidable _)).getLast?).elim 0
        PreemptiveSlot.stop = s_last.stop ∧
      ∀ s ∈ L, s.job = j → s.stop ≤ s_last.stop := by
  classical
  let flt := L.filter fun s ↦ @decide (s.job = j) (Classical.propDecidable _)
  have hne : flt ≠ [] := by
    intro hemp
    rcases hex with ⟨s, hs, hjob⟩
    have hmem : s ∈ flt :=
      List.mem_filter.mpr ⟨hs, @decide_eq_true _ (Classical.propDecidable _) hjob⟩
    rw [hemp] at hmem
    simp at hmem
  have hlast_mem : flt.getLast hne ∈ flt := List.getLast_mem hne
  have hgetLast? : flt.getLast? = some (flt.getLast hne) := List.getLast?_eq_some_getLast hne
  have hpw_flt : flt.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start) := hpw.filter _
  refine ⟨flt.getLast hne, (List.mem_filter.mp hlast_mem).1,
    @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hlast_mem).2,
    ?_, fun s hs hjob ↦ ?_⟩
  · change (flt.getLast?).elim 0 PreemptiveSlot.stop = (flt.getLast hne).stop
    rw [hgetLast?]
    rfl
  · have hs_flt : s ∈ flt :=
      List.mem_filter.mpr ⟨hs, @decide_eq_true _ (Classical.propDecidable _) hjob⟩
    by_cases heq : s = flt.getLast hne
    · rw [heq]
    · have hdl := List.dropLast_append_getLast hne
      have hs_dl : s ∈ flt.dropLast := by
        rw [← hdl] at hs_flt
        rcases List.mem_append.mp hs_flt with h1 | h2
        · exact h1
        · exact absurd (List.mem_singleton.mp h2) heq
      rw [← hdl, List.pairwise_append] at hpw_flt
      exact (hpw_flt.2.2 s hs_dl (flt.getLast hne) (List.mem_singleton.mpr rfl)).trans
        (flt.getLast hne).lt.le

/-- When `0 < S.procTime j`, there is a slot `s_last ∈ S.slots` with `s_last.job = j`,
`S.completionTime j = s_last.stop`, and `s.stop ≤ S.completionTime j` for every slot `s` of `j`. -/
theorem PreemptiveSchedule.exists_last_slot_of_procTime_pos {S : PreemptiveSchedule J} {j : J}
    (hpos : 0 < S.procTime j) :
    ∃ s_last ∈ S.slots, s_last.job = j ∧ S.completionTime j = s_last.stop ∧
      ∀ s ∈ S.slots, s.job = j → s.stop ≤ S.completionTime j := by
  obtain ⟨s_last, hs, hjob, hct, hle⟩ :=
    getLast?_filter_spec S.pairwise_disjoint j (S.exists_slot_of_procTime_pos hpos)
  refine ⟨s_last, hs, hjob, by rw [PreemptiveSchedule.completionTime_def]; exact hct,
    fun s hs' hj' ↦ ?_⟩
  rw [PreemptiveSchedule.completionTime_def, hct]
  exact hle s hs' hj'

/-- Every slot of `j` finishes at or before `S.completionTime j` when `0 < S.procTime j`. -/
theorem PreemptiveSchedule.stop_le_completionTime {S : PreemptiveSchedule J} {j : J}
    (hpos : 0 < S.procTime j) {s : PreemptiveSlot J} (hs : s ∈ S.slots) (hjob : s.job = j) :
    s.stop ≤ S.completionTime j :=
  (S.exists_last_slot_of_procTime_pos hpos).choose_spec.2.2.2 s hs hjob

/-- Distinct jobs with positive processing time cannot share the same completion time. -/
theorem PreemptiveSchedule.completionTime_ne_of_ne {S : PreemptiveSchedule J} {i j : J}
    (hne : i ≠ j) (hi : 0 < S.procTime i) (hj : 0 < S.procTime j) :
    S.completionTime i ≠ S.completionTime j := by
  obtain ⟨si, hsi, hij, hci, _⟩ := S.exists_last_slot_of_procTime_pos hi
  obtain ⟨sj, hsj, hjj, hcj, _⟩ := S.exists_last_slot_of_procTime_pos hj
  have hsne : si ≠ sj := fun h ↦ hne (by rw [← hij, ← hjj, h])
  rw [hci, hcj]
  rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint hsi hsj hsne with h | h
  · exact ne_of_lt (lt_of_le_of_lt h sj.lt)
  · exact ne_of_gt (lt_of_le_of_lt h si.lt)

/-- Feasibility of `S` for release times `r` and processing times `p`: every job receives exact
processing `p j`, and every execution slot starts at or after `r s.job`. -/
def IsPreemptiveFeasible (r p : J → ℝ) (S : PreemptiveSchedule J) : Prop :=
  (∀ j : J, S.procTime j = p j) ∧ ∀ s ∈ S.slots, r s.job ≤ s.start

lemma isPreemptiveFeasible_def (r p : J → ℝ) (S : PreemptiveSchedule J) :
    IsPreemptiveFeasible r p S =
      ((∀ j : J, S.procTime j = p j) ∧ ∀ s ∈ S.slots, r s.job ≤ s.start) := rfl

@[simp, grind =]
lemma isPreemptiveFeasible_iff (r p : J → ℝ) (S : PreemptiveSchedule J) :
    IsPreemptiveFeasible r p S ↔
      (∀ j : J, S.procTime j = p j) ∧ ∀ s ∈ S.slots, r s.job ≤ s.start := Iff.rfl

/-- `S` has unit-time (integer) preemptions only if `S.activeJob` is constant on every unit
half-open interval `[m, m + 1)` (`m : ℤ`). -/
def OnlyIntegerPreemptions (S : PreemptiveSchedule J) : Prop :=
  ∀ m : ℤ, ∃ a : Option J, ∀ t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), S.activeJob t = a

lemma onlyIntegerPreemptions_def (S : PreemptiveSchedule J) :
    OnlyIntegerPreemptions S =
      (∀ m : ℤ, ∃ a : Option J, ∀ t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), S.activeJob t = a) := rfl

@[simp, grind =]
lemma onlyIntegerPreemptions_iff (S : PreemptiveSchedule J) :
    OnlyIntegerPreemptions S ↔
      ∀ m : ℤ, ∃ a : Option J, ∀ t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), S.activeJob t = a := Iff.rfl

/-- Job `i` intersects job `j` in `S` if `i ≠ j` and `i` executes at some time `t₂` strictly
between two times `t₁ < t₃` at which `j` executes. -/
def Intersects (S : PreemptiveSchedule J) (i j : J) : Prop :=
  i ≠ j ∧ ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
    S.activeJob t₁ = some j ∧ S.activeJob t₂ = some i ∧ S.activeJob t₃ = some j

lemma intersects_def (S : PreemptiveSchedule J) (i j : J) :
    Intersects S i j =
      (i ≠ j ∧ ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
        S.activeJob t₁ = some j ∧ S.activeJob t₂ = some i ∧ S.activeJob t₃ = some j) := rfl

@[simp, grind =]
lemma intersects_iff (S : PreemptiveSchedule J) (i j : J) :
    Intersects S i j ↔
      (i ≠ j ∧ ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
        S.activeJob t₁ = some j ∧ S.activeJob t₂ = some i ∧ S.activeJob t₃ = some j) := Iff.rfl

/-- Two jobs `i` and `j` are intersecting in `S` if `i` intersects `j` and `j` intersects `i`. -/
def AreIntersecting (S : PreemptiveSchedule J) (i j : J) : Prop :=
  Intersects S i j ∧ Intersects S j i

lemma areIntersecting_def (S : PreemptiveSchedule J) (i j : J) :
    AreIntersecting S i j = (Intersects S i j ∧ Intersects S j i) := rfl

@[simp, grind =]
lemma areIntersecting_iff (S : PreemptiveSchedule J) (i j : J) :
    AreIntersecting S i j ↔ Intersects S i j ∧ Intersects S j i := Iff.rfl

/-- Componentwise strict monotonicity of a completion-time objective `F : (J → ℝ) → ℝ`. -/
def StrictMonoCoord (F : (J → ℝ) → ℝ) : Prop :=
  ∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → (∃ i, C₁ i < C₂ i) → F C₁ < F C₂

lemma strictMonoCoord_def (F : (J → ℝ) → ℝ) :
    StrictMonoCoord F =
      (∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → (∃ i, C₁ i < C₂ i) → F C₁ < F C₂) := rfl

@[simp, grind =]
lemma strictMonoCoord_iff (F : (J → ℝ) → ℝ) :
    StrictMonoCoord F ↔
      (∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → (∃ i, C₁ i < C₂ i) → F C₁ < F C₂) := Iff.rfl

/-- Optimality of a feasible schedule `S` for minimizing `F (S.completionTime)`. -/
def IsOptimalPreemptiveSchedule (r p : J → ℝ) (F : (J → ℝ) → ℝ)
    (S : PreemptiveSchedule J) : Prop :=
  IsPreemptiveFeasible r p S ∧
    ∀ S' : PreemptiveSchedule J, IsPreemptiveFeasible r p S' →
      F S.completionTime ≤ F S'.completionTime

lemma isOptimalPreemptiveSchedule_def (r p : J → ℝ) (F : (J → ℝ) → ℝ)
    (S : PreemptiveSchedule J) :
    IsOptimalPreemptiveSchedule r p F S =
      (IsPreemptiveFeasible r p S ∧
        ∀ S' : PreemptiveSchedule J, IsPreemptiveFeasible r p S' →
          F S.completionTime ≤ F S'.completionTime) := rfl

@[simp, grind =]
lemma isOptimalPreemptiveSchedule_iff (r p : J → ℝ) (F : (J → ℝ) → ℝ)
    (S : PreemptiveSchedule J) :
    IsOptimalPreemptiveSchedule r p F S ↔
      (IsPreemptiveFeasible r p S ∧
        ∀ S' : PreemptiveSchedule J, IsPreemptiveFeasible r p S' →
          F S.completionTime ≤ F S'.completionTime) := Iff.rfl

end ScheduleDefs

/-! ### Splitting, relabeling, and Theorem 2 (no intersecting jobs) -/

section NoIntersecting

variable {J : Type*}

private noncomputable def swapRep₂ (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ) :
    List (PreemptiveSlot J) :=
  @dite _ (δ < s₂.duration) (Classical.propDecidable _)
    (fun h ↦
      [⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩,
       ⟨s₂.start + δ, s₂.stop, s₂.job, by rw [PreemptiveSlot.duration_def] at h; linarith⟩])
    (fun _ ↦ [⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩])

private lemma swapRep₂_pos {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hlt : δ < s₂.duration) :
    swapRep₂ s₂ s_last δ hδpos =
      [⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩,
       ⟨s₂.start + δ, s₂.stop, s₂.job, by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩] := by
  rw [swapRep₂, @dite_eq_left _ (Classical.propDecidable _) hlt]

private lemma swapRep₂_neg {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hle : ¬ δ < s₂.duration) :
    swapRep₂ s₂ s_last δ hδpos = [⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩] := by
  rw [swapRep₂, @dite_eq_right _ (Classical.propDecidable _) hle]

private noncomputable def swapRepl (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ) :
    List (PreemptiveSlot J) :=
  @dite _ (δ < s_last.duration) (Classical.propDecidable _)
    (fun h ↦
      [⟨s_last.start, s_last.stop - δ, s_last.job,
          by rw [PreemptiveSlot.duration_def] at h; linarith⟩,
       ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩])
    (fun _ ↦ [⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩])

private lemma swapRepl_pos {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hlt : δ < s_last.duration) :
    swapRepl s₂ s_last δ hδpos =
      [⟨s_last.start, s_last.stop - δ, s_last.job,
          by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩,
       ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩] := by
  rw [swapRepl, @dite_eq_left _ (Classical.propDecidable _) hlt]

private lemma swapRepl_neg {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hle : ¬ δ < s_last.duration) :
    swapRepl s₂ s_last δ hδpos = [⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩] := by
  rw [swapRepl, @dite_eq_right _ (Classical.propDecidable _) hle]

private lemma swapRep₂_pairwise (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ) :
    (swapRep₂ s₂ s_last δ hδpos).Pairwise (fun a b ↦ a.stop ≤ b.start) := by
  by_cases hlt : δ < s₂.duration
  · rw [swapRep₂_pos hδpos hlt, List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro s hs
    rw [List.mem_singleton.mp hs]
  · rw [swapRep₂_neg hδpos hlt]
    exact List.pairwise_singleton _ _

private lemma swapRepl_pairwise (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ) :
    (swapRepl s₂ s_last δ hδpos).Pairwise (fun a b ↦ a.stop ≤ b.start) := by
  by_cases hlt : δ < s_last.duration
  · rw [swapRepl_pos hδpos hlt, List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro s hs
    rw [List.mem_singleton.mp hs]
  · rw [swapRepl_neg hδpos hlt]
    exact List.pairwise_singleton _ _

private lemma swapRep₂_bounds (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) {s : PreemptiveSlot J} (hs : s ∈ swapRep₂ s₂ s_last δ hδpos) :
    s₂.start ≤ s.start ∧ s.stop ≤ s₂.stop := by
  rw [PreemptiveSlot.duration_def] at hδ₂
  by_cases hlt : δ < s₂.duration
  · rw [swapRep₂_pos hδpos hlt] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · rw [swapRep₂_neg hδpos hlt, List.mem_singleton] at hs
    rw [hs]; exact ⟨le_rfl, le_rfl⟩

private lemma swapRepl_bounds (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (hδpos : 0 < δ)
    (hδl : δ ≤ s_last.duration) {s : PreemptiveSlot J} (hs : s ∈ swapRepl s₂ s_last δ hδpos) :
    s_last.start ≤ s.start ∧ s.stop ≤ s_last.stop := by
  rw [PreemptiveSlot.duration_def] at hδl
  by_cases hlt : δ < s_last.duration
  · rw [swapRepl_pos hδpos hlt] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · rw [swapRepl_neg hδpos hlt, List.mem_singleton] at hs
    rw [hs]; exact ⟨le_rfl, le_rfl⟩

/-- Splits off a prefix of length `δ` (`0 < δ ≤ s₂.duration`) from `s₂` and a suffix of length `δ`
from `s_last`, swapping their job labels (`j ↔ i`). -/
private noncomputable def swapTwoSlots (S : PreemptiveSchedule J) (s₂ s_last : PreemptiveSlot J)
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) : PreemptiveSchedule J :=
  ⟨S.slots.flatMap fun s ↦
      @ite _ (s = s₂) (Classical.propDecidable _) (swapRep₂ s₂ s_last δ hδpos)
        (@ite _ (s = s_last) (Classical.propDecidable _) (swapRepl s₂ s_last δ hδpos) [s]), by
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ ↦ ?_, S.pairwise_disjoint.imp fun {a b} hab u hu v hv ↦ ?_⟩
    · by_cases h1 : s = s₂
      · rw [@ite_eq_left _ (Classical.propDecidable _) h1]
        exact swapRep₂_pairwise s₂ s_last δ hδpos
      · rw [@ite_eq_right _ (Classical.propDecidable _) h1]
        by_cases h2 : s = s_last
        · rw [@ite_eq_left _ (Classical.propDecidable _) h2]
          exact swapRepl_pairwise s₂ s_last δ hδpos
        · rw [@ite_eq_right _ (Classical.propDecidable _) h2]
          exact List.pairwise_singleton _ _
    · have ha_b : a.start ≤ u.start ∧ u.stop ≤ a.stop := by
        by_cases h1 : a = s₂
        · rw [@ite_eq_left _ (Classical.propDecidable _) h1] at hu
          subst h1; exact swapRep₂_bounds a s_last δ hδpos hδ₂ hu
        · rw [@ite_eq_right _ (Classical.propDecidable _) h1] at hu
          by_cases h2 : a = s_last
          · rw [@ite_eq_left _ (Classical.propDecidable _) h2] at hu
            subst h2; exact swapRepl_bounds s₂ a δ hδpos hδl hu
          · rw [@ite_eq_right _ (Classical.propDecidable _) h2, List.mem_singleton] at hu
            rw [hu]; exact ⟨le_rfl, le_rfl⟩
      have hb_b : b.start ≤ v.start ∧ v.stop ≤ b.stop := by
        by_cases h1 : b = s₂
        · rw [@ite_eq_left _ (Classical.propDecidable _) h1] at hv
          subst h1; exact swapRep₂_bounds b s_last δ hδpos hδ₂ hv
        · rw [@ite_eq_right _ (Classical.propDecidable _) h1] at hv
          by_cases h2 : b = s_last
          · rw [@ite_eq_left _ (Classical.propDecidable _) h2] at hv
            subst h2; exact swapRepl_bounds s₂ b δ hδpos hδl hv
          · rw [@ite_eq_right _ (Classical.propDecidable _) h2, List.mem_singleton] at hv
            rw [hv]; exact ⟨le_rfl, le_rfl⟩
      exact ha_b.2.trans (hab.trans hb_b.1)⟩

private lemma nodup_of_pairwise_disjoint {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) : L.Nodup := by
  refine List.Pairwise.imp (fun {a b} hab heq ↦ ?_) hpw
  rw [heq] at hab
  linarith [b.lt]

private lemma sum_map_flatMap_eq {α β : Type*} [AddCommMonoid β] (L : List α)
    (f : α → List α) (g : α → β) :
    ((L.flatMap f).map g).sum = (L.map fun a ↦ ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma mem_swapTwoSlots_slots {S : PreemptiveSchedule J} {s₂ s_last : PreemptiveSlot J}
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) {s : PreemptiveSlot J} :
    s ∈ (swapTwoSlots S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl).slots ↔
      (s.job = s_last.job ∧ s.start = s₂.start ∧ s.stop = s₂.start + δ) ∨
      (δ < s₂.duration ∧ s.job = s₂.job ∧ s.start = s₂.start + δ ∧ s.stop = s₂.stop) ∨
      (δ < s_last.duration ∧ s.job = s_last.job ∧ s.start = s_last.start ∧
        s.stop = s_last.stop - δ) ∨
      (s.job = s₂.job ∧ s.start = s_last.stop - δ ∧ s.stop = s_last.stop) ∨
      (s ∈ S.slots ∧ s ≠ s₂ ∧ s ≠ s_last) := by
  dsimp [swapTwoSlots]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hs⟩
    by_cases h1 : a = s₂
    · rw [@ite_eq_left _ (Classical.propDecidable _) h1] at hs
      by_cases hlt : δ < s₂.duration
      · rw [swapRep₂_pos hδpos hlt] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hlt, rfl, rfl, rfl⟩)
      · rw [swapRep₂_neg hδpos hlt, List.mem_singleton] at hs
        have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
        have hstop : s₂.start + δ = s₂.stop := by
          rw [PreemptiveSlot.duration_def] at hdur; linarith
        rw [hs]; exact Or.inl ⟨rfl, rfl, hstop.symm⟩
    · rw [@ite_eq_right _ (Classical.propDecidable _) h1] at hs
      by_cases h2 : a = s_last
      · rw [@ite_eq_left _ (Classical.propDecidable _) h2] at hs
        by_cases hlt : δ < s_last.duration
        · rw [swapRepl_pos hδpos hlt] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨hlt, rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · rw [swapRepl_neg hδpos hlt, List.mem_singleton] at hs
          have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
          have hstart : s_last.stop - δ = s_last.start := by
            rw [PreemptiveSlot.duration_def] at hdur; linarith
          rw [hs]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hstart.symm, rfl⟩)))
      · rw [@ite_eq_right _ (Classical.propDecidable _) h2, List.mem_singleton] at hs
        rw [hs]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, h1, h2⟩)))
  · rintro (⟨hj, ha, hb⟩ | ⟨hlt, hj, ha, hb⟩ | ⟨hlt, hj, ha, hb⟩ | ⟨hj, ha, hb⟩ |
      ⟨ha, h1, h2⟩)
    · refine ⟨s₂, hs₂, ?_⟩
      rw [@ite_eq_left _ (Classical.propDecidable _) rfl]
      by_cases hlt : δ < s₂.duration
      · rw [swapRep₂_pos hδpos hlt]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; ext <;> assumption
      · have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
        have hstop : s₂.start + δ = s₂.stop := by
          rw [PreemptiveSlot.duration_def] at hdur; linarith
        rw [swapRep₂_neg hδpos hlt, List.mem_singleton]
        ext <;> [exact ha; exact hb.trans hstop; exact hj]
    · refine ⟨s₂, hs₂, ?_⟩
      rw [@ite_eq_left _ (Classical.propDecidable _) rfl, swapRep₂_pos hδpos hlt]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      right; ext <;> assumption
    · refine ⟨s_last, hsl, ?_⟩
      rw [@ite_eq_right _ (Classical.propDecidable _) hne.symm,
        @ite_eq_left _ (Classical.propDecidable _) rfl, swapRepl_pos hδpos hlt]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      left; ext <;> assumption
    · refine ⟨s_last, hsl, ?_⟩
      rw [@ite_eq_right _ (Classical.propDecidable _) hne.symm,
        @ite_eq_left _ (Classical.propDecidable _) rfl]
      by_cases hlt : δ < s_last.duration
      · rw [swapRepl_pos hδpos hlt]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; ext <;> assumption
      · have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
        have hstart : s_last.stop - δ = s_last.start := by
          rw [PreemptiveSlot.duration_def] at hdur; linarith
        rw [swapRepl_neg hδpos hlt, List.mem_singleton]
        ext <;> [exact ha.trans hstart; exact hb; exact hj]
    · refine ⟨s, ha, ?_⟩
      rw [@ite_eq_right _ (Classical.propDecidable _) h1,
        @ite_eq_right _ (Classical.propDecidable _) h2]
      exact List.mem_singleton.mpr rfl

private lemma swapTwoSlots_procTime {S : PreemptiveSchedule J} {s₂ s_last : PreemptiveSlot J}
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) (ℓ : J) :
    (swapTwoSlots S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl).procTime ℓ = S.procTime ℓ := by
  classical
  have hnd := nodup_of_pairwise_disjoint S.pairwise_disjoint
  rw [PreemptiveSchedule.procTime_def, PreemptiveSchedule.procTime_def]
  dsimp only [swapTwoSlots]
  rw [sum_map_flatMap_eq]
  let g : PreemptiveSlot J → ℝ :=
    fun s' ↦ @ite _ (s'.job = ℓ) (Classical.propDecidable _) s'.duration 0
  have hrep₂_sum : ((swapRep₂ s₂ s_last δ hδpos).map g).sum = g s₂ +
      (@ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0 -
       @ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0) := by
    by_cases hlt : δ < s₂.duration
    · rw [swapRep₂_pos hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> ring
    · have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
      rw [swapRep₂_neg hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      rw [PreemptiveSlot.duration_def] at hdur
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;>
        simp [hj1, hj2] <;> linarith
  have hrepl_sum : ((swapRepl s₂ s_last δ hδpos).map g).sum = g s_last +
      (@ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0 -
       @ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0) := by
    by_cases hlt : δ < s_last.duration
    · rw [swapRepl_pos hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> ring
    · have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
      rw [swapRepl_neg hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      rw [PreemptiveSlot.duration_def] at hdur
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;>
        simp [hj1, hj2] <;> linarith
  let diff : PreemptiveSlot J → ℝ := fun s ↦
    if s = s₂ then
      (@ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0 -
       @ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0)
    else if s = s_last then
      (@ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0 -
       @ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0)
    else 0
  have hterm : ∀ s ∈ S.slots,
      ((@ite _ (s = s₂) (Classical.propDecidable _) (swapRep₂ s₂ s_last δ hδpos)
        (@ite _ (s = s_last) (Classical.propDecidable _) (swapRepl s₂ s_last δ hδpos) [s])).map
        g).sum =
      g s + diff s := by
    intro s _
    by_cases h1 : s = s₂
    · rw [@ite_eq_left _ (Classical.propDecidable _) h1]; subst h1
      simp only [diff, ↓reduceIte]; exact hrep₂_sum
    · rw [@ite_eq_right _ (Classical.propDecidable _) h1]
      by_cases h2 : s = s_last
      · rw [@ite_eq_left _ (Classical.propDecidable _) h2]; subst h2
        simp only [diff, h1, ↓reduceIte]; exact hrepl_sum
      · rw [@ite_eq_right _ (Classical.propDecidable _) h2]
        simp [diff, h1, h2]
  rw [List.map_congr_left hterm]
  have hsplit : ∀ (f₁ f₂ : PreemptiveSlot J → ℝ) (L : List (PreemptiveSlot J)),
      (L.map fun s ↦ f₁ s + f₂ s).sum = (L.map f₁).sum + (L.map f₂).sum := by
    intro f₁ f₂ L; induction L with | nil => simp | cons a L ih => simp [ih]; ring
  rw [hsplit]
  suffices hzero : (S.slots.map diff).sum = 0 by
    rw [hzero, add_zero]
  have hsum_single : ∀ (L : List (PreemptiveSlot J)) (a : PreemptiveSlot J) (v : ℝ),
      L.Nodup → a ∈ L → (L.map fun s ↦ if s = a then v else 0).sum = v := by
    intro L a v hndL haL
    induction L with
    | nil => simp at haL
    | cons x L ih =>
      rw [List.nodup_cons] at hndL
      rcases List.mem_cons.mp haL with rfl | haL'
      · have h0 : (L.map fun s ↦ if s = a then v else 0).sum = 0 := by
          apply List.sum_eq_zero; intro y hy
          rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
          simp [show s ≠ a from fun heq ↦ hndL.1 (heq ▸ hs)]
        simp [h0]
      · have hx : x ≠ a := fun heq ↦ hndL.1 (heq ▸ haL')
        simp [hx, ih hndL.2 haL']
  let d₁ : PreemptiveSlot J → ℝ := fun s ↦
    if s = s₂ then (@ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0 -
      @ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0) else 0
  let d₂ : PreemptiveSlot J → ℝ := fun s ↦
    if s = s_last then (@ite _ (s₂.job = ℓ) (Classical.propDecidable _) δ 0 -
      @ite _ (s_last.job = ℓ) (Classical.propDecidable _) δ 0) else 0
  have hfg : ∀ s, diff s = d₁ s + d₂ s := by
    intro s
    by_cases h1 : s = s₂ <;> by_cases h2 : s = s_last
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [diff, d₁, d₂, hne]
    · subst h2; simp [diff, d₁, d₂, hne.symm]
    · simp [diff, d₁, d₂, h1, h2]
  rw [List.map_congr_left fun s _ ↦ hfg s, hsplit]
  rw [hsum_single S.slots s₂ _ hnd hs₂, hsum_single S.slots s_last _ hnd hsl]
  ring

private lemma swapTwoSlots_feasible {r p : J → ℝ} {S : PreemptiveSchedule J}
    (hfeas : IsPreemptiveFeasible r p S)
    {s₁ s₂ s_last : PreemptiveSlot J} (hs₁ : s₁ ∈ S.slots) (hs₂ : s₂ ∈ S.slots)
    (hsl : s_last ∈ S.slots) (h12 : s₁.stop ≤ s₂.start) (h2l : s₂.stop ≤ s_last.start)
    (hs₁_job : s₁.job = s_last.job) (δ : ℝ) (hδpos : 0 < δ) (hδ₂ : δ ≤ s₂.duration)
    (hδl : δ ≤ s_last.duration) :
    IsPreemptiveFeasible r p
      (swapTwoSlots S s₂ s_last hs₂ hsl (fun h ↦ by rw [h] at h2l; linarith [s_last.lt])
        δ hδpos hδ₂ hδl) := by
  have hne : s₂ ≠ s_last := fun h ↦ by rw [h] at h2l; linarith [s_last.lt]
  refine ⟨fun ℓ ↦ (swapTwoSlots_procTime hs₂ hsl hne δ hδpos hδ₂ hδl ℓ).trans (hfeas.1 ℓ),
    fun s hs ↦ ?_⟩
  rw [mem_swapTwoSlots_slots] at hs
  rcases hs with ⟨hj, ha, _⟩ | ⟨_, hj, ha, _⟩ | ⟨_, hj, ha, _⟩ | ⟨hj, ha, _⟩ | ⟨ha, _, _⟩
  · have hr := hfeas.2 s₁ hs₁
    rw [hj, ha, ← hs₁_job]
    linarith [s₁.lt]
  · have hr := hfeas.2 s₂ hs₂
    rw [hj, ha]
    linarith
  · have hr := hfeas.2 s_last hsl
    rw [hj, ha]
    exact hr
  · have hr := hfeas.2 s₂ hs₂
    rw [hj, ha]
    rw [PreemptiveSlot.duration_def] at hδl
    linarith [s₂.lt]
  · exact hfeas.2 s ha

private lemma swapTwoSlots_completion_strict {S : PreemptiveSchedule J}
    {s₂ s₃ s_last : PreemptiveSlot J} (hs₂ : s₂ ∈ S.slots)
    (hs₃ : s₃ ∈ S.slots) (hsl : s_last ∈ S.slots)
    (h23 : s₂.stop ≤ s₃.start) (h3l : s₃.stop ≤ s_last.stop)
    (hs₂_ne : s₂.job ≠ s_last.job)
    (hct_i : S.completionTime s_last.job = s_last.stop)
    (hlast_i : ∀ s ∈ S.slots, s.job = s_last.job → s.stop ≤ s_last.stop)
    (hlt_ij : S.completionTime s_last.job < S.completionTime s₂.job)
    (hpos_i : 0 < S.procTime s_last.job)
    (δ : ℝ) (hδpos : 0 < δ) (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) :
    let hne : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h])
    let S' := swapTwoSlots S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl
    S'.completionTime s_last.job < S.completionTime s_last.job ∧
      (∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ) := by
  classical
  intro hne S'
  have h2l_start : s₂.stop ≤ s_last.start := by
    by_cases h3eq : s₃ = s_last
    · rw [← h3eq]; exact h23
    · rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint hs₃ hsl h3eq with h | h
      · exact h23.trans (s₃.lt.le.trans h)
      · exfalso; linarith [s₃.lt, s_last.lt]
  have hproc' : ∀ ℓ, S'.procTime ℓ = S.procTime ℓ :=
    swapTwoSlots_procTime hs₂ hsl hne δ hδpos hδ₂ hδl
  constructor
  · obtain ⟨s', hs', hs'job, hs'ct, _⟩ :=
      S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hpos_i)
    rw [hs'ct, hct_i]
    rw [mem_swapTwoSlots_slots] at hs'
    rcases hs' with ⟨_, _, hb⟩ | ⟨_, hjj, _, _⟩ | ⟨_, _, _, hb⟩ | ⟨hjj, _, _⟩ |
        ⟨ha, _, hneq⟩
    · rw [PreemptiveSlot.duration_def] at hδ₂
      linarith [s₃.lt]
    · exact absurd (hjj.symm.trans hs'job) hs₂_ne
    · linarith
    · exact absurd (hjj.symm.trans hs'job) hs₂_ne
    · have hle := hlast_i s' ha hs'job
      rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint ha hsl hneq with h | h
      · exact lt_of_le_of_lt h s_last.lt
      · exfalso; linarith [s_last.lt, s'.lt]
  · intro ℓ hℓi
    by_cases hℓ0 : 0 < S.procTime ℓ
    · obtain ⟨s'l, hs'l, hs'lj, hs'lct, hs'lmax⟩ :=
        S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hℓ0)
      obtain ⟨sl, hsl0, hslj, hslct, hslmax⟩ := S.exists_last_slot_of_procTime_pos hℓ0
      rw [hs'lct, hslct]
      apply le_antisymm
      · rw [mem_swapTwoSlots_slots] at hs'l
        rcases hs'l with ⟨hj, _, _⟩ | ⟨_, hj, _, hb⟩ | ⟨_, hj, _, _⟩ | ⟨hj, _, hb⟩ |
            ⟨ha, _, _⟩
        · exact absurd (hj ▸ hs'lj) hℓi.symm
        · rw [hb, ← hslct]; exact hslmax s₂ hs₂ (hj ▸ hs'lj)
        · exact absurd (hj ▸ hs'lj) hℓi.symm
        · have hℓj : ℓ = s₂.job := (hj ▸ hs'lj).symm
          rw [hb, ← hct_i, ← hslct, hℓj]; exact hlt_ij.le
        · rw [← hslct]; exact hslmax s'l ha hs'lj
      · by_cases h_s₂ : sl = s₂
        · subst h_s₂
          by_cases hfull : δ < sl.duration
          · let slot : PreemptiveSlot J :=
              ⟨sl.start + δ, sl.stop, sl.job,
                by rw [PreemptiveSlot.duration_def] at hfull; linarith⟩
            have hmem : slot ∈ S'.slots := by
              rw [mem_swapTwoSlots_slots]
              exact Or.inr (Or.inl ⟨hfull, rfl, rfl, rfl⟩)
            rw [← hs'lct]
            exact hs'lmax slot hmem hslj
          · let slot : PreemptiveSlot J := ⟨s_last.stop - δ, s_last.stop, sl.job, by linarith⟩
            have hmem : slot ∈ S'.slots := by
              rw [mem_swapTwoSlots_slots]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            rw [← hs'lct]
            have hle' : slot.stop ≤ S'.completionTime ℓ := hs'lmax slot hmem hslj
            have hle_lt : sl.stop ≤ s_last.stop := h2l_start.trans s_last.lt.le
            exact hle_lt.trans hle'
        · by_cases h_sl : sl = s_last
          · exact absurd (h_sl ▸ hslj) hℓi.symm
          · have hmem : sl ∈ S'.slots := by
              rw [mem_swapTwoSlots_slots]
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsl0, h_s₂, h_sl⟩)))
            rw [← hs'lct]
            exact hs'lmax sl hmem hslj
    · have hnot : ¬ ∃ s ∈ S.slots, s.job = ℓ := by
        rintro ⟨s, hs, hj⟩
        have hpos : 0 < S.procTime ℓ := by
          rw [PreemptiveSchedule.procTime_def]
          have hmem : s.duration ∈ S.slots.map
              (fun x ↦ @ite _ (x.job = ℓ) (Classical.propDecidable _) x.duration 0) :=
            List.mem_map.mpr ⟨s, hs, by rw [@ite_eq_left _ (Classical.propDecidable _) hj]⟩
          have hnn : ∀ x ∈ S.slots.map
              (fun x ↦ @ite _ (x.job = ℓ) (Classical.propDecidable _) x.duration 0), 0 ≤ x := by
            intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
            by_cases hy : y.job = ℓ
            · rw [@ite_eq_left _ (Classical.propDecidable _) hy]; exact y.duration_pos.le
            · rw [@ite_eq_right _ (Classical.propDecidable _) hy]
          exact lt_of_lt_of_le s.duration_pos (List.single_le_sum hnn s.duration hmem)
        exact hℓ0 hpos
      have hnot' : ¬ ∃ s ∈ S'.slots, s.job = ℓ := by
        rintro ⟨s, hs, hj⟩
        rw [mem_swapTwoSlots_slots] at hs
        rcases hs with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _⟩ | ⟨ha, _, _⟩
        · exact hℓi (hj.symm.trans h)
        · exact hnot ⟨s₂, hs₂, hj ▸ h.symm⟩
        · exact hℓi (hj.symm.trans h)
        · exact hnot ⟨s₂, hs₂, hj ▸ h.symm⟩
        · exact hnot ⟨s, ha, hj⟩
      have hc1 : S.completionTime ℓ = 0 := by
        rw [PreemptiveSchedule.completionTime_def]
        have hf :
            (S.slots.filter fun x ↦ @decide (x.job = ℓ) (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hd
          exact hnot ⟨x, hx, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩
        simp [hf]
      have hc2 : S'.completionTime ℓ = 0 := by
        rw [PreemptiveSchedule.completionTime_def]
        have hf :
            (S'.slots.filter fun x ↦ @decide (x.job = ℓ) (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hd
          exact hnot' ⟨x, hx, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩
        simp [hf]
      rw [hc1, hc2]

private lemma slot_order_of_lt {S : PreemptiveSchedule J} {s₁ s₂ : PreemptiveSlot J}
    (hs₁ : s₁ ∈ S.slots) (hs₂ : s₂ ∈ S.slots) {t₁ t₂ : ℝ} (ht₁ : s₁.start ≤ t₁ ∧ t₁ < s₁.stop)
    (ht₂ : s₂.start ≤ t₂ ∧ t₂ < s₂.stop) (hlt : t₁ < t₂) (hne : s₁ ≠ s₂) :
    s₁.stop ≤ s₂.start := by
  rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint hs₁ hs₂ hne with h | h
  · exact h
  · exfalso; linarith

/-- **Theorem 2 (No intersecting jobs)**: For any componentwise strictly increasing objective
`F`, positive processing times `p`, and arbitrary release dates `r`, an optimal preemptive schedule
contains no pair of intersecting jobs. -/
theorem not_areIntersecting_of_isOptimalPreemptiveSchedule {r p : J → ℝ}
    (hp : ∀ j, 0 < p j) {F : (J → ℝ) → ℝ} (hF : StrictMonoCoord F) {S : PreemptiveSchedule J}
    (hopt : IsOptimalPreemptiveSchedule r p F S) :
    ∀ i j : J, ¬ AreIntersecting S i j := by
  classical
  intro i j ⟨hij, hji⟩
  have hpi : 0 < S.procTime i := (hopt.1.1 i).symm ▸ hp i
  have hpj : 0 < S.procTime j := (hopt.1.1 j).symm ▸ hp j
  have hne_ct := S.completionTime_ne_of_ne hij.1 hpi hpj
  -- Without loss of generality `completionTime i < completionTime j`.
  suffices hmain : ∀ a b : J, 0 < S.procTime a → 0 < S.procTime b →
      S.completionTime a < S.completionTime b → Intersects S b a → False by
    rcases lt_or_gt_of_ne hne_ct with hlt | hgt
    · exact hmain i j hpi hpj hlt hji
    · exact hmain j i hpj hpi hgt hij
  intro a b hpa hpb hlt_ct ⟨hba, t₁, t₂, t₃, ht12, ht23, ha1, hb2, ha3⟩
  rw [PreemptiveSchedule.activeJob_eq_some_iff] at ha1 hb2 ha3
  rcases ha1 with ⟨s₁, hs₁, hj₁, hcov₁⟩
  rcases hb2 with ⟨s₂, hs₂, hj₂, hcov₂⟩
  rcases ha3 with ⟨s₃, hs₃, hj₃, hcov₃⟩
  have hne12 : s₁ ≠ s₂ := fun h ↦ hba (hj₂ ▸ hj₁ ▸ h ▸ rfl)
  have hne23 : s₂ ≠ s₃ := fun h ↦ hba (hj₂ ▸ hj₃ ▸ h ▸ rfl)
  have h12 := slot_order_of_lt hs₁ hs₂ hcov₁ hcov₂ ht12 hne12
  have h23 := slot_order_of_lt hs₂ hs₃ hcov₂ hcov₃ ht23 hne23
  obtain ⟨s_last, hsl, hj_l, hct_l, hlast_l⟩ := S.exists_last_slot_of_procTime_pos hpa
  have h3l : s₃.stop ≤ s_last.stop := hct_l ▸ hlast_l s₃ hs₃ hj₃
  have h2l_start : s₂.stop ≤ s_last.start := by
    by_cases h3eq : s₃ = s_last
    · rw [← h3eq]; exact h23
    · rcases pairwise_rel_of_mem_of_ne S.pairwise_disjoint hs₃ hsl h3eq with h | h
      · exact h23.trans (s₃.lt.le.trans h)
      · exfalso; linarith [s₃.lt, s_last.lt]
  let δ := min s₂.duration s_last.duration
  have hδpos : 0 < δ := lt_min s₂.duration_pos s_last.duration_pos
  have hδ₂ : δ ≤ s₂.duration := min_le_left _ _
  have hδl : δ ≤ s_last.duration := min_le_right _ _
  have hfeas' := swapTwoSlots_feasible hopt.1 hs₁ hs₂ hsl h12 h2l_start (hj₁.trans hj_l.symm)
    δ hδpos hδ₂ hδl
  have hs₂_ne : s₂.job ≠ s_last.job := by rw [hj₂, hj_l]; exact hba
  have hlt_ij' : S.completionTime s_last.job < S.completionTime s₂.job := by
    rw [hj_l, hj₂]; exact hlt_ct
  have hct_imp := swapTwoSlots_completion_strict hs₂ hs₃ hsl h23 h3l hs₂_ne (hj_l ▸ hct_l)
    (fun s hs hjs ↦ hct_l ▸ hlast_l s hs (hjs.trans hj_l)) hlt_ij' (hj_l ▸ hpa)
    δ hδpos hδ₂ hδl
  have hltF := hF _ _
    (fun ℓ ↦ if h : ℓ = s_last.job then h ▸ hct_imp.1.le else (hct_imp.2 ℓ h).le)
    ⟨s_last.job, hct_imp.1⟩
  exact absurd (hopt.2 _ hfeas') (not_le.mpr hltF)

/-- **Corollary 2.1 (Nested execution between interruptions)**: If `S` has no intersecting jobs
and distinct jobs `i ≠ j` satisfy that `i` executes at `t₂` strictly between `t₁ < t₃` where `j`
executes, then every time `t` at which `i` executes satisfies `t₁ < t ∧ t < t₃`. -/
theorem fully_processed_between_of_intersects {S : PreemptiveSchedule J} {i j : J}
    (hne : i ≠ j) (hno : ¬ AreIntersecting S i j) {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hj1 : S.activeJob t₁ = some j) (hi2 : S.activeJob t₂ = some i)
    (hj3 : S.activeJob t₃ = some j) {t : ℝ} (hit : S.activeJob t = some i) :
    t₁ < t ∧ t < t₃ := by
  have hij : Intersects S i j := ⟨hne, t₁, t₂, t₃, h12, h23, hj1, hi2, hj3⟩
  constructor
  · by_contra hle
    have ht_lt : t < t₁ := lt_of_le_of_ne (not_lt.mp hle) fun h ↦
      hne (Option.some.inj ((h ▸ hit).symm.trans hj1))
    exact hno ⟨hij, hne.symm, t, t₁, t₂, ht_lt, h12, hit, hj1, hi2⟩
  · by_contra hge
    have ht_gt : t₃ < t := lt_of_le_of_ne (not_lt.mp hge) fun h ↦
      hne (Option.some.inj ((h.symm ▸ hit).symm.trans hj3))
    exact hno ⟨hij, hne.symm, t₂, t₃, t, h23, ht_gt, hi2, hj3, hit⟩

end NoIntersecting

/-! ### Discrete unit-slot schedules and continuous correspondence -/

section UnitSchedules

variable {J : Type*}

private lemma mem_zipIdx_iff {α : Type*} (L : List α) (k : ℕ) (x : α) (t : ℕ) :
    (x, t) ∈ L.zipIdx k ↔ k ≤ t ∧ t - k < L.length ∧ L[t - k]? = some x := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    rw [List.zipIdx_cons, List.mem_cons, ih (k + 1)]
    constructor
    · rintro (h | ⟨hk, hlt, hget⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : t - k = (t - (k + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget
    · rintro ⟨hk, hlt, hget⟩
      by_cases heq : t = k
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl (Prod.ext hget.symm rfl)
      · right
        have hlt' : k + 1 ≤ t := by omega
        have hsub : t - k = (t - (k + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        exact ⟨hlt', by simp at hlt; omega, hget⟩

/-- Converts a discrete unit-slot list `u : List (Option J)` (where index `t : ℕ` occupies
`[t, t + 1)`) to a continuous-time `PreemptiveSchedule J`. -/
def ofUnitList (u : List (Option J)) : PreemptiveSchedule J :=
  ⟨(u.zipIdx).filterMap fun ⟨oj, t⟩ ↦
      oj.map fun j ↦ (⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩ : PreemptiveSlot J), by
    have hzip : ∀ (k : ℕ) (L : List (Option J)),
        ((L.zipIdx k).filterMap fun ⟨oj, t⟩ ↦
            oj.map fun j ↦
              (⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩ : PreemptiveSlot J)).Pairwise
          (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start) := by
      intro k L
      induction L generalizing k with
      | nil => simp
      | cons a L ih =>
        rw [List.zipIdx_cons, List.filterMap_cons]
        cases a with
        | none => exact ih (k + 1)
        | some j =>
          simp only [Option.map_some, List.pairwise_cons]
          refine ⟨fun s hs ↦ ?_, ih (k + 1)⟩
          simp only [List.mem_filterMap] at hs
          rcases hs with ⟨⟨oj', t'⟩, hmem, hmap⟩
          rw [mem_zipIdx_iff] at hmem
          rcases oj' with _ | j'
          · simp at hmap
          · simp only [Option.map_some, Option.some.injEq] at hmap
            rw [← hmap]
            change ((k : ℝ) + 1) ≤ (t' : ℝ)
            exact_mod_cast hmem.1
    exact hzip 0 u⟩

lemma ofUnitList_slots_mem_iff (u : List (Option J)) (s : PreemptiveSlot J) :
    s ∈ (ofUnitList u).slots ↔
      ∃ (t : ℕ) (ht : t < u.length) (j : J), u[t] = some j ∧
        s.start = (t : ℝ) ∧ s.stop = (t : ℝ) + 1 ∧ s.job = j := by
  dsimp [ofUnitList]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨oj, t⟩, hmem, hmap⟩
    rw [mem_zipIdx_iff] at hmem
    rcases oj with _ | j
    · simp at hmap
    · simp only [Option.map_some, Option.some.injEq] at hmap
      have ht : t < u.length := by omega
      have hget : u[t] = some j := by
        have h' := hmem.2.2
        simp only [Nat.sub_zero, List.getElem?_eq_getElem ht, Option.some.injEq] at h'
        exact h'
      exact ⟨t, ht, j, hget, by rw [← hmap], by rw [← hmap], by rw [← hmap]⟩
  · rintro ⟨t, ht, j, hget, ha, hb, hj⟩
    refine ⟨(some j, t),
      (mem_zipIdx_iff u 0 (some j) t).mpr ⟨Nat.zero_le t, by simpa using ht, ?_⟩, ?_⟩
    · simp [List.getElem?_eq_getElem ht, hget]
    · simp only [Option.map_some, Option.some.injEq]
      ext <;> [exact ha.symm; exact hb.symm; exact hj.symm]

/-- `ofUnitList u` always has unit-time preemptions only. -/
theorem onlyIntegerPreemptions_ofUnitList (u : List (Option J)) :
    OnlyIntegerPreemptions (ofUnitList u) := by
  classical
  intro m
  by_cases hm : 0 ≤ m ∧ m.toNat < u.length
  · refine ⟨u[m.toNat]'hm.2, fun t ht ↦ ?_⟩
    have hmeq : (m : ℝ) = (m.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm.1).symm
    cases hval : u[m.toNat] with
    | none =>
      rw [PreemptiveSchedule.activeJob_eq_none_iff]
      intro s hs hcov
      rw [ofUnitList_slots_mem_iff] at hs
      rcases hs with ⟨t', ht', j', hget', ha, hb, _⟩
      rw [ha, hb] at hcov
      have h1 : (m.toNat : ℝ) < (t' : ℝ) + 1 := hmeq ▸ ht.1.trans_lt hcov.2
      have h2 : (t' : ℝ) < (m.toNat : ℝ) + 1 := hcov.1.trans_lt (hmeq ▸ ht.2)
      have hteq : t' = m.toNat := by
        have : m.toNat < t' + 1 := by exact_mod_cast h1
        have : t' < m.toNat + 1 := by exact_mod_cast h2
        omega
      subst hteq; rw [hval] at hget'; simp at hget'
    | some j =>
      rw [PreemptiveSchedule.activeJob_eq_some_iff]
      refine ⟨⟨(m.toNat : ℝ), (m.toNat : ℝ) + 1, j, lt_add_one _⟩, ?_, rfl,
        hmeq ▸ ht.1, hmeq ▸ ht.2⟩
      rw [ofUnitList_slots_mem_iff]
      exact ⟨m.toNat, hm.2, j, hval, rfl, rfl, rfl⟩
  · refine ⟨none, fun t ht ↦ ?_⟩
    rw [PreemptiveSchedule.activeJob_eq_none_iff]
    intro s hs hcov
    rw [ofUnitList_slots_mem_iff] at hs
    rcases hs with ⟨t', ht', _, _, ha, hb, _⟩
    rw [ha, hb] at hcov
    have h1 : (m : ℝ) < (t' : ℝ) + 1 := ht.1.trans_lt hcov.2
    have h2 : (t' : ℝ) < (m : ℝ) + 1 := hcov.1.trans_lt ht.2
    have hmeq : m = (t' : ℤ) := by
      have : m < (t' : ℤ) + 1 := by exact_mod_cast h1
      have : (t' : ℤ) < m + 1 := by exact_mod_cast h2
      omega
    exact hm ⟨hmeq ▸ Int.natCast_nonneg t', by simpa [hmeq] using ht'⟩

/-- `activeJob` of `ofUnitList u` at `t` evaluates directly from `u[⌊t⌋.toNat]?`. -/
@[simp, grind =]
theorem activeJob_ofUnitList (u : List (Option J)) {t : ℝ} (ht : 0 ≤ t) :
    (ofUnitList u).activeJob t = (u[⌊t⌋.toNat]?).join := by
  have hm0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
  have hmeq : (⌊t⌋ : ℝ) = (⌊t⌋.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hm0).symm
  have hIco : t ∈ Set.Ico ((⌊t⌋ : ℝ)) ((⌊t⌋ : ℝ) + 1) :=
    ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
  by_cases hlt : ⌊t⌋.toNat < u.length
  · rw [List.getElem?_eq_getElem hlt, Option.join_some]
    cases hval : u[⌊t⌋.toNat] with
    | none =>
      rw [PreemptiveSchedule.activeJob_eq_none_iff]
      intro s hs hcov
      rw [ofUnitList_slots_mem_iff] at hs
      rcases hs with ⟨t', ht', j', hget', ha, hb, _⟩
      rw [ha, hb] at hcov
      have h1 : (⌊t⌋.toNat : ℝ) < (t' : ℝ) + 1 := hmeq ▸ hIco.1.trans_lt hcov.2
      have h2 : (t' : ℝ) < (⌊t⌋.toNat : ℝ) + 1 := hcov.1.trans_lt (hmeq ▸ hIco.2)
      have hteq : t' = ⌊t⌋.toNat := by
        have : ⌊t⌋.toNat < t' + 1 := by exact_mod_cast h1
        have : t' < ⌊t⌋.toNat + 1 := by exact_mod_cast h2
        omega
      subst hteq; rw [hval] at hget'; simp at hget'
    | some j =>
      rw [PreemptiveSchedule.activeJob_eq_some_iff]
      exact ⟨⟨(⌊t⌋.toNat : ℝ), (⌊t⌋.toNat : ℝ) + 1, j, lt_add_one _⟩,
        (ofUnitList_slots_mem_iff u _).mpr ⟨⌊t⌋.toNat, hlt, j, hval, rfl, rfl, rfl⟩,
        rfl, hmeq ▸ hIco.1, hmeq ▸ hIco.2⟩
  · rw [List.getElem?_eq_none (not_lt.mp hlt), Option.join_none]
    rw [PreemptiveSchedule.activeJob_eq_none_iff]
    intro s hs hcov
    rw [ofUnitList_slots_mem_iff] at hs
    rcases hs with ⟨t', ht', _, _, ha, hb, _⟩
    rw [ha, hb] at hcov
    have h1 : (⌊t⌋.toNat : ℝ) < (t' : ℝ) + 1 := hmeq ▸ hIco.1.trans_lt hcov.2
    have h2 : (t' : ℝ) < (⌊t⌋.toNat : ℝ) + 1 := hcov.1.trans_lt (hmeq ▸ hIco.2)
    have hteq : t' = ⌊t⌋.toNat := by
      have : ⌊t⌋.toNat < t' + 1 := by exact_mod_cast h1
      have : t' < ⌊t⌋.toNat + 1 := by exact_mod_cast h2
      omega
    exact hlt (hteq ▸ ht')

/-- Processing time of `j` in `ofUnitList u` equals `(u.countP fun x ↦ decide (x = some j) : ℝ)`. -/
theorem procTime_ofUnitList (u : List (Option J)) (j : J) :
    (ofUnitList u).procTime j = ((u.countP fun x ↦ @decide (x = some j)
      (Classical.propDecidable _)) : ℝ) := by
  let pred : Option J → Bool := fun x ↦ @decide (x = some j) (Classical.propDecidable _)
  have haux : ∀ (k : ℕ) (L : List (Option J)),
      (((L.zipIdx k).filterMap fun ⟨oj, t⟩ ↦
          oj.map fun j' ↦
            (⟨(t : ℝ), (t : ℝ) + 1, j', lt_add_one (t : ℝ)⟩ : PreemptiveSlot J)).map
        fun s ↦ @ite _ (s.job = j) (Classical.propDecidable _) s.duration 0).sum =
      ((L.countP pred : ℕ) : ℝ) := by
    intro k L
    induction L generalizing k with
    | nil => simp
    | cons a L ih =>
      rw [List.zipIdx_cons, List.filterMap_cons, List.countP_cons]
      cases a with
      | none =>
        have hp : pred none = false := @decide_eq_false _ (Classical.propDecidable _) (by simp)
        simpa [hp] using ih (k + 1)
      | some j' =>
        simp only [Option.map_some, List.map_cons, List.sum_cons]
        have hdur :
            (⟨(k : ℝ), (k : ℝ) + 1, j', lt_add_one (k : ℝ)⟩ : PreemptiveSlot J).duration = 1 := by
          simp [PreemptiveSlot.duration_apply]
        by_cases hj : j' = j
        · have hp : pred (some j') = true :=
            @decide_eq_true _ (Classical.propDecidable _) (by simp [hj])
          rw [@ite_eq_left _ (Classical.propDecidable _) hj, hdur, ih (k + 1), hp]
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
        · have hp : pred (some j') = false :=
            @decide_eq_false _ (Classical.propDecidable _) (by simp [hj])
          rw [@ite_eq_right _ (Classical.propDecidable _) hj, ih (k + 1), hp]
          simp
  rw [PreemptiveSchedule.procTime_def]
  exact haux 0 u

/-- Last 1-based completion slot of job `j` in `u : List (Option J)` (`0` if `j` never occurs). -/
noncomputable def unitCompletionSlot (u : List (Option J)) (j : J) : ℕ :=
  ((u.zipIdx 1).filterMap fun ⟨oj, t⟩ ↦
      @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some t) none).getLast?.getD 0

lemma unitCompletionSlot_def (u : List (Option J)) (j : J) :
    unitCompletionSlot u j =
      ((u.zipIdx 1).filterMap fun ⟨oj, t⟩ ↦
          @ite (Option ℕ) (oj = some j) (Classical.propDecidable _)
            (some t) none).getLast?.getD 0 :=
  rfl

private lemma map_getLast?_getD {α β : Type*} (g : α → β) (L : List α) (d₁ : β) (d₂ : α → β)
    (h : ∀ x ∈ L, g x = d₂ x) :
    ((L.map g).getLast?.getD d₁) = (L.getLast?.elim d₁ d₂) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => simpa using h a List.mem_cons_self
    | cons b L' =>
      simp only [List.map_cons, List.getLast?_cons_cons] at ih ⊢
      exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)

private lemma map_getLast?_elim {α β γ : Type*} (g : α → β) (L : List α) (d : γ) (f : β → γ) :
    ((L.map g).getLast?.elim d f) = (L.getLast?.elim d fun x ↦ f (g x)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L' =>
      simp only [List.map_cons, List.getLast?_cons_cons] at ih ⊢
      exact ih

private lemma unitCompletionSlot_aux (k : ℕ) (u : List (Option J)) (j : J) :
    ((((u.zipIdx (k + 1)).filterMap fun ⟨oj, t⟩ ↦
        @ite (Option ℕ) (oj = some j) (Classical.propDecidable _)
          (some t) none).getLast?.getD 0 : ℕ) : ℝ) =
      (((((u.zipIdx k).filterMap fun ⟨oj, t⟩ ↦
          oj.map fun j' ↦
            (⟨(t : ℝ), (t : ℝ) + 1, j', lt_add_one (t : ℝ)⟩ : PreemptiveSlot J)).filter
          fun s ↦ @decide (s.job = j) (Classical.propDecidable _)).getLast?).elim 0
        PreemptiveSlot.stop) := by
  let f₁ : Option J × ℕ → Option ℕ :=
    fun x ↦ @ite (Option ℕ) (x.1 = some j) (Classical.propDecidable _) (some x.2) none
  let f₂ : Option J × ℕ → Option (PreemptiveSlot J) :=
    fun x ↦
      x.1.map fun j' ↦
        (⟨(x.2 : ℝ), (x.2 : ℝ) + 1, j', lt_add_one (x.2 : ℝ)⟩ : PreemptiveSlot J)
  let f₀ : Option J × ℕ → Option (PreemptiveSlot J × ℕ) :=
    fun x ↦
      @ite (Option (PreemptiveSlot J × ℕ)) (x.1 = some j) (Classical.propDecidable _)
        (some ((⟨(x.2 : ℝ), (x.2 : ℝ) + 1, j, lt_add_one (x.2 : ℝ)⟩ : PreemptiveSlot J),
          x.2 + 1))
        none
  let base : List (PreemptiveSlot J × ℕ) := (u.zipIdx k).filterMap f₀
  have hmap1 : (u.zipIdx (k + 1)).filterMap f₁ = base.map Prod.snd := by
    induction u generalizing k with
    | nil => simp [base, f₁, f₀]
    | cons a u ih =>
      dsimp only [base]
      rw [List.zipIdx_cons, List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
      cases a with
      | none =>
        have hne : (none : Option J) ≠ some j := by simp
        simp only [f₁, f₀, @ite_eq_right _ (Classical.propDecidable _) hne]
        exact ih (k + 1)
      | some j' =>
        by_cases hj : j' = j
        · subst hj
          simp only [f₁, f₀, @ite_eq_left _ (Classical.propDecidable _) rfl]
          exact congrArg (List.cons (k + 1)) (ih (k + 1))
        · have hne : some j' ≠ some j := by simp [hj]
          simp only [f₁, f₀, @ite_eq_right _ (Classical.propDecidable _) hne]
          exact ih (k + 1)
  have hmap2 : ((u.zipIdx k).filterMap f₂).filter
      (fun s ↦ @decide (s.job = j) (Classical.propDecidable _)) = base.map Prod.fst := by
    clear hmap1
    induction u generalizing k with
    | nil => simp [base, f₂, f₀]
    | cons a u ih =>
      dsimp only [base, f₂, f₀]
      rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
      cases a with
      | none =>
        have hne : (none : Option J) ≠ some j := by simp
        rw [Option.map_none, @ite_eq_right _ (Classical.propDecidable _) hne]
        exact ih (k + 1)
      | some j' =>
        rw [Option.map_some, List.filter_cons]
        by_cases hj : j' = j
        · subst hj
          rw [@decide_eq_true _ (Classical.propDecidable _) rfl,
            @ite_eq_left _ (Classical.propDecidable _) rfl]
          simp only [↓reduceIte, List.map_cons]
          exact congrArg (List.cons _) (ih (k + 1))
        · have hne : some j' ≠ some j := by simp [hj]
          rw [@decide_eq_false _ (Classical.propDecidable _) hj,
            @ite_eq_right _ (Classical.propDecidable _) hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (k + 1)
  change ((List.filterMap f₁ (u.zipIdx (k + 1))).getLast?.getD 0 : ℝ) = _
  rw [hmap1, hmap2, map_getLast?_getD Prod.snd base 0 Prod.snd fun _ _ ↦ rfl,
    map_getLast?_elim Prod.fst base 0 PreemptiveSlot.stop]
  cases h : base.getLast? with
  | none => simp
  | some p =>
    have hp := List.mem_of_getLast? h
    simp only [base, f₀, List.mem_filterMap] at hp
    rcases hp with ⟨⟨oj, t⟩, _, hite⟩
    by_cases hjo : oj = some j
    · rw [@ite_eq_left _ (Classical.propDecidable _) hjo, Option.some.injEq] at hite
      rw [← hite]
      simp
    · rw [@ite_eq_right _ (Classical.propDecidable _) hjo] at hite
      simp at hite

/-- Completion time of `j` in `ofUnitList u` equals `(unitCompletionSlot u j : ℝ)`. -/
@[simp, grind =]
theorem completionTime_ofUnitList (u : List (Option J)) (j : J) :
    (ofUnitList u).completionTime j = (unitCompletionSlot u j : ℝ) := by
  rw [PreemptiveSchedule.completionTime_def, unitCompletionSlot_def]
  exact (unitCompletionSlot_aux 0 u j).symm

/-- Converts a no-idle schedule `f : Fin T → J` on horizon `T` to a discrete unit-slot list. -/
def ofNoIdleMap {T : ℕ} (f : Fin T → J) : List (Option J) :=
  (List.finRange T).map (fun t ↦ some (f t))

lemma ofNoIdleMap_length {T : ℕ} (f : Fin T → J) : (ofNoIdleMap f).length = T := by
  simp [ofNoIdleMap]

@[simp, grind =]
lemma ofNoIdleMap_getElem {T : ℕ} (f : Fin T → J) {t : ℕ} (ht : t < T) :
    (ofNoIdleMap f)[t]'(by rw [ofNoIdleMap_length]; exact ht) = some (f ⟨t, ht⟩) := by
  simp [ofNoIdleMap]

end UnitSchedules

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma unitCompletionSlot_triple {J : Type*} {a b c : J}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    unitCompletionSlot [some a, some b, some c] a = 1 ∧
      unitCompletionSlot [some a, some b, some c] b = 2 ∧
      unitCompletionSlot [some a, some b, some c] c = 3 := by
  have hstep : ∀ (x : Option J) (u : List (Option J)) (j : J) (k : ℕ),
      ((x :: u).zipIdx k).filterMap (fun ⟨oj, t⟩ ↦
          @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some t) none) =
        (@ite (List ℕ) (x = some j) (Classical.propDecidable _) [k] []) ++
          (u.zipIdx (k + 1)).filterMap (fun ⟨oj, t⟩ ↦
            @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some t) none) := by
    intro x u j k
    rw [List.zipIdx_cons, List.filterMap_cons]
    dsimp only
    by_cases h : x = some j
    · rw [@ite_eq_left _ (Classical.propDecidable _) h,
        @ite_eq_left _ (Classical.propDecidable _) h]; rfl
    · rw [@ite_eq_right _ (Classical.propDecidable _) h,
        @ite_eq_right _ (Classical.propDecidable _) h]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [unitCompletionSlot_def, hstep, hstep, hstep]
    rw [@ite_eq_left _ (Classical.propDecidable _) rfl,
      @ite_eq_right _ (Classical.propDecidable _) (by simpa using hab.symm),
      @ite_eq_right _ (Classical.propDecidable _) (by simpa using hac.symm)]
    simp
  · rw [unitCompletionSlot_def, hstep, hstep, hstep]
    rw [@ite_eq_right _ (Classical.propDecidable _) (by simpa using hab),
      @ite_eq_left _ (Classical.propDecidable _) rfl,
      @ite_eq_right _ (Classical.propDecidable _) (by simpa using hbc.symm)]
    simp
  · rw [unitCompletionSlot_def, hstep, hstep, hstep]
    rw [@ite_eq_right _ (Classical.propDecidable _) (by simpa using hac),
      @ite_eq_right _ (Classical.propDecidable _) (by simpa using hbc),
      @ite_eq_left _ (Classical.propDecidable _) rfl]
    simp

/-- Concrete feasible preemptive schedule on `Fin 3` with fractional preemption at `t = 0.5`
exhibiting `Intersects`, `AreIntersecting`, and `¬ OnlyIntegerPreemptions`. -/
theorem preemptive_witness_fractional_intersecting :
    let r : Fin 3 → ℝ := fun _ ↦ 0
    let p : Fin 3 → ℝ := fun _ ↦ 1
    let s₀ : PreemptiveSlot (Fin 3) := ⟨0, 1 / 2, 0, by norm_num⟩
    let s₁ : PreemptiveSlot (Fin 3) := ⟨1 / 2, 3 / 2, 1, by norm_num⟩
    let s₂ : PreemptiveSlot (Fin 3) := ⟨3 / 2, 2, 0, by norm_num⟩
    let s₃ : PreemptiveSlot (Fin 3) := ⟨2, 3, 2, by norm_num⟩
    let S : PreemptiveSchedule (Fin 3) := ⟨[s₀, s₁, s₂, s₃], by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_, ?_, fun _ h ↦ False.elim h, List.Pairwise.nil⟩
      · rintro s (rfl | rfl | rfl) <;> norm_num [s₀, s₁, s₂, s₃]
      · rintro s (rfl | rfl) <;> norm_num [s₁, s₂, s₃]
      · rintro s rfl; norm_num [s₂, s₃]⟩
    IsPreemptiveFeasible r p S ∧ Intersects S 1 0 ∧ ¬ OnlyIntegerPreemptions S := by
  intro r p s₀ s₁ s₂ s₃ S
  refine ⟨⟨fun j ↦ ?_, fun s hs ↦ ?_⟩, ?_, ?_⟩
  · fin_cases j <;>
      simp [S, PreemptiveSchedule.procTime_def, s₀, s₁, s₂, s₃,
        PreemptiveSlot.duration_apply, p] <;> norm_num
  · simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num [r, s₀, s₁, s₂, s₃]
  · refine ⟨by decide, 1 / 4, 1, 7 / 4, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [PreemptiveSchedule.activeJob_eq_some_iff]
      exact ⟨s₀, by simp [S], rfl, by norm_num [s₀], by norm_num [s₀]⟩
    · rw [PreemptiveSchedule.activeJob_eq_some_iff]
      exact ⟨s₁, by simp [S], rfl, by norm_num [s₁], by norm_num [s₁]⟩
    · rw [PreemptiveSchedule.activeJob_eq_some_iff]
      exact ⟨s₂, by simp [S], rfl, by norm_num [s₂], by norm_num [s₂]⟩
  · intro hunit
    obtain ⟨a, ha⟩ := hunit 0
    have h0 : S.activeJob (1 / 4 : ℝ) = some 0 :=
      (S.activeJob_eq_some_iff (1 / 4) 0).mpr ⟨s₀, by simp [S], rfl, by norm_num [s₀],
        by norm_num [s₀]⟩
    have h1 : S.activeJob (3 / 4 : ℝ) = some 1 :=
      (S.activeJob_eq_some_iff (3 / 4) 1).mpr ⟨s₁, by simp [S], rfl, by norm_num [s₁],
        by norm_num [s₁]⟩
    have ha0 := ha (1 / 4) ⟨by norm_num, by norm_num⟩
    have ha1 := ha (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [h0] at ha0; rw [h1] at ha1
    have h01 : (some (0 : Fin 3)) = some 1 := ha0.trans ha1.symm
    simp at h01

/-- Concrete unit-slot optimal schedule witness on `Fin 3` (`ofUnitList`) satisfying
`OnlyIntegerPreemptions` and `∀ i j, ¬ AreIntersecting S i j`. -/
theorem preemptive_witness_unit_nonintersecting :
    let u : List (Option (Fin 3)) := [some 0, some 1, some 2]
    let S := ofUnitList u
    OnlyIntegerPreemptions S ∧ (∀ i j : Fin 3, ¬ AreIntersecting S i j) ∧
      S.completionTime 0 = 1 ∧ S.completionTime 1 = 2 ∧ S.completionTime 2 = 3 := by
  intro u S
  have htriple := unitCompletionSlot_triple (a := (0 : Fin 3)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  refine ⟨onlyIntegerPreemptions_ofUnitList u, fun i j ⟨hij, _⟩ ↦ ?_, ?_, ?_, ?_⟩
  · rcases hij with ⟨hne, t₁, t₂, t₃, ht12, ht23, hj1, hi2, hj3⟩
    rw [PreemptiveSchedule.activeJob_eq_some_iff] at hj1 hi2 hj3
    rcases hj1 with ⟨s₁, hs₁, hjs₁, hcov₁⟩
    rcases hi2 with ⟨s₂, hs₂, his₂, hcov₂⟩
    rcases hj3 with ⟨s₃, hs₃, hjs₃, hcov₃⟩
    rw [ofUnitList_slots_mem_iff] at hs₁ hs₂ hs₃
    rcases hs₁ with ⟨t₁', ht₁', j₁, hget₁, ha₁, hb₁, hjb₁⟩
    rcases hs₂ with ⟨t₂', ht₂', i₂, hget₂, ha₂, hb₂, hib₂⟩
    rcases hs₃ with ⟨t₃', ht₃', j₃, hget₃, ha₃, hb₃, hjb₃⟩
    have hlt12 : t₁' < t₂' := by
      have : (t₁' : ℝ) < (t₂' : ℝ) + 1 := by linarith
      have : t₁' < t₂' + 1 := by exact_mod_cast this
      have hne' : t₁' ≠ t₂' := fun h ↦ by
        subst h
        have hji : j = i := by
          rw [← hjs₁, hjb₁, ← his₂, hib₂]
          exact Option.some.inj (hget₁.symm.trans hget₂)
        exact hne hji.symm
      omega
    have hlt23 : t₂' < t₃' := by
      have : (t₂' : ℝ) < (t₃' : ℝ) + 1 := by linarith
      have : t₂' < t₃' + 1 := by exact_mod_cast this
      have hne' : t₂' ≠ t₃' := fun h ↦ by
        subst h
        have hji : j = i := by
          rw [← hjs₃, hjb₃, ← his₂, hib₂]
          exact Option.some.inj (hget₃.symm.trans hget₂)
        exact hne hji.symm
      omega
    have hu : ∀ a b : ℕ, a < 3 → b < 3 →
        ([some (0 : Fin 3), some 1, some 2] : List (Option (Fin 3)))[a]? = some (some j) →
        ([some (0 : Fin 3), some 1, some 2] : List (Option (Fin 3)))[b]? = some (some j) →
        a = b := by
      intro a b ha hb hga hgb
      interval_cases a <;> interval_cases b <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hga hgb <;>
        first | rfl | exact absurd (hga.trans hgb.symm) (by decide)
    have h1 :
        ([some (0 : Fin 3), some 1, some 2] : List (Option (Fin 3)))[t₁']? = some (some j) := by
      rw [List.getElem?_eq_getElem ht₁', hget₁, ← hjb₁, hjs₁]
    have h3 :
        ([some (0 : Fin 3), some 1, some 2] : List (Option (Fin 3)))[t₃']? = some (some j) := by
      rw [List.getElem?_eq_getElem ht₃', hget₃, ← hjb₃, hjs₃]
    dsimp [u] at ht₁' ht₃'
    have heq13 := hu t₁' t₃' ht₁' ht₃' h1 h3
    omega
  · rw [completionTime_ofUnitList]
    change (unitCompletionSlot [some 0, some 1, some 2] 0 : ℝ) = 1
    rw [htriple.1]; norm_num
  · rw [completionTime_ofUnitList]
    change (unitCompletionSlot [some 0, some 1, some 2] 1 : ℝ) = 2
    rw [htriple.2.1]; norm_num
  · rw [completionTime_ofUnitList]
    change (unitCompletionSlot [some 0, some 1, some 2] 2 : ℝ) = 3
    rw [htriple.2.2]; norm_num

end Witnesses

end PreemptiveScheduling

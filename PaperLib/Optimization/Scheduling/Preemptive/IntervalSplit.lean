module

public import PaperLib.Optimization.Scheduling.Preemptive.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Unit-Interval Refinement and Local Gap Accounting

Provides continuous-time splitting, integer-interval overlap counting, local `[m₀, m₀ + 1)`
partitioning, and idle-gap detection for preemptive single-machine schedules:

- **Monotone completion-time objectives**: `MonotoneCoord` and `StrictMonoCoord.monotoneCoord`.
- **Schedule splitting (`splitAt`)**: splits slots straddling a real threshold `x` while preserving
  `activeJob`, `procTime`, `completionTime`, and `IsPreemptiveFeasible`.
- **Local `[m₀, m₀ + 1)` analysis (`midSlots`, `afterSlots`, `beforeProc`, `midProc`,
  `afterProc`)**: relates integer constancy before `m₀` to integer accumulated processing
  (`sum_proc_before_eq_nat`) and extracts a post-`m₀ + 1` completion tail whenever a job executes
  for duration `< 1` inside `[m₀, m₀ + 1)` (`exists_after_slot_of_mid_lt_one`).
- **Idle-gap search and counting (`findIdleGap`, `gapCount`)**: finds an uncovered subinterval
  `[g₁, g₂)` inside `[cur, hi)` or certifies full coverage (`gapCount = 0`), with strict
  gap-count decrease upon filling a gap (`gapCount_insert_spec`).

## Main declarations

- `PreemptiveScheduling.MonotoneCoord`, `PreemptiveScheduling.StrictMonoCoord.monotoneCoord`.
- `PreemptiveScheduling.splitAt`, `PreemptiveScheduling.splitAt_activeJob`,
  `PreemptiveScheduling.splitAt_procTime`, `PreemptiveScheduling.splitAt_completionTime`,
  `PreemptiveScheduling.splitAt_feasible`.
- `PreemptiveScheduling.exists_lower_int_bound`, `PreemptiveScheduling.exists_upper_int_bound`.
- `PreemptiveScheduling.midSlots`, `PreemptiveScheduling.afterSlots`,
  `PreemptiveScheduling.beforeProc`, `PreemptiveScheduling.midProc`,
  `PreemptiveScheduling.afterProc`, `PreemptiveScheduling.sum_proc_before_eq_nat`,
  `PreemptiveScheduling.exists_after_slot_of_mid_lt_one`.
- `PreemptiveScheduling.findIdleGap`, `PreemptiveScheduling.gapCount`,
  `PreemptiveScheduling.findIdleGap_spec`, `PreemptiveScheduling.findIdleGap_eq_none_implies`,
  `PreemptiveScheduling.gapCount_eq_zero_of_covered`,
  `PreemptiveScheduling.gapCount_pos_iff_isSome`, `PreemptiveScheduling.gapCount_insert_spec`.

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreemptiveScheduling

/-! ### Componentwise nondecreasing objectives -/

section MonotoneObj

variable {J : Type*}

/-- Componentwise nondecreasing property of a completion-time objective `F : (J → ℝ) → ℝ`. -/
@[expose] def MonotoneCoord (F : (J → ℝ) → ℝ) : Prop :=
  ∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → F C₁ ≤ F C₂

lemma monotoneCoord_def (F : (J → ℝ) → ℝ) :
    MonotoneCoord F = (∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → F C₁ ≤ F C₂) := rfl

@[simp, grind =]
lemma monotoneCoord_iff (F : (J → ℝ) → ℝ) :
    MonotoneCoord F ↔ ∀ C₁ C₂ : J → ℝ, (∀ j, C₁ j ≤ C₂ j) → F C₁ ≤ F C₂ := Iff.rfl

/-- Every componentwise strictly increasing objective is componentwise nondecreasing. -/
theorem StrictMonoCoord.monotoneCoord {F : (J → ℝ) → ℝ} (hF : StrictMonoCoord F) :
    MonotoneCoord F := by
  intro C₁ C₂ hle
  by_cases heq : C₁ = C₂
  · rw [heq]
  · have hex : ∃ i, C₁ i < C₂ i := by
      by_contra hnone
      push Not at hnone
      exact heq (funext fun j ↦ le_antisymm (hle j) (hnone j))
    exact (hF C₁ C₂ hle hex).le

end MonotoneObj

/-! ### Schedule splitting, overlap accounting, and before-`m₀` integrality -/

section SplittingAndOverlap

variable {J : Type*}

/-- Any two distinct slots in a pairwise disjoint list are ordered in time. -/
theorem mem_pairwise_slot_order {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start))
    {a b : PreemptiveSlot J} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    a.stop ≤ b.start ∨ b.stop ≤ a.start := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hpw.1 b hb')
    · exact Or.inr (hpw.1 a ha')
    · exact ih hpw.2 ha' hb'

/-- A pairwise non-overlapping slot list is duplicate-free. -/
theorem nodup_of_pairwise_slots {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) : L.Nodup := by
  refine List.Pairwise.imp (fun {a b} hab heq ↦ ?_) hpw
  rw [heq] at hab
  linarith [b.lt]

private lemma list_sum_ite_eq {α : Type*} (L : List α) (P : α → Prop) (g : α → ℝ) :
    ((L.filter fun a ↦ @decide (P a) (Classical.propDecidable _)).map g).sum =
      (L.map fun a ↦ @ite ℝ (P a) (Classical.propDecidable _) (g a) 0).sum := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : P a
    · rw [@decide_eq_true _ (Classical.propDecidable _) hp,
        @ite_eq_left _ (Classical.propDecidable _) hp]
      simp [ih]
    · rw [@decide_eq_false _ (Classical.propDecidable _) hp,
        @ite_eq_right _ (Classical.propDecidable _) hp, zero_add]
      simp [ih]

private lemma list_sum_add_split {α : Type*} (L : List α) (f₁ f₂ : α → ℝ) :
    (L.map fun a ↦ f₁ a + f₂ a).sum = (L.map f₁).sum + (L.map f₂).sum := by
  induction L with
  | nil => simp
  | cons a xs ih => simp [ih]; ring

private lemma list_sum_finset_swap {α β : Type*} (L : List α) (S : Finset β) (f : α → β → ℝ) :
    (L.map fun a ↦ ∑ k ∈ S, f a k).sum = ∑ k ∈ S, (L.map fun a ↦ f a k).sum := by
  induction L with
  | nil => simp
  | cons a xs ih => simp [ih, Finset.sum_add_distrib]

private noncomputable def splitSlotAt (s : PreemptiveSlot J) (x : ℝ) : List (PreemptiveSlot J) :=
  @dite _ (s.start < x ∧ x < s.stop) (Classical.propDecidable _)
    (fun h ↦ [⟨s.start, x, s.job, h.1⟩, ⟨x, s.stop, s.job, h.2⟩])
    (fun _ ↦ [s])

private lemma splitSlotAt_pos {s : PreemptiveSlot J} {x : ℝ} (h : s.start < x ∧ x < s.stop) :
    splitSlotAt s x = [⟨s.start, x, s.job, h.1⟩, ⟨x, s.stop, s.job, h.2⟩] := by
  rw [splitSlotAt, @dite_eq_left _ (Classical.propDecidable _) h]

private lemma splitSlotAt_neg {s : PreemptiveSlot J} {x : ℝ} (h : ¬ (s.start < x ∧ x < s.stop)) :
    splitSlotAt s x = [s] := by
  rw [splitSlotAt, @dite_eq_right _ (Classical.propDecidable _) h]

private lemma splitSlotAt_pairwise (s : PreemptiveSlot J) (x : ℝ) :
    (splitSlotAt s x).Pairwise (fun a b ↦ a.stop ≤ b.start) := by
  by_cases h : s.start < x ∧ x < s.stop
  · rw [splitSlotAt_pos h, List.pairwise_cons]
    refine ⟨fun a ha ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp ha]
  · rw [splitSlotAt_neg h]; exact List.pairwise_singleton _ _

private lemma splitSlotAt_bounds (s : PreemptiveSlot J) (x : ℝ)
    {u : PreemptiveSlot J} (hu : u ∈ splitSlotAt s x) :
    s.start ≤ u.start ∧ u.stop ≤ s.stop ∧ u.job = s.job ∧ (u.stop ≤ x ∨ x ≤ u.start) := by
  by_cases h : s.start < x ∧ x < s.stop
  · rw [splitSlotAt_pos h] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨le_rfl, h.2.le, rfl, Or.inl le_rfl⟩
    · exact ⟨h.1.le, le_rfl, rfl, Or.inr le_rfl⟩
  · rw [splitSlotAt_neg h, List.mem_singleton] at hu
    rw [hu]
    have hsplit : s.stop ≤ x ∨ x ≤ s.start := by
      by_contra hnot
      push Not at hnot
      exact h ⟨hnot.2, hnot.1⟩
    exact ⟨le_rfl, le_rfl, rfl, hsplit⟩

/-- Refines `S` by splitting any execution slot straddling `x : ℝ`. -/
noncomputable def splitAt (S : PreemptiveSchedule J) (x : ℝ) : PreemptiveSchedule J :=
  ⟨S.slots.flatMap (fun s ↦ splitSlotAt s x), by
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ ↦ splitSlotAt_pairwise s x,
      S.pairwise_disjoint.imp fun {a b} hab u hu v hv ↦ ?_⟩
    exact (splitSlotAt_bounds a x hu).2.1.trans (hab.trans (splitSlotAt_bounds b x hv).1)⟩

/-- No slot of `splitAt S x` straddles `x`. -/
theorem splitAt_slots_boundary (S : PreemptiveSchedule J) (x : ℝ)
    {s : PreemptiveSlot J} (hs : s ∈ (splitAt S x).slots) :
    s.stop ≤ x ∨ x ≤ s.start := by
  dsimp [splitAt] at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨s₀, _, hu⟩
  exact (splitSlotAt_bounds s₀ x hu).2.2.2

/-- Splitting at `x` preserves global `[a, b]` bounds on all slots. -/
theorem splitAt_slots_subset_range (S : PreemptiveSchedule J) (x a b : ℝ)
    (hbounds : ∀ s ∈ S.slots, a ≤ s.start ∧ s.stop ≤ b)
    {u : PreemptiveSlot J} (hu : u ∈ (splitAt S x).slots) :
    a ≤ u.start ∧ u.stop ≤ b := by
  dsimp [splitAt] at hu
  rw [List.mem_flatMap] at hu
  rcases hu with ⟨s₀, hs₀, hus⟩
  have hb₀ := hbounds s₀ hs₀
  have hb := splitSlotAt_bounds s₀ x hus
  exact ⟨hb₀.1.trans hb.1, hb.2.1.trans hb₀.2⟩

/-- Successively splitting at `m₀` and `m₀ + 1` leaves every slot respecting both boundaries. -/
theorem splitAt_two_boundaries (S : PreemptiveSchedule J) (m₀ : ℤ)
    {s : PreemptiveSlot J} (hs : s ∈ (splitAt (splitAt S (m₀ : ℝ)) ((m₀ : ℝ) + 1)).slots) :
    (s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start) ∧
      (s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start) := by
  refine ⟨?_, splitAt_slots_boundary _ ((m₀ : ℝ) + 1) hs⟩
  dsimp [splitAt] at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨u, hu, hus⟩
  have hb := splitSlotAt_bounds u ((m₀ : ℝ) + 1) hus
  rcases splitAt_slots_boundary S (m₀ : ℝ) hu with h1 | h1
  · exact Or.inl (hb.2.1.trans h1)
  · exact Or.inr (h1.trans hb.1)

/-- `splitAt S x` preserves the active job at every time `t`. -/
@[simp, grind =]
theorem splitAt_activeJob (S : PreemptiveSchedule J) (x t : ℝ) :
    (splitAt S x).activeJob t = S.activeJob t := by
  cases h : S.activeJob t with
  | none =>
    rw [PreemptiveSchedule.activeJob_eq_none_iff] at h ⊢
    intro u hu hcov
    dsimp [splitAt] at hu
    rw [List.mem_flatMap] at hu
    rcases hu with ⟨s, hs, hus⟩
    have hb := splitSlotAt_bounds s x hus
    exact h s hs ⟨hb.1.trans hcov.1, hcov.2.trans_le hb.2.1⟩
  | some j =>
    rw [PreemptiveSchedule.activeJob_eq_some_iff] at h ⊢
    rcases h with ⟨s, hs, rfl, hst, hsp⟩
    by_cases hsplit : s.start < x ∧ x < s.stop
    · by_cases htx : t < x
      · refine ⟨⟨s.start, x, s.job, hsplit.1⟩, ?_, rfl, hst, htx⟩
        dsimp [splitAt]; rw [List.mem_flatMap]
        exact ⟨s, hs, by rw [splitSlotAt_pos hsplit]; exact List.mem_cons_self⟩
      · refine ⟨⟨x, s.stop, s.job, hsplit.2⟩, ?_, rfl, not_lt.mp htx, hsp⟩
        dsimp [splitAt]; rw [List.mem_flatMap]
        refine ⟨s, hs, by rw [splitSlotAt_pos hsplit]; simp⟩
    · refine ⟨s, ?_, rfl, hst, hsp⟩
      dsimp [splitAt]; rw [List.mem_flatMap]
      exact ⟨s, hs, by rw [splitSlotAt_neg hsplit]; exact List.mem_singleton.mpr rfl⟩

/-- `splitAt S x` preserves every job's total processing time. -/
@[simp, grind =]
theorem splitAt_procTime (S : PreemptiveSchedule J) (x : ℝ) (ℓ : J) :
    (splitAt S x).procTime ℓ = S.procTime ℓ := by
  classical
  rw [PreemptiveSchedule.procTime_def, PreemptiveSchedule.procTime_def]
  dsimp [splitAt]
  have hsum : ∀ (L : List (PreemptiveSlot J)) (g : PreemptiveSlot J → ℝ),
      ((L.flatMap (fun s ↦ splitSlotAt s x)).map g).sum =
        (L.map fun s ↦ ((splitSlotAt s x).map g).sum).sum := by
    intro L g; induction L with | nil => simp | cons a L ih => simp [ih]
  rw [hsum]
  congr 1
  apply List.map_congr_left
  intro s _
  by_cases hsplit : s.start < x ∧ x < s.stop
  · rw [splitSlotAt_pos hsplit]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hj : s.job = ℓ <;> simp [hj]
  · rw [splitSlotAt_neg hsplit]; simp

/-- `splitAt S x` preserves every job's completion time. -/
@[simp, grind =]
theorem splitAt_completionTime (S : PreemptiveSchedule J) (x : ℝ) (ℓ : J) :
    (splitAt S x).completionTime ℓ = S.completionTime ℓ := by
  by_cases hpos : 0 < S.procTime ℓ
  · have hpos' : 0 < (splitAt S x).procTime ℓ := by
      rw [splitAt_procTime S x ℓ]; exact hpos
    obtain ⟨s', hs', hs'j, hs'ct, _⟩ :=
      (splitAt S x).exists_last_slot_of_procTime_pos hpos'
    obtain ⟨s, hs, hsj, hsct, hsmax⟩ := S.exists_last_slot_of_procTime_pos hpos
    rw [hs'ct, hsct]
    apply le_antisymm
    · dsimp [splitAt] at hs'
      rw [List.mem_flatMap] at hs'
      rcases hs' with ⟨s₀, hs₀, hu⟩
      have hb := splitSlotAt_bounds s₀ x hu
      exact hb.2.1.trans (hsct ▸ hsmax s₀ hs₀ (hs'j ▸ hb.2.2.1.symm))
    · by_cases hsplit : s.start < x ∧ x < s.stop
      · let u : PreemptiveSlot J := ⟨x, s.stop, s.job, hsplit.2⟩
        have hu : u ∈ (splitAt S x).slots := by
          dsimp [splitAt]; rw [List.mem_flatMap]
          refine ⟨s, hs, by rw [splitSlotAt_pos hsplit]; simp [u]⟩
        rw [← hs'ct]
        exact (splitAt S x).stop_le_completionTime (s := u) hpos' hu hsj
      · have hu : s ∈ (splitAt S x).slots := by
          dsimp [splitAt]; rw [List.mem_flatMap]
          exact ⟨s, hs, by rw [splitSlotAt_neg hsplit]; exact List.mem_singleton.mpr rfl⟩
        rw [← hs'ct]
        exact (splitAt S x).stop_le_completionTime hpos' hu hsj
  · have hzero : S.procTime ℓ = 0 := le_antisymm (not_lt.mp hpos) (S.procTime_nonneg ℓ)
    have hnone : ¬ ∃ s ∈ S.slots, s.job = ℓ := by
      rintro ⟨s, hs, hj⟩
      rw [PreemptiveSchedule.procTime_def] at hzero
      have hmem : s.duration ∈ S.slots.map
          (fun u ↦ @ite _ (u.job = ℓ) (Classical.propDecidable _) u.duration 0) :=
        List.mem_map.mpr ⟨s, hs, by rw [@ite_eq_left _ (Classical.propDecidable _) hj]⟩
      have hnn : ∀ u ∈ S.slots.map
          (fun u ↦ @ite _ (u.job = ℓ) (Classical.propDecidable _) u.duration 0), 0 ≤ u := by
        intro u hu; rcases List.mem_map.mp hu with ⟨y, _, rfl⟩
        by_cases hy : y.job = ℓ
        · rw [@ite_eq_left _ (Classical.propDecidable _) hy]; exact y.duration_pos.le
        · rw [@ite_eq_right _ (Classical.propDecidable _) hy]
      have hpos_d := lt_of_lt_of_le s.duration_pos (List.single_le_sum hnn s.duration hmem)
      linarith
    have hnone' : ¬ ∃ u ∈ (splitAt S x).slots, u.job = ℓ := by
      rintro ⟨u, hu, hj⟩
      dsimp [splitAt] at hu
      rw [List.mem_flatMap] at hu
      rcases hu with ⟨s, hs, hus⟩
      exact hnone ⟨s, hs, (splitSlotAt_bounds s x hus).2.2.1.symm.trans hj⟩
    have hc1 : S.completionTime ℓ = 0 := by
      rw [PreemptiveSchedule.completionTime_def]
      have hf :
          (S.slots.filter fun u ↦ @decide (u.job = ℓ) (Classical.propDecidable _)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu hd; exact hnone ⟨u, hu, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩
      simp [hf]
    have hc2 : (splitAt S x).completionTime ℓ = 0 := by
      rw [PreemptiveSchedule.completionTime_def]
      have hf : ((splitAt S x).slots.filter fun u ↦
          @decide (u.job = ℓ) (Classical.propDecidable _)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu hd; exact hnone' ⟨u, hu, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩
      simp [hf]
    rw [hc1, hc2]

/-- `splitAt S x` preserves schedule feasibility. -/
theorem splitAt_feasible {r p : J → ℝ} {S : PreemptiveSchedule J} (x : ℝ)
    (hfeas : IsPreemptiveFeasible r p S) : IsPreemptiveFeasible r p (splitAt S x) := by
  refine ⟨fun j ↦ (splitAt_procTime S x j).trans (hfeas.1 j), fun u hu ↦ ?_⟩
  dsimp [splitAt] at hu
  rw [List.mem_flatMap] at hu
  rcases hu with ⟨s, hs, hus⟩
  have hb := splitSlotAt_bounds s x hus
  rw [hb.2.2.1]
  exact (hfeas.2 s hs).trans hb.1

private noncomputable def slotOverlap (s : PreemptiveSlot J) (k : ℤ) : ℝ :=
  max 0 (min s.stop ((k : ℝ) + 1) - max s.start (k : ℝ))

private lemma slotOverlap_eq_zero_of_stop_le {s : PreemptiveSlot J} {k : ℤ}
    (hle : s.stop ≤ (k : ℝ)) : slotOverlap s k = 0 := by
  rw [slotOverlap, max_eq_left_iff]
  have h1 : min s.stop ((k : ℝ) + 1) ≤ (k : ℝ) := (min_le_left s.stop _).trans hle
  have h2 : (k : ℝ) ≤ max s.start (k : ℝ) := le_max_right _ _
  linarith

private lemma slotOverlap_eq_zero_of_le_start {s : PreemptiveSlot J} {k : ℤ}
    (hle : (k : ℝ) + 1 ≤ s.start) : slotOverlap s k = 0 := by
  rw [slotOverlap, max_eq_left_iff]
  have h1 : min s.stop ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := min_le_right _ _
  have h2 : (k : ℝ) + 1 ≤ max s.start (k : ℝ) := le_trans hle (le_max_left _ _)
  linarith

private lemma sum_slotOverlap_Ico (s : PreemptiveSlot J) (a b : ℤ)
    (ha : (a : ℝ) ≤ s.start) (hb : s.stop ≤ (b : ℝ)) :
    ∑ k ∈ Finset.Ico a b, slotOverlap s k = s.duration := by
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) := ha.trans (s.lt.le.trans hb)
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).toNat, by omega⟩
  subst hn
  have hgen : ∀ (n : ℕ) (a : ℤ) (s : PreemptiveSlot J),
      (a : ℝ) ≤ s.start → s.stop ≤ (a : ℝ) + (n : ℝ) →
      ∑ k ∈ Finset.Ico a (a + (n : ℤ)), slotOverlap s k = s.duration := by
    intro n
    induction n with
    | zero =>
      intro a s ha hb
      push_cast at hb
      exfalso; linarith [s.lt]
    | succ n ih =>
      intro a s ha hb
      have hsplit : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
          insert a (Finset.Ico (a + 1) (a + ((n + 1 : ℕ) : ℤ))) := by
        ext x; simp [Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      by_cases hstop : s.stop ≤ (a : ℝ) + 1
      · have hrest : ∑ k ∈ Finset.Ico (a + 1) (a + ((n + 1 : ℕ) : ℤ)), slotOverlap s k = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk1 : (a : ℝ) + 1 ≤ (k : ℝ) := by
            have := (Finset.mem_Ico.mp hk).1
            exact_mod_cast this
          exact slotOverlap_eq_zero_of_stop_le (hstop.trans hk1)
        rw [hrest, add_zero, slotOverlap, min_eq_left hstop, max_eq_left ha,
          max_eq_right (sub_pos.mpr s.lt).le, PreemptiveSlot.duration_apply]
      · have hgt : (a : ℝ) + 1 < s.stop := lt_of_not_ge hstop
        by_cases hstart : (a : ℝ) + 1 ≤ s.start
        · have hzero : slotOverlap s a = 0 := slotOverlap_eq_zero_of_le_start hstart
          rw [hzero, zero_add]
          have heq : a + ((n + 1 : ℕ) : ℤ) = (a + 1) + (n : ℤ) := by omega
          rw [heq]
          exact ih (a + 1) s (by push_cast; exact hstart) (by push_cast at hb ⊢; linarith)
        · have hlt : s.start < (a : ℝ) + 1 := lt_of_not_ge hstart
          have hfirst : slotOverlap s a = (a : ℝ) + 1 - s.start := by
            rw [slotOverlap, min_eq_right hgt.le, max_eq_left ha,
              max_eq_right (sub_nonneg.mpr hlt.le)]
          let s' : PreemptiveSlot J := ⟨(a : ℝ) + 1, s.stop, s.job, hgt⟩
          have hs' : ∀ k : ℤ, a + 1 ≤ k → slotOverlap s k = slotOverlap s' k := by
            intro k hk
            have hk1 : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
            rw [slotOverlap, slotOverlap,
              max_eq_right (hlt.le.trans hk1), max_eq_right hk1]
          have hcongr : ∑ k ∈ Finset.Ico (a + 1) (a + ((n + 1 : ℕ) : ℤ)), slotOverlap s k =
              ∑ k ∈ Finset.Ico (a + 1) ((a + 1) + (n : ℤ)), slotOverlap s' k := by
            have heq : a + ((n + 1 : ℕ) : ℤ) = (a + 1) + (n : ℤ) := by omega
            rw [heq]
            exact Finset.sum_congr rfl fun k hk ↦ hs' k (Finset.mem_Ico.mp hk).1
          rw [hfirst, hcongr, ih (a + 1) s' (by push_cast; exact le_rfl)
            (by push_cast at hb ⊢; linarith)]
          simp [s', PreemptiveSlot.duration_apply]
  exact hgen n a s ha (by push_cast at hb ⊢; exact hb)

private lemma slotOverlap_eq_zero_of_not_active {L : List (PreemptiveSlot J)}
    {k : ℤ} (hne : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
      ∀ s ∈ L, ¬ (s.start ≤ t ∧ t < s.stop))
    {s : PreemptiveSlot J} (hs : s ∈ L) : slotOverlap s k = 0 := by
  rw [slotOverlap, max_eq_left_iff]
  by_contra hlt
  push Not at hlt
  have hcov_lo : max s.start (k : ℝ) < min s.stop ((k : ℝ) + 1) := by linarith
  have h1 : (k : ℝ) ≤ max s.start (k : ℝ) := le_max_right _ _
  have h2 : max s.start (k : ℝ) < (k : ℝ) + 1 := hcov_lo.trans_le (min_le_right _ _)
  have h3 : s.start ≤ max s.start (k : ℝ) := le_max_left _ _
  have h4 : max s.start (k : ℝ) < s.stop := hcov_lo.trans_le (min_le_left _ _)
  exact hne (max s.start (k : ℝ)) ⟨h1, h2⟩ s hs ⟨h3, h4⟩

private lemma slotOverlap_sum_of_covers {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) (a b : ℝ) (hab : a ≤ b)
    (hcov : ∀ t ∈ Set.Ico a b, ∃ s ∈ L, s.start ≤ t ∧ t < s.stop) :
    (L.map fun s ↦ max 0 (min s.stop b - max s.start a)).sum = b - a := by
  induction L generalizing a with
  | nil =>
    by_cases heq : a = b
    · subst heq; simp
    · exfalso
      obtain ⟨_, hmem, _⟩ := hcov a ⟨le_rfl, lt_of_le_of_ne hab heq⟩
      simp at hmem
  | cons s L ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.sum_cons]
    by_cases hsb : b ≤ s.start
    · have heq : a = b := by
        by_contra hne
        obtain ⟨w, hw, hws⟩ := hcov a ⟨le_rfl, lt_of_le_of_ne hab hne⟩
        rcases List.mem_cons.mp hw with rfl | hwL
        · exact absurd (le_antisymm hab (hsb.trans hws.1)) hne
        · have := hpw.1 w hwL
          exact absurd (le_antisymm hab (hsb.trans (s.lt.le.trans (this.trans hws.1)))) hne
      subst heq
      have hzero : max 0 (min s.stop a - max s.start a) = 0 := by
        rw [max_eq_left_iff]
        have := min_le_right s.stop a
        have := le_max_right s.start a
        linarith
      have htz : (L.map fun u ↦ max 0 (min u.stop a - max u.start a)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        rw [max_eq_left_iff]
        have := min_le_right u.stop a
        have := le_max_right u.start a
        linarith
      rw [hzero, htz, zero_add, sub_self]
    · rcases le_or_gt s.stop a with hsa | hsa
      · have hzero : max 0 (min s.stop b - max s.start a) = 0 := by
          rw [max_eq_left_iff]
          have := min_le_left s.stop b
          have := le_max_right s.start a
          linarith
        rw [hzero, zero_add]
        refine ih hpw.2 a hab fun t ht ↦ ?_
        obtain ⟨w, hw, hwt⟩ := hcov t ht
        rcases List.mem_cons.mp hw with rfl | hwL
        · exfalso; linarith [ht.1]
        · exact ⟨w, hwL, hwt⟩
      · have hle_sa : s.start ≤ a := by
          by_contra hlt
          have hsa_gt : a < s.start := lt_of_not_ge hlt
          have hab_lt : a < b := hsa_gt.trans (lt_of_not_ge hsb)
          obtain ⟨w, hw, hwt⟩ := hcov a ⟨le_rfl, hab_lt⟩
          rcases List.mem_cons.mp hw with rfl | hwL
          · linarith
          · have := hpw.1 w hwL; linarith [s.lt]
        by_cases hstop_b : b ≤ s.stop
        · have hfirst : max 0 (min s.stop b - max s.start a) = b - a := by
            rw [min_eq_right hstop_b, max_eq_right hle_sa, max_eq_right (sub_nonneg.mpr hab)]
          have htail : (L.map fun u ↦ max 0 (min u.stop b - max u.start a)).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            rw [max_eq_left_iff]
            have := hpw.1 u hu
            have := min_le_right u.stop b
            have := le_max_left u.start a
            linarith
          rw [hfirst, htail, add_zero]
        · have hlt_sb : s.stop < b := lt_of_not_ge hstop_b
          have hfirst : max 0 (min s.stop b - max s.start a) = s.stop - a := by
            rw [min_eq_left hlt_sb.le, max_eq_right hle_sa, max_eq_right (sub_nonneg.mpr hsa.le)]
          have htail : (L.map fun u ↦ max 0 (min u.stop b - max u.start a)).sum =
              (L.map fun u ↦ max 0 (min u.stop b - max u.start s.stop)).sum := by
            congr 1; apply List.map_congr_left
            intro u hu
            have := hpw.1 u hu
            rw [max_eq_left (hsa.le.trans this), max_eq_left this]
          rw [hfirst, htail, ih hpw.2 s.stop hlt_sb.le]
          · ring
          · intro t ht
            obtain ⟨w, hw, hwt⟩ := hcov t ⟨hsa.le.trans ht.1, ht.2⟩
            rcases List.mem_cons.mp hw with rfl | hwL
            · exfalso; linarith [ht.1]
            · exact ⟨w, hwL, hwt⟩

private lemma slotOverlap_zero_of_active_ne {S : PreemptiveSchedule J} {k : ℤ} {j₀ j : J}
    (hc : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S.activeJob t = some j₀) (hne : j₀ ≠ j)
    {s : PreemptiveSlot J} (hs : s ∈ S.slots) (hj : s.job = j) : slotOverlap s k = 0 := by
  rw [slotOverlap, max_eq_left_iff]
  by_contra hlt
  push Not at hlt
  let t := max s.start (k : ℝ)
  have ht1 : (k : ℝ) ≤ t := le_max_right _ _
  have ht2 : t < (k : ℝ) + 1 :=
    (by linarith : t < min s.stop ((k : ℝ) + 1)).trans_le (min_le_right _ _)
  have hts1 : s.start ≤ t := le_max_left _ _
  have hts2 : t < s.stop :=
    (by linarith : t < min s.stop ((k : ℝ) + 1)).trans_le (min_le_left _ _)
  have hact1 : S.activeJob t = some j := (S.activeJob_eq_some_iff t j).mpr ⟨s, hs, hj, hts1, hts2⟩
  have hact2 := hc t ⟨ht1, ht2⟩
  exact hne (Option.some.inj (hact2.symm.trans hact1))

private lemma sum_overlap_unit_eq {S : PreemptiveSchedule J} {k : ℤ} {c : Option J}
    (hc : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S.activeJob t = c) (j : J) :
    (S.slots.map fun s ↦ @ite _ (s.job = j) (Classical.propDecidable _) (slotOverlap s k) 0).sum =
      @ite ℝ (c = some j) (Classical.propDecidable _) 1 0 := by
  classical
  cases c with
  | none =>
    have hne : (none : Option J) ≠ some j := by simp
    rw [@ite_eq_right _ (Classical.propDecidable _) hne]
    apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    by_cases hj : s.job = j
    · rw [@ite_eq_left _ (Classical.propDecidable _) hj]
      refine slotOverlap_eq_zero_of_not_active (fun t ht u hu hcov ↦ ?_) hs
      have hact := hc t ht
      rw [PreemptiveSchedule.activeJob_eq_none_iff] at hact
      exact hact u hu hcov
    · rw [@ite_eq_right _ (Classical.propDecidable _) hj]
  | some j₀ =>
    by_cases hj0 : j₀ = j
    · subst hj0
      rw [@ite_eq_left _ (Classical.propDecidable _) rfl]
      let L_j := S.slots.filter (fun s ↦ @decide (s.job = j₀) (Classical.propDecidable _))
      have hcov : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), ∃ s ∈ L_j, s.start ≤ t ∧ t < s.stop := by
        intro t ht
        have hact := hc t ht
        rw [PreemptiveSchedule.activeJob_eq_some_iff] at hact
        rcases hact with ⟨s, hs, hjob, hcov'⟩
        exact ⟨s, List.mem_filter.mpr ⟨hs, @decide_eq_true _ (Classical.propDecidable _) hjob⟩,
          hcov'⟩
      have hcov_sum := slotOverlap_sum_of_covers (S.pairwise_disjoint.filter _)
        (k : ℝ) ((k : ℝ) + 1) (by linarith) hcov
      have hfilt_sum :
          (S.slots.map fun s ↦ @ite _ (s.job = j₀) (Classical.propDecidable _)
            (slotOverlap s k) 0).sum =
            (L_j.map fun s ↦ slotOverlap s k).sum := by
        rw [← list_sum_ite_eq S.slots (fun s ↦ s.job = j₀) (fun s ↦ slotOverlap s k)]
      rw [hfilt_sum]
      simpa [slotOverlap] using hcov_sum
    · have hne : some j₀ ≠ some j := by simp [hj0]
      rw [@ite_eq_right _ (Classical.propDecidable _) hne]
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      by_cases hj : s.job = j
      · rw [@ite_eq_left _ (Classical.propDecidable _) hj]
        exact slotOverlap_zero_of_active_ne hc hj0 hs hj
      · rw [@ite_eq_right _ (Classical.propDecidable _) hj]

/-- Every finite list of execution slots admits an integer lower bound on all start times. -/
theorem exists_lower_int_bound (L : List (PreemptiveSlot J)) :
    ∃ a : ℤ, ∀ s ∈ L, (a : ℝ) ≤ s.start := by
  refine ⟨(L.map fun s ↦ ⌊s.start⌋).foldl min 0, fun s hs ↦ ?_⟩
  have hfold : ∀ (K : List ℤ) (init : ℤ), ∀ z ∈ K, K.foldl min init ≤ z := by
    intro K
    induction K with
    | nil => simp
    | cons x xs ih =>
      intro init z hz
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | hzx
      · have hfold_le : ∀ (M : List ℤ) (i : ℤ), M.foldl min i ≤ i := by
          intro M; induction M with
          | nil => intro i; exact le_rfl
          | cons y ys ih2 =>
            intro i; rw [List.foldl_cons]
            exact (ih2 (min i y)).trans (min_le_left i y)
        exact (hfold_le xs (min init z)).trans (min_le_right init z)
      · exact ih (min init x) z hzx
  have hmem : ⌊s.start⌋ ∈ L.map (fun u ↦ ⌊u.start⌋) := List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle : ((L.map fun s ↦ ⌊s.start⌋).foldl min 0 : ℤ) ≤ ⌊s.start⌋ :=
    hfold _ 0 ⌊s.start⌋ hmem
  have hleR : (((L.map fun s ↦ ⌊s.start⌋).foldl min 0 : ℤ) : ℝ) ≤ (⌊s.start⌋ : ℝ) := by
    exact_mod_cast hle
  exact hleR.trans (Int.floor_le s.start)

/-- Every finite list of execution slots admits an integer upper bound on all stop times. -/
theorem exists_upper_int_bound (L : List (PreemptiveSlot J)) :
    ∃ b : ℤ, ∀ s ∈ L, s.stop ≤ (b : ℝ) := by
  refine ⟨(L.map fun s ↦ ⌈s.stop⌉).foldl max 0, fun s hs ↦ ?_⟩
  have hfold : ∀ (K : List ℤ) (init : ℤ), ∀ z ∈ K, z ≤ K.foldl max init := by
    intro K
    induction K with
    | nil => simp
    | cons x xs ih =>
      intro init z hz
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | hzx
      · have hfold_ge : ∀ (M : List ℤ) (i : ℤ), i ≤ M.foldl max i := by
          intro M; induction M with
          | nil => intro i; exact le_rfl
          | cons y ys ih2 =>
            intro i; rw [List.foldl_cons]
            exact (le_max_left i y).trans (ih2 (max i y))
        exact (le_max_right init z).trans (hfold_ge xs (max init z))
      · exact ih (max init x) z hzx
  have hmem : ⌈s.stop⌉ ∈ L.map (fun u ↦ ⌈u.stop⌉) := List.mem_map.mpr ⟨s, hs, rfl⟩
  have hle : ⌈s.stop⌉ ≤ ((L.map fun s ↦ ⌈s.stop⌉).foldl max 0 : ℤ) :=
    hfold _ 0 ⌈s.stop⌉ hmem
  have hleR : (⌈s.stop⌉ : ℝ) ≤ (((L.map fun s ↦ ⌈s.stop⌉).foldl max 0 : ℤ) : ℝ) := by
    exact_mod_cast hle
  exact (Int.le_ceil s.stop).trans hleR

/-- Total processing time assigned to `j` in slots finishing at or before `m₀`. -/
@[expose] noncomputable def beforeProc (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) : ℝ :=
  (S.slots.map fun s ↦
    @ite ℝ (s.job = j ∧ s.stop ≤ (m₀ : ℝ)) (Classical.propDecidable _) s.duration 0).sum

lemma beforeProc_def (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    beforeProc S m₀ j =
      (S.slots.map fun s ↦
        @ite ℝ (s.job = j ∧ s.stop ≤ (m₀ : ℝ)) (Classical.propDecidable _) s.duration 0).sum :=
  rfl

/-- `beforeProc` is always nonnegative. -/
theorem beforeProc_nonneg (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    0 ≤ beforeProc S m₀ j := by
  classical
  dsimp [beforeProc]
  apply List.sum_nonneg; intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  by_cases h : s.job = j ∧ s.stop ≤ (m₀ : ℝ)
  · rw [@ite_eq_left _ (Classical.propDecidable _) h]; exact s.duration_pos.le
  · rw [@ite_eq_right _ (Classical.propDecidable _) h]

/-- If `S` is constant on every `[k, k + 1)` for `k < m₀` and no slot straddles `m₀`, then every
job accumulates a natural-number processing duration before `m₀`. -/
theorem sum_proc_before_eq_nat (S : PreemptiveSchedule J) (m₀ : ℤ)
    (hbefore : ∀ k : ℤ, k < m₀ →
      ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S.activeJob t = a)
    (hsplit : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start) (j : J) :
    ∃ n : ℕ, beforeProc S m₀ j = (n : ℝ) := by
  classical
  rw [beforeProc_def]
  obtain ⟨a₀, ha₀⟩ := exists_lower_int_bound S.slots
  have hslot_eq : ∀ s ∈ S.slots,
      @ite ℝ (s.job = j ∧ s.stop ≤ (m₀ : ℝ)) (Classical.propDecidable _) s.duration 0 =
        ∑ k ∈ Finset.Ico a₀ m₀,
          @ite ℝ (s.job = j) (Classical.propDecidable _) (slotOverlap s k) 0 := by
    intro s hs
    by_cases hstop : s.stop ≤ (m₀ : ℝ)
    · by_cases hj : s.job = j
      · rw [@ite_eq_left _ (Classical.propDecidable _) ⟨hj, hstop⟩]
        simp only [hj, ↓reduceIte]
        exact (sum_slotOverlap_Ico s a₀ m₀ (ha₀ s hs) hstop).symm
      · rw [@ite_eq_right _ (Classical.propDecidable _) (fun h ↦ hj h.1)]
        simp [hj]
    · rw [@ite_eq_right _ (Classical.propDecidable _) (fun h ↦ hstop h.2)]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : (k : ℝ) + 1 ≤ (m₀ : ℝ) := by
        have := (Finset.mem_Ico.mp hk).2
        exact_mod_cast this
      have hstart : (m₀ : ℝ) ≤ s.start := (hsplit s hs).resolve_left hstop
      have hzero : slotOverlap s k = 0 := slotOverlap_eq_zero_of_le_start (hk1.trans hstart)
      by_cases hj : s.job = j <;> simp [hj, hzero]
  rw [List.map_congr_left hslot_eq, list_sum_finset_swap]
  have hfin : ∀ F : Finset ℤ, (∀ k ∈ F, k < m₀) →
      ∃ n : ℕ, ∑ k ∈ F, (S.slots.map fun s ↦
        @ite ℝ (s.job = j) (Classical.propDecidable _) (slotOverlap s k) 0).sum = (n : ℝ) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert k F' hkF' ih =>
      intro hk_lt
      obtain ⟨n, hn⟩ := ih fun z hz ↦ hk_lt z (Finset.mem_insert_of_mem hz)
      obtain ⟨c, hc⟩ := hbefore k (hk_lt k (Finset.mem_insert_self k F'))
      rw [Finset.sum_insert hkF', sum_overlap_unit_eq hc j, hn]
      by_cases hcj : c = some j
      · rw [@ite_eq_left _ (Classical.propDecidable _) hcj]
        exact ⟨n + 1, by push_cast; ring⟩
      · rw [@ite_eq_right _ (Classical.propDecidable _) hcj]
        exact ⟨n, by ring⟩
  exact hfin (Finset.Ico a₀ m₀) fun k hk ↦ (Finset.mem_Ico.mp hk).2

end SplittingAndOverlap

/-! ### Local analysis on `[m₀, m₀ + 1)`, idle gap search, and gap counting -/

section MidAndGaps

variable {J : Type*}

/-- Execution slots of `S` lying inside `[m₀, m₀ + 1]`. -/
@[expose] noncomputable def midSlots (S : PreemptiveSchedule J) (m₀ : ℤ) :
    List (PreemptiveSlot J) :=
  S.slots.filter fun s ↦ @decide ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1)
    (Classical.propDecidable _)

lemma midSlots_def (S : PreemptiveSchedule J) (m₀ : ℤ) :
    midSlots S m₀ = S.slots.filter fun s ↦ @decide ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1)
      (Classical.propDecidable _) := rfl

/-- Execution slots of `S` starting at or after `m₀ + 1`. -/
@[expose] noncomputable def afterSlots (S : PreemptiveSchedule J) (m₀ : ℤ) :
    List (PreemptiveSlot J) :=
  S.slots.filter fun s ↦ @decide ((m₀ : ℝ) + 1 ≤ s.start) (Classical.propDecidable _)

lemma afterSlots_def (S : PreemptiveSchedule J) (m₀ : ℤ) :
    afterSlots S m₀ =
      S.slots.filter fun s ↦ @decide ((m₀ : ℝ) + 1 ≤ s.start) (Classical.propDecidable _) := rfl

/-- Processing time of job `j` within `midSlots S m₀`. -/
@[expose] noncomputable def midProc (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) : ℝ :=
  ((midSlots S m₀).map fun s ↦
    @ite ℝ (s.job = j) (Classical.propDecidable _) s.duration 0).sum

lemma midProc_def (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    midProc S m₀ j = ((midSlots S m₀).map fun s ↦
      @ite ℝ (s.job = j) (Classical.propDecidable _) s.duration 0).sum := rfl

/-- Processing time of job `j` within `afterSlots S m₀`. -/
@[expose] noncomputable def afterProc (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) : ℝ :=
  ((afterSlots S m₀).map fun s ↦
    @ite ℝ (s.job = j) (Classical.propDecidable _) s.duration 0).sum

lemma afterProc_def (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    afterProc S m₀ j = ((afterSlots S m₀).map fun s ↦
      @ite ℝ (s.job = j) (Classical.propDecidable _) s.duration 0).sum := rfl

/-- Membership characterization for `midSlots S m₀`. -/
@[simp, grind =]
theorem mem_midSlots_iff (S : PreemptiveSchedule J) (m₀ : ℤ) (s : PreemptiveSlot J) :
    s ∈ midSlots S m₀ ↔ s ∈ S.slots ∧ (m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1 := by
  dsimp [midSlots]; rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩

/-- Membership characterization for `afterSlots S m₀`. -/
@[simp, grind =]
theorem mem_afterSlots_iff (S : PreemptiveSchedule J) (m₀ : ℤ) (s : PreemptiveSlot J) :
    s ∈ afterSlots S m₀ ↔ s ∈ S.slots ∧ (m₀ : ℝ) + 1 ≤ s.start := by
  dsimp [afterSlots]; rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩

/-- Slots in `midSlots S m₀` are pairwise non-overlapping. -/
theorem midSlots_pairwise (S : PreemptiveSchedule J) (m₀ : ℤ) :
    (midSlots S m₀).Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start) :=
  S.pairwise_disjoint.filter _

/-- Every slot in `midSlots S m₀` lies inside `[m₀, m₀ + 1]`. -/
theorem midSlots_bounds (S : PreemptiveSchedule J) (m₀ : ℤ) :
    ∀ s ∈ midSlots S m₀, (m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1 :=
  fun s hs ↦ ((mem_midSlots_iff S m₀ s).mp hs).2

/-- Total duration of pairwise non-overlapping slots in `[a, b]` is at most `b - a`. -/
theorem duration_sum_le_sub_of_bounds {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {a b : ℝ} (hab : a ≤ b)
    (hbounds : ∀ s ∈ L, a ≤ s.start ∧ s.stop ≤ b) :
    (L.map PreemptiveSlot.duration).sum ≤ b - a := by
  induction L generalizing a with
  | nil => simp [hab]
  | cons s L ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.sum_cons, PreemptiveSlot.duration_apply]
    have hs := hbounds s List.mem_cons_self
    have ih' := ih hpw.2 hs.2 fun u hu ↦
      ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩
    linarith

/-- Total duration is strictly less than `b - a` if some `t ∈ [a, b)` is uncovered. -/
theorem duration_sum_lt_of_uncovered {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {a b : ℝ}
    (hbounds : ∀ s ∈ L, a ≤ s.start ∧ s.stop ≤ b)
    {t : ℝ} (ht : t ∈ Set.Ico a b) (huncov : ∀ s ∈ L, ¬ (s.start ≤ t ∧ t < s.stop)) :
    (L.map PreemptiveSlot.duration).sum < b - a := by
  induction L generalizing a with
  | nil => simp only [List.map_nil, List.sum_nil, sub_pos]; exact ht.1.trans_lt ht.2
  | cons s L ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.sum_cons]
    have hs := hbounds s List.mem_cons_self
    by_cases hlt : a < s.start
    · have hsum_le := duration_sum_le_sub_of_bounds (List.pairwise_cons.mpr hpw)
        (s.lt.le.trans hs.2) fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | huL
        · exact ⟨le_rfl, hs.2⟩
        · exact ⟨s.lt.le.trans (hpw.1 u huL), (hbounds u (List.mem_cons_of_mem s huL)).2⟩
      rw [List.map_cons, List.sum_cons] at hsum_le
      linarith
    · have ha_eq : a = s.start := le_antisymm hs.1 (not_lt.mp hlt)
      have hst : s.stop ≤ t := by
        by_contra hlt_t
        exact huncov s List.mem_cons_self ⟨ha_eq ▸ ht.1, not_le.mp hlt_t⟩
      have ih' := ih hpw.2 (fun u hu ↦
        ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) ⟨hst, ht.2⟩
        (fun u hu ↦ huncov u (List.mem_cons_of_mem s hu))
      rw [PreemptiveSlot.duration_apply, ← ha_eq]
      linarith

/-- Any job with a slot in `midSlots S m₀` has `0 < midProc S m₀ s.job`. -/
theorem midProc_pos_of_mem {S : PreemptiveSchedule J} {m₀ : ℤ} {s : PreemptiveSlot J}
    (hs : s ∈ midSlots S m₀) : 0 < midProc S m₀ s.job := by
  classical
  dsimp [midProc]
  have hmem : s.duration ∈ (midSlots S m₀).map (fun u ↦
      @ite ℝ (u.job = s.job) (Classical.propDecidable _) u.duration 0) :=
    List.mem_map.mpr ⟨s, hs, by rw [@ite_eq_left _ (Classical.propDecidable _) rfl]⟩
  have hnn : ∀ x ∈ (midSlots S m₀).map (fun u ↦
      @ite ℝ (u.job = s.job) (Classical.propDecidable _) u.duration 0), 0 ≤ x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    by_cases hj : u.job = s.job
    · rw [@ite_eq_left _ (Classical.propDecidable _) hj]; exact u.duration_pos.le
    · rw [@ite_eq_right _ (Classical.propDecidable _) hj]
  exact lt_of_lt_of_le s.duration_pos (List.single_le_sum hnn s.duration hmem)

/-- `midProc S m₀ j` is bounded above by the total slot duration in `midSlots S m₀`. -/
theorem midProc_le_sum (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    midProc S m₀ j ≤ ((midSlots S m₀).map PreemptiveSlot.duration).sum := by
  classical
  dsimp [midProc]
  induction (midSlots S m₀) with
  | nil => simp
  | cons s xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    by_cases hj : s.job = j
    · rw [@ite_eq_left _ (Classical.propDecidable _) hj,
        show s.duration = s.stop - s.start from rfl]
      linarith
    · rw [@ite_eq_right _ (Classical.propDecidable _) hj]
      have hpos : 0 < s.duration := s.duration_pos
      linarith

/-- If `midProc S m₀ j` equals the full `midSlots` duration sum, every `midSlots` entry belongs
to `j`. -/
theorem all_midSlots_job_of_midProc_eq_sum {S : PreemptiveSchedule J} {m₀ : ℤ} {j : J}
    (heq : midProc S m₀ j = ((midSlots S m₀).map PreemptiveSlot.duration).sum) :
    ∀ u ∈ midSlots S m₀, u.job = j := by
  classical
  intro u hu
  by_contra hne
  let f_diff : PreemptiveSlot J → ℝ :=
    fun x ↦ @ite ℝ (x.job ≠ j) (Classical.propDecidable _) x.duration 0
  let f_eq : PreemptiveSlot J → ℝ :=
    fun x ↦ @ite ℝ (x.job = j) (Classical.propDecidable _) x.duration 0
  have hadd : ((midSlots S m₀).map f_eq).sum + ((midSlots S m₀).map f_diff).sum =
      ((midSlots S m₀).map PreemptiveSlot.duration).sum := by
    rw [← list_sum_add_split]
    congr 1; apply List.map_congr_left; intro x _
    by_cases hj : x.job = j <;> simp [f_eq, f_diff, hj]
  have hdiff_pos : 0 < ((midSlots S m₀).map f_diff).sum := by
    have hmem : u.duration ∈ (midSlots S m₀).map f_diff :=
      List.mem_map.mpr ⟨u, hu, by simp [f_diff, hne]⟩
    have hnn : ∀ y ∈ (midSlots S m₀).map f_diff, 0 ≤ y := by
      intro y hy; rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      by_cases hj : x.job = j
      · simp [f_diff, hj]
      · simpa [f_diff, hj] using x.duration_pos.le
    exact lt_of_lt_of_le u.duration_pos (List.single_le_sum hnn u.duration hmem)
  have hmid_val : ((midSlots S m₀).map f_eq).sum = midProc S m₀ j := rfl
  linarith

/-- If `s₂ ∈ midSlots S m₀` has `s₂.job ≠ j`, then `midProc S m₀ j < 1`. -/
theorem midProc_lt_one_of_exists_ne {S : PreemptiveSchedule J} {m₀ : ℤ} {j : J}
    {s₂ : PreemptiveSlot J} (hs₂ : s₂ ∈ midSlots S m₀) (hne : s₂.job ≠ j) :
    midProc S m₀ j < 1 := by
  have hle : midProc S m₀ j ≤ ((midSlots S m₀).map PreemptiveSlot.duration).sum :=
    midProc_le_sum S m₀ j
  have hsum : ((midSlots S m₀).map PreemptiveSlot.duration).sum ≤ 1 := by
    have h := duration_sum_le_sub_of_bounds (midSlots_pairwise S m₀)
      (by linarith : (m₀ : ℝ) ≤ (m₀ : ℝ) + 1) (midSlots_bounds S m₀)
    linarith
  by_contra hge
  have heq : midProc S m₀ j = ((midSlots S m₀).map PreemptiveSlot.duration).sum :=
    le_antisymm hle (hsum.trans (not_lt.mp hge))
  exact hne (all_midSlots_job_of_midProc_eq_sum heq s₂ hs₂)

/-- `S.procTime j` decomposes into `beforeProc`, `midProc`, and `afterProc` when no slot
straddles `m₀` or `m₀ + 1`. -/
theorem procTime_split_mid_after (S : PreemptiveSchedule J) (m₀ : ℤ)
    (hsplit₁ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hsplit₂ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start) (j : J) :
    S.procTime j = beforeProc S m₀ j + midProc S m₀ j + afterProc S m₀ j := by
  classical
  rw [PreemptiveSchedule.procTime_def, beforeProc_def, midProc_def, afterProc_def,
    midSlots_def, afterSlots_def, list_sum_ite_eq S.slots _ _, list_sum_ite_eq S.slots _ _,
    ← list_sum_add_split, ← list_sum_add_split]
  congr 1; apply List.map_congr_left
  intro s hs
  rcases hsplit₁ s hs with hB | hMA <;> rcases hsplit₂ s hs with hBM | hA
  · have hm1 : ¬ ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1) := fun h ↦ by linarith [s.lt]
    have ha1 : ¬ ((m₀ : ℝ) + 1 ≤ s.start) := fun h ↦ by linarith [s.lt]
    by_cases hj : s.job = j <;> simp [hj, hB, hm1, ha1]
  · exfalso; linarith [s.lt]
  · have hb1 : ¬ (s.stop ≤ (m₀ : ℝ)) := fun h ↦ by linarith [s.lt]
    have ha1 : ¬ ((m₀ : ℝ) + 1 ≤ s.start) := fun h ↦ by linarith [s.lt]
    by_cases hj : s.job = j <;> simp [hj, hb1, hMA, hBM, ha1]
  · have hb1 : ¬ (s.stop ≤ (m₀ : ℝ)) := fun h ↦ by linarith [s.lt]
    have hm1 : ¬ ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1) := fun h ↦ by linarith [s.lt]
    by_cases hj : s.job = j <;> simp [hj, hb1, hm1, hA]

/-- `afterProc` is always nonnegative. -/
theorem afterProc_nonneg (S : PreemptiveSchedule J) (m₀ : ℤ) (j : J) :
    0 ≤ afterProc S m₀ j := by
  classical
  dsimp [afterProc]
  apply List.sum_nonneg; intro x hx
  rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
  by_cases hj : s.job = j
  · rw [@ite_eq_left _ (Classical.propDecidable _) hj]; exact s.duration_pos.le
  · rw [@ite_eq_right _ (Classical.propDecidable _) hj]

/-- If `midSlots S m₀ = []` and no slot straddles `m₀` or `m₀ + 1`, then `S` is idle throughout
`[m₀, m₀ + 1)`. -/
theorem activeJob_none_on_mid_of_midSlots_nil {S : PreemptiveSchedule J} {m₀ : ℤ}
    (hsplit₁ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hsplit₂ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hnil : midSlots S m₀ = []) :
    ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S.activeJob t = none := by
  intro t ht
  rw [PreemptiveSchedule.activeJob_eq_none_iff]
  intro s hs hcov
  rcases hsplit₁ s hs with h1 | h1 <;> rcases hsplit₂ s hs with h2 | h2
  · linarith [ht.1]
  · linarith [s.lt]
  · have hmem : s ∈ midSlots S m₀ := (mem_midSlots_iff S m₀ s).mpr ⟨hs, h1, h2⟩
    rw [hnil] at hmem; simp at hmem
  · linarith [ht.2]

/-- If `S.activeJob` is not constant on `[m₀, m₀ + 1)` and no slot straddles the endpoints, then
`midSlots S m₀` is nonempty. -/
theorem nonempty_midSlots_of_not_const {S : PreemptiveSchedule J} {m₀ : ℤ}
    (hsplit₁ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hsplit₂ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hnot : ¬ ∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S.activeJob t = a) :
    midSlots S m₀ ≠ [] :=
  fun hemp ↦ hnot ⟨none, activeJob_none_on_mid_of_midSlots_nil hsplit₁ hsplit₂ hemp⟩

/-- A job with positive integer total duration, integer duration before `m₀`, and fractional
duration `0 < midProc S m₀ j < 1` inside `[m₀, m₀ + 1)` has at least `1 - midProc S m₀ j`
remaining processing strictly after `m₀ + 1` and finishes in `afterSlots S m₀`. -/
theorem exists_after_slot_of_mid_lt_one {S : PreemptiveSchedule J} {m₀ : ℤ} {j : J}
    {n_b p_j : ℕ} (hbefore_j : beforeProc S m₀ j = (n_b : ℝ))
    (hsplit₁ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hsplit₂ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hproc : S.procTime j = (p_j : ℝ))
    (hmid_pos : 0 < midProc S m₀ j) (hmid_lt : midProc S m₀ j < 1) :
    1 - midProc S m₀ j ≤ afterProc S m₀ j ∧
      ∃ s_last ∈ afterSlots S m₀, s_last.job = j ∧ S.completionTime j = s_last.stop ∧
        ∀ s ∈ S.slots, s.job = j → s.stop ≤ s_last.stop := by
  have hsum := procTime_split_mid_after S m₀ hsplit₁ hsplit₂ j
  rw [hproc, hbefore_j] at hsum
  have ha_nn := afterProc_nonneg S m₀ j
  have hnb_lt : n_b < p_j := by
    by_contra hle
    have hle' : (p_j : ℝ) ≤ (n_b : ℝ) := by exact_mod_cast (not_lt.mp hle)
    linarith
  have hnb1 : (n_b : ℝ) + 1 ≤ (p_j : ℝ) := by exact_mod_cast hnb_lt
  have hle_tail : 1 - midProc S m₀ j ≤ afterProc S m₀ j := by linarith
  have ha_pos : 0 < afterProc S m₀ j := by linarith
  have hp_pos : 0 < S.procTime j := by rw [hproc]; exact_mod_cast (Nat.zero_lt_of_lt hnb_lt)
  obtain ⟨s_last, hsl, hj_l, hct_l, hmax_l⟩ := S.exists_last_slot_of_procTime_pos hp_pos
  have hsl_after : s_last ∈ afterSlots S m₀ := by
    rw [mem_afterSlots_iff]
    refine ⟨hsl, ?_⟩
    by_contra hlt_a
    have hle_b : s_last.stop ≤ (m₀ : ℝ) + 1 := (hsplit₂ s_last hsl).resolve_right hlt_a
    have hex_after : ∃ s ∈ afterSlots S m₀, s.job = j := by
      by_contra hnone
      push Not at hnone
      have ha_zero : afterProc S m₀ j = 0 := by
        dsimp [afterProc]; apply List.sum_eq_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rw [@ite_eq_right _ (Classical.propDecidable _) (hnone u hu)]
      linarith
    rcases hex_after with ⟨u, hu, huj⟩
    rw [mem_afterSlots_iff] at hu
    have hle_s := hmax_l u hu.1 huj
    linarith [u.lt]
  exact ⟨hle_tail, s_last, hsl_after, hj_l, hct_l, fun s hs hj ↦ hct_l ▸ hmax_l s hs hj⟩

/-- Finds the first uncovered idle gap `[g₁, g₂)` inside `[cur, hi)` for sorted slots `L`. -/
@[expose] noncomputable def findIdleGap (L : List (PreemptiveSlot J)) (cur hi : ℝ) :
    Option (ℝ × ℝ) :=
  match L with
  | [] => @ite (Option (ℝ × ℝ)) (cur < hi) (Classical.propDecidable _) (some (cur, hi)) none
  | s :: xs => @ite (Option (ℝ × ℝ)) (cur < s.start) (Classical.propDecidable _)
      (some (cur, min s.start hi)) (findIdleGap xs (max cur s.stop) hi)

lemma findIdleGap_def (L : List (PreemptiveSlot J)) (cur hi : ℝ) :
    findIdleGap L cur hi = match L with
      | [] => @ite (Option (ℝ × ℝ)) (cur < hi) (Classical.propDecidable _) (some (cur, hi)) none
      | s :: xs => @ite (Option (ℝ × ℝ)) (cur < s.start) (Classical.propDecidable _)
          (some (cur, min s.start hi)) (findIdleGap xs (max cur s.stop) hi) := by
  cases L <;> rfl

/-- Counts maximal idle gaps within `[cur, hi)` relative to `L`. -/
@[expose] noncomputable def gapCount (L : List (PreemptiveSlot J)) (cur hi : ℝ) : ℕ :=
  match L with
  | [] => @ite ℕ (cur < hi) (Classical.propDecidable _) 1 0
  | s :: xs => (@ite ℕ (cur < s.start) (Classical.propDecidable _) 1 0) +
      gapCount xs s.stop hi

lemma gapCount_def (L : List (PreemptiveSlot J)) (cur hi : ℝ) :
    gapCount L cur hi = match L with
      | [] => @ite ℕ (cur < hi) (Classical.propDecidable _) 1 0
      | s :: xs => (@ite ℕ (cur < s.start) (Classical.propDecidable _) 1 0) +
          gapCount xs s.stop hi := by
  cases L <;> rfl

/-- When `findIdleGap` returns `some (g₁, g₂)`, `[g₁, g₂)` is a nonempty subinterval of `[cur, hi)`
disjoint from every slot of `L`. -/
theorem findIdleGap_spec {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {cur hi g₁ g₂ : ℝ}
    (hcur : cur ≤ hi) (hbounds : ∀ s ∈ L, cur ≤ s.start ∧ s.stop ≤ hi)
    (hgap : findIdleGap L cur hi = some (g₁, g₂)) :
    cur ≤ g₁ ∧ g₁ < g₂ ∧ g₂ ≤ hi ∧ ∀ s ∈ L, s.stop ≤ g₁ ∨ g₂ ≤ s.start := by
  induction L generalizing cur with
  | nil =>
    dsimp [findIdleGap] at hgap
    by_cases hlt : cur < hi
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt, Option.some.injEq] at hgap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgap
      exact ⟨le_rfl, hlt, le_rfl, fun _ h ↦ by simp at h⟩
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt] at hgap; simp at hgap
  | cons s xs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp [findIdleGap] at hgap
    have hs := hbounds s List.mem_cons_self
    by_cases hlt : cur < s.start
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt, Option.some.injEq] at hgap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgap
      refine ⟨le_rfl, lt_min hlt (hlt.trans_le (s.lt.le.trans hs.2)), min_le_right _ _,
        fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inr (min_le_left _ _)
      · exact Or.inr ((min_le_left _ _).trans (s.lt.le.trans (hpw.1 u hu')))
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt] at hgap
      have hcur_eq : cur = s.start := le_antisymm hs.1 (not_lt.mp hlt)
      have hmax : max cur s.stop = s.stop := max_eq_right (hcur_eq ▸ s.lt.le)
      rw [hmax] at hgap
      obtain ⟨h1, h2, h3, h4⟩ := ih hpw.2 hs.2 (fun u hu ↦
        ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) hgap
      refine ⟨(hcur_eq ▸ s.lt.le).trans h1, h2, h3, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inl h1
      · exact h4 u hu'

/-- When `findIdleGap` returns `none`, `gapCount = 0` and every `t ∈ [cur, hi)` is covered. -/
theorem findIdleGap_eq_none_implies {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {cur hi : ℝ}
    (hcur : cur ≤ hi) (hbounds : ∀ s ∈ L, cur ≤ s.start ∧ s.stop ≤ hi)
    (hnone : findIdleGap L cur hi = none) :
    gapCount L cur hi = 0 ∧ hi - cur ≤ (L.map PreemptiveSlot.duration).sum ∧
      ∀ t ∈ Set.Ico cur hi, ∃ s ∈ L, s.start ≤ t ∧ t < s.stop := by
  induction L generalizing cur with
  | nil =>
    dsimp [findIdleGap] at hnone
    by_cases hlt : cur < hi
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt] at hnone; simp at hnone
    · have heq : cur = hi := le_antisymm hcur (not_lt.mp hlt)
      subst heq
      refine ⟨by simp [gapCount], by simp, fun t ht ↦ ?_⟩
      exfalso; linarith [ht.1, ht.2]
  | cons s xs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp [findIdleGap] at hnone
    have hs := hbounds s List.mem_cons_self
    by_cases hlt : cur < s.start
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt] at hnone; simp at hnone
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt] at hnone
      have hcur_eq : cur = s.start := le_antisymm hs.1 (not_lt.mp hlt)
      have hmax : max cur s.stop = s.stop := max_eq_right (hcur_eq ▸ s.lt.le)
      rw [hmax] at hnone
      obtain ⟨hgc, hsum, hcov⟩ := ih hpw.2 hs.2 (fun u hu ↦
        ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) hnone
      refine ⟨?_, ?_, fun t ht ↦ ?_⟩
      · dsimp [gapCount]; rw [@ite_eq_right _ (Classical.propDecidable _) hlt, hgc]
      · rw [List.map_cons, List.sum_cons, PreemptiveSlot.duration_apply, ← hcur_eq]; linarith
      · by_cases hts : t < s.stop
        · exact ⟨s, List.mem_cons_self, hcur_eq ▸ ht.1, hts⟩
        · obtain ⟨u, hu, hucov⟩ := hcov t ⟨not_lt.mp hts, ht.2⟩
          exact ⟨u, List.mem_cons_of_mem s hu, hucov⟩

/-- Positive `gapCount` is equivalent to `findIdleGap` returning `some _`. -/
theorem gapCount_pos_iff_isSome {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {cur hi : ℝ}
    (hcur : cur ≤ hi) (hbounds : ∀ s ∈ L, cur ≤ s.start ∧ s.stop ≤ hi) :
    0 < gapCount L cur hi ↔ (findIdleGap L cur hi).isSome := by
  induction L generalizing cur with
  | nil =>
    dsimp [gapCount, findIdleGap]
    by_cases hlt : cur < hi
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt,
        @ite_eq_left _ (Classical.propDecidable _) hlt]
      simp
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt,
        @ite_eq_right _ (Classical.propDecidable _) hlt]
      simp
  | cons s xs ih =>
    rw [List.pairwise_cons] at hpw
    have hs := hbounds s List.mem_cons_self
    dsimp [gapCount, findIdleGap]
    by_cases hlt : cur < s.start
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt,
        @ite_eq_left _ (Classical.propDecidable _) hlt]
      simp
    · have hcur_eq : cur = s.start := le_antisymm hs.1 (not_lt.mp hlt)
      have hmax : max cur s.stop = s.stop := max_eq_right (hcur_eq ▸ s.lt.le)
      rw [@ite_eq_right _ (Classical.propDecidable _) hlt,
        @ite_eq_right _ (Classical.propDecidable _) hlt, hmax, zero_add]
      exact ih hpw.2 hs.2 (fun u hu ↦
        ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩)

/-- Full coverage of `[cur, hi)` implies `gapCount L cur hi = 0`. -/
theorem gapCount_eq_zero_of_covered {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {cur hi : ℝ}
    (hcur : cur ≤ hi) (hbounds : ∀ s ∈ L, cur ≤ s.start ∧ s.stop ≤ hi)
    (hcov : ∀ t ∈ Set.Ico cur hi, ∃ s ∈ L, s.start ≤ t ∧ t < s.stop) :
    gapCount L cur hi = 0 := by
  induction L generalizing cur with
  | nil =>
    dsimp [gapCount]
    by_cases hlt : cur < hi
    · exfalso
      obtain ⟨_, hmem, _⟩ := hcov cur ⟨le_rfl, hlt⟩
      simp at hmem
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt]
  | cons s xs ih =>
    rw [List.pairwise_cons] at hpw
    have hs := hbounds s List.mem_cons_self
    dsimp [gapCount]
    have hnot : ¬ cur < s.start := by
      intro hlt
      obtain ⟨w, hw, hwcov⟩ := hcov cur ⟨le_rfl, hlt.trans_le (s.lt.le.trans hs.2)⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · linarith
      · have := hpw.1 w hw'; linarith [s.lt]
    rw [@ite_eq_right _ (Classical.propDecidable _) hnot, zero_add]
    refine ih hpw.2 hs.2 (fun u hu ↦
      ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) fun t ht ↦ ?_
    obtain ⟨w, hw, hwcov⟩ := hcov t ⟨(hs.1.trans s.lt.le).trans ht.1, ht.2⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exfalso; linarith [ht.1]
    · exact ⟨w, hw', hwcov⟩

/-- Inserting a slot `[g₁, g₂')` (`g₁ < g₂' ≤ g₂`) into the gap `[g₁, g₂)` found by `findIdleGap`
never increases `gapCount`, and strictly decreases it when `g₂' = g₂`. -/
theorem gapCount_insert_spec {L : List (PreemptiveSlot J)}
    (hpw : L.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {cur hi g₁ g₂ g₂' : ℝ}
    (hcur : cur ≤ hi) (hbounds : ∀ s ∈ L, cur ≤ s.start ∧ s.stop ≤ hi)
    (hgap : findIdleGap L cur hi = some (g₁, g₂))
    (hg12 : g₁ < g₂') (hg2' : g₂' ≤ g₂) (j : J) :
    let slot : PreemptiveSlot J := ⟨g₁, g₂', j, hg12⟩
    let L₁ := L.filter (fun s ↦ @decide (s.stop ≤ g₁) (Classical.propDecidable _))
    let L₂ := L.filter (fun s ↦ @decide (g₂ ≤ s.start) (Classical.propDecidable _))
    (g₂' = g₂ → gapCount (L₁ ++ slot :: L₂) cur hi < gapCount L cur hi) ∧
    (gapCount (L₁ ++ slot :: L₂) cur hi ≤ gapCount L cur hi) := by
  induction L generalizing cur with
  | nil =>
    dsimp [findIdleGap] at hgap
    by_cases hlt : cur < hi
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt, Option.some.injEq] at hgap
      obtain ⟨hg1_eq, hg2_eq⟩ := Prod.mk.inj hgap
      intro slot L₁ L₂
      have hl1 : L₁ = [] := rfl
      have hl2 : L₂ = [] := rfl
      rw [hl1, hl2, List.nil_append]
      dsimp [gapCount, slot]
      rw [@ite_eq_left _ (Classical.propDecidable _) hlt]
      have hnot : ¬ cur < g₁ := by rw [hg1_eq]; exact lt_irrefl g₁
      rw [@ite_eq_right _ (Classical.propDecidable _) hnot, zero_add]
      constructor
      · intro heq
        have heq_hi : g₂' = hi := heq.trans hg2_eq.symm
        rw [heq_hi, @ite_eq_right _ (Classical.propDecidable _) (lt_irrefl hi)]; omega
      · by_cases hlt2 : g₂' < hi
        · rw [@ite_eq_left _ (Classical.propDecidable _) hlt2]
        · rw [@ite_eq_right _ (Classical.propDecidable _) hlt2]; omega
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt] at hgap; simp at hgap
  | cons s xs ih =>
    rw [List.pairwise_cons] at hpw
    have hs := hbounds s List.mem_cons_self
    dsimp [findIdleGap] at hgap
    by_cases hlt : cur < s.start
    · rw [@ite_eq_left _ (Classical.propDecidable _) hlt, Option.some.injEq] at hgap
      obtain ⟨hg1_eq, hg2_eq⟩ := Prod.mk.inj hgap
      have hg2 : g₂ = s.start := hg2_eq.symm.trans (min_eq_left (s.lt.le.trans hs.2))
      intro slot L₁ L₂
      have hs1 : ¬ s.stop ≤ g₁ := fun h ↦ by linarith [s.lt]
      have hl1 : L₁ = [] := by
        dsimp [L₁]; rw [List.filter_eq_nil_iff]
        intro u hu hd
        have hu_le : u.stop ≤ g₁ := @of_decide_eq_true _ (Classical.propDecidable _) hd
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hs1 hu_le
        · have := hpw.1 u hu'; linarith [s.lt, u.lt]
      have hl2 : L₂ = s :: xs := by
        dsimp [L₂]; rw [List.filter_eq_self]
        intro u hu
        apply @decide_eq_true _ (Classical.propDecidable _)
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hg2.le
        · exact hg2.le.trans (s.lt.le.trans (hpw.1 u hu'))
      rw [hl1, hl2, List.nil_append]
      dsimp [gapCount, slot]
      rw [@ite_eq_left _ (Classical.propDecidable _) hlt,
        @ite_eq_right _ (Classical.propDecidable _) (by rw [hg1_eq]; exact lt_irrefl g₁),
        zero_add]
      constructor
      · intro heq
        have heqs : g₂' = s.start := heq.trans hg2
        rw [heqs, @ite_eq_right _ (Classical.propDecidable _) (lt_irrefl s.start)]; omega
      · by_cases hlt2 : g₂' < s.start
        · rw [@ite_eq_left _ (Classical.propDecidable _) hlt2]
        · rw [@ite_eq_right _ (Classical.propDecidable _) hlt2]; omega
    · rw [@ite_eq_right _ (Classical.propDecidable _) hlt] at hgap
      have hcur_eq : cur = s.start := le_antisymm hs.1 (not_lt.mp hlt)
      have hmax : max cur s.stop = s.stop := max_eq_right (hcur_eq ▸ s.lt.le)
      rw [hmax] at hgap
      obtain ⟨hg1_s, _, _, _⟩ := findIdleGap_spec hpw.2 hs.2
        (fun u hu ↦ ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) hgap
      have hs_stop_le : s.stop ≤ g₁ := hg1_s
      have hs_not_g2 : ¬ g₂ ≤ s.start := fun h ↦ by linarith [s.lt, hg12.trans_le hg2']
      intro slot L₁ L₂
      have hl1 : L₁ = s :: xs.filter (fun u ↦ @decide (u.stop ≤ g₁) (Classical.propDecidable _)) :=
        by
          dsimp [L₁]
          rw [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) hs_stop_le]
          rfl
      have hl2 : L₂ = xs.filter (fun u ↦ @decide (g₂ ≤ u.start) (Classical.propDecidable _)) := by
        dsimp [L₂]; rw [List.filter_cons, @decide_eq_false _ (Classical.propDecidable _) hs_not_g2]
        rfl
      rw [hl1, hl2, List.cons_append]
      dsimp [gapCount]
      rw [@ite_eq_right _ (Classical.propDecidable _) hlt, zero_add, zero_add]
      exact ih hpw.2 hs.2 (fun u hu ↦
        ⟨hpw.1 u hu, (hbounds u (List.mem_cons_of_mem s hu)).2⟩) hgap

end MidAndGaps

end PreemptiveScheduling

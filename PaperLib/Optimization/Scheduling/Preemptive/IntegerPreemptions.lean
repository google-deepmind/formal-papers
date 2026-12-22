module

public import PaperLib.Optimization.Scheduling.Preemptive.IntervalSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integer-Preemption Theorem (Theorem 1)

Proves Theorem 1 for preemptive single-machine scheduling
($1 \mid \mathrm{pmtn}; r_j; p_j \mid F(C_j)$) when release dates `r : J → ℤ` and processing
requirements `p : J → ℕ` are integers, under standard Lean axioms:

- **Integer Preemption Theorem (`onlyIntegerPreemptions_of_isOptimalPreemptiveSchedule`)**: for
  any componentwise strictly increasing completion-time objective `F`, every optimal preemptive
  schedule has unit-time preemptions only.
- **Mid-interval transition primitives (`fillGapStep`, `swapMidLast`)**: single-step gap-filling
  and mid-to-tail slot-exchange operators preserving feasibility and strictly decreasing the
  completion time of the moved job, reused in `MonotonePreemptions`.

## Main declarations

- `PreemptiveScheduling.exists_min_midSlot`,
  `PreemptiveScheduling.activeJob_const_of_one_le_midProc`.
- `PreemptiveScheduling.fillGapStep`, `PreemptiveScheduling.mem_fillGapStep_slots`,
  `PreemptiveScheduling.fillGapStep_feasible_and_ct`.
- `PreemptiveScheduling.swapMidLast`, `PreemptiveScheduling.mem_swapMidLast_slots`,
  `PreemptiveScheduling.swapMidLast_feasible_and_ct`.
- `PreemptiveScheduling.onlyIntegerPreemptions_of_isOptimalPreemptiveSchedule`.

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreemptiveScheduling

/-! ### Mid-interval gap filling and adjacent-slot exchange -/

section MidIntervalOperations

variable {J : Type*}

private lemma list_flatMap_map_sum {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun s ↦ ((g s).map f).sum).sum := by
  induction L with | nil => simp | cons a xs ih => simp [ih]

private lemma list_map_add_sum {α : Type*} (L : List α) (g₁ g₂ : α → ℝ) :
    (L.map fun s ↦ g₁ s + g₂ s).sum = (L.map g₁).sum + (L.map g₂).sum := by
  induction L with | nil => simp | cons a xs ih => simp [ih]; ring

private lemma list_map_sub_sum {α : Type*} (L : List α) (g₁ g₂ : α → ℝ) :
    (L.map fun s ↦ g₁ s - g₂ s).sum = (L.map g₁).sum - (L.map g₂).sum := by
  induction L with | nil => simp | cons a xs ih => simp [ih]; ring

private lemma list_map_ite_eq_sum {α : Type*} [DecidableEq α] (L : List α) (a : α) (v : ℝ)
    (hnd : L.Nodup) (ha : a ∈ L) :
    (L.map fun s ↦ if s = a then v else 0).sum = v := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h0 : (xs.map fun s ↦ if s = a then v else 0).sum = 0 := by
        apply List.sum_eq_zero; intro y hy
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        simp [show u ≠ a from fun h ↦ hnd.1 (h ▸ hu)]
      simp [h0]
    · simp [show x ≠ a from fun h ↦ hnd.1 (h ▸ hmem), ih hnd.2 hmem]

private lemma completionTime_eq_zero_of_no_slot (S : PreemptiveSchedule J) (ℓ : J)
    (hnot : ¬ ∃ s ∈ S.slots, s.job = ℓ) : S.completionTime ℓ = 0 := by
  classical
  rw [PreemptiveSchedule.completionTime_def]
  have hf : (S.slots.filter fun x ↦ decide (x.job = ℓ)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hd; exact hnot ⟨x, hx, of_decide_eq_true hd⟩
  simp [hf]

private lemma not_exists_slot_of_procTime_nonpos (S : PreemptiveSchedule J) (ℓ : J)
    (hℓ0 : ¬ 0 < S.procTime ℓ) : ¬ ∃ s ∈ S.slots, s.job = ℓ := by
  classical
  rintro ⟨s, hs, hj⟩
  have hpos : 0 < S.procTime ℓ := by
    rw [PreemptiveSchedule.procTime_def]
    have hmem : s.duration ∈ S.slots.map (fun x ↦ if x.job = ℓ then x.duration else 0) :=
      List.mem_map.mpr ⟨s, hs, by simp [hj]⟩
    have hnn : ∀ x ∈ S.slots.map (fun x ↦ if x.job = ℓ then x.duration else 0), 0 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      split_ifs; exacts [y.duration_pos.le, le_rfl]
    exact lt_of_lt_of_le s.duration_pos (List.single_le_sum hnn s.duration hmem)
  exact hℓ0 hpos

/-- Selects a slot in `midSlots S m₀` whose job minimizes completion time in `S`. -/
lemma exists_min_midSlot (S : PreemptiveSchedule J) (m₀ : ℤ)
    (hne : midSlots S m₀ ≠ []) :
    ∃ s_i ∈ midSlots S m₀,
      ∀ s ∈ midSlots S m₀, S.completionTime s_i.job ≤ S.completionTime s.job := by
  generalize midSlots S m₀ = L at hne ⊢
  induction L with
  | nil => simp at hne
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a, List.mem_cons_self, fun s hs ↦ by rw [List.mem_singleton.mp hs]⟩
    | cons b ys =>
      obtain ⟨s_m, hsm, hmin⟩ := ih (by simp)
      by_cases hle : S.completionTime a.job ≤ S.completionTime s_m.job
      · refine ⟨a, List.mem_cons_self, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_rfl
        · exact hle.trans (hmin s hs')
      · refine ⟨s_m, List.mem_cons_of_mem a hsm, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact (not_le.mp hle).le
        · exact hmin s hs'

/-- If job `j` has `midProc S m₀ j ≥ 1`, then `S.activeJob t = some j` throughout `[m₀, m₀ + 1)`. -/
lemma activeJob_const_of_one_le_midProc {S : PreemptiveSchedule J} {m₀ : ℤ} {j : J}
    (hge : 1 ≤ midProc S m₀ j) :
    ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S.activeJob t = some j := by
  have hmid_pw := midSlots_pairwise S m₀; have hmid_b := midSlots_bounds S m₀
  have hmid_sum_le : ((midSlots S m₀).map PreemptiveSlot.duration).sum ≤ 1 := by
    have h := duration_sum_le_sub_of_bounds hmid_pw (by linarith) hmid_b; linarith
  have hmid_eq : midProc S m₀ j = ((midSlots S m₀).map PreemptiveSlot.duration).sum :=
    le_antisymm (midProc_le_sum S m₀ j) (hge.trans' hmid_sum_le)
  have hall_job : ∀ u ∈ midSlots S m₀, u.job = j := all_midSlots_job_of_midProc_eq_sum hmid_eq
  intro t ht
  have hcov : ∃ u ∈ midSlots S m₀, u.start ≤ t ∧ t < u.stop := by
    by_contra hnone; push Not at hnone
    have hnone' : ∀ u ∈ midSlots S m₀, ¬ (u.start ≤ t ∧ t < u.stop) :=
      fun u hu h ↦ absurd h.2 (not_lt.mpr (hnone u hu h.1))
    have hlt := duration_sum_lt_of_uncovered hmid_pw hmid_b ht hnone'; linarith
  obtain ⟨u, hu, hucov⟩ := hcov
  exact (S.activeJob_eq_some_iff t j).mpr
    ⟨u, ((mem_midSlots_iff S m₀ u).mp hu).1, hall_job u hu, hucov⟩

/-- Trims duration `δ` from the right endpoint of slot `s`, returning `[]` when `δ ≥ s.duration`. -/
noncomputable def trimTail (s : PreemptiveSlot J) (δ : ℝ) (_hδ : 0 < δ) :
    List (PreemptiveSlot J) :=
  @dite _ (δ < s.duration) (Classical.propDecidable _)
    (fun h ↦ [⟨s.start, s.stop - δ, s.job, by rw [PreemptiveSlot.duration_def] at h; linarith⟩])
    (fun _ ↦ [])

/-- Reduction of `trimTail` when `δ < s.duration`. -/
lemma trimTail_pos {s : PreemptiveSlot J} {δ : ℝ} (hδ : 0 < δ) (hlt : δ < s.duration) :
    trimTail s δ hδ =
      [⟨s.start, s.stop - δ, s.job, by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩] := by
  dsimp [trimTail]; exact dite_eq_left hlt

/-- Reduction of `trimTail` when `¬ δ < s.duration`. -/
lemma trimTail_neg {s : PreemptiveSlot J} {δ : ℝ} (hδ : 0 < δ) (hle : ¬ δ < s.duration) :
    trimTail s δ hδ = [] := by
  dsimp [trimTail]; exact dite_eq_right hle

/-- Single-step gap-filling transformation for Case 1 of Theorem 1: inserts `[g₁, g₁ + δ)`
assigned to `s_last.job` into an idle gap `[g₁, g₂)` and trims duration `δ` from the end of
`s_last`. -/
noncomputable def fillGapStep (S : PreemptiveSchedule J) (g₁ g₂ : ℝ)
    (hg12 : g₁ < g₂) (s_last : PreemptiveSlot J)
    (δ : ℝ) (hδpos : 0 < δ) (hδg : δ ≤ g₂ - g₁) :
    PreemptiveSchedule J := by
  classical
  let left := S.slots.filter (fun s ↦ decide (s.stop ≤ g₁))
  let right := S.slots.filter (fun s ↦ decide (g₂ ≤ s.start))
  let newSlot : PreemptiveSlot J := ⟨g₁, g₁ + δ, s_last.job, by linarith⟩
  let right' := right.flatMap fun s ↦ if s = s_last then trimTail s δ hδpos else [s]
  refine ⟨left ++ newSlot :: right', ?_⟩
  have hbounds : ∀ x u : PreemptiveSlot J,
      u ∈ (if x = s_last then trimTail x δ hδpos else [x]) →
      x.start ≤ u.start ∧ u.stop ≤ x.stop := by
    intro x u hu; by_cases h : x = s_last
    · subst h; simp only [↓reduceIte] at hu
      by_cases hlt : δ < x.duration
      · rw [trimTail_pos hδpos hlt, List.mem_singleton] at hu; rw [hu]; exact ⟨le_rfl, by linarith⟩
      · rw [trimTail_neg hδpos hlt] at hu; simp at hu
    · simp only [h, ↓reduceIte, List.mem_singleton] at hu; rw [hu]; exact ⟨le_rfl, le_rfl⟩
  have hpw_r : right'.Pairwise (fun a b ↦ a.stop ≤ b.start) := by
    dsimp [right']; rw [List.pairwise_flatMap]
    refine ⟨fun s _ ↦ ?_, (S.pairwise_disjoint.filter _).imp fun {a b} hab u hu v hv ↦
      (hbounds a u hu).2.trans (hab.trans (hbounds b v hv).1)⟩
    by_cases h : s = s_last
    · subst h; simp only [↓reduceIte]; by_cases hlt : δ < s.duration
      · rw [trimTail_pos hδpos hlt]; exact List.pairwise_singleton _ _
      · rw [trimTail_neg hδpos hlt]; exact List.Pairwise.nil
    · simp only [h, ↓reduceIte]; exact List.pairwise_singleton _ _
  rw [List.pairwise_append]
  refine ⟨S.pairwise_disjoint.filter _, List.pairwise_cons.mpr ⟨fun v hv ↦ ?_, hpw_r⟩,
    fun u hu v hv ↦ ?_⟩
  · dsimp [right'] at hv; rw [List.mem_flatMap] at hv
    rcases hv with ⟨s, hs, hsv⟩
    have hs2 : g₂ ≤ s.start := of_decide_eq_true (List.mem_filter.mp hs).2
    have hvs := (hbounds s v hsv).1; change g₁ + δ ≤ v.start; linarith
  · have hu1 : u.stop ≤ g₁ := of_decide_eq_true (List.mem_filter.mp hu).2
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hu1
    · dsimp [right'] at hv'; rw [List.mem_flatMap] at hv'
      rcases hv' with ⟨s, hs, hsv⟩
      have hs2 : g₂ ≤ s.start := of_decide_eq_true (List.mem_filter.mp hs).2
      have hvs := (hbounds s v hsv).1; linarith

/-- Slot list projection of `fillGapStep`. -/
lemma fillGapStep_slots {S : PreemptiveSchedule J} {g₁ g₂ : ℝ}
    {hg12 : g₁ < g₂} {s_last : PreemptiveSlot J}
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} :
    (fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg).slots =
      (S.slots.filter (fun s ↦ decide (s.stop ≤ g₁))) ++
        ⟨g₁, g₁ + δ, s_last.job, by linarith⟩ ::
          ((S.slots.filter (fun s ↦ decide (g₂ ≤ s.start))).flatMap
            fun s ↦ @ite _ (s = s_last) (Classical.propDecidable _) (trimTail s δ hδpos) [s]) := by
  classical
  dsimp only [fillGapStep]

/-- Membership characterization for `fillGapStep`. -/
lemma mem_fillGapStep_slots {S : PreemptiveSchedule J} {g₁ g₂ : ℝ}
    {hg12 : g₁ < g₂} {s_last : PreemptiveSlot J} (hsl : s_last ∈ S.slots)
    (hg_last : g₂ ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁}
    {s : PreemptiveSlot J} :
    s ∈ (fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg).slots ↔
      (s ∈ S.slots ∧ s.stop ≤ g₁) ∨
      (s.job = s_last.job ∧ s.start = g₁ ∧ s.stop = g₁ + δ) ∨
      (s ∈ S.slots ∧ g₂ ≤ s.start ∧ s ≠ s_last) ∨
      (δ < s_last.duration ∧ s.job = s_last.job ∧ s.start = s_last.start ∧
        s.stop = s_last.stop - δ) := by
  classical
  dsimp [fillGapStep]
  rw [List.mem_append, List.mem_cons, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro (⟨hs, hd⟩ | rfl | ⟨a, ha, hsa⟩)
    · exact Or.inl ⟨hs, of_decide_eq_true hd⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rw [List.mem_filter] at ha
      have ha2 : g₂ ≤ a.start := of_decide_eq_true ha.2
      by_cases heq : a = s_last
      · subst heq; simp only [↓reduceIte] at hsa
        by_cases hlt : δ < a.duration
        · rw [trimTail_pos hδpos hlt, List.mem_singleton] at hsa
          rw [hsa]; exact Or.inr (Or.inr (Or.inr ⟨hlt, rfl, rfl, rfl⟩))
        · rw [trimTail_neg hδpos hlt] at hsa; simp at hsa
      · simp only [heq, ↓reduceIte, List.mem_singleton] at hsa
        rw [hsa]; exact Or.inr (Or.inr (Or.inl ⟨ha.1, ha2, heq⟩))
  · rintro (⟨hs, hstop⟩ | ⟨hj, ha, hb⟩ | ⟨hs, hstart, hne⟩ | ⟨hlt, hj, ha, hb⟩)
    · exact Or.inl ⟨hs, decide_eq_true hstop⟩
    · right; left; ext <;> assumption
    · right; right; refine ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true hstart⟩, ?_⟩
      simp [hne]
    · right; right; refine ⟨s_last, List.mem_filter.mpr ⟨hsl, decide_eq_true hg_last⟩, ?_⟩
      simp only [↓reduceIte, trimTail_pos hδpos hlt, List.mem_singleton]; ext <;> assumption

private lemma list_split_filter_sum {α : Type*} (L : List α) (P Q : α → Prop)
    (hPQ : ∀ a ∈ L, P a ∨ Q a) (hdisj : ∀ a ∈ L, ¬ (P a ∧ Q a)) (f : α → ℝ) :
    ((L.filter fun a ↦ @decide (P a) (Classical.propDecidable _)).map f).sum +
      ((L.filter fun a ↦ @decide (Q a) (Classical.propDecidable _)).map f).sum =
      (L.map f).sum := by
  classical
  induction L with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons]
    have h1 := hPQ a List.mem_cons_self; have h2 := hdisj a List.mem_cons_self
    have ih' := ih (fun u hu ↦ hPQ u (List.mem_cons_of_mem a hu))
      (fun u hu ↦ hdisj u (List.mem_cons_of_mem a hu))
    rcases h1 with hp | hq
    · simp only [decide_eq_true hp, decide_eq_false (fun h ↦ h2 ⟨hp, h⟩), Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]; linarith
    · simp only [decide_eq_false (fun h ↦ h2 ⟨h, hq⟩), decide_eq_true hq, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons]; linarith

private lemma fillGapStep_procTime {S : PreemptiveSchedule J} {g₁ g₂ : ℝ}
    {hg12 : g₁ < g₂} {s_last : PreemptiveSlot J} (hsl : s_last ∈ S.slots)
    (hg_disj : ∀ s ∈ S.slots, s.stop ≤ g₁ ∨ g₂ ≤ s.start) (hg_last : g₂ ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} (hδl : δ ≤ s_last.duration) (ℓ : J) :
    (fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg).procTime ℓ =
      S.procTime ℓ := by
  classical
  let f : PreemptiveSlot J → ℝ := fun s ↦ if s.job = ℓ then s.duration else 0
  have hproc_eq : ∀ U : PreemptiveSchedule J, U.procTime ℓ = (U.slots.map f).sum := by
    intro U; rw [PreemptiveSchedule.procTime_def]
  rw [hproc_eq, hproc_eq]
  dsimp [fillGapStep]
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, list_flatMap_map_sum]
  let R := S.slots.filter (fun s ↦ decide (g₂ ≤ s.start))
  have hR_nodup : R.Nodup := nodup_of_pairwise_slots (S.pairwise_disjoint.filter _)
  have hsR : s_last ∈ R := List.mem_filter.mpr ⟨hsl, decide_eq_true hg_last⟩
  have hsplit_r : ∀ s ∈ R,
      ((if s = s_last then trimTail s δ hδpos else [s]).map f).sum =
      f s - if s = s_last then (if s_last.job = ℓ then δ else 0) else 0 := by
    intro s _; by_cases hs : s = s_last
    · subst hs; simp only [↓reduceIte]
      by_cases hlt : δ < s.duration
      · rw [trimTail_pos hδpos hlt]
        simp only [f, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          PreemptiveSlot.duration_apply]
        by_cases hj : s.job = ℓ <;> simp [hj]; ring
      · have hdur : δ = s.duration := le_antisymm hδl (not_lt.mp hlt)
        rw [trimTail_neg hδpos hlt, PreemptiveSlot.duration_def] at *
        simp only [f, List.map_nil, List.sum_nil, PreemptiveSlot.duration_apply]
        by_cases hj : s.job = ℓ <;> simp [hj]; linarith
    · simp [hs]
  rw [List.map_congr_left hsplit_r, list_map_sub_sum,
    list_map_ite_eq_sum R s_last _ hR_nodup hsR]
  have hf_new : f ⟨g₁, g₁ + δ, s_last.job, by linarith⟩ = if s_last.job = ℓ then δ else 0 := by
    dsimp [f]; simp
  rw [hf_new]
  have hpart := list_split_filter_sum S.slots (fun s ↦ s.stop ≤ g₁) (fun s ↦ g₂ ≤ s.start)
    hg_disj (fun s _ h ↦ by linarith [s.lt]) f
  linarith

private lemma fillGapStep_completion_strict {S : PreemptiveSchedule J} {g₁ g₂ : ℝ}
    {hg12 : g₁ < g₂} {s_last : PreemptiveSlot J} (hsl : s_last ∈ S.slots)
    (hg_disj : ∀ s ∈ S.slots, s.stop ≤ g₁ ∨ g₂ ≤ s.start) (hg_last : g₂ ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} (hδl : δ ≤ s_last.duration)
    (hpos_i : 0 < S.procTime s_last.job)
    (hct_i : S.completionTime s_last.job = s_last.stop)
    (hlast_i : ∀ s ∈ S.slots, s.job = s_last.job → s.stop ≤ s_last.stop) :
    let S' := fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg
    S'.completionTime s_last.job < S.completionTime s_last.job ∧
      ∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ := by
  intro S'
  have hproc' : ∀ ℓ, S'.procTime ℓ = S.procTime ℓ :=
    fillGapStep_procTime hsl hg_disj hg_last hδl
  constructor
  · obtain ⟨s', hs', hs'j, hs'ct, _⟩ :=
      S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hpos_i)
    rw [hs'ct, hct_i]; rw [mem_fillGapStep_slots hsl hg_last] at hs'
    rcases hs' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨ha, _, hne⟩ | ⟨_, _, _, _⟩
    · linarith [s_last.lt]
    · linarith [s_last.lt]
    · have hle := hlast_i s' ha hs'j
      rcases mem_pairwise_slot_order S.pairwise_disjoint ha hsl hne with h | h
      · exact lt_of_le_of_lt h s_last.lt
      · exfalso; linarith [s_last.lt, s'.lt]
    · linarith
  · intro ℓ hℓi; by_cases hℓ0 : 0 < S.procTime ℓ
    · obtain ⟨s'l, hs'l, hs'lj, hs'lct, hs'lmax⟩ :=
        S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hℓ0)
      obtain ⟨sl, hsl0, hslj, hslct, hslmax⟩ := S.exists_last_slot_of_procTime_pos hℓ0
      rw [hs'lct, hslct]; apply le_antisymm
      · rw [mem_fillGapStep_slots hsl hg_last] at hs'l
        rcases hs'l with ⟨ha, _⟩ | ⟨hj, _, _⟩ | ⟨ha, _, _⟩ | ⟨_, hj, _, _⟩
        · rw [← hslct]; exact hslmax s'l ha hs'lj
        · exact absurd (hj ▸ hs'lj) hℓi.symm
        · rw [← hslct]; exact hslmax s'l ha hs'lj
        · exact absurd (hj ▸ hs'lj) hℓi.symm
      · have hne : sl ≠ s_last := fun h ↦ hℓi (hslj ▸ h ▸ rfl)
        have hmem : sl ∈ S'.slots := by
          rw [mem_fillGapStep_slots hsl hg_last]
          rcases hg_disj sl hsl0 with h1 | h2
          · exact Or.inl ⟨hsl0, h1⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hsl0, h2, hne⟩))
        rw [← hs'lct]; exact hs'lmax sl hmem hslj
    · have hnot := not_exists_slot_of_procTime_nonpos S ℓ hℓ0
      have hnot' : ¬ ∃ s ∈ S'.slots, s.job = ℓ := by
        rintro ⟨s, hs, hj⟩; rw [mem_fillGapStep_slots hsl hg_last] at hs
        rcases hs with ⟨ha, _⟩ | ⟨h, _, _⟩ | ⟨ha, _, _⟩ | ⟨_, h, _, _⟩
        · exact hnot ⟨s, ha, hj⟩
        · exact hℓi (hj.symm.trans h)
        · exact hnot ⟨s, ha, hj⟩
        · exact hℓi (hj.symm.trans h)
      rw [completionTime_eq_zero_of_no_slot S ℓ hnot,
        completionTime_eq_zero_of_no_slot S' ℓ hnot']

private noncomputable def swapMidSlot (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (_hδ : 0 < δ) :
    List (PreemptiveSlot J) :=
  @dite _ (δ < s₂.duration) (Classical.propDecidable _)
    (fun h ↦
      [⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩,
       ⟨s₂.start + δ, s₂.stop, s₂.job, by rw [PreemptiveSlot.duration_def] at h; linarith⟩])
    (fun _ ↦ [⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩])

private lemma swapMidSlot_pos {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hlt : δ < s₂.duration) :
    swapMidSlot s₂ s_last δ hδpos =
      [⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩,
       ⟨s₂.start + δ, s₂.stop, s₂.job, by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩] := by
  dsimp [swapMidSlot]; exact dite_eq_left hlt

private lemma swapMidSlot_neg {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hle : ¬ δ < s₂.duration) :
    swapMidSlot s₂ s_last δ hδpos = [⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩] := by
  dsimp [swapMidSlot]; exact dite_eq_right hle

private noncomputable def swapTailSlot (s₂ s_last : PreemptiveSlot J) (δ : ℝ) (_hδ : 0 < δ) :
    List (PreemptiveSlot J) :=
  @dite _ (δ < s_last.duration) (Classical.propDecidable _)
    (fun h ↦
      [⟨s_last.start, s_last.stop - δ, s_last.job,
          by rw [PreemptiveSlot.duration_def] at h; linarith⟩,
       ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩])
    (fun _ ↦ [⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩])

private lemma swapTailSlot_pos {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hlt : δ < s_last.duration) :
    swapTailSlot s₂ s_last δ hδpos =
      [⟨s_last.start, s_last.stop - δ, s_last.job,
          by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩,
       ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩] := by
  dsimp [swapTailSlot]; exact dite_eq_left hlt

private lemma swapTailSlot_neg {s₂ s_last : PreemptiveSlot J} {δ : ℝ} (hδpos : 0 < δ)
    (hle : ¬ δ < s_last.duration) :
    swapTailSlot s₂ s_last δ hδpos = [⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩] := by
  dsimp [swapTailSlot]; exact dite_eq_right hle

/-- Single-step mid-to-tail slot-exchange transformation for Case 2 of Theorem 1: exchanges
duration `δ` between `s₂` and `s_last`. -/
noncomputable def swapMidLast (S : PreemptiveSchedule J) (s₂ s_last : PreemptiveSlot J)
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) : PreemptiveSchedule J := by
  classical
  refine ⟨S.slots.flatMap fun s ↦
      if s = s₂ then swapMidSlot s₂ s_last δ hδpos
      else if s = s_last then swapTailSlot s₂ s_last δ hδpos else [s], ?_⟩
  have hb2 : ∀ u ∈ swapMidSlot s₂ s_last δ hδpos, s₂.start ≤ u.start ∧ u.stop ≤ s₂.stop := by
    intro u hu; rw [PreemptiveSlot.duration_def] at hδ₂
    by_cases hlt : δ < s₂.duration
    · rw [swapMidSlot_pos hδpos hlt] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rw [swapMidSlot_neg hδpos hlt, List.mem_singleton] at hu; rw [hu]; exact ⟨le_rfl, le_rfl⟩
  have hbl : ∀ u ∈ swapTailSlot s₂ s_last δ hδpos,
      s_last.start ≤ u.start ∧ u.stop ≤ s_last.stop := by
    intro u hu; rw [PreemptiveSlot.duration_def] at hδl
    by_cases hlt : δ < s_last.duration
    · rw [swapTailSlot_pos hδpos hlt] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rw [swapTailSlot_neg hδpos hlt, List.mem_singleton] at hu; rw [hu]; exact ⟨le_rfl, le_rfl⟩
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ ↦ ?_, S.pairwise_disjoint.imp fun {a b} hab u hu v hv ↦ ?_⟩
  · by_cases h1 : s = s₂
    · simp only [h1, ↓reduceIte]; by_cases hlt : δ < s₂.duration
      · rw [swapMidSlot_pos hδpos hlt, List.pairwise_cons]
        exact ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx], List.pairwise_singleton _ _⟩
      · rw [swapMidSlot_neg hδpos hlt]; exact List.pairwise_singleton _ _
    · simp only [h1, ↓reduceIte]; by_cases h2 : s = s_last
      · simp only [h2, ↓reduceIte]; by_cases hlt : δ < s_last.duration
        · rw [swapTailSlot_pos hδpos hlt, List.pairwise_cons]
          exact ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx], List.pairwise_singleton _ _⟩
        · rw [swapTailSlot_neg hδpos hlt]; exact List.pairwise_singleton _ _
      · simp only [h2, ↓reduceIte]; exact List.pairwise_singleton _ _
  · have hb_fn : ∀ (x u : PreemptiveSlot J), u ∈
        (if x = s₂ then swapMidSlot s₂ s_last δ hδpos
         else if x = s_last then swapTailSlot s₂ s_last δ hδpos else [x]) →
        x.start ≤ u.start ∧ u.stop ≤ x.stop := by
      intro x u hu; by_cases h1 : x = s₂
      · simp only [h1, ↓reduceIte] at hu; subst h1; exact hb2 u hu
      · simp only [h1, ↓reduceIte] at hu; by_cases h2 : x = s_last
        · simp only [h2, ↓reduceIte] at hu; subst h2; exact hbl u hu
        · simp only [h2, ↓reduceIte, List.mem_singleton] at hu; rw [hu]; exact ⟨le_rfl, le_rfl⟩
    exact (hb_fn a u hu).2.trans (hab.trans (hb_fn b v hv).1)

/-- Slot list projection of `swapMidLast`. -/
lemma swapMidLast_slots {S : PreemptiveSchedule J} {s₂ s_last : PreemptiveSlot J}
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ)
    (hδpos : 0 < δ) (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) :
    (swapMidLast S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl).slots =
      S.slots.flatMap fun s ↦
        @ite _ (s = s₂) (Classical.propDecidable _)
          (@dite _ (δ < s₂.duration) (Classical.propDecidable _)
            (fun h ↦
              [⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩,
               ⟨s₂.start + δ, s₂.stop, s₂.job,
                 by rw [PreemptiveSlot.duration_def] at h; linarith⟩])
            (fun _ ↦ [⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩]))
          (@ite _ (s = s_last) (Classical.propDecidable _)
            (@dite _ (δ < s_last.duration) (Classical.propDecidable _)
              (fun h ↦
                [⟨s_last.start, s_last.stop - δ, s_last.job,
                    by rw [PreemptiveSlot.duration_def] at h; linarith⟩,
                 ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩])
              (fun _ ↦ [⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩]))
            [s]) := by
  classical
  dsimp only [swapMidLast, swapMidSlot, swapTailSlot]

/-- Membership characterization for `swapMidLast`. -/
@[simp, grind =]
lemma mem_swapMidLast_slots {S : PreemptiveSchedule J} {s₂ s_last : PreemptiveSlot J}
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) {s : PreemptiveSlot J} :
    s ∈ (swapMidLast S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl).slots ↔
      (s.job = s_last.job ∧ s.start = s₂.start ∧ s.stop = s₂.start + δ) ∨
      (δ < s₂.duration ∧ s.job = s₂.job ∧ s.start = s₂.start + δ ∧ s.stop = s₂.stop) ∨
      (δ < s_last.duration ∧ s.job = s_last.job ∧ s.start = s_last.start ∧
        s.stop = s_last.stop - δ) ∨
      (s.job = s₂.job ∧ s.start = s_last.stop - δ ∧ s.stop = s_last.stop) ∨
      (s ∈ S.slots ∧ s ≠ s₂ ∧ s ≠ s_last) := by
  classical
  dsimp [swapMidLast]; rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hs⟩
    by_cases h1 : a = s₂
    · simp only [h1, ↓reduceIte] at hs; by_cases hlt : δ < s₂.duration
      · rw [swapMidSlot_pos hδpos hlt] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨hlt, rfl, rfl, rfl⟩)]
      · rw [swapMidSlot_neg hδpos hlt, List.mem_singleton] at hs
        have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
        rw [PreemptiveSlot.duration_def] at hdur; rw [hs]; exact Or.inl ⟨rfl, rfl, by linarith⟩
    · simp only [h1, ↓reduceIte] at hs; by_cases h2 : a = s_last
      · simp only [h2, ↓reduceIte] at hs; by_cases hlt : δ < s_last.duration
        · rw [swapTailSlot_pos hδpos hlt] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          exacts [Or.inr (Or.inr (Or.inl ⟨hlt, rfl, rfl, rfl⟩)),
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))]
        · rw [swapTailSlot_neg hδpos hlt, List.mem_singleton] at hs
          have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
          rw [PreemptiveSlot.duration_def] at hdur
          rw [hs]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl⟩)))
      · simp only [h2, ↓reduceIte, List.mem_singleton] at hs
        rw [hs]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, h1, h2⟩)))
  · rintro (⟨hj, ha, hb⟩ | ⟨hlt, hj, ha, hb⟩ | ⟨hlt, hj, ha, hb⟩ | ⟨hj, ha, hb⟩ | ⟨ha, h1, h2⟩)
    · refine ⟨s₂, hs₂, ?_⟩; simp only [↓reduceIte]
      by_cases hlt : δ < s₂.duration
      · rw [swapMidSlot_pos hδpos hlt]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        left; ext <;> assumption
      · have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
        rw [PreemptiveSlot.duration_def] at hdur
        rw [swapMidSlot_neg hδpos hlt, List.mem_singleton]; ext <;> [exact ha; linarith; exact hj]
    · refine ⟨s₂, hs₂, ?_⟩; simp only [↓reduceIte, swapMidSlot_pos hδpos hlt, List.mem_cons,
        List.not_mem_nil, or_false]; right; ext <;> assumption
    · refine ⟨s_last, hsl, ?_⟩; simp only [hne.symm, ↓reduceIte, swapTailSlot_pos hδpos hlt,
        List.mem_cons, List.not_mem_nil, or_false]; left; ext <;> assumption
    · refine ⟨s_last, hsl, ?_⟩; simp only [hne.symm, ↓reduceIte]
      by_cases hlt : δ < s_last.duration
      · rw [swapTailSlot_pos hδpos hlt]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; ext <;> assumption
      · have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
        rw [PreemptiveSlot.duration_def] at hdur
        rw [swapTailSlot_neg hδpos hlt, List.mem_singleton]; ext <;> [linarith; exact hb; exact hj]
    · refine ⟨s, ha, ?_⟩; simp [h1, h2]

private lemma swapMidLast_procTime {S : PreemptiveSchedule J} {s₂ s_last : PreemptiveSlot J}
    (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots) (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) (ℓ : J) :
    (swapMidLast S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl).procTime ℓ = S.procTime ℓ := by
  classical
  have hnd := nodup_of_pairwise_slots S.pairwise_disjoint
  let g : PreemptiveSlot J → ℝ := fun s' ↦ if s'.job = ℓ then s'.duration else 0
  have hproc_eq : ∀ U : PreemptiveSchedule J, U.procTime ℓ = (U.slots.map g).sum :=
    fun U ↦ by rw [PreemptiveSchedule.procTime_def]
  rw [hproc_eq, hproc_eq]; dsimp only [swapMidLast]; rw [list_flatMap_map_sum]
  have hrep₂ : ((swapMidSlot s₂ s_last δ hδpos).map g).sum = g s₂ +
      ((if s_last.job = ℓ then δ else 0) - (if s₂.job = ℓ then δ else 0)) := by
    by_cases hlt : δ < s₂.duration
    · rw [swapMidSlot_pos hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> ring
    · have hdur : δ = s₂.duration := le_antisymm hδ₂ (not_lt.mp hlt)
      rw [swapMidSlot_neg hδpos hlt, PreemptiveSlot.duration_def] at *
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> linarith
  have hrepl : ((swapTailSlot s₂ s_last δ hδpos).map g).sum = g s_last +
      ((if s₂.job = ℓ then δ else 0) - (if s_last.job = ℓ then δ else 0)) := by
    by_cases hlt : δ < s_last.duration
    · rw [swapTailSlot_pos hδpos hlt]
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> ring
    · have hdur : δ = s_last.duration := le_antisymm hδl (not_lt.mp hlt)
      rw [swapTailSlot_neg hδpos hlt, PreemptiveSlot.duration_def] at *
      simp only [g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PreemptiveSlot.duration_apply]
      by_cases hj1 : s_last.job = ℓ <;> by_cases hj2 : s₂.job = ℓ <;> simp [hj1, hj2] <;> linarith
  let d₁ : PreemptiveSlot J → ℝ := fun s ↦
    if s = s₂ then ((if s_last.job = ℓ then δ else 0) - (if s₂.job = ℓ then δ else 0)) else 0
  let d₂ : PreemptiveSlot J → ℝ := fun s ↦
    if s = s_last then ((if s₂.job = ℓ then δ else 0) - (if s_last.job = ℓ then δ else 0)) else 0
  have hterm : ∀ s ∈ S.slots,
      ((if s = s₂ then swapMidSlot s₂ s_last δ hδpos
        else if s = s_last then swapTailSlot s₂ s_last δ hδpos else [s]).map g).sum =
      g s + (d₁ s + d₂ s) := by
    intro s _; by_cases h1 : s = s₂
    · subst h1; simp only [d₁, d₂, hne, ↓reduceIte, add_zero]; exact hrep₂
    · by_cases h2 : s = s_last
      · subst h2; simp only [d₁, d₂, h1, ↓reduceIte, zero_add]; exact hrepl
      · simp [d₁, d₂, h1, h2]
  rw [List.map_congr_left hterm, list_map_add_sum, list_map_add_sum,
    list_map_ite_eq_sum S.slots s₂ _ hnd hs₂,
    list_map_ite_eq_sum S.slots s_last _ hnd hsl]; ring

private lemma swapMidLast_completion_strict {S : PreemptiveSchedule J}
    {s₂ s_last : PreemptiveSlot J} (hs₂ : s₂ ∈ S.slots) (hsl : s_last ∈ S.slots)
    (h2l : s₂.stop ≤ s_last.start) (hs₂_ne : s₂.job ≠ s_last.job)
    (hct_i : S.completionTime s_last.job = s_last.stop)
    (hlast_i : ∀ s ∈ S.slots, s.job = s_last.job → s.stop ≤ s_last.stop)
    (hlt_ij : S.completionTime s_last.job < S.completionTime s₂.job)
    (hpos_i : 0 < S.procTime s_last.job)
    (δ : ℝ) (hδpos : 0 < δ) (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) :
    let hne : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h])
    let S' := swapMidLast S s₂ s_last hs₂ hsl hne δ hδpos hδ₂ hδl
    S'.completionTime s_last.job < S.completionTime s_last.job ∧
      (∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ) := by
  intro hne S'
  have hproc' : ∀ ℓ, S'.procTime ℓ = S.procTime ℓ :=
    swapMidLast_procTime hs₂ hsl hne δ hδpos hδ₂ hδl
  constructor
  · obtain ⟨s', hs', hs'j, hs'ct, _⟩ :=
      S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hpos_i)
    rw [hs'ct, hct_i]; rw [mem_swapMidLast_slots] at hs'
    rcases hs' with ⟨_, _, _⟩ | ⟨_, hjj, _, _⟩ | ⟨_, _, _, _⟩ | ⟨hjj, _, _⟩ | ⟨ha, _, hneq⟩
    · rw [PreemptiveSlot.duration_def] at hδ₂; linarith [s_last.lt]
    · exact absurd (hjj.symm.trans hs'j) hs₂_ne
    · linarith
    · exact absurd (hjj.symm.trans hs'j) hs₂_ne
    · have hle := hlast_i s' ha hs'j
      rcases mem_pairwise_slot_order S.pairwise_disjoint ha hsl hneq with h | h
      · exact lt_of_le_of_lt h s_last.lt
      · exfalso; linarith [s_last.lt, s'.lt]
  · intro ℓ hℓi; by_cases hℓ0 : 0 < S.procTime ℓ
    · obtain ⟨s'l, hs'l, hs'lj, hs'lct, hs'lmax⟩ :=
        S'.exists_last_slot_of_procTime_pos (by rw [hproc']; exact hℓ0)
      obtain ⟨sl, hsl0, hslj, hslct, hslmax⟩ := S.exists_last_slot_of_procTime_pos hℓ0
      rw [hs'lct, hslct]; apply le_antisymm
      · rw [mem_swapMidLast_slots] at hs'l
        rcases hs'l with ⟨hj, _, _⟩ | ⟨_, hj, _, hb⟩ | ⟨_, hj, _, _⟩ | ⟨hj, _, hb⟩ | ⟨ha, _, _⟩
        · exact absurd (hj ▸ hs'lj) hℓi.symm
        · rw [hb, ← hslct]; exact hslmax s₂ hs₂ (hj ▸ hs'lj)
        · exact absurd (hj ▸ hs'lj) hℓi.symm
        · have hℓj : ℓ = s₂.job := (hj ▸ hs'lj).symm
          rw [hb, ← hct_i, ← hslct, hℓj]; exact hlt_ij.le
        · rw [← hslct]; exact hslmax s'l ha hs'lj
      · by_cases h_s₂ : sl = s₂
        · subst h_s₂; by_cases hfull : δ < sl.duration
          · have hlt_sl : sl.start + δ < sl.stop := by
              rw [PreemptiveSlot.duration_def] at hfull; linarith
            let slot : PreemptiveSlot J := ⟨sl.start + δ, sl.stop, sl.job, hlt_sl⟩
            have hmem : slot ∈ S'.slots := by
              rw [mem_swapMidLast_slots]; exact Or.inr (Or.inl ⟨hfull, rfl, rfl, rfl⟩)
            rw [← hs'lct]; exact hs'lmax slot hmem hslj
          · let slot : PreemptiveSlot J := ⟨s_last.stop - δ, s_last.stop, sl.job, by linarith⟩
            have hmem : slot ∈ S'.slots := by
              rw [mem_swapMidLast_slots]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            rw [← hs'lct]; exact (h2l.trans s_last.lt.le).trans (hs'lmax slot hmem hslj)
        · by_cases h_sl : sl = s_last
          · exact absurd (h_sl ▸ hslj) hℓi.symm
          · have hmem : sl ∈ S'.slots := by
              rw [mem_swapMidLast_slots]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsl0, h_s₂, h_sl⟩)))
            rw [← hs'lct]; exact hs'lmax sl hmem hslj
    · have hnot := not_exists_slot_of_procTime_nonpos S ℓ hℓ0
      have hnot' : ¬ ∃ s ∈ S'.slots, s.job = ℓ := by
        rintro ⟨s, hs, hj⟩; rw [mem_swapMidLast_slots] at hs
        rcases hs with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _⟩ | ⟨ha, _, _⟩
        · exact hℓi (hj.symm.trans h)
        · exact hnot ⟨s₂, hs₂, hj ▸ h.symm⟩
        · exact hℓi (hj.symm.trans h)
        · exact hnot ⟨s₂, hs₂, hj ▸ h.symm⟩
        · exact hnot ⟨s, ha, hj⟩
      rw [completionTime_eq_zero_of_no_slot S ℓ hnot,
        completionTime_eq_zero_of_no_slot S' ℓ hnot']

private lemma hg_disj_of_mid_disj {S : PreemptiveSchedule J} {m₀ : ℤ} {g₁ g₂ : ℝ}
    (hs1 : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hs2 : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hg1_lo : (m₀ : ℝ) ≤ g₁) (hg2_hi : g₂ ≤ (m₀ : ℝ) + 1)
    (hg_mid : ∀ s ∈ midSlots S m₀, s.stop ≤ g₁ ∨ g₂ ≤ s.start) :
    ∀ s ∈ S.slots, s.stop ≤ g₁ ∨ g₂ ≤ s.start := fun s hs ↦ by
  rcases hs1 s hs with hB | hMA <;> rcases hs2 s hs with hBM | hA
  · exact Or.inl (hB.trans hg1_lo)
  · have : (m₀ : ℝ) + 1 ≤ (m₀ : ℝ) := hA.trans (s.lt.le.trans hB); linarith
  · exact hg_mid s ((mem_midSlots_iff S m₀ s).mpr ⟨hs, hMA, hBM⟩)
  · exact Or.inr (hg2_hi.trans hA)

/-- `fillGapStep` preserves feasibility and strictly decreases the moved job's completion time. -/
lemma fillGapStep_feasible_and_ct {r : J → ℤ} {p : J → ℕ}
    {S : PreemptiveSchedule J} {m₀ : ℤ}
    (hfeas : IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) S)
    (hs1 : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hs2 : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    {s_m : PreemptiveSlot J} (hs_m : s_m ∈ midSlots S m₀) (hmid_lt : midProc S m₀ s_m.job < 1)
    (nb : ℕ) (hnb : beforeProc S m₀ s_m.job = nb)
    {g₁ g₂ : ℝ} (hg1_lo : (m₀ : ℝ) ≤ g₁) (hg12 : g₁ < g₂) (hg2_hi : g₂ ≤ (m₀ : ℝ) + 1)
    (hg_mid : ∀ s ∈ midSlots S m₀, s.stop ≤ g₁ ∨ g₂ ≤ s.start) :
    let hex_a := exists_after_slot_of_mid_lt_one hnb hs1 hs2 (hfeas.1 s_m.job)
      (midProc_pos_of_mem hs_m) hmid_lt
    let s_last := hex_a.2.choose
    let δ := min (g₂ - g₁) s_last.duration
    have hδpos : 0 < δ := lt_min (sub_pos.mpr hg12) s_last.duration_pos
    let S' := fillGapStep S g₁ g₂ hg12 s_last δ hδpos (min_le_left _ _)
    IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) S' ∧
      S'.completionTime s_last.job < S.completionTime s_last.job ∧
      ∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ := by
  intro hex_a s_last δ hδpos S'
  let j := s_m.job
  have hsl := (mem_afterSlots_iff S m₀ s_last).mp hex_a.2.choose_spec.1
  have hg_disj := hg_disj_of_mid_disj hs1 hs2 hg1_lo hg2_hi hg_mid
  have hj_l : s_last.job = j := hex_a.2.choose_spec.2.1
  have hct_l : S.completionTime j = s_last.stop := hex_a.2.choose_spec.2.2.1
  have hlast_l := hex_a.2.choose_spec.2.2.2
  have hr_le : (r j : ℝ) ≤ g₁ := by
    have hs_m' := (mem_midSlots_iff S m₀ s_m).mp hs_m
    have hr_lt : (r j : ℝ) < (m₀ : ℝ) + 1 :=
      (hfeas.2 s_m hs_m'.1).trans_lt (s_m.lt.trans_le hs_m'.2.2)
    have hr_int : r j ≤ m₀ := by
      have : r j < m₀ + 1 := by exact_mod_cast hr_lt
      omega
    exact (Int.cast_le.mpr hr_int).trans hg1_lo
  have hfeas' : IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) S' := by
    refine ⟨fun ℓ ↦ (fillGapStep_procTime hsl.1 hg_disj (hg2_hi.trans hsl.2)
      (min_le_right _ _) ℓ).trans (hfeas.1 ℓ), fun s hs ↦ ?_⟩
    rw [mem_fillGapStep_slots hsl.1 (hg2_hi.trans hsl.2)] at hs
    rcases hs with ⟨ha, _⟩ | ⟨hj, ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, hj, ha, _⟩
    · exact hfeas.2 s ha
    · rw [hj, hj_l, ha]; exact hr_le
    · exact hfeas.2 s ha
    · rw [hj, ha]; exact hfeas.2 s_last hsl.1
  have hp_pos_j : 0 < S.procTime j := by
    have hpeq := hfeas.1 j; dsimp only at hpeq; rw [hpeq]
    have hsp := procTime_split_mid_after S m₀ hs1 hs2 j; rw [hnb] at hsp
    have := afterProc_nonneg S m₀ j
    have : 0 < midProc S m₀ j := midProc_pos_of_mem hs_m
    linarith [(Nat.cast_nonneg nb : (0 : ℝ) ≤ (nb : ℝ))]
  have hct_imp := fillGapStep_completion_strict (hg12 := hg12) hsl.1 hg_disj
    (hg2_hi.trans hsl.2) (hδpos := hδpos) (hδg := min_le_left _ _) (min_le_right _ _)
    (hj_l ▸ hp_pos_j) (hj_l ▸ hct_l) (fun s hs hjs ↦ hlast_l s hs (hjs.trans hj_l))
  exact ⟨hfeas', hct_imp.1, hct_imp.2⟩

/-- `swapMidLast` preserves feasibility and strictly decreases the moved job's completion time. -/
lemma swapMidLast_feasible_and_ct {r : J → ℤ} {p : J → ℕ}
    {T : PreemptiveSchedule J} {m₀ : ℤ} {i : J}
    (hfeasT : IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) T)
    (hs1T : ∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hs2T : ∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hbefT : ∀ k : ℤ, k < m₀ →
      ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), T.activeJob t = a)
    (hpos_mid_i : 0 < midProc T m₀ i)
    (hminT : ∀ u ∈ midSlots T m₀, T.completionTime i ≤ T.completionTime u.job)
    {s₂ : PreemptiveSlot J} (hs₂_mid : s₂ ∈ midSlots T m₀) (hs₂_ne : s₂.job ≠ i)
    (hmid_lt_i : midProc T m₀ i < 1)
    (nb : ℕ) (hnb : beforeProc T m₀ i = nb) :
    let hex_a := exists_after_slot_of_mid_lt_one hnb hs1T hs2T (hfeasT.1 i) hpos_mid_i hmid_lt_i
    let s_last := hex_a.2.choose
    let hsl_after := hex_a.2.choose_spec.1
    have hj_l : s_last.job = i := hex_a.2.choose_spec.2.1
    let hs₂ := (mem_midSlots_iff T m₀ s₂).mp hs₂_mid
    let hsl := (mem_afterSlots_iff T m₀ s_last).mp hsl_after
    have hne_slots : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h, hj_l])
    let δ := min s₂.duration s_last.duration
    have hδpos : 0 < δ := lt_min s₂.duration_pos s_last.duration_pos
    let T' := swapMidLast T s₂ s_last hs₂.1 hsl.1 hne_slots δ hδpos
      (min_le_left _ _) (min_le_right _ _)
    IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) T' ∧
      T'.completionTime s_last.job < T.completionTime s_last.job ∧
      ∀ ℓ, ℓ ≠ s_last.job → T'.completionTime ℓ = T.completionTime ℓ := by
  classical
  intro hex_a s_last hsl_after hj_l hs₂ hsl hne_slots δ hδpos T'
  have hct_l : T.completionTime i = s_last.stop := hex_a.2.choose_spec.2.2.1
  have hlast_l := hex_a.2.choose_spec.2.2.2
  have hp_pos_i : 0 < T.procTime i := by
    have hpeq := hfeasT.1 i; dsimp only at hpeq; rw [hpeq]
    have hsp := procTime_split_mid_after T m₀ hs1T hs2T i; rw [hnb] at hsp
    have := afterProc_nonneg T m₀ i; linarith [(Nat.cast_nonneg nb : (0 : ℝ) ≤ (nb : ℝ))]
  have hp_pos_2 : 0 < T.procTime s₂.job := by
    have hpeq := hfeasT.1 s₂.job; dsimp only at hpeq; rw [hpeq]
    obtain ⟨nb2, hnb2⟩ := sum_proc_before_eq_nat T m₀ hbefT hs1T s₂.job
    have hsp := procTime_split_mid_after T m₀ hs1T hs2T s₂.job; rw [hnb2] at hsp
    have := afterProc_nonneg T m₀ s₂.job; have := midProc_pos_of_mem hs₂_mid
    linarith [(Nat.cast_nonneg nb2 : (0 : ℝ) ≤ (nb2 : ℝ))]
  have hlt_ij : T.completionTime i < T.completionTime s₂.job := lt_of_le_of_ne
    (hminT s₂ hs₂_mid) (T.completionTime_ne_of_ne hs₂_ne.symm hp_pos_i hp_pos_2)
  have hfeas' : IsPreemptiveFeasible (fun x ↦ (r x : ℝ)) (fun x ↦ (p x : ℝ)) T' := by
    refine ⟨fun ℓ ↦ (swapMidLast_procTime hs₂.1 hsl.1 hne_slots δ hδpos
      (min_le_left _ _) (min_le_right _ _) ℓ).trans (hfeasT.1 ℓ), fun s hs ↦ ?_⟩
    rw [mem_swapMidLast_slots] at hs
    rcases hs with ⟨hj, ha, _⟩ | ⟨_, hj, ha, _⟩ | ⟨_, hj, ha, _⟩ | ⟨hj, ha, _⟩ | ⟨ha, _, _⟩
    · have hex_mid_i : ∃ u ∈ midSlots T m₀, u.job = i := by
        by_contra hnone_i; push Not at hnone_i
        have hz : midProc T m₀ i = 0 := by
          rw [midProc_def]; apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; simp [hnone_i u hu]
        linarith
      rcases hex_mid_i with ⟨u, hu, huj⟩
      have hu' := (mem_midSlots_iff T m₀ u).mp hu
      have hru := hfeasT.2 u hu'.1; rw [huj] at hru
      have hr_lt : (r i : ℝ) < (m₀ : ℝ) + 1 := hru.trans_lt (u.lt.trans_le hu'.2.2)
      have hr_int : r i ≤ m₀ := by
        have : r i < m₀ + 1 := by exact_mod_cast hr_lt
        omega
      rw [hj, hj_l, ha]; exact (Int.cast_le.mpr hr_int).trans hs₂.2.1
    · rw [hj, ha]; exact (hfeasT.2 s₂ hs₂.1).trans (by linarith)
    · rw [hj, ha]; exact hfeasT.2 s_last hsl.1
    · have hr2_lt : (r s₂.job : ℝ) < (m₀ : ℝ) + 1 :=
        (hfeasT.2 s₂ hs₂.1).trans_lt (s₂.lt.trans_le hs₂.2.2)
      have hr2_int : r s₂.job ≤ m₀ := by
        have : r s₂.job < m₀ + 1 := by exact_mod_cast hr2_lt
        omega
      have hr2_m0 : (r s₂.job : ℝ) ≤ (m₀ : ℝ) := Int.cast_le.mpr hr2_int
      have hδl : δ ≤ s_last.duration := min_le_right _ _
      rw [PreemptiveSlot.duration_def] at hδl; rw [hj, ha]; linarith [hsl.2]
    · exact hfeasT.2 s ha
  have hct_imp := swapMidLast_completion_strict hs₂.1 hsl.1 (hs₂.2.2.trans hsl.2)
    (by rw [hj_l]; exact hs₂_ne) (hj_l ▸ hct_l)
    (fun s hs hjs ↦ hlast_l s hs (hjs.trans hj_l))
    (by rw [hj_l]; exact hlt_ij) (hj_l ▸ hp_pos_i) δ hδpos
    (min_le_left _ _) (min_le_right _ _)
  exact ⟨hfeas', hct_imp.1, hct_imp.2⟩

/-- **Theorem 1 (Integer preemption theorem)**: for any job set `J`, integer release dates
`r : J → ℤ`, integer processing times `p : J → ℕ`, and componentwise strictly increasing objective
`F`, every optimal preemptive schedule has unit-time preemptions only. -/
theorem onlyIntegerPreemptions_of_isOptimalPreemptiveSchedule {r : J → ℤ} {p : J → ℕ}
    {F : (J → ℝ) → ℝ} (hF : StrictMonoCoord F) {S : PreemptiveSchedule J}
    (hopt : IsOptimalPreemptiveSchedule (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) F S) :
    OnlyIntegerPreemptions S := by
  classical
  by_contra hnot_unit
  rw [onlyIntegerPreemptions_iff] at hnot_unit
  obtain ⟨m_bad, hm_bad⟩ := not_forall.mp hnot_unit
  obtain ⟨a_min, ha_min⟩ := exists_lower_int_bound S.slots
  have hnonconst_ge : ∀ m : ℤ,
      (¬ ∃ a : Option J, ∀ t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), S.activeJob t = a) →
      a_min ≤ m := by
    intro m hm; by_contra hlt; apply hm; refine ⟨none, fun t ht ↦ ?_⟩
    rw [PreemptiveSchedule.activeJob_eq_none_iff]; intro s hs hcov
    have hma : (m : ℝ) + 1 ≤ (a_min : ℝ) := by exact_mod_cast (not_le.mp hlt)
    have ha := ha_min s hs; linarith [ht.2, hcov.1]
  let P : ℕ → Prop := fun d ↦ ∃ m : ℤ, m = a_min + (d : ℤ) ∧
    ¬ ∃ a : Option J, ∀ t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), S.activeJob t = a
  have hex : ∃ d : ℕ, P d := ⟨(m_bad - a_min).toNat, m_bad, by
    have := hnonconst_ge m_bad hm_bad; omega, hm_bad⟩
  let m₀ : ℤ := a_min + (Nat.find hex : ℤ)
  have hm₀_spec : (¬ ∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S.activeJob t = a) ∧
      ∀ k : ℤ, k < m₀ →
        ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S.activeJob t = a := by
    rcases Nat.find_spec hex with ⟨m', hm', hnc⟩
    refine ⟨by rwa [show m₀ = m' from hm'.symm], fun k hk ↦ ?_⟩
    by_contra hknc; have hge := hnonconst_ge k hknc; dsimp [m₀] at hk
    have hk_sub : ((k - a_min).toNat : ℤ) = k - a_min := Int.toNat_of_nonneg (by omega)
    have hPk : P (k - a_min).toNat := ⟨k, by omega, hknc⟩
    have hle := Nat.find_min' hex hPk
    have : (k - a_min).toNat < Nat.find hex := by omega
    exact absurd hle (not_le.mpr this)
  let S₁ := splitAt (splitAt S (m₀ : ℝ)) ((m₀ : ℝ) + 1)
  have hfeas₁ := splitAt_feasible ((m₀ : ℝ) + 1) (splitAt_feasible (m₀ : ℝ) hopt.1)
  have hact₁ : ∀ t, S₁.activeJob t = S.activeJob t := fun t ↦
    (splitAt_activeJob _ ((m₀ : ℝ) + 1) t).trans (splitAt_activeJob S (m₀ : ℝ) t)
  have hct₁ : ∀ ℓ, S₁.completionTime ℓ = S.completionTime ℓ := fun ℓ ↦
    (splitAt_completionTime _ ((m₀ : ℝ) + 1) ℓ).trans (splitAt_completionTime S (m₀ : ℝ) ℓ)
  have hsplit₁ : ∀ s ∈ S₁.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start :=
    fun s hs ↦ (splitAt_two_boundaries S m₀ hs).1
  have hsplit₂ : ∀ s ∈ S₁.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start :=
    fun s hs ↦ (splitAt_two_boundaries S m₀ hs).2
  have hnot₁ : ¬ ∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S₁.activeJob t = a := by
    intro ⟨a, ha⟩; exact hm₀_spec.1 ⟨a, fun t ht ↦ (hact₁ t).symm.trans (ha t ht)⟩
  have hbefore₁ : ∀ k : ℤ, k < m₀ →
      ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S₁.activeJob t = a := by
    intro k hk; obtain ⟨a, ha⟩ := hm₀_spec.2 k hk
    exact ⟨a, fun t ht ↦ (hact₁ t).trans (ha t ht)⟩
  have hmid_ne : midSlots S₁ m₀ ≠ [] := nonempty_midSlots_of_not_const hsplit₁ hsplit₂ hnot₁
  have hmid_lt_one : ∀ s ∈ midSlots S₁ m₀, midProc S₁ m₀ s.job < 1 := by
    intro s hs; by_contra hge
    exact hnot₁ ⟨some s.job, activeJob_const_of_one_le_midProc (not_lt.mp hge)⟩
  by_cases hgap : (findIdleGap (midSlots S₁ m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1)).isSome
  · obtain ⟨⟨g₁, g₂⟩, hgap_eq⟩ := Option.isSome_iff_exists.mp hgap
    obtain ⟨hg1_lo, hg12, hg2_hi, hg_mid⟩ :=
      findIdleGap_spec (midSlots_pairwise S₁ m₀) (by linarith) (midSlots_bounds S₁ m₀) hgap_eq
    rcases List.exists_mem_of_ne_nil _ hmid_ne with ⟨s_m, hs_m⟩
    set nb := (sum_proc_before_eq_nat S₁ m₀ hbefore₁ hsplit₁ s_m.job).choose
    set hnb := (sum_proc_before_eq_nat S₁ m₀ hbefore₁ hsplit₁ s_m.job).choose_spec
    have hfg := fillGapStep_feasible_and_ct hfeas₁ hsplit₁ hsplit₂ hs_m
      (hmid_lt_one s_m hs_m) nb hnb hg1_lo hg12 hg2_hi hg_mid
    dsimp only at hfg
    set hex_a := exists_after_slot_of_mid_lt_one hnb hsplit₁ hsplit₂ (hfeas₁.1 s_m.job)
      (midProc_pos_of_mem hs_m) (hmid_lt_one s_m hs_m)
    set s_last := hex_a.2.choose
    let δ := min (g₂ - g₁) s_last.duration
    have hδpos : 0 < δ := lt_min (sub_pos.mpr hg12) s_last.duration_pos
    set S' := fillGapStep S₁ g₁ g₂ hg12 s_last δ hδpos (min_le_left _ _)
    have hlt_S : S'.completionTime s_last.job < S.completionTime s_last.job ∧
        ∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ :=
      ⟨by rw [← hct₁]; exact hfg.2.1, fun ℓ hℓ ↦ by rw [← hct₁]; exact hfg.2.2 ℓ hℓ⟩
    exact absurd (hopt.2 S' hfg.1) (not_le.mpr (hF _ _
      (fun ℓ ↦ if h : ℓ = s_last.job then h ▸ hlt_S.1.le else (hlt_S.2 ℓ h).le)
      ⟨s_last.job, hlt_S.1⟩))
  · have hnone : findIdleGap (midSlots S₁ m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = none := by
      cases h : findIdleGap (midSlots S₁ m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) with
      | none => rfl | some v => simp [h] at hgap
    obtain ⟨_, _, hcov⟩ := findIdleGap_eq_none_implies (midSlots_pairwise S₁ m₀)
      (by linarith) (midSlots_bounds S₁ m₀) hnone
    obtain ⟨s_i, hsi, hmin_i⟩ := exists_min_midSlot S₁ m₀ hmid_ne
    let i := s_i.job
    have hex_ne : ∃ s₂ ∈ midSlots S₁ m₀, s₂.job ≠ i := by
      by_contra hnone_ne; push Not at hnone_ne; apply hnot₁
      refine ⟨some i, fun t ht ↦ ?_⟩
      obtain ⟨u, hu, hucov⟩ := hcov t ht
      exact (S₁.activeJob_eq_some_iff t i).mpr
        ⟨u, ((mem_midSlots_iff S₁ m₀ u).mp hu).1, hnone_ne u hu, hucov⟩
    obtain ⟨s₂, hs₂_mid, hs₂_ne⟩ := hex_ne
    have hmid_lt_i : midProc S₁ m₀ i < 1 := midProc_lt_one_of_exists_ne hs₂_mid hs₂_ne
    set nb := (sum_proc_before_eq_nat S₁ m₀ hbefore₁ hsplit₁ i).choose
    set hnb := (sum_proc_before_eq_nat S₁ m₀ hbefore₁ hsplit₁ i).choose_spec
    have hswap := swapMidLast_feasible_and_ct
      hfeas₁ hsplit₁ hsplit₂ hbefore₁ (midProc_pos_of_mem hsi) hmin_i hs₂_mid hs₂_ne
      hmid_lt_i nb hnb
    dsimp only at hswap
    set hex_a := exists_after_slot_of_mid_lt_one hnb hsplit₁ hsplit₂ (hfeas₁.1 i)
      (midProc_pos_of_mem hsi) hmid_lt_i
    set s_last := hex_a.2.choose
    have hsl := (mem_afterSlots_iff S₁ m₀ s_last).mp hex_a.2.choose_spec.1
    have hj_l : s_last.job = i := hex_a.2.choose_spec.2.1
    have hs₂ := (mem_midSlots_iff S₁ m₀ s₂).mp hs₂_mid
    have hne_slots : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h, hj_l])
    let δ := min s₂.duration s_last.duration
    have hδpos : 0 < δ := lt_min s₂.duration_pos s_last.duration_pos
    set S' := swapMidLast S₁ s₂ s_last hs₂.1 hsl.1 hne_slots δ hδpos
      (min_le_left _ _) (min_le_right _ _)
    have hlt_S : S'.completionTime s_last.job < S.completionTime s_last.job ∧
        ∀ ℓ, ℓ ≠ s_last.job → S'.completionTime ℓ = S.completionTime ℓ :=
      ⟨by rw [← hct₁]; exact hswap.2.1, fun ℓ hℓ ↦ by rw [← hct₁]; exact hswap.2.2 ℓ hℓ⟩
    exact absurd (hopt.2 S' hswap.1) (not_le.mpr (hF _ _
      (fun ℓ ↦ if h : ℓ = s_last.job then h ▸ hlt_S.1.le else (hlt_S.2 ℓ h).le)
      ⟨s_last.job, hlt_S.1⟩))

end MidIntervalOperations

end PreemptiveScheduling

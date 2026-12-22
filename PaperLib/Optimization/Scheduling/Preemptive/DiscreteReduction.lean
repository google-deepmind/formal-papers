module

public import PaperLib.Optimization.Scheduling.Preemptive.MonotonePreemptions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discrete Unit-Slot Reduction and Divisibility Between Consecutive Executions

Reduces continuous-time preemptive scheduling with nonnegative integer release dates `r : J → ℕ`
and integer processing requirements `p : J → ℕ` to discrete unit-slot schedules without
intersecting jobs or internal idle time, and proves the divisibility condition on gaps between
consecutive executions of a job when all jobs have equal processing time `p` and no two jobs
intersect, under standard Lean axioms:

- **Internal-Idle-Free Predicate (`NoInternalIdle`)**: no job `j` has an idle slot strictly
  between two slots in which `j` is processed.
- **Discrete Non-Intersecting & Internal-Idle-Free Reduction
  (`exists_unitList_no_areIntersecting_le`)**: every feasible preemptive schedule `S` can be
  transformed into a discrete unit-slot list `u : List (Option J)` such that `ofUnitList u` is
  feasible, has no intersecting pair of jobs (`∀ i j, ¬ AreIntersecting (ofUnitList u) i j`),
  satisfies `NoInternalIdle u`, and achieves `(unitCompletionSlot u j : ℝ) ≤ S.completionTime j`
  for every job `j`.
- **Consecutive-Execution Divisibility (`dvd_sub_of_no_areIntersecting_equal_proc`)**: in a no-idle
  discrete schedule `f : Fin T → J` where every job has processing time `p` and no two jobs
  intersect, the number `t₂ - t₁ - 1` of slots strictly between consecutive occurrences `t₁ < t₂`
  of any job `j` is divisible by `p`.

## Main declarations

- `PreemptiveScheduling.NoInternalIdle`, `PreemptiveScheduling.noInternalIdle_def`,
  `PreemptiveScheduling.noInternalIdle_iff`.
- `PreemptiveScheduling.exists_unitList_no_areIntersecting_le`.
- `PreemptiveScheduling.dvd_sub_of_no_areIntersecting_equal_proc`.

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreemptiveScheduling

/-! ### Internal-idle-free discrete schedules -/

section Defs

variable {J : Type*}

/-- Predicate asserting that no job `j` has an idle slot (`none`) strictly between two slots in
which `j` is processed. -/
@[expose]
def NoInternalIdle (u : List (Option J)) : Prop :=
  ∀ (j : J) (t₁ t₂ t₃ : ℕ) (h1 : t₁ < u.length) (h2 : t₂ < u.length) (h3 : t₃ < u.length),
    t₁ < t₂ → t₂ < t₃ → u[t₁] = some j → u[t₃] = some j → u[t₂] ≠ none

lemma noInternalIdle_def (u : List (Option J)) :
    NoInternalIdle u =
      (∀ (j : J) (t₁ t₂ t₃ : ℕ) (h1 : t₁ < u.length) (h2 : t₂ < u.length) (h3 : t₃ < u.length),
        t₁ < t₂ → t₂ < t₃ → u[t₁] = some j → u[t₃] = some j → u[t₂] ≠ none) :=
  rfl

lemma noInternalIdle_iff (u : List (Option J)) :
    NoInternalIdle u ↔
      ∀ (j : J) (t₁ t₂ t₃ : ℕ) (h1 : t₁ < u.length) (h2 : t₂ < u.length) (h3 : t₃ < u.length),
        t₁ < t₂ → t₂ < t₃ → u[t₁] = some j → u[t₃] = some j → u[t₂] ≠ none :=
  Iff.rfl

end Defs

/-! ### Unit-list completion slots, transpositions, and continuous-to-discrete bridge -/

section DiscreteHelpers

variable {J : Type*}

private lemma le_unitCompletionSlot_of_getElem {u : List (Option J)} {t : ℕ} (ht : t < u.length)
    {j : J} (hj : u[t] = some j) :
    t + 1 ≤ unitCompletionSlot u j := by
  classical
  let s : PreemptiveSlot J := ⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩
  have hs : s ∈ (ofUnitList u).slots :=
    (ofUnitList_slots_mem_iff u s).mpr ⟨t, ht, j, hj, rfl, rfl, rfl⟩
  have hp_pos : 0 < (ofUnitList u).procTime j := by
    rw [procTime_ofUnitList, Nat.cast_pos, List.countP_pos_iff]
    exact ⟨u[t], List.getElem_mem ht, by simp [hj]⟩
  have hle : (t : ℝ) + 1 ≤ (unitCompletionSlot u j : ℝ) := by
    rw [← completionTime_ofUnitList]
    exact (ofUnitList u).stop_le_completionTime hp_pos hs rfl
  exact_mod_cast hle

private lemma unitCompletionSlot_pos_iff {u : List (Option J)} {j : J} :
    0 < unitCompletionSlot u j ↔ ∃ (t : ℕ) (ht : t < u.length), u[t] = some j := by
  classical
  constructor
  · intro hpos
    by_contra hnone; push Not at hnone
    have hct0 : (ofUnitList u).completionTime j = 0 := by
      rw [PreemptiveSchedule.completionTime_def]
      have hf : ((ofUnitList u).slots.filter fun s ↦ decide (s.job = j)) = [] := by
        rw [List.filter_eq_nil_iff]; intro s hs hd
        rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨t, ht, j', hget, _, _, hjb⟩
        exact hnone t ht (hget.trans (congrArg some (hjb.symm.trans (of_decide_eq_true hd))))
      simp [hf]
    rw [completionTime_ofUnitList, Nat.cast_eq_zero] at hct0
    omega
  · rintro ⟨t, ht, hj⟩
    exact lt_of_lt_of_le (Nat.succ_pos t) (le_unitCompletionSlot_of_getElem ht hj)

private lemma exists_last_getElem_of_unitCompletionSlot_pos {u : List (Option J)} {j : J}
    (hpos : 0 < unitCompletionSlot u j) :
    ∃ (b : ℕ) (hb : b < u.length),
      u[b] = some j ∧ unitCompletionSlot u j = b + 1 ∧
      ∀ (t : ℕ) (ht : t < u.length), u[t] = some j → t ≤ b := by
  classical
  obtain ⟨t₀, ht₀, hj₀⟩ := unitCompletionSlot_pos_iff.mp hpos
  have hp_pos : 0 < (ofUnitList u).procTime j := by
    rw [procTime_ofUnitList, Nat.cast_pos, List.countP_pos_iff]
    exact ⟨u[t₀], List.getElem_mem ht₀, by simp [hj₀]⟩
  obtain ⟨s, hs, hjs, hct, _⟩ := (ofUnitList u).exists_last_slot_of_procTime_pos hp_pos
  rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨b, hb, j', hget, _, hstop, hjb⟩
  have hct_eq : (unitCompletionSlot u j : ℝ) = (b : ℝ) + 1 := by
    rw [← completionTime_ofUnitList, hct, hstop]
  have hucs : unitCompletionSlot u j = b + 1 := by exact_mod_cast hct_eq
  refine ⟨b, hb, hget.trans (congrArg some (hjb.symm.trans hjs)), hucs, fun t ht htj ↦ ?_⟩
  have hle := le_unitCompletionSlot_of_getElem ht htj
  omega

private lemma unitCompletionSlot_le_of_forall {u : List (Option J)} {j : J} {m : ℕ}
    (h : ∀ (t : ℕ) (ht : t < u.length), u[t] = some j → t + 1 ≤ m) :
    unitCompletionSlot u j ≤ m := by
  rcases Nat.eq_zero_or_pos (unitCompletionSlot u j) with hz | hpos
  · omega
  · obtain ⟨b, hb, hjb, hucs, _⟩ := exists_last_getElem_of_unitCompletionSlot_pos hpos
    rw [hucs]; exact h b hb hjb

private lemma countP_eq_card_fin {α : Type*} (u : List α) (P : α → Bool) :
    u.countP P = (Finset.univ.filter fun t : Fin u.length ↦ P u[t]).card := by
  induction u with
  | nil => simp
  | cons a xs ih =>
    rw [List.countP_cons, Fin.univ_succ, Finset.filter_cons]
    by_cases hPa : P a = true
    · simp [hPa, ih, Finset.filter_map]
    · simp [hPa, ih, Finset.filter_map]

private def swapList (u : List (Option J)) (a b : ℕ) (ha : a < u.length) (hb : b < u.length) :
    List (Option J) :=
  (u.set a (u[b]'hb)).set b (u[a]'ha)

private lemma swapList_length (u : List (Option J)) (a b : ℕ) (ha : a < u.length)
    (hb : b < u.length) :
    (swapList u a b ha hb).length = u.length := by
  simp [swapList]

private lemma swapList_getElem_left (u : List (Option J)) {a b : ℕ} (ha : a < u.length)
    (hb : b < u.length) (hab : a ≠ b) :
    (swapList u a b ha hb)[a]'(by rw [swapList_length]; exact ha) = u[b]'hb := by
  simp [swapList, hab.symm]

private lemma swapList_getElem_right (u : List (Option J)) {a b : ℕ} (ha : a < u.length)
    (hb : b < u.length) :
    (swapList u a b ha hb)[b]'(by rw [swapList_length]; exact hb) = u[a]'ha := by
  simp [swapList]

private lemma swapList_getElem_other (u : List (Option J)) {a b t : ℕ} (ha : a < u.length)
    (hb : b < u.length) (ht : t < u.length) (hta : t ≠ a) (htb : t ≠ b) :
    (swapList u a b ha hb)[t]'(by rw [swapList_length]; exact ht) = u[t]'ht := by
  simp [swapList, hta.symm, htb.symm]

private lemma swapList_countP (u : List (Option J)) (a b : ℕ) (ha : a < u.length)
    (hb : b < u.length) (P : Option J → Bool) :
    (swapList u a b ha hb).countP P = u.countP P := by
  rw [countP_eq_card_fin, countP_eq_card_fin]
  let e : Fin (swapList u a b ha hb).length ≃ Fin u.length :=
    (finCongr (swapList_length u a b ha hb)).trans (Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩)
  have hval : ∀ t : Fin (swapList u a b ha hb).length,
      (swapList u a b ha hb)[t.val] = u[(e t).val] := by
    intro t
    dsimp [e, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · have hta : t.val = a := congrArg Fin.val h1
      by_cases hab : a = b
      · subst hab; simp only [hta]; exact swapList_getElem_right u ha hb
      · simp only [hta]; exact swapList_getElem_left u ha hb hab
    · have htb : t.val = b := congrArg Fin.val h2
      simp only [htb]
      exact swapList_getElem_right u ha hb
    · exact swapList_getElem_other u ha hb (by rw [← swapList_length u a b ha hb]; exact t.isLt)
        (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h))
  refine Finset.card_bij (fun t _ ↦ e t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ e.injective h)
    (fun t' ht' ↦ ?_)
  · rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Fin.getElem_fin, ← hval t]
    exact ht.2
  · rw [Finset.mem_filter] at ht'
    refine ⟨e.symm t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply t'⟩
    have h1 := hval (e.symm t')
    simp only [Equiv.apply_symm_apply] at h1
    simp only [Fin.getElem_fin, h1]
    exact ht'.2

private lemma swapList_feasible_and_ct {r p : J → ℕ} {u : List (Option J)}
    (hfeas : IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u))
    {a b : ℕ} (ha : a < u.length) (hb : b < u.length) (hab : a < b)
    (hr_b : ∀ j : J, u[b]'hb = some j → r j ≤ a) :
    let u' := swapList u a b ha hb
    IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u') ∧
    (∀ ℓ : J, u[a]'ha ≠ some ℓ → u[b]'hb ≠ some ℓ →
      unitCompletionSlot u' ℓ = unitCompletionSlot u ℓ) ∧
    (∀ j : J, u[b]'hb = some j → u[a]'ha ≠ some j → unitCompletionSlot u j = b + 1 →
      unitCompletionSlot u' j ≤ b) ∧
    (∀ i : J, u[a]'ha = some i → u[b]'hb ≠ some i →
      unitCompletionSlot u' i = max (unitCompletionSlot u i) (b + 1)) := by
  classical
  intro u'
  have hlen' : u'.length = u.length := swapList_length u a b ha hb
  have hfeas_rel : ∀ (t : ℕ) (ht : t < u.length) (ℓ : J), u[t] = some ℓ → r ℓ ≤ t := by
    intro t ht ℓ hℓ
    let s : PreemptiveSlot J := ⟨(t : ℝ), (t : ℝ) + 1, ℓ, lt_add_one (t : ℝ)⟩
    have hs : s ∈ (ofUnitList u).slots :=
      (ofUnitList_slots_mem_iff u s).mpr ⟨t, ht, ℓ, hℓ, rfl, rfl, rfl⟩
    have h := hfeas.2 s hs
    dsimp [s] at h
    exact Nat.cast_le.mp h
  refine ⟨⟨fun ℓ ↦ ?_, fun s hs ↦ ?_⟩, fun ℓ hna hnb ↦ ?_, fun j hjb hja hucj ↦ ?_,
    fun i hia hib ↦ ?_⟩
  · rw [procTime_ofUnitList, swapList_countP, ← procTime_ofUnitList]
    exact hfeas.1 ℓ
  · rcases (ofUnitList_slots_mem_iff u' s).mp hs with ⟨t, ht', ℓ, hget, ha_s, _, hjb_s⟩
    have ht : t < u.length := hlen' ▸ ht'
    rw [ha_s, hjb_s]; apply Nat.cast_le.mpr
    by_cases hta : t = a
    · subst hta; rw [swapList_getElem_left u ha hb (Nat.ne_of_lt hab)] at hget
      exact hr_b ℓ hget
    · by_cases htb : t = b
      · subst htb; rw [swapList_getElem_right u ha hb] at hget
        exact (hfeas_rel a ha ℓ hget).trans (Nat.le_of_lt hab)
      · rw [swapList_getElem_other u ha hb ht hta htb] at hget
        exact hfeas_rel t ht ℓ hget
  · apply le_antisymm
    · refine unitCompletionSlot_le_of_forall fun t ht' htℓ ↦ ?_
      have ht : t < u.length := hlen' ▸ ht'
      by_cases hta : t = a
      · subst hta; rw [swapList_getElem_left u ha hb (Nat.ne_of_lt hab)] at htℓ
        exact absurd htℓ hnb
      · by_cases htb : t = b
        · subst htb; rw [swapList_getElem_right u ha hb] at htℓ
          exact absurd htℓ hna
        · rw [swapList_getElem_other u ha hb ht hta htb] at htℓ
          exact le_unitCompletionSlot_of_getElem ht htℓ
    · refine unitCompletionSlot_le_of_forall fun t ht htℓ ↦ ?_
      by_cases hta : t = a
      · subst hta; exact absurd htℓ hna
      · by_cases htb : t = b
        · subst htb; exact absurd htℓ hnb
        · have ht' : t < u'.length := hlen'.symm ▸ ht
          have htℓ' : u'[t] = some ℓ :=
            (swapList_getElem_other u ha hb ht hta htb).trans htℓ
          exact le_unitCompletionSlot_of_getElem ht' htℓ'
  · refine unitCompletionSlot_le_of_forall fun t ht' htj ↦ ?_
    have ht : t < u.length := hlen' ▸ ht'
    by_cases hta : t = a
    · omega
    · by_cases htb : t = b
      · subst htb; rw [swapList_getElem_right u ha hb] at htj
        exact absurd htj hja
      · rw [swapList_getElem_other u ha hb ht hta htb] at htj
        have hle := le_unitCompletionSlot_of_getElem ht htj
        omega
  · apply le_antisymm
    · refine unitCompletionSlot_le_of_forall fun t ht' hti ↦ ?_
      have ht : t < u.length := hlen' ▸ ht'
      by_cases hta : t = a
      · subst hta; rw [swapList_getElem_left u ha hb (Nat.ne_of_lt hab)] at hti
        exact absurd hti hib
      · by_cases htb : t = b
        · subst htb; exact le_max_right _ _
        · rw [swapList_getElem_other u ha hb ht hta htb] at hti
          exact (le_unitCompletionSlot_of_getElem ht hti).trans (le_max_left _ _)
    · apply max_le
      · refine unitCompletionSlot_le_of_forall fun t ht hti ↦ ?_
        by_cases hta : t = a
        · subst hta
          have hb' : b < u'.length := hlen'.symm ▸ hb
          have hbi' : u'[b] = some i := (swapList_getElem_right u ha hb).trans hti
          exact (Nat.succ_le_succ (Nat.le_of_lt hab)).trans
            (le_unitCompletionSlot_of_getElem hb' hbi')
        · by_cases htb : t = b
          · subst htb; exact absurd hti hib
          · have ht' : t < u'.length := hlen'.symm ▸ ht
            have hti' : u'[t] = some i :=
              (swapList_getElem_other u ha hb ht hta htb).trans hti
            exact le_unitCompletionSlot_of_getElem ht' hti'
      · have hb' : b < u'.length := hlen'.symm ▸ hb
        have hbi' : u'[b] = some i := (swapList_getElem_right u ha hb).trans hia
        exact le_unitCompletionSlot_of_getElem hb' hbi'

private lemma interval_overlap_sum_range (B : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (B : ℝ)) :
    ((List.range B).map fun t : ℕ ↦ max 0 (min b ((t : ℝ) + 1) - max a (t : ℝ))).sum = b - a := by
  induction B generalizing b with
  | zero =>
    simp only [Nat.cast_zero] at hb
    have heq : a = b := by linarith
    simp [heq]
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [Nat.cast_add, Nat.cast_one] at hb ⊢
    by_cases hbB : b ≤ (B : ℝ)
    · have h0 : max 0 (min b ((B : ℝ) + 1) - max a (B : ℝ)) = 0 := by
        apply max_eq_left
        have h1 : min b ((B : ℝ) + 1) ≤ (B : ℝ) := (min_le_left _ _).trans hbB
        have h2 : (B : ℝ) ≤ max a (B : ℝ) := le_max_right _ _
        linarith
      rw [ih hab hbB, h0, add_zero]
    · push Not at hbB
      by_cases haB : a ≤ (B : ℝ)
      · have hpref :
            ((List.range B).map fun t : ℕ ↦ max 0 (min b ((t : ℝ) + 1) - max a (t : ℝ))).sum =
            ((List.range B).map fun t : ℕ ↦
              max 0 (min (B : ℝ) ((t : ℝ) + 1) - max a (t : ℝ))).sum := by
          congr 1; apply List.map_congr_left
          intro t ht
          have htB : ((t : ℝ) + 1) ≤ (B : ℝ) := by
            have : t + 1 ≤ B := List.mem_range.mp ht
            exact_mod_cast this
          rw [min_eq_right (htB.trans hbB.le), min_eq_right htB]
        have hlast : max 0 (min b ((B : ℝ) + 1) - max a (B : ℝ)) = b - (B : ℝ) := by
          rw [min_eq_left hb, max_eq_right haB]
          exact max_eq_right (by linarith)
        rw [hpref, ih haB (le_rfl : (B : ℝ) ≤ (B : ℝ)), hlast]
        ring
      · push Not at haB
        have hpref :
            ((List.range B).map fun t : ℕ ↦
              max 0 (min b ((t : ℝ) + 1) - max a (t : ℝ))).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
          have htB : ((t : ℝ) + 1) ≤ (B : ℝ) := by
            have : t + 1 ≤ B := List.mem_range.mp ht
            exact_mod_cast this
          apply max_eq_left
          have h1 : min b ((t : ℝ) + 1) ≤ (B : ℝ) := (min_le_right _ _).trans htB
          have h2 : (B : ℝ) ≤ max a (t : ℝ) := haB.le.trans (le_max_left _ _)
          linarith
        have hlast : max 0 (min b ((B : ℝ) + 1) - max a (B : ℝ)) = b - a := by
          rw [min_eq_left hb, max_eq_left haB.le]
          exact max_eq_right (by linarith)
        rw [hpref, hlast, zero_add]

private lemma covered_overlap_sum_eq (K : List (PreemptiveSlot J))
    (hpw : K.Pairwise (fun s₁ s₂ ↦ s₁.stop ≤ s₂.start)) {a b : ℝ} (hab : a ≤ b)
    (hcov : ∀ x ∈ Set.Ico a b, ∃ s ∈ K, s.start ≤ x ∧ x < s.stop) :
    (K.map fun s ↦ max 0 (min s.stop b - max s.start a)).sum = b - a := by
  induction K generalizing a with
  | nil =>
    by_cases hlt : a < b
    · obtain ⟨s, hs, _⟩ := hcov a ⟨le_rfl, hlt⟩
      simp at hs
    · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
      simp [heq]
  | cons s ss ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.sum_cons]
    by_cases hbs : b ≤ s.start
    · have heq : a = b := by
        by_contra hne
        have hlt : a < b := lt_of_le_of_ne hab hne
        obtain ⟨w, hw, hwcov⟩ := hcov a ⟨le_rfl, hlt⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · linarith
        · have := hpw.1 w hws; linarith [s.lt, hwcov.1]
      subst heq
      have hs0 : max 0 (min s.stop a - max s.start a) = 0 :=
        max_eq_left (by linarith [min_le_right s.stop a, le_max_right s.start a])
      have hss0 : (ss.map fun w ↦ max 0 (min w.stop a - max w.start a)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact max_eq_left (by linarith [min_le_right w.stop a, le_max_right w.start a])
      rw [hs0, hss0]; ring
    · push Not at hbs
      by_cases hsa : s.stop ≤ a
      · have hs0 : max 0 (min s.stop b - max s.start a) = 0 :=
          max_eq_left (by linarith [min_le_left s.stop b, le_max_right s.start a])
        have hcov_ss : ∀ x ∈ Set.Ico a b, ∃ w ∈ ss, w.start ≤ x ∧ x < w.stop := by
          intro x hx
          obtain ⟨w, hw, hwcov⟩ := hcov x hx
          rcases List.mem_cons.mp hw with rfl | hws
          · linarith [hx.1, hwcov.2]
          · exact ⟨w, hws, hwcov⟩
        rw [hs0, zero_add]
        exact ih hpw.2 hab hcov_ss
      · push Not at hsa
        have hsa_le : s.start ≤ a := by
          by_contra hgt; push Not at hgt
          obtain ⟨w, hw, hwcov⟩ := hcov a ⟨le_rfl, hgt.trans hbs⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · linarith
          · have := hpw.1 w hws; linarith [s.lt, hwcov.1]
        let a' := min s.stop b
        have ha'_le : a' ≤ b := min_le_right _ _
        have hs_val : max 0 (min s.stop b - max s.start a) = a' - a := by
          rw [max_eq_right hsa_le]
          exact max_eq_right (sub_nonneg.mpr (le_min hsa.le hab))
        have hss_eq : (ss.map fun w ↦ max 0 (min w.stop b - max w.start a)).sum =
            (ss.map fun w ↦ max 0 (min w.stop b - max w.start a')).sum := by
          congr 1; apply List.map_congr_left; intro w hw
          have hsw : s.stop ≤ w.start := hpw.1 w hw
          have ha'w : a' ≤ w.start := (min_le_left _ _).trans hsw
          have haw : a ≤ w.start := hsa.le.trans hsw
          rw [max_eq_left haw, max_eq_left ha'w]
        have hcov_ss : ∀ x ∈ Set.Ico a' b, ∃ w ∈ ss, w.start ≤ x ∧ x < w.stop := by
          intro x hx
          have hax : a ≤ x := (le_min hsa.le hab).trans hx.1
          obtain ⟨w, hw, hwcov⟩ := hcov x ⟨hax, hx.2⟩
          rcases List.mem_cons.mp hw with hws_eq | hws
          · rw [hws_eq] at hwcov
            have hsx : s.stop ≤ x := by
              rcases le_total s.stop b with hsb | hbs'
              · have ha'eq : a' = s.stop := min_eq_left hsb
                linarith [hx.1]
              · have ha'eq : a' = b := min_eq_right hbs'
                linarith [hx.1, hx.2]
            linarith [hwcov.2]
          · exact ⟨w, hws, hwcov⟩
        rw [hs_val, hss_eq, ih hpw.2 ha'_le hcov_ss]
        ring

private lemma cell_overlap_sum_eq [DecidableEq J] (S : PreemptiveSchedule J) (t : ℕ)
    (hunit_t : ∃ a : Option J, ∀ x ∈ Set.Ico (t : ℝ) ((t : ℝ) + 1), S.activeJob x = a) (j : J) :
    (S.slots.map fun s ↦
      if s.job = j then max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ)) else 0).sum =
    if S.activeJob (t : ℝ) = some j then 1 else 0 := by
  obtain ⟨a, ha⟩ := hunit_t
  have h0 : S.activeJob (t : ℝ) = a := ha (t : ℝ) ⟨le_rfl, lt_add_one _⟩
  rw [h0]
  cases a with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte]
    apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    split_ifs with hj
    · apply max_eq_left
      by_contra hgt; push Not at hgt
      have h1 : max s.start (t : ℝ) < min s.stop ((t : ℝ) + 1) := by linarith
      let xm := (max s.start (t : ℝ) + min s.stop ((t : ℝ) + 1)) / 2
      have hxm_lo : max s.start (t : ℝ) < xm := by dsimp [xm]; linarith
      have hxm_hi : xm < min s.stop ((t : ℝ) + 1) := by dsimp [xm]; linarith
      have hxm_t : xm ∈ Set.Ico (t : ℝ) ((t : ℝ) + 1) :=
        ⟨(le_max_right s.start (t : ℝ)).trans hxm_lo.le,
         hxm_hi.trans_le (min_le_right _ _)⟩
      have hxm_s : s.start ≤ xm ∧ xm < s.stop :=
        ⟨(le_max_left s.start (t : ℝ)).trans hxm_lo.le,
         hxm_hi.trans_le (min_le_left _ _)⟩
      have hact1 : S.activeJob xm = some s.job :=
        (S.activeJob_eq_some_iff xm s.job).mpr ⟨s, hs, rfl, hxm_s.1, hxm_s.2⟩
      have hact2 := ha xm hxm_t
      simp [hact1] at hact2
    · rfl
  | some j' =>
    have hjob_of_pos : ∀ s ∈ S.slots,
        0 < max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ)) → s.job = j' := by
      intro s hs hpos
      have h1 : max s.start (t : ℝ) < min s.stop ((t : ℝ) + 1) := by
        by_contra hle; push Not at hle
        have : max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ)) = 0 :=
          max_eq_left (by linarith)
        linarith
      let xm := (max s.start (t : ℝ) + min s.stop ((t : ℝ) + 1)) / 2
      have hxm_lo : max s.start (t : ℝ) < xm := by dsimp [xm]; linarith
      have hxm_hi : xm < min s.stop ((t : ℝ) + 1) := by dsimp [xm]; linarith
      have hxm_t : xm ∈ Set.Ico (t : ℝ) ((t : ℝ) + 1) :=
        ⟨(le_max_right s.start (t : ℝ)).trans hxm_lo.le,
         hxm_hi.trans_le (min_le_right _ _)⟩
      have hxm_s : s.start ≤ xm ∧ xm < s.stop :=
        ⟨(le_max_left s.start (t : ℝ)).trans hxm_lo.le,
         hxm_hi.trans_le (min_le_left _ _)⟩
      have hact1 : S.activeJob xm = some s.job :=
        (S.activeJob_eq_some_iff xm s.job).mpr ⟨s, hs, rfl, hxm_s.1, hxm_s.2⟩
      have hact2 := ha xm hxm_t
      exact Option.some.inj (hact1.symm.trans hact2)
    by_cases hjj : j' = j
    · subst hjj; simp only [↓reduceIte]
      have hcongr :
          (S.slots.map fun s ↦
            if s.job = j' then max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ)) else 0) =
          (S.slots.map fun s ↦ max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ))) := by
        apply List.map_congr_left; intro s hs
        by_cases hpos : 0 < max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ))
        · simp [hjob_of_pos s hs hpos]
        · have hz : max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ)) = 0 :=
            le_antisymm (not_lt.mp hpos) (le_max_left _ _)
          simp [hz]
      rw [hcongr]
      have hcov : ∀ x ∈ Set.Ico (t : ℝ) ((t : ℝ) + 1), ∃ s ∈ S.slots, s.start ≤ x ∧ x < s.stop := by
        intro x hx
        have hax := ha x hx
        rw [PreemptiveSchedule.activeJob_eq_some_iff] at hax
        rcases hax with ⟨s, hs, _, hsc⟩
        exact ⟨s, hs, hsc⟩
      have hsum := covered_overlap_sum_eq S.slots S.pairwise_disjoint (by linarith) hcov
      linarith
    · simp only [Option.some.injEq, hjj, ↓reduceIte]
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      split_ifs with hjs
      · by_cases hpos : 0 < max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ))
        · exact absurd ((hjob_of_pos s hs hpos).symm.trans hjs) hjj
        · exact le_antisymm (not_lt.mp hpos) (le_max_left _ _)
      · rfl

private lemma list_sum_add_fn {α : Type*} (L : List α) (f h : α → ℝ) :
    (L.map fun x ↦ f x + h x).sum = (L.map f).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_swap {α β : Type*} (L₁ : List α) (L₂ : List β) (g : α → β → ℝ) :
    (L₁.map fun a ↦ (L₂.map fun b ↦ g a b).sum).sum =
    (L₂.map fun b ↦ (L₁.map fun a ↦ g a b).sum).sum := by
  induction L₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    exact List.sum_eq_zero fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← list_sum_add_fn]

private lemma schedule_to_unitList {r p : J → ℕ} (S : PreemptiveSchedule J)
    (hfeas : IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S)
    (hunit : OnlyIntegerPreemptions S) :
    ∃ u : List (Option J),
      IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u) ∧
      ∀ j : J, (unitCompletionSlot u j : ℝ) ≤ S.completionTime j := by
  classical
  obtain ⟨b_raw, hb_raw⟩ := exists_upper_int_bound S.slots
  let B : ℕ := max 1 b_raw.toNat
  have hb_S : ∀ s ∈ S.slots, 0 ≤ s.start ∧ s.stop ≤ (B : ℝ) := by
    intro s hs
    have hr0 : (0 : ℝ) ≤ (r s.job : ℝ) := Nat.cast_nonneg (r s.job)
    have hsb : s.stop ≤ (B : ℝ) := (hb_raw s hs).trans (by
      have h1 : b_raw ≤ (B : ℤ) := by
        dsimp [B]; omega
      exact_mod_cast h1)
    exact ⟨hr0.trans (hfeas.2 s hs), hsb⟩
  let u : List (Option J) := List.map (fun t : ℕ ↦ S.activeJob (Nat.cast t)) (List.range B)
  have hu_len : u.length = B := by simp [u]
  have hu_get : ∀ (t : ℕ) (ht : t < u.length), u[t] = S.activeJob (Nat.cast t) := by
    intro t ht; have htB : t < B := hu_len ▸ ht
    dsimp [u]; rw [List.getElem_map, List.getElem_range]
  have hcount_eq : ∀ j : J, ((u.countP fun x ↦ decide (x = some j) : ℕ) : ℝ) =
      ((List.range B).map fun t : ℕ ↦
        if S.activeJob (Nat.cast t) = some j then (1 : ℝ) else 0).sum := by
    intro j
    have haux : ∀ (K : List ℕ),
        (((K.map fun t : ℕ ↦ S.activeJob (Nat.cast t)).countP
          fun x ↦ decide (x = some j) : ℕ) : ℝ) =
        (K.map fun t : ℕ ↦ if S.activeJob (Nat.cast t) = some j then (1 : ℝ) else 0).sum := by
      intro K; induction K with
      | nil => simp
      | cons a xs ih =>
        rw [List.map_cons, List.countP_cons, List.map_cons, List.sum_cons]
        by_cases ha : S.activeJob (Nat.cast a) = some j
        · simp only [ha, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, ih]; ring
        · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, ih]
    exact haux (List.range B)
  have hpos_S : ∀ {s₀ : PreemptiveSlot J}, s₀ ∈ S.slots → 0 < S.procTime s₀.job := by
    intro s₀ hs₀
    rw [PreemptiveSchedule.procTime_def]
    have hmem_map :
        s₀.duration ∈ S.slots.map (fun s ↦ if s.job = s₀.job then s.duration else 0) :=
      List.mem_map.mpr ⟨s₀, hs₀, by simp⟩
    have hle_sum :
        s₀.duration ≤ (S.slots.map (fun s ↦ if s.job = s₀.job then s.duration else 0)).sum :=
      List.single_le_sum (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        split_ifs <;> [exact s.duration_pos.le; exact le_rfl]) s₀.duration hmem_map
    exact lt_of_lt_of_le s₀.duration_pos hle_sum
  refine ⟨u, ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [procTime_ofUnitList]
    dsimp only
    have hpj : S.procTime j = (p j : ℝ) := hfeas.1 j
    rw [← hpj, PreemptiveSchedule.procTime_def]
    have hcount_eq' :
        (((u.countP fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℕ) : ℝ) =
        ((List.range B).map fun t : ℕ ↦
          if S.activeJob (Nat.cast t) = some j then (1 : ℝ) else 0).sum := by
      convert hcount_eq j using 2
      congr 1; funext x; congr 1
    refine hcount_eq'.trans ?_
    have h1 :
        ((List.range B).map fun t : ℕ ↦
          if S.activeJob (Nat.cast t) = some j then (1 : ℝ) else 0).sum =
        ((List.range B).map fun t : ℕ ↦
          (S.slots.map fun s ↦
            if s.job = j then
              max 0 (min s.stop ((t : ℝ) + 1) - max s.start (t : ℝ))
            else 0).sum).sum := by
      congr 1; apply List.map_congr_left; intro t _
      exact (cell_overlap_sum_eq S t (hunit (t : ℤ)) j).symm
    rw [h1, ← list_sum_swap]
    congr 1; apply List.map_congr_left; intro s hs
    by_cases hjs : s.job = j
    · simp only [hjs, ↓reduceIte]
      have hsb := hb_S s hs
      rw [interval_overlap_sum_range B hsb.1 s.lt.le hsb.2, PreemptiveSlot.duration_apply]
    · simp only [hjs, ↓reduceIte]
      exact List.sum_eq_zero fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  · rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨t, ht, j, hget, ha_s, _, hjb_s⟩
    rw [hu_get t ht, PreemptiveSchedule.activeJob_eq_some_iff] at hget
    rcases hget with ⟨s₀, hs₀, hjs₀, hcov⟩
    have hr := hfeas.2 s₀ hs₀
    rw [ha_s, hjb_s, ← hjs₀]
    exact hr.trans hcov.1
  · have hle_nat : unitCompletionSlot u j ≤ ⌊S.completionTime j⌋.toNat := by
      refine unitCompletionSlot_le_of_forall fun t ht htj ↦ ?_
      rw [hu_get t ht] at htj
      have hconst : ∀ x ∈ Set.Ico (t : ℝ) ((t : ℝ) + 1), S.activeJob x = some j := by
        obtain ⟨a, ha⟩ := hunit (t : ℤ)
        have h0 : S.activeJob (t : ℝ) = a := ha (t : ℝ) ⟨le_rfl, lt_add_one _⟩
        intro x hx; rw [ha x hx, ← h0, htj]
      have h_le_ct : (t : ℝ) + 1 ≤ S.completionTime j := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ := min (1 / 2 : ℝ) (ε / 2)
        have hδpos : 0 < δ := lt_min (by norm_num) (half_pos hε)
        have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hact_x := hconst ((t : ℝ) + 1 - δ) ⟨by linarith, by linarith⟩
        rw [PreemptiveSchedule.activeJob_eq_some_iff] at hact_x
        rcases hact_x with ⟨s₀, hs₀, hjs₀, hcov⟩
        have hpos0 : 0 < S.procTime j := hjs₀ ▸ hpos_S hs₀
        have hstop := S.stop_le_completionTime hpos0 hs₀ hjs₀
        linarith [hcov.2, min_le_right (1 / 2 : ℝ) (ε / 2)]
      have hnn : 0 ≤ S.completionTime j := (Nat.cast_nonneg t).trans (by linarith)
      have hfl : (t + 1 : ℤ) ≤ ⌊S.completionTime j⌋ :=
        Int.le_floor.mpr (by exact_mod_cast h_le_ct)
      omega
    have hnn : 0 ≤ S.completionTime j := by
      by_cases hpos : 0 < S.procTime j
      · obtain ⟨sl, hsl, _, heq, _⟩ :=
          PreemptiveSchedule.exists_last_slot_of_procTime_pos hpos
        rw [heq]
        exact (hb_S sl hsl).1.trans sl.lt.le
      · have h0 : S.procTime j = 0 :=
          le_antisymm (not_lt.mp hpos) (S.procTime_nonneg j)
        have hfilt :
            (S.slots.filter fun s ↦ @decide (s.job = j) (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs hd
          have hsj : s.job = j := of_decide_eq_true hd
          have := hsj ▸ hpos_S hs
          linarith
        simp [PreemptiveSchedule.completionTime_def, hfilt]
    have h1 : ((unitCompletionSlot u j : ℕ) : ℝ) ≤ (⌊S.completionTime j⌋.toNat : ℝ) := by
      exact_mod_cast hle_nat
    have h2 : (⌊S.completionTime j⌋.toNat : ℝ) = (⌊S.completionTime j⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
    exact h1.trans (h2 ▸ Int.floor_le _)

end DiscreteHelpers

/-! ### Main theorems of discrete reduction and consecutive-execution divisibility -/

section MainTheorems

variable {J : Type*}

/-- **Discrete Non-Intersecting & Internal-Idle-Free Reduction**: for any finite job set `J`
with nonnegative integer release dates `r : J → ℕ` and integer processing times `p : J → ℕ`, any
feasible preemptive schedule `S` can be reduced to a discrete unit-slot list `u : List (Option J)`
such that `ofUnitList u` is feasible, has no intersecting pair of jobs, satisfies
`NoInternalIdle u`, and achieves `(unitCompletionSlot u j : ℝ) ≤ S.completionTime j` for every
job `j`. -/
theorem exists_unitList_no_areIntersecting_le [Finite J] {r p : J → ℕ}
    (S : PreemptiveSchedule J)
    (hfeas : IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S) :
    ∃ u : List (Option J),
      IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u) ∧
      (∀ i j : J, ¬ AreIntersecting (ofUnitList u) i j) ∧
      NoInternalIdle u ∧
      ∀ j : J, (unitCompletionSlot u j : ℝ) ≤ S.completionTime j := by
  classical
  let _ := Fintype.ofFinite J
  have hfeasZ : IsPreemptiveFeasible (fun j ↦ ((r j : ℤ) : ℝ)) (fun j ↦ (p j : ℝ)) S := by
    simpa using hfeas
  obtain ⟨S₁, hfeas₁Z, hunit₁, hct₁⟩ := exists_onlyIntegerPreemptions_le_of_feasible S hfeasZ
  have hfeas₁ : IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S₁ := by
    simpa using hfeas₁Z
  obtain ⟨u₀, hfeas₀, hct₀⟩ := schedule_to_unitList S₁ hfeas₁ hunit₁
  let meas : List (Option J) → ℕ := fun u ↦ ∑ j : J, (unitCompletionSlot u j - r j)
  let C : ℕ → Prop := fun n ↦ ∀ u : List (Option J), meas u = n →
    IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u) →
    (∀ j : J, (unitCompletionSlot u j : ℝ) ≤ S.completionTime j) →
    ∃ u' : List (Option J),
      IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) (ofUnitList u') ∧
      (∀ i j : J, ¬ AreIntersecting (ofUnitList u') i j) ∧
      NoInternalIdle u' ∧
      ∀ j : J, (unitCompletionSlot u' j : ℝ) ≤ S.completionTime j
  refine WellFounded.fix (C := C) wellFounded_lt (fun n ih u hmeas hfeas_u hct_u ↦ ?_)
    (meas u₀) u₀ rfl hfeas₀ (fun j ↦ (hct₀ j).trans (hct₁ j))
  have hrel_u : ∀ (t : ℕ) (ht : t < u.length) (j : J), u[t] = some j → r j ≤ t := by
    intro t ht j htj
    let s : PreemptiveSlot J := ⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩
    have hs : s ∈ (ofUnitList u).slots :=
      (ofUnitList_slots_mem_iff u s).mpr ⟨t, ht, j, htj, rfl, rfl, rfl⟩
    have h := hfeas_u.2 s hs
    dsimp [s] at h
    exact Nat.cast_le.mp h
  by_cases hint : ∃ i j : J, AreIntersecting (ofUnitList u) i j
  · rcases hint with ⟨i₀, j₀, hij₀, hji₀⟩
    have hne₀ : i₀ ≠ j₀ := hij₀.1
    have hpi₀ : 0 < (ofUnitList u).procTime i₀ := by
      rcases hij₀ with ⟨_, _, t₂, _, _, _, _, hi2, _⟩
      rw [PreemptiveSchedule.activeJob_eq_some_iff] at hi2
      rcases hi2 with ⟨s, hs, hjs, _⟩
      rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨t, ht, _, hget, _, _, hjb⟩
      have htu : u[t] = some i₀ := hget.trans (congrArg some (hjb.symm.trans hjs))
      rw [procTime_ofUnitList, Nat.cast_pos, List.countP_pos_iff]
      refine ⟨u[t], List.getElem_mem ht, ?_⟩
      simp [htu]
    have hpj₀ : 0 < (ofUnitList u).procTime j₀ := by
      rcases hji₀ with ⟨_, _, t₂, _, _, _, _, hj2, _⟩
      rw [PreemptiveSchedule.activeJob_eq_some_iff] at hj2
      rcases hj2 with ⟨s, hs, hjs, _⟩
      rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨t, ht, _, hget, _, _, hjb⟩
      have htu : u[t] = some j₀ := hget.trans (congrArg some (hjb.symm.trans hjs))
      rw [procTime_ofUnitList, Nat.cast_pos, List.countP_pos_iff]
      refine ⟨u[t], List.getElem_mem ht, ?_⟩
      simp [htu]
    have hct_ne : unitCompletionSlot u i₀ ≠ unitCompletionSlot u j₀ := by
      intro heq
      have hctR : (ofUnitList u).completionTime i₀ = (ofUnitList u).completionTime j₀ := by
        simp [completionTime_ofUnitList, heq]
      exact (ofUnitList u).completionTime_ne_of_ne hne₀ hpi₀ hpj₀ hctR
    suffices hstep_int : ∀ (i j : J), Intersects (ofUnitList u) j i →
        unitCompletionSlot u i < unitCompletionSlot u j →
        ∃ u' : List (Option J),
          IsPreemptiveFeasible (fun ℓ ↦ (r ℓ : ℝ)) (fun ℓ ↦ (p ℓ : ℝ)) (ofUnitList u') ∧
          (∀ ℓ : J, (unitCompletionSlot u' ℓ : ℝ) ≤ S.completionTime ℓ) ∧
          meas u' < meas u by
      rcases lt_or_gt_of_ne hct_ne with hlt | hgt
      · obtain ⟨u', hf', hct', hm'⟩ := hstep_int i₀ j₀ hji₀ hlt
        exact ih (meas u') (hmeas ▸ hm') u' rfl hf' hct'
      · obtain ⟨u', hf', hct', hm'⟩ := hstep_int j₀ i₀ hij₀ hgt
        exact ih (meas u') (hmeas ▸ hm') u' rfl hf' hct'
    intro i j ⟨hji, x₁, x₂, x₃, hx12, hx23, hi1, hj2, hi3⟩ hct_ij
    have hidx : ∀ (x : ℝ) (ℓ : J), (ofUnitList u).activeJob x = some ℓ →
        ∃ (t : ℕ) (ht : t < u.length), u[t] = some ℓ ∧ (t : ℝ) ≤ x ∧ x < (t : ℝ) + 1 := by
      intro x ℓ hax
      rw [PreemptiveSchedule.activeJob_eq_some_iff] at hax
      rcases hax with ⟨s, hs, hjs, hcov⟩
      rcases (ofUnitList_slots_mem_iff u s).mp hs with ⟨t, ht, _, hget, ha_s, hb_s, hjb⟩
      exact ⟨t, ht, hget.trans (congrArg some (hjb.symm.trans hjs)),
        ha_s ▸ hcov.1, hb_s ▸ hcov.2⟩
    obtain ⟨t₁, ht₁, hti₁, hxt1_lo, _⟩ := hidx x₁ i hi1
    obtain ⟨a, ha, hja, hxa_lo, hxa_hi⟩ := hidx x₂ j hj2
    obtain ⟨t₃, ht₃, hti₃, hx3_lo, _⟩ := hidx x₃ i hi3
    have ht1a : t₁ < a := by
      have h1 : (t₁ : ℝ) < (a : ℝ) + 1 := by linarith
      have h2 : t₁ < a + 1 := by exact_mod_cast h1
      have hne1a : t₁ ≠ a := fun h ↦ by
        subst h; have := hti₁.symm.trans hja; exact hji (Option.some.inj this.symm)
      omega
    have hat3 : a < t₃ := by
      have h1 : (a : ℝ) < (t₃ : ℝ) + 1 := by linarith
      have h2 : a < t₃ + 1 := by exact_mod_cast h1
      have hneat3 : a ≠ t₃ := fun h ↦ by
        subst h; have := hja.symm.trans hti₃; exact hji (Option.some.inj this)
      omega
    have hpos_i : 0 < unitCompletionSlot u i :=
      lt_of_lt_of_le (Nat.succ_pos t₃) (le_unitCompletionSlot_of_getElem ht₃ hti₃)
    obtain ⟨b, hb, hib, huc_i, hmax_i⟩ := exists_last_getElem_of_unitCompletionSlot_pos hpos_i
    have ht3b : t₃ ≤ b := hmax_i t₃ ht₃ hti₃
    have hab : a < b := lt_of_lt_of_le hat3 ht3b
    let u' := swapList u a b ha hb
    have hsw := swapList_feasible_and_ct hfeas_u ha hb hab
      (fun ℓ hℓ ↦ by
        rw [hib] at hℓ; cases Option.some.inj hℓ
        exact (hrel_u t₁ ht₁ i hti₁).trans (Nat.le_of_lt ht1a))
    refine ⟨u', hsw.1, fun ℓ ↦ ?_, ?_⟩
    · by_cases hℓi : ℓ = i
      · subst hℓi
        have hle' : (unitCompletionSlot u' ℓ : ℝ) ≤ (unitCompletionSlot u ℓ : ℝ) := by
          exact_mod_cast (hsw.2.2.1 ℓ hib (by rw [hja]; simp [hji]) huc_i).trans (by omega)
        exact hle'.trans (hct_u ℓ)
      · by_cases hℓj : ℓ = j
        · subst hℓj
          have heq' := hsw.2.2.2 ℓ hja (by rw [hib]; simp [Ne.symm hji])
          rw [max_eq_left (by omega)] at heq'
          rw [heq']; exact hct_u ℓ
        · rw [hsw.2.1 ℓ (by rw [hja]; simp [Ne.symm hℓj]) (by rw [hib]; simp [Ne.symm hℓi])]
          exact hct_u ℓ
    · dsimp [meas]
      refine Finset.sum_lt_sum (fun ℓ _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hℓi : ℓ = i
        · subst hℓi
          have hle := (hsw.2.2.1 ℓ hib (by rw [hja]; simp [hji]) huc_i).trans
            (by omega : b ≤ unitCompletionSlot u ℓ)
          dsimp only [u']; omega
        · by_cases hℓj : ℓ = j
          · subst hℓj
            have heq' := hsw.2.2.2 ℓ hja (by rw [hib]; simp [Ne.symm hji])
            rw [max_eq_left (by omega)] at heq'; rw [heq']
          · rw [hsw.2.1 ℓ (by rw [hja]; simp [Ne.symm hℓj]) (by rw [hib]; simp [Ne.symm hℓi])]
      · have hle_b := hsw.2.2.1 i hib (by rw [hja]; simp [hji]) huc_i
        have hri : r i ≤ t₁ := hrel_u t₁ ht₁ i hti₁
        dsimp only [u']; omega
  · push Not at hint
    by_cases hidle : NoInternalIdle u
    · exact ⟨u, hfeas_u, hint, hidle, hct_u⟩
    · dsimp [NoInternalIdle] at hidle; push Not at hidle
      rcases hidle with ⟨j, t₁, a, t₃, ht₁, ha, ht₃, ht1a, hat3, htj₁, htj₃, hja⟩
      have hpos_j : 0 < unitCompletionSlot u j :=
        lt_of_lt_of_le (Nat.succ_pos t₃) (le_unitCompletionSlot_of_getElem ht₃ htj₃)
      obtain ⟨b, hb, hjb, huc_j, hmax_j⟩ := exists_last_getElem_of_unitCompletionSlot_pos hpos_j
      have ht3b : t₃ ≤ b := hmax_j t₃ ht₃ htj₃
      have hab : a < b := lt_of_lt_of_le hat3 ht3b
      let u' := swapList u a b ha hb
      have hsw := swapList_feasible_and_ct hfeas_u ha hb hab
        (fun ℓ hℓ ↦ by
          rw [hjb] at hℓ; cases Option.some.inj hℓ
          exact (hrel_u t₁ ht₁ j htj₁).trans (Nat.le_of_lt ht1a))
      have hm_lt : meas u' < meas u := by
        dsimp [meas]
        refine Finset.sum_lt_sum (fun ℓ _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hℓj : ℓ = j
          · subst hℓj
            have hle := (hsw.2.2.1 ℓ hjb (by rw [hja]; simp) huc_j).trans
              (by omega : b ≤ unitCompletionSlot u ℓ)
            dsimp only [u']; omega
          · rw [hsw.2.1 ℓ (by rw [hja]; simp) (by rw [hjb]; simp [Ne.symm hℓj])]
        · have hle_b := hsw.2.2.1 j hjb (by rw [hja]; simp) huc_j
          have hrj : r j ≤ t₁ := hrel_u t₁ ht₁ j htj₁
          dsimp only [u']; omega
      refine ih (meas u') (hmeas ▸ hm_lt) u' rfl hsw.1 fun ℓ ↦ ?_
      by_cases hℓj : ℓ = j
      · subst hℓj
        have hle' : (unitCompletionSlot u' ℓ : ℝ) ≤ (unitCompletionSlot u ℓ : ℝ) := by
          exact_mod_cast (hsw.2.2.1 ℓ hjb (by rw [hja]; simp) huc_j).trans (by omega)
        exact hle'.trans (hct_u ℓ)
      · rw [hsw.2.1 ℓ (by rw [hja]; simp) (by rw [hjb]; simp [Ne.symm hℓj])]
        exact hct_u ℓ

/-- **Divisibility Between Consecutive Executions**: in a no-idle discrete schedule `f : Fin T → J`
in which every job has processing time `p` and no two jobs intersect (`∀ i j, ¬ AreIntersecting
(ofUnitList (ofNoIdleMap f)) i j`), the number `t₂ - t₁ - 1` of slots strictly between
consecutive occurrences `t₁ < t₂` of any job `j` is divisible by `p`. -/
theorem dvd_sub_of_no_areIntersecting_equal_proc [DecidableEq J] {T p : ℕ}
    (f : Fin T → J)
    (heq_proc : ∀ j : J, (Finset.univ.filter fun t : Fin T ↦ f t = j).card = p)
    (hno_int : ∀ i j : J, ¬ AreIntersecting (ofUnitList (ofNoIdleMap f)) i j)
    {j : J} {t₁ t₂ : Fin T} (h1 : f t₁ = j) (h2 : f t₂ = j)
    (hconsec : ∀ t : Fin T, t₁ < t → t < t₂ → f t ≠ j) :
    p ∣ (t₂.val - t₁.val - 1) := by
  let S := ofUnitList (ofNoIdleMap f)
  have hact_f : ∀ t : Fin T, S.activeJob ((t.val : ℝ) + 1 / 2) = some (f t) := by
    intro t
    have hnn : (0 : ℝ) ≤ (t.val : ℝ) + 1 / 2 := by positivity
    rw [activeJob_ofUnitList _ hnn]
    have hfl : ⌊(t.val : ℝ) + 1 / 2⌋ = (t.val : ℤ) := by
      rw [Int.floor_eq_iff]; constructor <;> norm_num
    have htoNat : ⌊(t.val : ℝ) + 1 / 2⌋.toNat = t.val := by rw [hfl]; simp
    have hlt' : t.val < (ofNoIdleMap f).length := by rw [ofNoIdleMap_length]; exact t.isLt
    rw [htoNat, List.getElem?_eq_getElem hlt', ofNoIdleMap_getElem f t.isLt, Option.join_some]
  let I : Finset (Fin T) := Finset.Ioo t₁ t₂
  have hI_card : I.card = t₂.val - t₁.val - 1 := by
    have himg : I.image Fin.val = Finset.Ioo t₁.val t₂.val := by
      ext x; simp only [I, Finset.mem_image, Finset.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨h1t, ht2⟩, rfl⟩; exact ⟨h1t, ht2⟩
      · rintro ⟨h1x, hx2⟩
        exact ⟨⟨x, hx2.trans t₂.isLt⟩, ⟨h1x, hx2⟩, rfl⟩
    rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ioo]
  have hfiber : I.card = ∑ i ∈ I.image f, (I.filter fun t ↦ f t = i).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_image_of_mem f ‹_›
  have hfiber_eq : ∀ i ∈ I.image f, (I.filter fun t ↦ f t = i).card = p := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨t_mid, ht_mid, rfl⟩
    rw [Finset.mem_Ioo] at ht_mid
    have hne : f t_mid ≠ j := hconsec t_mid ht_mid.1 ht_mid.2
    have hset_eq : I.filter (fun t ↦ f t = f t_mid) =
        Finset.univ.filter (fun t : Fin T ↦ f t = f t_mid) := by
      ext t; simp only [I, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun hft ↦ ⟨?_, hft⟩⟩
      have h1_lt : (t₁.val : ℝ) + 1 / 2 < (t_mid.val : ℝ) + 1 / 2 := by
        have h : (t₁.val : ℝ) < (t_mid.val : ℝ) := Nat.cast_lt.mpr ht_mid.1
        linarith
      have h2_lt : (t_mid.val : ℝ) + 1 / 2 < (t₂.val : ℝ) + 1 / 2 := by
        have h : (t_mid.val : ℝ) < (t₂.val : ℝ) := Nat.cast_lt.mpr ht_mid.2
        linarith
      have hbtw := fully_processed_between_of_intersects (S := S) hne (hno_int (f t_mid) j)
        h1_lt h2_lt (h1 ▸ hact_f t₁) (hact_f t_mid) (h2 ▸ hact_f t₂) (hft ▸ hact_f t)
      exact ⟨by exact_mod_cast show (t₁.val : ℝ) < (t.val : ℝ) by linarith [hbtw.1],
        by exact_mod_cast show (t.val : ℝ) < (t₂.val : ℝ) by linarith [hbtw.2]⟩
    rw [hset_eq, heq_proc (f t_mid)]
  rw [← hI_card, hfiber, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left p _

end MainTheorems

end PreemptiveScheduling

module

public import PaperLib.Optimization.Scheduling.Preemptive.IntegerPreemptions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Constructive Unit-Preemption Reduction for Monotone Objectives

Extends Theorem 1 (`IntegerPreemptions`) from componentwise strictly increasing objectives to all
componentwise nondecreasing completion-time objectives $F(C_1, \dots, C_n)$ on
$1 \mid \mathrm{pmtn}; r_j; p_j \mid F(C_j)$ when release dates `r : J → ℤ` and processing
requirements `p : J → ℕ` are integers, under standard Lean axioms:

- **Constructive Unit-Preemption Reduction (`exists_onlyIntegerPreemptions_le_of_feasible`)**:
  every feasible preemptive schedule `S` can be transformed into a feasible schedule `S'` having
  unit-time preemptions only with `S'.completionTime j ≤ S.completionTime j` for every job `j`.
- **Monotone-Objective Unit-Preemption Optimality
  (`exists_isOptimalPreemptiveSchedule_onlyIntegerPreemptions`)**: for any componentwise
  nondecreasing objective `F`, if an optimal preemptive schedule exists then there exists an
  optimal preemptive schedule having unit-time preemptions only.

## Main declarations

- `PreemptiveScheduling.exists_onlyIntegerPreemptions_le_of_feasible`.
- `PreemptiveScheduling.exists_isOptimalPreemptiveSchedule_onlyIntegerPreemptions`.

## References

* Artem Fomin, Boris Goldengorin, *An efficient model for the preemptive single machine
  scheduling of equal-length jobs*, arXiv:2012.08152 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PreemptiveScheduling

/-! ### Constructive unit-preemption reduction -/

section ConstructiveReductions

variable {J : Type*}

private lemma flatMap_filter_length_le_of_two {α : Type*}
    (P : α → Bool) (a b : α) (f : α → List α)
    (hf_other : ∀ x, x ≠ a → x ≠ b → f x = [x])
    (hfa : ((f a).filter P).length ≤ if P a then 1 else 0)
    (hfb : ((f b).filter P).length ≤ if P b then 1 else 0)
    (K : List α) :
    ((K.flatMap f).filter P).length ≤ (K.filter P).length ∧
    (a ∈ K → ((f a).filter P).length < (if P a then 1 else 0) →
      ((K.flatMap f).filter P).length < (K.filter P).length) := by
  classical
  induction K with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
    by_cases h1 : x = a
    · subst h1; cases hPa : P x <;>
        simp only [hPa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hfa ⊢
      exacts [⟨by have := ih.1; omega, fun _ hlt ↦ by omega⟩,
        ⟨by have := ih.1; omega, fun _ hlt ↦ by have := ih.1; omega⟩]
    · have ih_mem : a ∈ x :: xs → a ∈ xs := fun hm ↦ (List.mem_cons.mp hm).resolve_left (Ne.symm h1)
      by_cases h2 : x = b
      · subst h2; cases hPb : P x <;>
          simp only [hPb, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hfb ⊢ <;>
          exact ⟨by have := ih.1; omega, fun hm hlt ↦ by have := ih.2 (ih_mem hm) hlt; omega⟩
      · rw [hf_other x h1 h2, List.filter_cons, List.filter_nil]
        cases hPx : P x <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons] <;>
          exact ⟨by have := ih.1; omega, fun hm hlt ↦ by have := ih.2 (ih_mem hm) hlt; omega⟩

private lemma fillGapStep_preserves_invariants {S : PreemptiveSchedule J} {m₀ a₀ b₀ : ℤ}
    (hsplit₁ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hsplit₂ : ∀ s ∈ S.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hbounds : ∀ s ∈ S.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ))
    (ha₀ : a₀ ≤ m₀) (hb₀ : m₀ + 1 ≤ b₀)
    {g₁ g₂ : ℝ} (hg_m0 : (m₀ : ℝ) ≤ g₁) (hg12 : g₁ < g₂) (hg2_m1 : g₂ ≤ (m₀ : ℝ) + 1)
    {s_last : PreemptiveSlot J} (hsl : s_last ∈ S.slots) (hsl_m : (m₀ : ℝ) + 1 ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} :
    let S' := fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg
    (∀ s ∈ S'.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start) ∧
    (∀ s ∈ S'.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start) ∧
    (∀ s ∈ S'.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ)) ∧
    (∀ t : ℝ, t < (m₀ : ℝ) → S'.activeJob t = S.activeJob t) := by
  intro S'
  have ha₀R : (a₀ : ℝ) ≤ (m₀ : ℝ) := Int.cast_le.mpr ha₀
  have hb₀R : (m₀ : ℝ) + 1 ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
  have hsl_b := hbounds s_last hsl
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_fillGapStep_slots hsl (hg2_m1.trans hsl_m)] at hs
    rcases hs with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, _, ha, _⟩
    exacts [hsplit₁ s ha, Or.inr (hg_m0.trans ha.symm.le), hsplit₁ s ha, Or.inr (by linarith)]
  · rw [mem_fillGapStep_slots hsl (hg2_m1.trans hsl_m)] at hs
    rcases hs with ⟨ha, _⟩ | ⟨_, _, hb⟩ | ⟨ha, _, _⟩ | ⟨_, _, ha, _⟩
    exacts [hsplit₂ s ha, Or.inl (by linarith), hsplit₂ s ha, Or.inr (by linarith)]
  · rw [mem_fillGapStep_slots hsl (hg2_m1.trans hsl_m)] at hs
    rcases hs with ⟨ha, _⟩ | ⟨_, ha, hb⟩ | ⟨ha, _, _⟩ | ⟨_, _, ha, hb⟩
    exacts [hbounds s ha, ⟨by linarith, by linarith⟩, hbounds s ha, ⟨by linarith, by linarith⟩]
  · cases h : S.activeJob t with
    | none =>
      rw [PreemptiveSchedule.activeJob_eq_none_iff] at h ⊢
      intro s hs hcov; rw [mem_fillGapStep_slots hsl (hg2_m1.trans hsl_m)] at hs
      rcases hs with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, _, ha, _⟩
      exacts [h s ha hcov, by linarith, h s ha hcov, by linarith]
    | some j =>
      rw [PreemptiveSchedule.activeJob_eq_some_iff] at h ⊢
      rcases h with ⟨s, hs, hj, hcov⟩
      have hstop : s.stop ≤ g₁ := (hsplit₁ s hs).elim (fun h ↦ h.trans hg_m0)
        (fun h ↦ absurd h (not_le.mpr (ht.trans_le' hcov.1)))
      refine ⟨s, ?_, hj, hcov⟩
      rw [mem_fillGapStep_slots hsl (hg2_m1.trans hsl_m)]
      exact Or.inl ⟨hs, hstop⟩

private lemma midSlots_fillGapStep {S : PreemptiveSchedule J} {m₀ : ℤ}
    {g₁ g₂ : ℝ} (hg_m0 : (m₀ : ℝ) ≤ g₁) (hg12 : g₁ < g₂) (hg2_m1 : g₂ ≤ (m₀ : ℝ) + 1)
    {s_last : PreemptiveSlot J} (hsl_a : (m₀ : ℝ) + 1 ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} :
    let S' := fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg
    let L := midSlots S m₀
    midSlots S' m₀ =
      L.filter (fun s ↦ decide (s.stop ≤ g₁)) ++
      ⟨g₁, g₁ + δ, s_last.job, by linarith⟩ :: L.filter (fun s ↦ decide (g₂ ≤ s.start)) := by
  intro S' L
  classical
  let Q : PreemptiveSlot J → Bool := fun s ↦ decide ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1)
  have hQ_true : ∀ s, (m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1 → Q s = true :=
    fun s h ↦ decide_eq_true h
  have hQ_false : ∀ s, ¬((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1) → Q s = false :=
    fun s h ↦ decide_eq_false h
  have hcond : (m₀ : ℝ) ≤ g₁ ∧ g₁ + δ ≤ (m₀ : ℝ) + 1 := ⟨hg_m0, by linarith⟩
  have hQ_new : Q ⟨g₁, g₁ + δ, s_last.job, by linarith⟩ = true := hQ_true _ hcond
  have hflt_fm : ∀ K : List (PreemptiveSlot J),
      (K.flatMap fun s ↦ if s = s_last then trimTail s δ hδpos else [s]).filter Q =
      K.filter Q := by
    intro K; induction K with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons, List.filter_append, List.filter_cons]
      by_cases heq : a = s_last
      · subst heq; simp only [↓reduceIte]
        have hf1 : Q a = false := hQ_false a fun h ↦ by linarith [a.lt]
        have hf2 : (trimTail a δ hδpos).filter Q = [] := by
          by_cases hlt : δ < a.duration
          · rw [trimTail_pos hδpos hlt, List.filter_cons, List.filter_nil]
            have hf : Q ⟨a.start, a.stop - δ, a.job,
                by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩ = false :=
              hQ_false _ fun h ↦ by rw [PreemptiveSlot.duration_def] at hlt; linarith
            rw [hf]; rfl
          · rw [trimTail_neg hδpos hlt]; rfl
        rw [hf1, hf2, List.nil_append, ih]; rfl
      · simp only [heq, ↓reduceIte, List.filter_cons, List.filter_nil, ih]
        by_cases ha_mid : (m₀ : ℝ) ≤ a.start ∧ a.stop ≤ (m₀ : ℝ) + 1
        · simp [hQ_true a ha_mid]
        · simp [hQ_false a ha_mid]
  have hmidS : midSlots S m₀ = S.slots.filter Q := by
    rw [midSlots_def]; congr 1; funext s; simp [Q]
  have hmidS' : midSlots S' m₀ = S'.slots.filter Q := by
    rw [midSlots_def]; congr 1; funext s; simp [Q]
  rw [hmidS']; dsimp only [S', L]; rw [fillGapStep_slots]
  rw [List.filter_append, List.filter_cons, hQ_new]
  simp only [↓reduceIte, hflt_fm, hmidS, List.filter_filter, Bool.and_comm]

private lemma afterSlots_fillGapStep_length {S : PreemptiveSchedule J} {m₀ : ℤ}
    {g₁ g₂ : ℝ} (hg12 : g₁ < g₂) (hg2_m1 : g₂ ≤ (m₀ : ℝ) + 1)
    {s_last : PreemptiveSlot J} (hsl : s_last ∈ S.slots) (hsl_a : (m₀ : ℝ) + 1 ≤ s_last.start)
    {δ : ℝ} {hδpos : 0 < δ} {hδg : δ ≤ g₂ - g₁} :
    let S' := fillGapStep S g₁ g₂ hg12 s_last δ hδpos hδg
    (afterSlots S' m₀).length ≤ (afterSlots S m₀).length ∧
      (¬ δ < s_last.duration → (afterSlots S' m₀).length < (afterSlots S m₀).length) := by
  classical
  intro S'
  let P : PreemptiveSlot J → Bool := fun s ↦ decide ((m₀ : ℝ) + 1 ≤ s.start)
  have h1 : afterSlots S' m₀ =
      ((S.slots.filter fun s ↦ decide (g₂ ≤ s.start)).flatMap
        fun s ↦ if s = s_last then trimTail s δ hδpos else [s]).filter P := by
    rw [afterSlots_def]; dsimp only [P, S']; rw [fillGapStep_slots]
    have hf1 : (S.slots.filter fun s ↦ decide (s.stop ≤ g₁)).filter P = [] := by
      rw [List.filter_eq_nil_iff]; intro s hs hd
      have h1 : s.stop ≤ g₁ := of_decide_eq_true (List.mem_filter.mp hs).2
      have h2 : (m₀ : ℝ) + 1 ≤ s.start := of_decide_eq_true hd
      linarith [s.lt]
    have hf2 : decide ((m₀ : ℝ) + 1 ≤ g₁) = false := decide_eq_false fun h ↦ by linarith
    rw [List.filter_append, hf1, List.filter_cons]; dsimp only
    simp only [hf2, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  let R := S.slots.filter (fun s ↦ decide (g₂ ≤ s.start))
  have hR_a : afterSlots S m₀ = R.filter P := by
    rw [afterSlots_def]; dsimp only [P, R]; rw [List.filter_filter]; congr 1; funext s
    by_cases hA : (m₀ : ℝ) + 1 ≤ s.start
    · rw [decide_eq_true hA, decide_eq_true (hg2_m1.trans hA)]; rfl
    · rw [decide_eq_false hA]; simp
  have hsR : s_last ∈ R := List.mem_filter.mpr ⟨hsl, decide_eq_true (hg2_m1.trans hsl_a)⟩
  have hPs : P s_last = true := decide_eq_true hsl_a
  have hfa : ((if s_last = s_last then trimTail s_last δ hδpos else [s_last]).filter P).length ≤
      if P s_last then 1 else 0 := by
    simp only [↓reduceIte, hPs]
    by_cases hlt : δ < s_last.duration
    · rw [trimTail_pos hδpos hlt, List.filter_cons, List.filter_nil, hPs]; simp
    · rw [trimTail_neg hδpos hlt, List.filter_nil, List.length_nil]; omega
  have hstep := flatMap_filter_length_le_of_two P s_last s_last
    (fun s ↦ if s = s_last then trimTail s δ hδpos else [s])
    (fun x hx _ ↦ by simp [hx]) hfa hfa R
  rw [h1, hR_a]
  refine ⟨hstep.1, fun hnot ↦ hstep.2 hsR ?_⟩
  simp only [↓reduceIte, trimTail_neg hδpos hnot, List.filter_nil, List.length_nil, hPs,
    Nat.zero_lt_one]

private def MidStepInv (r : J → ℤ) (p : J → ℕ) (m₀ a₀ b₀ : ℤ)
    (S₀ T : PreemptiveSchedule J) : Prop :=
  IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) T ∧
  (∀ j, T.completionTime j ≤ S₀.completionTime j) ∧
  (∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start) ∧
  (∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start) ∧
  (∀ s ∈ T.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ)) ∧
  ∀ k : ℤ, k < m₀ → ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), T.activeJob t = a

private lemma findIdleGap_eq_none_of_gapCount_zero (S : PreemptiveSchedule J) (m₀ : ℤ)
    (hgc : gapCount (midSlots S m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0) :
    findIdleGap (midSlots S m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = none := by
  have hns : ¬ (findIdleGap (midSlots S m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1)).isSome := by
    rw [← gapCount_pos_iff_isSome (midSlots_pairwise S m₀) (by linarith) (midSlots_bounds S m₀)]
    omega
  cases h : findIdleGap (midSlots S m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) with
  | none => rfl | some v => simp [h] at hns

private lemma hbef_of_lt_m₀ {T T' : PreemptiveSchedule J} {m₀ : ℤ}
    (hact : ∀ t : ℝ, t < (m₀ : ℝ) → T'.activeJob t = T.activeJob t)
    (hbef : ∀ k : ℤ, k < m₀ →
      ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), T.activeJob t = a) :
    ∀ k : ℤ, k < m₀ →
      ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), T'.activeJob t = a := by
  intro k hk; obtain ⟨a, ha⟩ := hbef k hk
  have hkm : (k : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hk
  exact ⟨a, fun t ht ↦ (hact t (ht.2.trans_le hkm)).trans (ha t ht)⟩

private lemma ct_le_of_step {T T' : PreemptiveSchedule J} {j₀ : J}
    (hstep : T'.completionTime j₀ < T.completionTime j₀ ∧
      ∀ ℓ, ℓ ≠ j₀ → T'.completionTime ℓ = T.completionTime ℓ) (ℓ : J) :
    T'.completionTime ℓ ≤ T.completionTime ℓ := by
  by_cases hℓ : ℓ = j₀
  · subst hℓ; exact hstep.1.le
  · exact (hstep.2 ℓ hℓ).le

private lemma fill_gaps_mid {r : J → ℤ} {p : J → ℕ} {m₀ a₀ b₀ : ℤ}
    (ha₀ : a₀ ≤ m₀) (hb₀ : m₀ + 1 ≤ b₀) (S : PreemptiveSchedule J)
    (hinit : MidStepInv r p m₀ a₀ b₀ S S) :
    ∃ S' : PreemptiveSchedule J, MidStepInv r p m₀ a₀ b₀ S S' ∧
      ((∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S'.activeJob t = a) ∨
        gapCount (midSlots S' m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0) := by
  classical
  let meas : PreemptiveSchedule J → ℕ × ℕ :=
    fun T ↦ (gapCount (midSlots T m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1), (afterSlots T m₀).length)
  let C : ℕ × ℕ → Prop := fun n ↦ ∀ T : PreemptiveSchedule J, meas T = n →
    MidStepInv r p m₀ a₀ b₀ T T →
    ∃ S' : PreemptiveSchedule J, MidStepInv r p m₀ a₀ b₀ T S' ∧
      ((∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S'.activeJob t = a) ∨
        gapCount (midSlots S' m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0)
  refine WellFounded.fix (C := C) wellFounded_lt
    (fun n ih T hmeas ⟨hfeasT, _, hs1T, hs2T, hbT, hbefT⟩ ↦ ?_) (meas S) S rfl hinit
  by_cases hgc : gapCount (midSlots T m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0
  · exact ⟨T, ⟨hfeasT, fun _ ↦ le_rfl, hs1T, hs2T, hbT, hbefT⟩, Or.inr hgc⟩
  · by_cases hemp : midSlots T m₀ = []
    · exact ⟨T, ⟨hfeasT, fun _ ↦ le_rfl, hs1T, hs2T, hbT, hbefT⟩,
        Or.inl ⟨none, activeJob_none_on_mid_of_midSlots_nil hs1T hs2T hemp⟩⟩
    · rcases List.exists_mem_of_ne_nil _ hemp with ⟨s_m, hs_m⟩
      by_cases hmid_lt : midProc T m₀ s_m.job < 1
      · have hsome := (gapCount_pos_iff_isSome (midSlots_pairwise T m₀) (by linarith)
          (midSlots_bounds T m₀)).mp (Nat.pos_of_ne_zero hgc)
        obtain ⟨⟨g₁, g₂⟩, hgap_eq⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hg1_lo, hg12, hg2_hi, hg_mid⟩ :=
          findIdleGap_spec (midSlots_pairwise T m₀) (by linarith) (midSlots_bounds T m₀) hgap_eq
        set nb := (sum_proc_before_eq_nat T m₀ hbefT hs1T s_m.job).choose
        set hnb := (sum_proc_before_eq_nat T m₀ hbefT hs1T s_m.job).choose_spec
        have hfg := fillGapStep_feasible_and_ct hfeasT hs1T hs2T hs_m hmid_lt
          nb hnb hg1_lo hg12 hg2_hi hg_mid
        dsimp only at hfg
        set hex_a := exists_after_slot_of_mid_lt_one hnb hs1T hs2T (hfeasT.1 s_m.job)
          (midProc_pos_of_mem hs_m) hmid_lt
        set s_last := hex_a.2.choose
        have hsl := (mem_afterSlots_iff T m₀ s_last).mp hex_a.2.choose_spec.1
        let δ := min (g₂ - g₁) s_last.duration
        have hδpos : 0 < δ := lt_min (sub_pos.mpr hg12) s_last.duration_pos
        set T' := fillGapStep T g₁ g₂ hg12 s_last δ hδpos (min_le_left _ _)
        have hpres := fillGapStep_preserves_invariants hs1T hs2T hbT ha₀ hb₀
          hg1_lo hg12 hg2_hi hsl.1 hsl.2 (hδpos := hδpos) (hδg := min_le_left _ _)
        have hmid_eq := midSlots_fillGapStep (S := T) hg1_lo hg12 hg2_hi hsl.2
          (hδpos := hδpos) (hδg := min_le_left _ _)
        have hle_g2 : g₁ + δ ≤ g₂ := by linarith [min_le_left (g₂ - g₁) s_last.duration]
        have hgc_spec := gapCount_insert_spec (midSlots_pairwise T m₀) (by linarith)
          (midSlots_bounds T m₀) hgap_eq (by linarith : g₁ < g₁ + δ) hle_g2 s_last.job
        have hafter_spec := afterSlots_fillGapStep_length hg12 hg2_hi hsl.1 hsl.2
          (hδpos := hδpos) (hδg := min_le_left _ _)
        have hlex : meas T' < n := by
          rw [← hmeas, Prod.lt_iff]; dsimp only [meas]
          by_cases hfull_g : g₁ + δ = g₂
          · exact Or.inl ⟨by rw [hmid_eq]; exact hgc_spec.1 hfull_g, hafter_spec.1⟩
          · have hnot_dl : ¬ δ < s_last.duration := fun hlt_l ↦ hfull_g (by
              rcases min_cases (g₂ - g₁) s_last.duration with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith)
            have hgc_le : gapCount (midSlots T' m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) ≤
                gapCount (midSlots T m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) := by
              rw [hmid_eq]; exact hgc_spec.2
            rcases lt_or_eq_of_le hgc_le with hlt_g | heq_g
            exacts [Or.inl ⟨hlt_g, hafter_spec.1⟩, Or.inr ⟨le_of_eq heq_g, hafter_spec.2 hnot_dl⟩]
        obtain ⟨S', ⟨hfeasS', hctS', hs1S', hs2S', hbS', hbefS'⟩, hendS'⟩ :=
          ih (meas T') hlex T' rfl ⟨hfg.1, fun _ ↦ le_rfl, hpres.1, hpres.2.1, hpres.2.2.1,
            hbef_of_lt_m₀ hpres.2.2.2 hbefT⟩
        exact ⟨S', ⟨hfeasS', fun ℓ ↦ (hctS' ℓ).trans (ct_le_of_step hfg.2 ℓ),
          hs1S', hs2S', hbS', hbefS'⟩, hendS'⟩
      · exact ⟨T, ⟨hfeasT, fun _ ↦ le_rfl, hs1T, hs2T, hbT, hbefT⟩,
          Or.inl ⟨some s_m.job, activeJob_const_of_one_le_midProc (not_lt.mp hmid_lt)⟩⟩

private lemma swapMidLast_preserves_invariants {T : PreemptiveSchedule J} {m₀ a₀ b₀ : ℤ}
    (ha₀ : a₀ ≤ m₀) (hb₀ : m₀ + 1 ≤ b₀)
    (hs1T : ∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start)
    (hs2T : ∀ s ∈ T.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start)
    (hbT : ∀ s ∈ T.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ))
    (hgcT : gapCount (midSlots T m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0)
    {s₂ s_last : PreemptiveSlot J} (hs₂ : s₂ ∈ midSlots T m₀) (hsl : s_last ∈ afterSlots T m₀)
    (hne : s₂ ≠ s_last) (δ : ℝ) (hδpos : 0 < δ)
    (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) :
    let hs₂' := (mem_midSlots_iff T m₀ s₂).mp hs₂
    let hsl' := (mem_afterSlots_iff T m₀ s_last).mp hsl
    let T' := swapMidLast T s₂ s_last hs₂'.1 hsl'.1 hne δ hδpos hδ₂ hδl
    (∀ s ∈ T'.slots, s.stop ≤ (m₀ : ℝ) ∨ (m₀ : ℝ) ≤ s.start) ∧
    (∀ s ∈ T'.slots, s.stop ≤ (m₀ : ℝ) + 1 ∨ (m₀ : ℝ) + 1 ≤ s.start) ∧
    (∀ s ∈ T'.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ)) ∧
    (∀ t : ℝ, t < (m₀ : ℝ) → T'.activeJob t = T.activeJob t) ∧
    gapCount (midSlots T' m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0 := by
  intro hs₂' hsl' T'
  have ha₀R : (a₀ : ℝ) ≤ (m₀ : ℝ) := Int.cast_le.mpr ha₀
  have hb₀R : (m₀ : ℝ) + 1 ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
  have hsl_b := hbT s_last hsl'.1
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rw [mem_swapMidLast_slots] at hs
    rcases hs with ⟨_, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩
    · exact Or.inr (hs₂'.2.1.trans ha.symm.le)
    · exact Or.inr (by linarith [hs₂'.2.1])
    · exact Or.inr (by linarith [hsl'.2])
    · rw [PreemptiveSlot.duration_def] at hδl; exact Or.inr (by linarith [hsl'.2])
    · exact hs1T s ha
  · rw [mem_swapMidLast_slots] at hs
    rcases hs with ⟨_, _, hb⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩
    · rw [PreemptiveSlot.duration_def] at hδ₂; exact Or.inl (by linarith [hs₂'.2.2])
    · exact Or.inl (hb.le.trans hs₂'.2.2)
    · exact Or.inr (hsl'.2.trans ha.symm.le)
    · rw [PreemptiveSlot.duration_def] at hδl; exact Or.inr (by linarith [hsl'.2])
    · exact hs2T s ha
  · rw [mem_swapMidLast_slots] at hs
    rcases hs with ⟨_, ha, hb⟩ | ⟨_, _, ha, hb⟩ | ⟨_, _, ha, hb⟩ | ⟨_, ha, hb⟩ | ⟨ha, _, _⟩
    · rw [PreemptiveSlot.duration_def] at hδ₂
      exact ⟨by linarith [hs₂'.2.1], by linarith [hs₂'.2.2]⟩
    · exact ⟨by linarith [hs₂'.2.1], hb.le.trans (hs₂'.2.2.trans hb₀R)⟩
    · exact ⟨hsl_b.1.trans ha.symm.le, by linarith [hsl_b.2]⟩
    · rw [PreemptiveSlot.duration_def] at hδl; exact ⟨by linarith [hsl_b.1], hb.le.trans hsl_b.2⟩
    · exact hbT s ha
  · cases h : T.activeJob t with
    | none =>
      rw [PreemptiveSchedule.activeJob_eq_none_iff] at h ⊢
      intro s hs hcov; rw [mem_swapMidLast_slots] at hs
      rcases hs with ⟨_, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩
      · linarith [hs₂'.2.1]
      · linarith [hs₂'.2.1]
      · linarith [hsl'.2]
      · rw [PreemptiveSlot.duration_def] at hδl; linarith [hsl'.2]
      · exact h s ha hcov
    | some j =>
      rw [PreemptiveSchedule.activeJob_eq_some_iff] at h ⊢
      rcases h with ⟨s, hs, hj, hcov⟩
      have hne2 : s ≠ s₂ := fun h_eq ↦ by rw [h_eq] at hcov; linarith [hs₂'.2.1]
      have hnel : s ≠ s_last := fun h_eq ↦ by rw [h_eq] at hcov; linarith [hsl'.2]
      refine ⟨s, ?_, hj, hcov⟩
      rw [mem_swapMidLast_slots]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hne2, hnel⟩)))
  · obtain ⟨_, _, hcov⟩ := findIdleGap_eq_none_implies (midSlots_pairwise T m₀) (by linarith)
      (midSlots_bounds T m₀) (findIdleGap_eq_none_of_gapCount_zero T m₀ hgcT)
    refine gapCount_eq_zero_of_covered (midSlots_pairwise T' m₀) (by linarith)
      (midSlots_bounds T' m₀) fun t ht ↦ ?_
    obtain ⟨u, hu, hucov⟩ := hcov t ht
    by_cases hu2 : u = s₂
    · subst hu2; by_cases ht_lt : t < u.start + δ
      · let w : PreemptiveSlot J := ⟨u.start, u.start + δ, s_last.job, by linarith⟩
        have hw : w ∈ midSlots T' m₀ := by
          rw [mem_midSlots_iff, mem_swapMidLast_slots, PreemptiveSlot.duration_def] at *
          exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, hs₂'.2.1, by linarith [hs₂'.2.2]⟩
        exact ⟨w, hw, hucov.1, ht_lt⟩
      · have hlt_d : δ < u.duration := by rw [PreemptiveSlot.duration_def]; linarith [hucov.2]
        let w : PreemptiveSlot J := ⟨u.start + δ, u.stop, u.job,
          by rw [PreemptiveSlot.duration_def] at hlt_d; linarith⟩
        have hw : w ∈ midSlots T' m₀ := by
          rw [mem_midSlots_iff, mem_swapMidLast_slots]
          exact ⟨Or.inr (Or.inl ⟨hlt_d, rfl, rfl, rfl⟩), by linarith [hs₂'.2.1], hs₂'.2.2⟩
        exact ⟨w, hw, not_lt.mp ht_lt, hucov.2⟩
    · have hu' := (mem_midSlots_iff T m₀ u).mp hu
      have hul : u ≠ s_last := fun h_eq ↦ by
        rw [h_eq] at hu'; linarith [s_last.lt, hu'.2.2, hsl'.2]
      have hw : u ∈ midSlots T' m₀ := by
        rw [mem_midSlots_iff, mem_swapMidLast_slots]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hu'.1, hu2, hul⟩))), hu'.2⟩
      exact ⟨u, hw, hucov⟩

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

private lemma swapMidLast_counts_dec [DecidableEq J] {T : PreemptiveSchedule J} {m₀ : ℤ} {i : J}
    {s₂ s_last : PreemptiveSlot J} (hs₂ : s₂ ∈ midSlots T m₀) (hsl : s_last ∈ afterSlots T m₀)
    (hs₂_ne : s₂.job ≠ i) (hsl_eq : s_last.job = i)
    (δ : ℝ) (hδpos : 0 < δ) (hδ₂ : δ ≤ s₂.duration) (hδl : δ ≤ s_last.duration) :
    let hs₂' := (mem_midSlots_iff T m₀ s₂).mp hs₂
    let hsl' := (mem_afterSlots_iff T m₀ s_last).mp hsl
    let hne : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h, hsl_eq])
    let T' := swapMidLast T s₂ s_last hs₂'.1 hsl'.1 hne δ hδpos hδ₂ hδl
    ((midSlots T' m₀).filter fun s ↦ decide (s.job ≠ i)).length ≤
      ((midSlots T m₀).filter fun s ↦ decide (s.job ≠ i)).length ∧
    (¬ δ < s₂.duration →
      ((midSlots T' m₀).filter fun s ↦ decide (s.job ≠ i)).length <
        ((midSlots T m₀).filter fun s ↦ decide (s.job ≠ i)).length) ∧
    ((afterSlots T' m₀).filter fun s ↦ decide (s.job = i)).length ≤
      ((afterSlots T m₀).filter fun s ↦ decide (s.job = i)).length ∧
    (δ < s₂.duration → ¬ δ < s_last.duration →
      ((afterSlots T' m₀).filter fun s ↦ decide (s.job = i)).length <
        ((afterSlots T m₀).filter fun s ↦ decide (s.job = i)).length) := by
  intro hs₂' hsl' hne T'
  let P_mid : PreemptiveSlot J → Bool :=
    fun s ↦ decide ((m₀ : ℝ) ≤ s.start ∧ s.stop ≤ (m₀ : ℝ) + 1) && decide (s.job ≠ i)
  let P_aft : PreemptiveSlot J → Bool :=
    fun s ↦ decide ((m₀ : ℝ) + 1 ≤ s.start) && decide (s.job = i)
  have hmid_eq : ∀ U : PreemptiveSchedule J,
      ((midSlots U m₀).filter fun s ↦ decide (s.job ≠ i)) = U.slots.filter P_mid := by
    intro U; rw [midSlots_def]; simp only [P_mid, List.filter_filter, Bool.and_comm]
    congr 1; funext s; congr 1; exact decide_eq_decide.mpr Iff.rfl
  have haft_eq : ∀ U : PreemptiveSchedule J,
      ((afterSlots U m₀).filter fun s ↦ decide (s.job = i)) = U.slots.filter P_aft := by
    intro U; rw [afterSlots_def]; simp only [P_aft, List.filter_filter, Bool.and_comm]
  let f : PreemptiveSlot J → List (PreemptiveSlot J) := fun s ↦
    @ite _ (s = s₂) (Classical.propDecidable _) (swapMidSlot s₂ s_last δ hδpos)
      (@ite _ (s = s_last) (Classical.propDecidable _) (swapTailSlot s₂ s_last δ hδpos) [s])
  have hT'_slots : T'.slots = T.slots.flatMap f := by
    dsimp only [T', f, swapMidSlot, swapTailSlot]
    exact swapMidLast_slots hs₂'.1 hsl'.1 hne δ hδpos hδ₂ hδl
  rw [hmid_eq T', hmid_eq T, haft_eq T', haft_eq T, hT'_slots]
  have hPmid_s₂ : P_mid s₂ = true := by
    dsimp [P_mid]; rw [decide_eq_true hs₂'.2, decide_eq_true hs₂_ne]; rfl
  have hPmid_sl : P_mid s_last = false := by
    dsimp [P_mid]; rw [decide_eq_false (fun h ↦ by linarith [s_last.lt, hsl'.2])]; rfl
  have hPmid_rep₂ : ((swapMidSlot s₂ s_last δ hδpos).filter P_mid).length ≤ 1 ∧
      (¬ δ < s₂.duration → ((swapMidSlot s₂ s_last δ hδpos).filter P_mid).length = 0) := by
    by_cases hlt : δ < s₂.duration
    · rw [swapMidSlot_pos hδpos hlt, List.filter_cons, List.filter_cons, List.filter_nil]
      have hf1 : P_mid ⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩ = false := by
        simp [P_mid, hsl_eq]
      have hf2 : P_mid ⟨s₂.start + δ, s₂.stop, s₂.job,
          by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩ = true := by
        dsimp [P_mid]
        rw [decide_eq_true ⟨by linarith [hs₂'.2.1], hs₂'.2.2⟩, decide_eq_true hs₂_ne]; rfl
      rw [hf1, hf2]; exact ⟨by simp, fun h ↦ absurd hlt h⟩
    · rw [swapMidSlot_neg hδpos hlt, List.filter_cons, List.filter_nil]
      have hf1 : P_mid ⟨s₂.start, s₂.stop, s_last.job, s₂.lt⟩ = false := by simp [P_mid, hsl_eq]
      rw [hf1]; exact ⟨by simp, fun _ ↦ rfl⟩
  have hPmid_repl : ((swapTailSlot s₂ s_last δ hδpos).filter P_mid).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro u hu hd
    have hst : s_last.start ≤ u.start := by
      by_cases hlt : δ < s_last.duration
      · rw [swapTailSlot_pos hδpos hlt] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact le_rfl
        · rw [PreemptiveSlot.duration_def] at hlt; linarith
      · rw [swapTailSlot_neg hδpos hlt, List.mem_singleton] at hu; rw [hu]
    dsimp [P_mid] at hd; rw [Bool.and_eq_true, decide_eq_true_eq] at hd; linarith [u.lt, hsl'.2]
  have hfs₂ : f s₂ = swapMidSlot s₂ s_last δ hδpos := by simp [f]
  have hfsl : f s_last = swapTailSlot s₂ s_last δ hδpos := by simp [f, hne.symm]
  have hmid_step := flatMap_filter_length_le_of_two P_mid s₂ s_last f
    (fun x h1 h2 ↦ by simp [f, h1, h2]) (by rw [hfs₂, hPmid_s₂]; exact hPmid_rep₂.1)
    (by rw [hfsl, hPmid_sl, hPmid_repl]; simp) T.slots
  have hPaft_s₂ : P_aft s₂ = false := by
    dsimp [P_aft]; rw [decide_eq_false (fun h ↦ by linarith [s₂.lt, hs₂'.2.2])]; rfl
  have hPaft_sl : P_aft s_last = true := by
    dsimp [P_aft]; rw [decide_eq_true hsl'.2, decide_eq_true hsl_eq]; rfl
  have hPaft_rep₂ : ((swapMidSlot s₂ s_last δ hδpos).filter P_aft).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro u hu hd
    rw [PreemptiveSlot.duration_def] at hδ₂
    have hst : u.stop ≤ s₂.stop := by
      by_cases hlt : δ < s₂.duration
      · rw [swapMidSlot_pos hδpos hlt] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> [linarith; exact le_rfl]
      · rw [swapMidSlot_neg hδpos hlt, List.mem_singleton] at hu; rw [hu]
    dsimp [P_aft] at hd; rw [Bool.and_eq_true, decide_eq_true_eq] at hd; linarith [u.lt, hs₂'.2.2]
  have hPaft_repl : ((swapTailSlot s₂ s_last δ hδpos).filter P_aft).length ≤ 1 := by
    by_cases hlt : δ < s_last.duration
    · rw [swapTailSlot_pos hδpos hlt, List.filter_cons, List.filter_cons, List.filter_nil]
      have hf2 : P_aft ⟨s_last.stop - δ, s_last.stop, s₂.job, by linarith⟩ = false := by
        simp [P_aft, hs₂_ne]
      rw [hf2]; cases P_aft ⟨s_last.start, s_last.stop - δ, s_last.job,
        by rw [PreemptiveSlot.duration_def] at hlt; linarith⟩ <;> simp
    · rw [swapTailSlot_neg hδpos hlt, List.filter_cons, List.filter_nil]
      have hf1 : P_aft ⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩ = false := by
        simp [P_aft, hs₂_ne]
      rw [hf1]; simp
  have haft_step := flatMap_filter_length_le_of_two P_aft s_last s₂ f
    (fun x h1 h2 ↦ by simp [f, h2, h1]) (by rw [hfsl, hPaft_sl]; exact hPaft_repl)
    (by rw [hfs₂, hPaft_s₂, hPaft_rep₂]; simp) T.slots
  refine ⟨hmid_step.1, fun hnot₂ ↦ hmid_step.2 hs₂'.1 ?_, haft_step.1,
    fun _ hnot_l ↦ haft_step.2 hsl'.1 ?_⟩
  · rw [hfs₂, hPmid_s₂, hPmid_rep₂.2 hnot₂]; simp
  · rw [hfsl, hPaft_sl, swapTailSlot_neg hδpos hnot_l, List.filter_cons, List.filter_nil]
    have hf1 : P_aft ⟨s_last.start, s_last.stop, s₂.job, s_last.lt⟩ = false := by
      simp [P_aft, hs₂_ne]
    rw [hf1]; simp

private lemma make_mid_constant {r : J → ℤ} {p : J → ℕ} {m₀ a₀ b₀ : ℤ}
    (ha₀ : a₀ ≤ m₀) (hb₀ : m₀ + 1 ≤ b₀) (S : PreemptiveSchedule J)
    (hinit : MidStepInv r p m₀ a₀ b₀ S S)
    (hgc : gapCount (midSlots S m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0) :
    ∃ S' : PreemptiveSchedule J, MidStepInv r p m₀ a₀ b₀ S S' ∧
      ∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S'.activeJob t = a := by
  classical
  by_cases hemp : midSlots S m₀ = []
  · exact ⟨S, hinit, ⟨none, activeJob_none_on_mid_of_midSlots_nil hinit.2.2.1 hinit.2.2.2.1 hemp⟩⟩
  · obtain ⟨s_i, hsi, hmin_init⟩ := exists_min_midSlot S m₀ hemp
    let i := s_i.job
    let meas : PreemptiveSchedule J → ℕ × ℕ := fun T ↦
      (((midSlots T m₀).filter fun s ↦ decide (s.job ≠ i)).length,
       ((afterSlots T m₀).filter fun s ↦ decide (s.job = i)).length)
    let C : ℕ × ℕ → Prop := fun n ↦ ∀ T : PreemptiveSchedule J, meas T = n →
      MidStepInv r p m₀ a₀ b₀ T T →
      gapCount (midSlots T m₀) (m₀ : ℝ) ((m₀ : ℝ) + 1) = 0 →
      0 < midProc T m₀ i →
      (∀ u ∈ midSlots T m₀, T.completionTime i ≤ T.completionTime u.job) →
      ∃ S' : PreemptiveSchedule J, MidStepInv r p m₀ a₀ b₀ T S' ∧
        ∃ a : Option J, ∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), S'.activeJob t = a
    refine WellFounded.fix (C := C) wellFounded_lt
      (fun n ih T hmeas ⟨hfeasT, _, hs1T, hs2T, hbT, hbefT⟩ hgcT hpos_mid_i hminT ↦ ?_)
      (meas S) S rfl hinit hgc (midProc_pos_of_mem hsi) hmin_init
    by_cases hno_other : ((midSlots T m₀).filter fun s ↦ decide (s.job ≠ i)) = []
    · have hall_i : ∀ u ∈ midSlots T m₀, u.job = i := by
        intro u hu; by_contra hne
        have hmem : u ∈ (midSlots T m₀).filter fun s ↦ decide (s.job ≠ i) :=
          List.mem_filter.mpr ⟨hu, decide_eq_true hne⟩
        rw [hno_other] at hmem; simp at hmem
      obtain ⟨_, _, hcov⟩ := findIdleGap_eq_none_implies (midSlots_pairwise T m₀) (by linarith)
        (midSlots_bounds T m₀) (findIdleGap_eq_none_of_gapCount_zero T m₀ hgcT)
      refine ⟨T, ⟨hfeasT, fun _ ↦ le_rfl, hs1T, hs2T, hbT, hbefT⟩, ⟨some i, fun t ht ↦ ?_⟩⟩
      obtain ⟨u, hu, hucov⟩ := hcov t ht
      exact (T.activeJob_eq_some_iff t i).mpr
        ⟨u, ((mem_midSlots_iff T m₀ u).mp hu).1, hall_i u hu, hucov⟩
    · rcases List.exists_mem_of_ne_nil _ hno_other with ⟨s₂, hs₂_flt⟩
      rw [List.mem_filter] at hs₂_flt
      have hs₂_mid := hs₂_flt.1; have hs₂_ne : s₂.job ≠ i := of_decide_eq_true hs₂_flt.2
      have hmid_lt_i : midProc T m₀ i < 1 := midProc_lt_one_of_exists_ne hs₂_mid hs₂_ne
      set nb := (sum_proc_before_eq_nat T m₀ hbefT hs1T i).choose
      set hnb := (sum_proc_before_eq_nat T m₀ hbefT hs1T i).choose_spec
      have hswap := swapMidLast_feasible_and_ct hfeasT hs1T hs2T hbefT
        hpos_mid_i hminT hs₂_mid hs₂_ne hmid_lt_i nb hnb
      dsimp only at hswap
      set hex_a := exists_after_slot_of_mid_lt_one hnb hs1T hs2T (hfeasT.1 i)
        hpos_mid_i hmid_lt_i
      set s_last := hex_a.2.choose; set hsl_after := hex_a.2.choose_spec.1
      have hj_l : s_last.job = i := hex_a.2.choose_spec.2.1
      have hs₂ := (mem_midSlots_iff T m₀ s₂).mp hs₂_mid
      have hsl := (mem_afterSlots_iff T m₀ s_last).mp hsl_after
      have hne_slots : s₂ ≠ s_last := fun h ↦ hs₂_ne (by rw [h, hj_l])
      let δ := min s₂.duration s_last.duration
      have hδpos : 0 < δ := lt_min s₂.duration_pos s_last.duration_pos
      set T' := swapMidLast T s₂ s_last hs₂.1 hsl.1 hne_slots δ hδpos
        (min_le_left _ _) (min_le_right _ _)
      have hctT' := ct_le_of_step hswap.2
      have hpres := swapMidLast_preserves_invariants ha₀ hb₀ hs1T hs2T hbT hgcT
        hs₂_mid hsl_after hne_slots δ hδpos (min_le_left _ _) (min_le_right _ _)
      have hpos_mid_i' : 0 < midProc T' m₀ i := by
        let w : PreemptiveSlot J := ⟨s₂.start, s₂.start + δ, s_last.job, by linarith⟩
        have hw : w ∈ midSlots T' m₀ := by
          rw [mem_midSlots_iff, mem_swapMidLast_slots]
          have hδ₂ : δ ≤ s₂.duration := min_le_left _ _
          rw [PreemptiveSlot.duration_def] at hδ₂
          exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, hs₂.2.1, by linarith [hs₂.2.2]⟩
        simpa [w, hj_l] using midProc_pos_of_mem hw
      have hminT' : ∀ u ∈ midSlots T' m₀, T'.completionTime i ≤ T'.completionTime u.job := by
        intro u hu; rw [mem_midSlots_iff, mem_swapMidLast_slots] at hu
        rcases hu.1 with ⟨hj, _, _⟩ | ⟨_, hj, _, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, ha, _⟩ | ⟨ha, _, _⟩
        · rw [hj, hj_l]
        · rw [hj, hswap.2.2 s₂.job (by rw [hj_l]; exact hs₂_ne)]
          exact (hctT' i).trans (hminT s₂ hs₂_mid)
        · exfalso; linarith [u.lt, hu.2.2, hsl.2]
        · exfalso; have hδl : δ ≤ s_last.duration := min_le_right _ _
          rw [PreemptiveSlot.duration_def] at hδl; linarith [hu.2.2, hsl.2]
        · by_cases hui : u.job = i
          · rw [hui]
          · rw [hswap.2.2 u.job (by rw [hj_l]; exact hui)]
            exact (hctT' i).trans (hminT u ((mem_midSlots_iff T m₀ u).mpr ⟨ha, hu.2⟩))
      have hdec := swapMidLast_counts_dec hs₂_mid hsl_after hs₂_ne hj_l δ hδpos
        (min_le_left _ _) (min_le_right _ _)
      have hlex : meas T' < n := by
        rw [← hmeas, Prod.lt_iff]; dsimp only [meas]
        by_cases hlt_d2 : δ < s₂.duration
        · have hnot_dl : ¬ δ < s_last.duration := fun hlt_dl ↦ lt_irrefl δ (lt_min hlt_d2 hlt_dl)
          rcases lt_or_eq_of_le hdec.1 with hlt_m | heq_m
          exacts [Or.inl ⟨hlt_m, hdec.2.2.1⟩, Or.inr ⟨le_of_eq heq_m, hdec.2.2.2 hlt_d2 hnot_dl⟩]
        · exact Or.inl ⟨hdec.2.1 hlt_d2, hdec.2.2.1⟩
      obtain ⟨S', ⟨hfeasS', hctS', hs1S', hs2S', hbS', hbefS'⟩, hendS'⟩ :=
        ih (meas T') hlex T' rfl
          ⟨hswap.1, fun _ ↦ le_rfl, hpres.1, hpres.2.1, hpres.2.2.1,
            hbef_of_lt_m₀ hpres.2.2.2.1 hbefT⟩
          hpres.2.2.2.2 hpos_mid_i' hminT'
      exact ⟨S', ⟨hfeasS', fun ℓ ↦ (hctS' ℓ).trans (hctT' ℓ), hs1S', hs2S', hbS', hbefS'⟩, hendS'⟩

/-- **Constructive Unit-Preemption Reduction**: every feasible preemptive schedule `S` with
integer release dates `r : J → ℤ` and integer processing times `p : J → ℕ` can be transformed
into a feasible schedule `S'` satisfying `OnlyIntegerPreemptions S'` and
`S'.completionTime j ≤ S.completionTime j` for every job `j`. -/
theorem exists_onlyIntegerPreemptions_le_of_feasible {r : J → ℤ} {p : J → ℕ}
    (S : PreemptiveSchedule J)
    (hfeas : IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S) :
    ∃ S' : PreemptiveSchedule J,
      IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S' ∧
      OnlyIntegerPreemptions S' ∧
      ∀ j : J, S'.completionTime j ≤ S.completionTime j := by
  obtain ⟨a₀, ha₀⟩ := exists_lower_int_bound S.slots
  obtain ⟨b_raw, hb_raw⟩ := exists_upper_int_bound S.slots
  let b₀ : ℤ := max (a₀ + 1) b_raw
  have hb_init : ∀ s ∈ S.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ) := fun s hs ↦
    ⟨ha₀ s hs, (hb_raw s hs).trans (by exact_mod_cast le_max_right (a₀ + 1) b_raw)⟩
  have hbef_ext : ∀ {U : PreemptiveSchedule J} {m₀ : ℤ} {a : Option J},
      (∀ k : ℤ, k < m₀ → ∃ c : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), U.activeJob t = c) →
      (∀ t ∈ Set.Ico (m₀ : ℝ) ((m₀ : ℝ) + 1), U.activeJob t = a) →
      ∀ k : ℤ, k < m₀ + 1 →
        ∃ c : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), U.activeJob t = c := by
    intro U m₀ a h1 h2 k hk
    by_cases hkm : k < m₀
    · exact h1 k hkm
    · have hkeq : k = m₀ := by omega
      subst hkeq; exact ⟨a, h2⟩
  have hstep : ∀ d : ℕ, ∃ S_d : PreemptiveSchedule J,
      IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S_d ∧
      (∀ j : J, S_d.completionTime j ≤ S.completionTime j) ∧
      (∀ s ∈ S_d.slots, (a₀ : ℝ) ≤ s.start ∧ s.stop ≤ (b₀ : ℝ)) ∧
      ∀ k : ℤ, k < a₀ + (d : ℤ) →
        ∃ a : Option J, ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), S_d.activeJob t = a := by
    intro d; induction d with
    | zero =>
      refine ⟨S, hfeas, fun _ ↦ le_rfl, hb_init, fun k hk ↦ ⟨none, fun t ht ↦ ?_⟩⟩
      rw [PreemptiveSchedule.activeJob_eq_none_iff]; intro s hs hcov
      have hka : (k : ℝ) + 1 ≤ (a₀ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ a₀)
      have hsa := (hb_init s hs).1; linarith [ht.2, hcov.1]
    | succ d ih =>
      obtain ⟨S_d, hfeas_d, hct_d, hb_d, hbef_d⟩ := ih
      let m₀ : ℤ := a₀ + (d : ℤ)
      have hcast_d : a₀ + ((d + 1 : ℕ) : ℤ) = m₀ + 1 := by dsimp [m₀]; omega
      rw [hcast_d]
      by_cases hlt_b : m₀ < b₀
      · have ha_m0 : a₀ ≤ m₀ := by omega
        have hb_m0 : m₀ + 1 ≤ b₀ := by omega
        let T₀ := splitAt (splitAt S_d (m₀ : ℝ)) ((m₀ : ℝ) + 1)
        have hct₀ : ∀ j : J, T₀.completionTime j = S_d.completionTime j := fun j ↦
          (splitAt_completionTime _ ((m₀ : ℝ) + 1) j).trans (splitAt_completionTime S_d (m₀ : ℝ) j)
        have hact₀ : ∀ t : ℝ, T₀.activeJob t = S_d.activeJob t := fun t ↦
          (splitAt_activeJob _ ((m₀ : ℝ) + 1) t).trans (splitAt_activeJob S_d (m₀ : ℝ) t)
        have hinit₀ : MidStepInv r p m₀ a₀ b₀ T₀ T₀ :=
          ⟨splitAt_feasible ((m₀ : ℝ) + 1) (splitAt_feasible (m₀ : ℝ) hfeas_d), fun _ ↦ le_rfl,
           fun s hs ↦ (splitAt_two_boundaries S_d m₀ hs).1,
           fun s hs ↦ (splitAt_two_boundaries S_d m₀ hs).2,
           fun s hs ↦ splitAt_slots_subset_range _ ((m₀ : ℝ) + 1) (a₀ : ℝ) (b₀ : ℝ)
             (fun u hu ↦ splitAt_slots_subset_range S_d (m₀ : ℝ) (a₀ : ℝ) (b₀ : ℝ) hb_d hu) hs,
           fun k hk ↦ let ⟨a, ha⟩ := hbef_d k hk; ⟨a, fun t ht ↦ (hact₀ t).trans (ha t ht)⟩⟩
        obtain ⟨T₁, ⟨hfeas₁, hct₁, hs1₁, hs2₁, hb₁, hbef₁⟩, hmid₁⟩ :=
          fill_gaps_mid ha_m0 hb_m0 T₀ hinit₀
        rcases hmid₁ with ⟨a, ha⟩ | hgc0
        · exact ⟨T₁, hfeas₁, fun j ↦ (hct₁ j).trans ((hct₀ j).le.trans (hct_d j)), hb₁,
            hbef_ext hbef₁ ha⟩
        · obtain ⟨T₂, ⟨hfeas₂, hct₂, _, _, hb₂, hbef₂⟩, ⟨a, ha⟩⟩ :=
            make_mid_constant ha_m0 hb_m0 T₁
              ⟨hfeas₁, fun _ ↦ le_rfl, hs1₁, hs2₁, hb₁, hbef₁⟩ hgc0
          exact ⟨T₂, hfeas₂,
            fun j ↦ (hct₂ j).trans ((hct₁ j).trans ((hct₀ j).le.trans (hct_d j))), hb₂,
            hbef_ext hbef₂ ha⟩
      · refine ⟨S_d, hfeas_d, hct_d, hb_d, hbef_ext (a := none) hbef_d fun t ht ↦ ?_⟩
        rw [PreemptiveSchedule.activeJob_eq_none_iff]; intro s hs hcov
        have hbk : (b₀ : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (not_lt.mp hlt_b)
        have hsb := (hb_d s hs).2; linarith [ht.1, hcov.2]
  obtain ⟨S_final, hfeas_f, hct_f, hb_f, hbef_f⟩ := hstep (b₀ - a₀).toNat
  refine ⟨S_final, hfeas_f, fun m ↦ ?_, hct_f⟩
  by_cases hmb : m < b₀
  · apply hbef_f m; omega
  · refine ⟨none, fun t ht ↦ ?_⟩
    rw [PreemptiveSchedule.activeJob_eq_none_iff]; intro s hs hcov
    have hbm : (b₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hmb)
    have hsb := (hb_f s hs).2; linarith [ht.1, hcov.2]

/-- **Integer Preemption Reduction for Monotone Objectives**: for any job set `J`,
integer release dates `r : J → ℤ`, integer processing times `p : J → ℕ`, and componentwise
nondecreasing objective `F`, if `S` is an optimal preemptive schedule then there exists an optimal
preemptive schedule `S'` having unit-time preemptions only. -/
theorem exists_isOptimalPreemptiveSchedule_onlyIntegerPreemptions
    {r : J → ℤ} {p : J → ℕ} {F : (J → ℝ) → ℝ} (hF : MonotoneCoord F)
    {S : PreemptiveSchedule J}
    (hopt : IsOptimalPreemptiveSchedule (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) F S) :
    ∃ S' : PreemptiveSchedule J,
      IsOptimalPreemptiveSchedule (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) F S' ∧
      OnlyIntegerPreemptions S' := by
  obtain ⟨S', hfeas', hunit', hct'⟩ := exists_onlyIntegerPreemptions_le_of_feasible S hopt.1
  exact ⟨S', ⟨hfeas', fun T hT ↦ (hF S'.completionTime S.completionTime hct').trans (hopt.2 T hT)⟩,
    hunit'⟩

end ConstructiveReductions

end PreemptiveScheduling

module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Sparse-vs-Exponential Census Dichotomy for Regular Languages and Automatic Sets

Develops the Bell–Hare–Shallit (2018) census dichotomy classifying regular languages and
`b`-automatic subsets of `ℕ` (`2 ≤ b`) into sparse (polylogarithmic / polynomial slice growth)
versus dense (exponential slice growth / frequent power lower bound), together with its
constructive decision procedure:

1. **Trimmed states, cycle branching, and DFA census dichotomy**: for a finite-state `DFA`
   `D : DFA α σ`, `D.trimmedStates` isolates the co-accessible reachable states, and
   `D.HasCycleBranching` holds when some trimmed state admits two cycles starting with distinct
   letters `a₁ ≠ a₂` (equivalently via bounded paths of length `< Fintype.card σ`, yielding a
   computable `Decidable` instance via `DFA.reachWithin`). Absence of cycle branching forces
   polynomial growth `{w | w.length ≤ L ∧ w ∈ D.accepts}.ncard ≤ C * (L + 1) ^ c`
   (`DFA.card_accepts_length_le_poly`), while cycle branching produces exponentially many
   accepted words at arithmetic-progression lengths
   `2 ^ r ≤ {w | w.length = pIn.length + r * M + pOut.length ∧ w ∈ D.accepts}.ncard`
   (`DFA.exists_pow_le_card_accepts_length_eq`).
2. **Canonical base-`b` digits DFA (`2 ≤ b`)**: `TauCeti.canonicalDigitsDFA b` recognizes the
   most-significant-digit-first canonical base-`b` representations of `ℕ`, establishing a bijection
   `TauCeti.canonicalDigitsEquiv` with length bound `w.length ≤ Nat.log b n + 1`.
3. **Decidable sparsity and the automatic-set dichotomy**: `TauCeti.DFAO.IsSparse` is a computable
   decidable predicate on `M : DFAO (Fin b) σ Bool` (`[Fintype σ] [DecidableEq σ]`) that
   separates `O((Real.log n) ^ c)` counting growth (`TauCeti.DFAO.IsSparse.isBigO_natCount`) from
   frequent `(n : ℝ) ^ d` lower bounds (`TauCeti.DFAO.frequently_rpow_le_natCount_of_not_isSparse`),
   yielding `TauCeti.IsAutomatic.natCount_dichotomy` together with concrete sparse (`{2 ^ k}`) and
   dense (`{n | Even n}`) witnesses.

## Main declarations

- `DFA.trimmedStates`, `DFA.CanReach`, `DFA.reachWithin`, `DFA.HasCycleBranching`,
  `DFA.hasCycleBranching_iff_unbounded`, `DFA.instDecidableHasCycleBranching`.
- `DFA.card_accepts_length_le_poly`, `DFA.exists_pow_le_card_accepts_length_eq`.
- `TauCeti.canonicalDigitsDFA`, `TauCeti.canonicalDigitsWord`,
  `TauCeti.length_le_log_add_one_of_mem_canonicalDigitsDFA`, `TauCeti.canonicalDigitsEquiv`.
- `TauCeti.DFAO.IsSparse`, `TauCeti.DFAO.instDecidableIsSparse`,
  `TauCeti.DFAO.IsSparse.isBigO_natCount`,
  `TauCeti.DFAO.frequently_rpow_le_natCount_of_not_isSparse`,
  `TauCeti.IsAutomatic.natCount_dichotomy`.
- `TauCeti.powTwoMsdDFAO`, `TauCeti.isSparse_powTwoMsdDFAO`, `TauCeti.isAutomatic_powTwoSet`,
  `TauCeti.isBigO_log_natCount_powTwoSet`, `TauCeti.evenMsdDFAO`,
  `TauCeti.not_isSparse_evenMsdDFAO`, `TauCeti.isAutomatic_evenSet`,
  `TauCeti.frequently_rpow_le_natCount_evenSet`.

## References

* Jason P. Bell, Jeffrey Shallit, *Counterexamples to a Conjecture of Dombi in Additive Number
  Theory*, arXiv:2212.12473 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma finite_list_length_le {α : Type*} [Finite α] :
    ∀ L : ℕ, {w : List α | w.length ≤ L}.Finite
  | 0 => (Set.finite_singleton []).subset fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff] at hw
    exact hw
  | L + 1 => by
    have hsub : {w : List α | w.length ≤ L + 1} ⊆
        {[]} ∪ ⋃ a : α, (a :: ·) '' {w : List α | w.length ≤ L} := by
      intro w hw
      cases w with
      | nil => exact Or.inl rfl
      | cons a u =>
        right
        refine Set.mem_iUnion.mpr ⟨a, u, ?_, rfl⟩
        simp only [Set.mem_ofPred_eq, List.length_cons] at hw ⊢
        omega
    exact ((Set.finite_singleton []).union
      (Set.finite_iUnion fun a ↦ (finite_list_length_le L).image (a :: ·))).subset hsub

namespace DFA

section TrimmedAndCycleBranching

variable {α σ : Type*}

/-- The set of trimmed (reachable and co-accessible) states of a `DFA`. -/
def trimmedStates (D : DFA α σ) : Set σ :=
  {q | (∃ u, D.eval u = q) ∧ (∃ v, D.evalFrom q v ∈ D.accept)}

/-- Definitional unfolding of `DFA.trimmedStates`. -/
theorem trimmedStates_def (D : DFA α σ) :
    D.trimmedStates = {q | (∃ u, D.eval u = q) ∧ (∃ v, D.evalFrom q v ∈ D.accept)} :=
  rfl

/-- Membership characterization for `DFA.trimmedStates`. -/
@[simp, grind =]
theorem mem_trimmedStates_iff (D : DFA α σ) {q : σ} :
    q ∈ D.trimmedStates ↔ (∃ u, D.eval u = q) ∧ (∃ v, D.evalFrom q v ∈ D.accept) :=
  Iff.rfl

/-- Direct reachability relation between states of a `DFA` along finite words. -/
def CanReach (D : DFA α σ) (q₁ q₂ : σ) : Prop :=
  ∃ w : List α, D.evalFrom q₁ w = q₂

/-- Definitional unfolding of `DFA.CanReach`. -/
theorem canReach_def (D : DFA α σ) (q₁ q₂ : σ) :
    D.CanReach q₁ q₂ = ∃ w : List α, D.evalFrom q₁ w = q₂ :=
  rfl

/-- Characterization of `DFA.CanReach`. -/
@[simp, grind =]
theorem canReach_iff (D : DFA α σ) {q₁ q₂ : σ} :
    D.CanReach q₁ q₂ ↔ ∃ w : List α, D.evalFrom q₁ w = q₂ :=
  Iff.rfl

/-- Every state can reach itself along the empty word. -/
theorem CanReach.refl (D : DFA α σ) (q : σ) : D.CanReach q q :=
  ⟨[], rfl⟩

/-- Reachability between states is transitive by word concatenation. -/
theorem CanReach.trans {D : DFA α σ} {q₁ q₂ q₃ : σ}
    (h₁₂ : D.CanReach q₁ q₂) (h₂₃ : D.CanReach q₂ q₃) : D.CanReach q₁ q₃ := by
  obtain ⟨u, rfl⟩ := h₁₂
  obtain ⟨v, rfl⟩ := h₂₃
  exact ⟨u ++ v, D.evalFrom_of_append q₁ u v⟩

/-- Stepping by one letter preserves reachability to a target state. -/
theorem CanReach.of_step {D : DFA α σ} {q₁ q₂ : σ} (a : α) (h : D.CanReach (D.step q₁ a) q₂) :
    D.CanReach q₁ q₂ := by
  obtain ⟨w, hw⟩ := h
  exact ⟨a :: w, by simpa using hw⟩

/-- If `q` is trimmed and mutually reachable with `r`, then `r` is also trimmed. -/
theorem mem_trimmedStates_of_canReach {D : DFA α σ} {q r : σ} (hq : q ∈ D.trimmedStates)
    (hqr : D.CanReach q r) (hrq : D.CanReach r q) : r ∈ D.trimmedStates := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (D.mem_trimmedStates_iff).mp hq
  obtain ⟨w₁, hw₁⟩ := hqr
  obtain ⟨w₂, hw₂⟩ := hrq
  refine (D.mem_trimmedStates_iff).mpr ⟨⟨u ++ w₁, ?_⟩, ⟨w₂ ++ v, ?_⟩⟩
  · rw [D.eval_append, hu, hw₁]
  · rw [D.evalFrom_of_append, hw₂]
    exact hv

/-- If `q₂` is reached from `q₁` along some word in a finite-state `DFA`, it is reached along a
word of length strictly less than `Fintype.card σ`. -/
theorem exists_length_lt_card_of_evalFrom_eq [Fintype σ] (D : DFA α σ) {q₁ q₂ : σ} {w : List α}
    (hw : D.evalFrom q₁ w = q₂) :
    ∃ w' : List α, w'.length < Fintype.card σ ∧ D.evalFrom q₁ w' = q₂ := by
  classical
  have hstrong : ∀ n : ℕ, ∀ u : List α, u.length = n → D.evalFrom q₁ u = q₂ →
      ∃ w' : List α, w'.length < Fintype.card σ ∧ D.evalFrom q₁ w' = q₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hun hu
      by_cases hlt : u.length < Fintype.card σ
      · exact ⟨u, hlt, hu⟩
      · have hle : Fintype.card σ ≤ u.length := Nat.not_lt.mp hlt
        obtain ⟨_, a, b, c, rfl, _, hbne, ha, hb, hc⟩ := D.evalFrom_split hle hu
        have hlen : (a ++ c).length < n := by
          have hbpos : 0 < b.length := List.length_pos_of_ne_nil hbne
          simp only [List.length_append] at hun ⊢
          omega
        refine ih (a ++ c).length hlen (a ++ c) rfl ?_
        rw [D.evalFrom_of_append, ha, hc]
  exact hstrong w.length w rfl hw

/-- In a finite-state `DFA`, reachability from `q₁` to `q₂` is equivalent to reachability along a
word of length `< Fintype.card σ`. -/
theorem canReach_iff_exists_length_lt_card [Fintype σ] (D : DFA α σ) (q₁ q₂ : σ) :
    D.CanReach q₁ q₂ ↔ ∃ w : List α, w.length < Fintype.card σ ∧ D.evalFrom q₁ w = q₂ :=
  ⟨fun ⟨_, hw⟩ ↦ D.exists_length_lt_card_of_evalFrom_eq hw, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Bounded characterization of `DFA.trimmedStates` for finite-state `DFA`s. -/
theorem mem_trimmedStates_iff_bounded [Fintype σ] (D : DFA α σ) (q : σ) :
    q ∈ D.trimmedStates ↔
      (∃ u : List α, u.length < Fintype.card σ ∧ D.eval u = q) ∧
        (∃ v : List α, v.length < Fintype.card σ ∧ D.evalFrom q v ∈ D.accept) := by
  rw [D.mem_trimmedStates_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨u', hu'len, hu'⟩ := D.exists_length_lt_card_of_evalFrom_eq (q₁ := D.start) hu
    obtain ⟨v', hv'len, hv'⟩ :=
      D.exists_length_lt_card_of_evalFrom_eq (q₁ := q) (q₂ := D.evalFrom q v) rfl
    exact ⟨⟨u', hu'len, hu'⟩, ⟨v', hv'len, hv'.symm ▸ hv⟩⟩
  · rintro ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- Cycle branching predicate on a finite-state `DFA`: there exist a trimmed state `q`, distinct
letters `a₁ ≠ a₂`, and bounded words `p₁, p₂` of length `< Fintype.card σ` returning from
`D.step q a₁` and `D.step q a₂` to `q`. -/
def HasCycleBranching [Fintype σ] (D : DFA α σ) : Prop :=
  ∃ q ∈ D.trimmedStates, ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧
    ∃ p₁ p₂ : List α, p₁.length < Fintype.card σ ∧ p₂.length < Fintype.card σ ∧
      D.evalFrom (D.step q a₁) p₁ = q ∧ D.evalFrom (D.step q a₂) p₂ = q

/-- Definitional unfolding of `DFA.HasCycleBranching`. -/
theorem hasCycleBranching_def [Fintype σ] (D : DFA α σ) :
    D.HasCycleBranching =
      (∃ q ∈ D.trimmedStates, ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧
        ∃ p₁ p₂ : List α, p₁.length < Fintype.card σ ∧ p₂.length < Fintype.card σ ∧
          D.evalFrom (D.step q a₁) p₁ = q ∧ D.evalFrom (D.step q a₂) p₂ = q) :=
  rfl

/-- Characterization of `DFA.HasCycleBranching` with unbounded return paths. -/
theorem hasCycleBranching_iff_unbounded [Fintype σ] (D : DFA α σ) :
    D.HasCycleBranching ↔
      ∃ q ∈ D.trimmedStates, ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧
        D.CanReach (D.step q a₁) q ∧ D.CanReach (D.step q a₂) q := by
  constructor
  · rintro ⟨q, hq, a₁, a₂, hne, p₁, p₂, _, _, hp₁, hp₂⟩
    exact ⟨q, hq, a₁, a₂, hne, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
  · rintro ⟨q, hq, a₁, a₂, hne, hp₁, hp₂⟩
    obtain ⟨p₁, hp₁len, hp₁eq⟩ := (D.canReach_iff_exists_length_lt_card _ _).mp hp₁
    obtain ⟨p₂, hp₂len, hp₂eq⟩ := (D.canReach_iff_exists_length_lt_card _ _).mp hp₂
    exact ⟨q, hq, a₁, a₂, hne, p₁, p₂, hp₁len, hp₂len, hp₁eq, hp₂eq⟩

/-- One-step breadth-first expansion of a finite state set along all transitions of `D`. -/
def expandReachStep [Fintype α] [DecidableEq σ] (D : DFA α σ) (S : Finset σ) : Finset σ :=
  S ∪ S.biUnion (fun q ↦ Finset.univ.image (D.step q))

/-- The finite set of states of `D` reachable from `q₀` in at most `n` steps. -/
def reachWithin [Fintype α] [DecidableEq σ] (D : DFA α σ) (q₀ : σ) : ℕ → Finset σ
  | 0 => {q₀}
  | n + 1 => expandReachStep D (reachWithin D q₀ n)

/-- Base case of `DFA.reachWithin` at `0` steps. -/
@[simp]
theorem reachWithin_zero [Fintype α] [DecidableEq σ] (D : DFA α σ) (q₀ : σ) :
    D.reachWithin q₀ 0 = {q₀} :=
  rfl

/-- Step recurrence for `DFA.reachWithin`. -/
@[simp]
theorem reachWithin_succ [Fintype α] [DecidableEq σ] (D : DFA α σ) (q₀ : σ) (n : ℕ) :
    D.reachWithin q₀ (n + 1) = expandReachStep D (D.reachWithin q₀ n) :=
  rfl

private lemma mem_reachWithin_iff [Fintype α] [DecidableEq σ] (D : DFA α σ) (q₀ : σ) :
    ∀ n q, q ∈ D.reachWithin q₀ n ↔ ∃ w : List α, w.length ≤ n ∧ D.evalFrom q₀ w = q := by
  intro n
  induction n with
  | zero =>
    intro q
    simp only [reachWithin_zero, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, rfl, rfl⟩
      rfl
  | succ n ih =>
    intro q
    simp only [reachWithin_succ, expandReachStep, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and, ih]
    constructor
    · rintro (⟨w, hwlen, hweq⟩ | ⟨r, ⟨w, hwlen, hweq⟩, a, rfl⟩)
      · exact ⟨w, by omega, hweq⟩
      · exact ⟨w ++ [a], by simp; omega, by simp [hweq]⟩
    · rintro ⟨w, hwlen, hweq⟩
      rcases eq_or_lt_of_le hwlen with hlen | hlt
      · have hne : w ≠ [] := by
          intro h
          simp [h] at hlen
        let u := w.dropLast
        let a := w.getLast hne
        have hw_eq : u ++ [a] = w := List.dropLast_append_getLast hne
        have hulen : u.length ≤ n := by
          have hu := congrArg List.length hw_eq
          simp only [List.length_append, List.length_singleton] at hu
          omega
        right
        refine ⟨D.evalFrom q₀ u, ⟨u, hulen, rfl⟩, a, ?_⟩
        rw [← D.evalFrom_append_singleton, hw_eq, hweq]
      · left
        exact ⟨w, by omega, hweq⟩

private lemma canReach_iff_mem_reachWithin [Fintype σ] [Fintype α] [DecidableEq σ]
    (D : DFA α σ) (q₁ q₂ : σ) :
    D.CanReach q₁ q₂ ↔ q₂ ∈ D.reachWithin q₁ (Fintype.card σ - 1) := by
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨D.start⟩
  rw [D.canReach_iff_exists_length_lt_card, mem_reachWithin_iff]
  constructor
  · rintro ⟨w, hwlen, hweq⟩
    exact ⟨w, by omega, hweq⟩
  · rintro ⟨w, hwlen, hweq⟩
    exact ⟨w, by omega, hweq⟩

/-- Computable decision procedure for membership in `DFA.trimmedStates`. -/
instance instDecidableMemTrimmedStates [Fintype σ] [Fintype α] [DecidableEq σ]
    (D : DFA α σ) [DecidablePred (· ∈ D.accept)] : DecidablePred (· ∈ D.trimmedStates) :=
  fun q ↦ decidable_of_iff
    (q ∈ D.reachWithin D.start (Fintype.card σ - 1) ∧
      ∃ r ∈ D.reachWithin q (Fintype.card σ - 1), r ∈ D.accept)
    (by
      have hstart : (∃ u, D.eval u = q) ↔ q ∈ D.reachWithin D.start (Fintype.card σ - 1) := by
        simpa [D.canReach_iff, DFA.eval] using (canReach_iff_mem_reachWithin D D.start q)
      have hacc : (∃ v, D.evalFrom q v ∈ D.accept) ↔
          ∃ r ∈ D.reachWithin q (Fintype.card σ - 1), r ∈ D.accept := by
        constructor
        · rintro ⟨v, hv⟩
          exact ⟨D.evalFrom q v, (canReach_iff_mem_reachWithin D q _).mp ⟨v, rfl⟩, hv⟩
        · rintro ⟨r, hr, hracc⟩
          obtain ⟨v, hv⟩ := (canReach_iff_mem_reachWithin D q r).mpr hr
          exact ⟨v, hv ▸ hracc⟩
      change (q ∈ D.reachWithin D.start (Fintype.card σ - 1) ∧
          ∃ r ∈ D.reachWithin q (Fintype.card σ - 1), r ∈ D.accept) ↔ q ∈ D.trimmedStates
      rw [D.mem_trimmedStates_iff, hstart, hacc])

/-- Computable decision procedure for `DFA.HasCycleBranching`. -/
instance instDecidableHasCycleBranching [Fintype σ] [Fintype α] [DecidableEq σ] [DecidableEq α]
    (D : DFA α σ) [DecidablePred (· ∈ D.accept)] : Decidable D.HasCycleBranching :=
  decidable_of_iff
    (∃ q : σ, q ∈ D.trimmedStates ∧ ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧
      q ∈ D.reachWithin (D.step q a₁) (Fintype.card σ - 1) ∧
      q ∈ D.reachWithin (D.step q a₂) (Fintype.card σ - 1))
    (by
      rw [D.hasCycleBranching_iff_unbounded]
      refine exists_congr fun q ↦ and_congr_right fun _ ↦
        exists_congr fun a₁ ↦ exists_congr fun a₂ ↦ and_congr_right fun _ ↦ ?_
      rw [canReach_iff_mem_reachWithin, canReach_iff_mem_reachWithin])

/-- Computable `DecidablePred` for membership in the accepting states of `DFA.prodInter`. -/
instance instDecidableProdInterAccept {α Q₁ Q₂ : Type*}
    (M₁ : DFA α Q₁) (M₂ : DFA α Q₂)
    [DecidablePred (· ∈ M₁.accept)] [DecidablePred (· ∈ M₂.accept)] :
    DecidablePred (· ∈ (M₁.prodInter M₂).accept) :=
  fun q ↦ decidable_of_iff (q.1 ∈ M₁.accept ∧ q.2 ∈ M₂.accept) (by
    rw [DFA.prodInter_def, DFA.prod_def]
    rfl)

private lemma ncard_finset_biUnion_le {β γ : Type*} (s : Finset β) (F : β → Set γ) :
    (⋃ x ∈ s, F x).ncard ≤ ∑ x ∈ s, (F x).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hx]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma eq_of_length_eq_of_canReach_self [Fintype σ] {D : DFA α σ}
    (hnb : ¬ D.HasCycleBranching) :
    ∀ ⦃q : σ⦄, q ∈ D.trimmedStates → ∀ ⦃u₁ u₂ : List α⦄, u₁.length = u₂.length →
      D.CanReach (D.evalFrom q u₁) q → D.CanReach (D.evalFrom q u₂) q → u₁ = u₂ := by
  intro q hq u₁
  induction u₁ generalizing q with
  | nil =>
    intro u₂ hlen _ _
    cases u₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    intro u₂ hlen h₁ h₂
    cases u₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hreach₁ : D.CanReach (D.step q a₁) q := by
        obtain ⟨s₁, hs₁⟩ := h₁
        exact ⟨t₁ ++ s₁, by simpa [D.evalFrom_of_append] using hs₁⟩
      have hreach₂ : D.CanReach (D.step q a₂) q := by
        obtain ⟨s₂, hs₂⟩ := h₂
        exact ⟨t₂ ++ s₂, by simpa [D.evalFrom_of_append] using hs₂⟩
      have ha : a₁ = a₂ := by
        by_contra hne
        exact hnb ((D.hasCycleBranching_iff_unbounded).mpr ⟨q, hq, a₁, a₂, hne, hreach₁, hreach₂⟩)
      subst ha
      let q' := D.step q a₁
      have hq' : q' ∈ D.trimmedStates :=
        D.mem_trimmedStates_of_canReach hq (DFA.CanReach.of_step a₁ (DFA.CanReach.refl D q'))
          hreach₁
      have hback : D.CanReach q q' := ⟨[a₁], rfl⟩
      have ht₁ : D.CanReach (D.evalFrom q' t₁) q' := by
        obtain ⟨s₁, hs₁⟩ := h₁
        exact DFA.CanReach.trans ⟨s₁, by simpa using hs₁⟩ hback
      have ht₂ : D.CanReach (D.evalFrom q' t₂) q' := by
        obtain ⟨s₂, hs₂⟩ := h₂
        exact DFA.CanReach.trans ⟨s₂, by simpa using hs₂⟩ hback
      congr 1
      exact ih hq' hlen ht₁ ht₂

private lemma card_canReach_self_le [Fintype σ] {D : DFA α σ} (hnb : ¬ D.HasCycleBranching)
    {q : σ} (hq : q ∈ D.trimmedStates) (L : ℕ) :
    {u : List α | u.length ≤ L ∧ D.CanReach (D.evalFrom q u) q}.ncard ≤ L + 1 := by
  have hsub : {u : List α | u.length ≤ L ∧ D.CanReach (D.evalFrom q u) q}.ncard ≤
      (Set.Iic L).ncard := by
    refine Set.ncard_le_ncard_of_injOn List.length (fun _ hu ↦ hu.1) ?_ (Set.finite_Iic L)
    intro u₁ hu₁ u₂ hu₂ hlen
    exact eq_of_length_eq_of_canReach_self hnb hq hlen hu₁.2 hu₂.2
  exact hsub.trans_eq (by
    have hcoe : ((Finset.Iic L : Finset ℕ) : Set ℕ) = Set.Iic L := by ext x; simp
    rw [← hcoe, Set.ncard_coe_finset, Nat.card_Iic])

private lemma split_accepting_last_return {D : DFA α σ} {q : σ} (hq : q ∈ D.trimmedStates)
    {L : ℕ} {w : List α} (hw : w.length ≤ L ∧ D.evalFrom q w ∈ D.accept)
    (hwS₁ : w ∉ {u : List α | u.length ≤ L ∧ D.CanReach (D.evalFrom q u) q}) :
    ∃ u ∈ {u : List α | u.length ≤ L ∧ D.CanReach (D.evalFrom q u) q},
      ∃ (a : α) (v : List α),
        D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
        ¬ D.CanReach (D.step (D.evalFrom q u) a) q ∧
        v.length ≤ L ∧ D.evalFrom (D.step (D.evalFrom q u) a) v ∈ D.accept ∧
        w = u ++ a :: v := by
  classical
  let I : Finset ℕ :=
    (Finset.range (w.length + 1)).filter fun i ↦ D.CanReach (D.evalFrom q (w.take i)) q
  have h0I : 0 ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), DFA.CanReach.refl D q⟩
  let i := I.max' ⟨0, h0I⟩
  have hiI : i ∈ I := Finset.max'_mem I ⟨0, h0I⟩
  have hi_le : i ≤ w.length := by
    have := (Finset.mem_filter.mp hiI).1
    rw [Finset.mem_range] at this
    omega
  have hi_reach : D.CanReach (D.evalFrom q (w.take i)) q := (Finset.mem_filter.mp hiI).2
  have hi_lt : i < w.length := by
    by_contra hge
    have heq : i = w.length := by omega
    have hw_take : w.take i = w := by simp [heq]
    exact hwS₁ ⟨hw.1, hw_take ▸ hi_reach⟩
  let u := w.take i
  let a := w[i]'hi_lt
  let v := w.drop (i + 1)
  have hu_len : u.length ≤ L := by
    have h1 : u.length ≤ w.length := by simp [u, List.length_take]
    exact h1.trans hw.1
  have hw_split : w = u ++ a :: v := by
    have htake : w.take (i + 1) = u ++ [a] := List.take_succ_eq_append_getElem hi_lt
    have hfull := List.take_append_drop (i + 1) w
    rw [htake, List.append_assoc, List.singleton_append] at hfull
    exact hfull.symm
  let q₂ := D.step (D.evalFrom q u) a
  have hq₂_eq : q₂ = D.evalFrom q (w.take (i + 1)) := by
    rw [List.take_succ_eq_append_getElem hi_lt, D.evalFrom_of_append]
    simp [q₂, u, a]
  have hq₂_not_reach : ¬ D.CanReach q₂ q := by
    intro hcr
    have hmem : i + 1 ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₂_eq ▸ hcr⟩
    have := Finset.le_max' I (i + 1) hmem
    omega
  have hv_acc : D.evalFrom q₂ v ∈ D.accept := by
    have heval := hw.2
    rw [hw_split, D.evalFrom_of_append] at heval
    simpa [q₂] using heval
  have hq₂_trim : q₂ ∈ D.trimmedStates := by
    obtain ⟨⟨u₀, hu₀⟩, _⟩ := (D.mem_trimmedStates_iff).mp hq
    refine (D.mem_trimmedStates_iff).mpr ⟨⟨u₀ ++ (u ++ [a]), ?_⟩, ⟨v, hv_acc⟩⟩
    rw [D.eval_append, hu₀, D.evalFrom_of_append, D.evalFrom_singleton]
  have hv_len : v.length ≤ L := by
    have := hw.1
    simp only [v, List.length_drop]
    omega
  exact ⟨u, ⟨hu_len, hi_reach⟩, a, v, hq₂_trim, hq₂_not_reach, hv_len, hv_acc, hw_split⟩

private lemma card_evalFrom_accepts_le_of_not_hasCycleBranching [Fintype σ] [Fintype α]
    {D : DFA α σ} (hnb : ¬ D.HasCycleBranching) :
    ∀ (k : ℕ) (q : σ), q ∈ D.trimmedStates →
      {r ∈ D.trimmedStates | D.CanReach q r}.ncard ≤ k →
      ∀ L : ℕ, {w : List α | w.length ≤ L ∧ D.evalFrom q w ∈ D.accept}.ncard ≤
        (Fintype.card α + 1) ^ k * (L + 1) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro q hq hcard L
    have hpos : 0 < {r ∈ D.trimmedStates | D.CanReach q r}.ncard :=
      (Set.ncard_pos (Set.finite_univ.subset (Set.subset_univ _))).mpr
        ⟨q, hq, DFA.CanReach.refl D q⟩
    omega
  | succ k ih =>
    intro q hq hcard L
    let S : Set (List α) := {w : List α | w.length ≤ L ∧ D.evalFrom q w ∈ D.accept}
    let S₁ : Set (List α) := {u : List α | u.length ≤ L ∧ D.CanReach (D.evalFrom q u) q}
    have hS₁fin : S₁.Finite := (finite_list_length_le L).subset fun _ hu ↦ hu.1
    have hS₁card : S₁.ncard ≤ L + 1 := card_canReach_self_le hnb hq L
    let slice : List α → α → Set (List α) := fun u a ↦
      {w : List α |
        D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
        ¬ D.CanReach (D.step (D.evalFrom q u) a) q ∧
        w ∈ (fun v ↦ u ++ a :: v) ''
          {v : List α | v.length ≤ L ∧ D.evalFrom (D.step (D.evalFrom q u) a) v ∈ D.accept}}
    have hcov : S ⊆ S₁ ∪ ⋃ u ∈ hS₁fin.toFinset, ⋃ a : α, slice u a := by
      intro w hw
      by_cases hwS₁ : w ∈ S₁
      · exact Or.inl hwS₁
      · right
        obtain ⟨u, huS₁, a, v, hq₂_trim, hq₂_not_reach, hv_len, hv_acc, hw_split⟩ :=
          split_accepting_last_return hq hw hwS₁
        refine Set.mem_iUnion₂.mpr ⟨u, hS₁fin.mem_toFinset.mpr huS₁, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
        exact ⟨hq₂_trim, hq₂_not_reach, v, ⟨hv_len, hv_acc⟩, hw_split.symm⟩
    have hslice_eq_of : ∀ u a (hcond : D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
        ¬ D.CanReach (D.step (D.evalFrom q u) a) q),
        slice u a = (fun v ↦ u ++ a :: v) ''
          {v : List α | v.length ≤ L ∧ D.evalFrom (D.step (D.evalFrom q u) a) v ∈ D.accept} := by
      intro u a hcond
      ext w
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ ⟨hcond.1, hcond.2, hw⟩⟩
    have hslice_empty : ∀ u a, ¬ (D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
        ¬ D.CanReach (D.step (D.evalFrom q u) a) q) → slice u a = ∅ := by
      intro u a hcond
      ext w
      exact ⟨fun ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩, fun h ↦ False.elim h⟩
    have hslice_le : ∀ u ∈ hS₁fin.toFinset, ∀ a : α,
        (slice u a).ncard ≤ (Fintype.card α + 1) ^ k * (L + 1) ^ k := by
      intro u _ a
      by_cases hcond : D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
          ¬ D.CanReach (D.step (D.evalFrom q u) a) q
      · rw [hslice_eq_of u a hcond]
        let q₂ := D.step (D.evalFrom q u) a
        have hsub_reach : {r ∈ D.trimmedStates | D.CanReach q₂ r} ⊆
            {r ∈ D.trimmedStates | D.CanReach q r} \ {q} := by
          intro r hr
          refine ⟨⟨hr.1, DFA.CanReach.trans
            (⟨u ++ [a], by simp [q₂, D.evalFrom_of_append]⟩ : D.CanReach q q₂) hr.2⟩, ?_⟩
          rintro rfl
          exact hcond.2 hr.2
        have hcard_lt : {r ∈ D.trimmedStates | D.CanReach q₂ r}.ncard ≤ k := by
          have hfin : ({r ∈ D.trimmedStates | D.CanReach q r}).Finite :=
            Set.finite_univ.subset (Set.subset_univ _)
          have hle1 := Set.ncard_le_ncard hsub_reach hfin.sdiff
          have hmemq : q ∈ {r ∈ D.trimmedStates | D.CanReach q r} := ⟨hq, DFA.CanReach.refl D q⟩
          rw [Set.ncard_sdiff_singleton_of_mem hmemq] at hle1
          omega
        have hset_fin : {v : List α | v.length ≤ L ∧ D.evalFrom q₂ v ∈ D.accept}.Finite :=
          (finite_list_length_le L).subset fun _ hv ↦ hv.1
        exact (Set.ncard_image_le hset_fin).trans (ih q₂ hcond.1 hcard_lt L)
      · simp [hslice_empty u a hcond]
    have hSfin : (S₁ ∪ ⋃ u ∈ hS₁fin.toFinset, ⋃ a : α, slice u a).Finite := by
      refine hS₁fin.union ((Finset.finite_toSet _).biUnion fun u _ ↦ Set.finite_iUnion fun a ↦ ?_)
      by_cases hcond : D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
          ¬ D.CanReach (D.step (D.evalFrom q u) a) q
      · rw [hslice_eq_of u a hcond]
        let T : Set (List α) :=
          {v : List α | v.length ≤ L ∧ D.evalFrom (D.step (D.evalFrom q u) a) v ∈ D.accept}
        exact ((finite_list_length_le L).subset (fun _ hv ↦ hv.1 : T ⊆ _)).image _
      · rw [hslice_empty u a hcond]
        exact Set.finite_empty
    have hle_union : S.ncard ≤
        S₁.ncard + (⋃ u ∈ hS₁fin.toFinset, ⋃ a : α, slice u a).ncard :=
      (Set.ncard_le_ncard hcov hSfin).trans (Set.ncard_union_le _ _)
    have hbi_le : (⋃ u ∈ hS₁fin.toFinset, ⋃ a : α, slice u a).ncard ≤
        ∑ _u ∈ hS₁fin.toFinset, ∑ _a : α, (Fintype.card α + 1) ^ k * (L + 1) ^ k := by
      refine (ncard_finset_biUnion_le hS₁fin.toFinset _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      have hi_le' : (⋃ a : α, slice u a).ncard ≤
          ∑ a ∈ (Finset.univ : Finset α), (slice u a).ncard := by
        simpa using ncard_finset_biUnion_le (Finset.univ : Finset α) (fun a ↦ slice u a)
      exact hi_le'.trans (Finset.sum_le_sum fun a _ ↦ hslice_le u hu a)
    have hsum_eval :
        (∑ _u ∈ hS₁fin.toFinset, ∑ _a : α, (Fintype.card α + 1) ^ k * (L + 1) ^ k) ≤
          (L + 1) * Fintype.card α * ((Fintype.card α + 1) ^ k * (L + 1) ^ k) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [(Set.ncard_eq_toFinset_card S₁ hS₁fin).symm]
      calc
        S₁.ncard * (Fintype.card α * ((Fintype.card α + 1) ^ k * (L + 1) ^ k))
            ≤ (L + 1) * (Fintype.card α * ((Fintype.card α + 1) ^ k * (L + 1) ^ k)) :=
          Nat.mul_le_mul_right _ hS₁card
        _ = (L + 1) * Fintype.card α * ((Fintype.card α + 1) ^ k * (L + 1) ^ k) := by ring
    have hS₁_le : S₁.ncard ≤ (Fintype.card α + 1) ^ k * (L + 1) ^ (k + 1) := by
      have h1 : 1 ≤ (Fintype.card α + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      have h2 : L + 1 ≤ (L + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (L + 1)
      calc
        S₁.ncard ≤ L + 1 := hS₁card
        _ ≤ (L + 1) ^ (k + 1) := h2
        _ = 1 * (L + 1) ^ (k + 1) := (one_mul _).symm
        _ ≤ (Fintype.card α + 1) ^ k * (L + 1) ^ (k + 1) := Nat.mul_le_mul_right _ h1
    calc
      S.ncard ≤ S₁.ncard + (L + 1) * Fintype.card α * ((Fintype.card α + 1) ^ k * (L + 1) ^ k) :=
        hle_union.trans (Nat.add_le_add_left (hbi_le.trans hsum_eval) _)
      _ ≤ (Fintype.card α + 1) ^ k * (L + 1) ^ (k + 1) +
            Fintype.card α * (Fintype.card α + 1) ^ k * (L + 1) ^ (k + 1) := by
        refine Nat.add_le_add hS₁_le (le_of_eq ?_)
        rw [pow_succ']
        ring
      _ = (Fintype.card α + 1) ^ (k + 1) * (L + 1) ^ (k + 1) := by
        rw [pow_succ']
        ring

/-- **Bell–Hare–Shallit polynomial census bound (Lemma 2.1–2.2).** If a finite-state `DFA` has no
cycle branching (`¬ D.HasCycleBranching`), then the number of accepted words of length at most `L`
is bounded by `C * (L + 1) ^ c` for some `C, c : ℕ`. -/
theorem card_accepts_length_le_poly [Fintype σ] [Finite α] {D : DFA α σ}
    (hnb : ¬ D.HasCycleBranching) :
    ∃ C c : ℕ, ∀ L : ℕ, {w : List α | w.length ≤ L ∧ w ∈ D.accepts}.ncard ≤ C * (L + 1) ^ c := by
  have := Fintype.ofFinite α
  by_cases hstart : D.start ∈ D.trimmedStates
  · refine ⟨(Fintype.card α + 1) ^ Fintype.card σ, Fintype.card σ, fun L ↦ ?_⟩
    have hcard : {r ∈ D.trimmedStates | D.CanReach D.start r}.ncard ≤ Fintype.card σ := by
      have hle := Set.ncard_le_ncard (Set.subset_univ {r ∈ D.trimmedStates | D.CanReach D.start r})
        Set.finite_univ
      simpa using hle
    have hbound :=
      card_evalFrom_accepts_le_of_not_hasCycleBranching hnb (Fintype.card σ) D.start hstart hcard L
    simpa [DFA.mem_accepts, DFA.eval] using hbound
  · refine ⟨0, 0, fun L ↦ ?_⟩
    have hemp : {w : List α | w.length ≤ L ∧ w ∈ D.accepts} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hw
      exact hstart ((D.mem_trimmedStates_iff).mpr ⟨⟨[], rfl⟩, ⟨w, hw⟩⟩)
    simp [hemp]

private lemma flatMap_ite_eq_inj {w₁ w₂ : List α} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    ∀ {x₁ x₂ : List Bool}, x₁.length = x₂.length →
      x₁.flatMap (fun b ↦ if b then w₁ else w₂) = x₂.flatMap (fun b ↦ if b then w₁ else w₂) →
      x₁ = x₂ := by
  intro x₁
  induction x₁ with
  | nil =>
    intro x₂ hxlen _
    cases x₂ with
    | nil => rfl
    | cons _ _ => simp at hxlen
  | cons b₁ t₁ ih =>
    intro x₂ hxlen heq
    cases x₂ with
    | nil => simp at hxlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hxlen
      simp only [List.flatMap_cons] at heq
      have hhead_len : (if b₁ then w₁ else w₂).length = (if b₂ then w₁ else w₂).length := by
        cases b₁ <;> cases b₂ <;> simp [hlen]
      obtain ⟨hb_eq, ht_eq⟩ := List.append_inj heq hhead_len
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp_all
      subst hb
      congr 1
      exact ih hxlen ht_eq

private lemma length_flatMap_ite {w₁ w₂ : List α} {M : ℕ}
    (hw₁ : w₁.length = M) (hw₂ : w₂.length = M) (x : List Bool) :
    (x.flatMap fun b ↦ if b then w₁ else w₂).length = x.length * M := by
  induction x with
  | nil => simp
  | cons b t ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.add_mul, one_mul]
    cases b <;> simp [hw₁, hw₂, add_comm]

private lemma evalFrom_flatMap_ite {D : DFA α σ} {q : σ} {w₁ w₂ : List α}
    (hw₁ : D.evalFrom q w₁ = q) (hw₂ : D.evalFrom q w₂ = q) (x : List Bool) :
    D.evalFrom q (x.flatMap fun b ↦ if b then w₁ else w₂) = q := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [List.flatMap_cons, D.evalFrom_of_append]
    have hstep : D.evalFrom q (if b then w₁ else w₂) = q := by
      cases b <;> simp [hw₁, hw₂]
    rw [hstep, ih]

/-- **Bell–Hare–Shallit exponential census lower bound (Lemma 2.1–2.2).** If a finite-state `DFA`
exhibits cycle branching (`D.HasCycleBranching`), then there exist words `pIn, pOut` and a positive
step `M > 0` such that at least `2 ^ r` accepted words have length
`pIn.length + r * M + pOut.length` for every `r : ℕ`. -/
theorem exists_pow_le_card_accepts_length_eq [Fintype σ] [Finite α] {D : DFA α σ}
    (hb : D.HasCycleBranching) :
    ∃ (pIn pOut : List α) (M : ℕ), 0 < M ∧
      ∀ r : ℕ, 2 ^ r ≤
        {w : List α | w.length = pIn.length + r * M + pOut.length ∧ w ∈ D.accepts}.ncard := by
  obtain ⟨q, hq, a₁, a₂, hne, p₁, p₂, _, _, hp₁, hp₂⟩ := hb
  obtain ⟨⟨pIn, hpIn⟩, ⟨pOut, hpOut⟩⟩ := (D.mem_trimmedStates_iff).mp hq
  let c₁ := a₁ :: p₁
  let c₂ := a₂ :: p₂
  let w₁ := c₁ ++ c₂
  let w₂ := c₂ ++ c₁
  let M := c₁.length + c₂.length
  refine ⟨pIn, pOut, M, by simp [M, c₁, c₂], fun r ↦ ?_⟩
  have hw₁_len : w₁.length = M := by simp [w₁, M]
  have hw₂_len : w₂.length = M := by simp [w₂, M, add_comm]
  have hw₁_ne : w₁ ≠ w₂ := by
    intro h
    have h0 := congrArg List.head? h
    simp only [w₁, w₂, c₁, c₂, List.cons_append, List.head?_cons, Option.some.injEq] at h0
    exact hne h0
  have hw₁_eval : D.evalFrom q w₁ = q := by
    rw [D.evalFrom_of_append]
    have hc₁ : D.evalFrom q c₁ = q := by simpa [c₁] using hp₁
    have hc₂ : D.evalFrom q c₂ = q := by simpa [c₂] using hp₂
    rw [hc₁, hc₂]
  have hw₂_eval : D.evalFrom q w₂ = q := by
    rw [D.evalFrom_of_append]
    have hc₁ : D.evalFrom q c₁ = q := by simpa [c₁] using hp₁
    have hc₂ : D.evalFrom q c₂ = q := by simpa [c₂] using hp₂
    rw [hc₂, hc₁]
  let enc : (Fin r → Bool) → List α :=
    fun f ↦ pIn ++ ((List.finRange r).map f).flatMap (fun b ↦ if b then w₁ else w₂) ++ pOut
  have henc_mem : ∀ f : Fin r → Bool,
      enc f ∈ {w : List α | w.length = pIn.length + r * M + pOut.length ∧ w ∈ D.accepts} := by
    intro f
    refine ⟨?_, ?_⟩
    · simp only [enc, List.length_append, length_flatMap_ite hw₁_len hw₂_len, List.length_map,
        List.length_finRange]
    · rw [DFA.mem_accepts, DFA.eval, D.evalFrom_of_append, D.evalFrom_of_append]
      have hin : D.evalFrom D.start pIn = q := hpIn
      rw [hin, evalFrom_flatMap_ite hw₁_eval hw₂_eval]
      exact hpOut
  have henc_inj : Function.Injective enc := by
    intro f₁ f₂ h
    have h1 : pIn ++ ((List.finRange r).map f₁).flatMap (fun b ↦ if b then w₁ else w₂) =
        pIn ++ ((List.finRange r).map f₂).flatMap (fun b ↦ if b then w₁ else w₂) :=
      (List.append_left_inj pOut).mp h
    have hmid : ((List.finRange r).map f₁).flatMap (fun b ↦ if b then w₁ else w₂) =
        ((List.finRange r).map f₂).flatMap (fun b ↦ if b then w₁ else w₂) :=
      (List.append_right_inj pIn).mp h1
    have hlist := flatMap_ite_eq_inj (hw₁_len.trans hw₂_len.symm) hw₁_ne (by simp) hmid
    funext i
    have hi := congrArg (fun l ↦ l[i.val]?) hlist
    simpa using hi
  have ht_fin : {w : List α | w.length = pIn.length + r * M + pOut.length ∧ w ∈ D.accepts}.Finite :=
    (finite_list_length_le (pIn.length + r * M + pOut.length)).subset fun _ hw ↦ le_of_eq hw.1
  have hcard := Set.ncard_le_ncard_of_injOn (s := Set.univ) enc (fun f _ ↦ henc_mem f)
    (fun f₁ _ f₂ _ h ↦ henc_inj h) ht_fin
  simpa using hcard

end TrimmedAndCycleBranching

end DFA

namespace TauCeti

section CanonicalDigitsDFA

/-- The 3-state `DFA` over `Fin b` accepting canonical most-significant-digit-first base-`b`
representations: `[]` and words `d :: rest` with `d.val ≠ 0`. -/
def canonicalDigitsDFA (b : ℕ) : DFA (Fin b) (Fin 3) where
  step q d := if q = 0 then (if d.val = 0 then 2 else 1) else q
  start := 0
  accept := {q | q ≠ 2}

/-- Definitional unfolding of `canonicalDigitsDFA`. -/
theorem canonicalDigitsDFA_def (b : ℕ) :
    canonicalDigitsDFA b =
      { step := fun q d ↦ if q = 0 then (if d.val = 0 then 2 else 1) else q
        start := 0
        accept := {q | q ≠ 2} } :=
  rfl

/-- Initial state of `canonicalDigitsDFA b`. -/
@[simp, grind =]
theorem canonicalDigitsDFA_start (b : ℕ) : (canonicalDigitsDFA b).start = 0 :=
  rfl

/-- Transition function of `canonicalDigitsDFA b`. -/
@[simp, grind =]
theorem canonicalDigitsDFA_step (b : ℕ) (q : Fin 3) (d : Fin b) :
    (canonicalDigitsDFA b).step q d = if q = 0 then (if d.val = 0 then 2 else 1) else q :=
  rfl

/-- Accepting state set of `canonicalDigitsDFA b`. -/
@[simp, grind =]
theorem canonicalDigitsDFA_accept (b : ℕ) : (canonicalDigitsDFA b).accept = {q | q ≠ 2} :=
  rfl

/-- Evaluating `canonicalDigitsDFA b` from state `1` stays in state `1`. -/
@[simp]
theorem canonicalDigitsDFA_evalFrom_one (b : ℕ) (w : List (Fin b)) :
    (canonicalDigitsDFA b).evalFrom 1 w = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

/-- Evaluating `canonicalDigitsDFA b` from state `2` stays in state `2`. -/
@[simp]
theorem canonicalDigitsDFA_evalFrom_two (b : ℕ) (w : List (Fin b)) :
    (canonicalDigitsDFA b).evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

/-- A word over `Fin b` is accepted by `canonicalDigitsDFA b` if and only if it is empty or begins
with a nonzero digit. -/
@[simp, grind =]
theorem mem_accepts_canonicalDigitsDFA_iff (b : ℕ) (w : List (Fin b)) :
    w ∈ (canonicalDigitsDFA b).accepts ↔ w = [] ∨ ∃ d rest, w = d :: rest ∧ d.val ≠ 0 := by
  cases w with
  | nil => simp [DFA.mem_accepts, DFA.eval]
  | cons d rest =>
    by_cases hd : d.val = 0
    · simp [DFA.mem_accepts, DFA.eval, hd]
    · simp [DFA.mem_accepts, DFA.eval, hd]

/-- Canonical most-significant-digit-first base-`b` word of `n : ℕ`. -/
def canonicalDigitsWord (b n : ℕ) [NeZero b] : List (Fin b) :=
  ((Nat.digits b n).map (Fin.ofNat b)).reverse

/-- Definitional unfolding of `canonicalDigitsWord`. -/
theorem canonicalDigitsWord_def (b n : ℕ) [NeZero b] :
    canonicalDigitsWord b n = ((Nat.digits b n).map (Fin.ofNat b)).reverse :=
  rfl

/-- The canonical base-`b` word of `0` is the empty word `[]`. -/
@[simp, grind =]
theorem canonicalDigitsWord_zero (b : ℕ) [NeZero b] : canonicalDigitsWord b 0 = [] := by
  simp [canonicalDigitsWord_def]

private lemma digits_getLast_ne_zero {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, (h : Nat.digits b n ≠ []) → (Nat.digits b n).getLast h ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hne
    have hn0 : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hne
    by_cases hlt : n < b
    · simp only [Nat.digits_of_lt b n hn0 hlt, List.getLast_singleton]
      exact hn0
    · have hdiv_pos : 0 < n / b := Nat.div_pos (Nat.not_lt.mp hlt) (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
      have hne_div : Nat.digits b (n / b) ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr hdiv_pos.ne'
      rw [Nat.digits_getLast n (by omega) hne hne_div]
      exact ih (n / b) hdiv_lt hne_div

/-- For `2 ≤ b`, every `canonicalDigitsWord b n` is accepted by `canonicalDigitsDFA b`. -/
theorem canonicalDigitsWord_mem_accepts {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    canonicalDigitsWord b n ∈ (canonicalDigitsDFA b).accepts := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hlast_ne : (Nat.digits b n).getLast hne ≠ 0 := digits_getLast_ne_zero hb n hne
    have hlast_lt : (Nat.digits b n).getLast hne < b :=
      Nat.digits_lt_base (by omega) (List.getLast_mem hne)
    rw [canonicalDigitsWord_def]
    have hmap_ne : (Nat.digits b n).map (Fin.ofNat b) ≠ [] := by simpa using hne
    let u := ((Nat.digits b n).map (Fin.ofNat b)).dropLast
    let d := ((Nat.digits b n).map (Fin.ofNat b)).getLast hmap_ne
    have hu : u ++ [d] = (Nat.digits b n).map (Fin.ofNat b) :=
      List.dropLast_append_getLast hmap_ne
    have hrev : ((Nat.digits b n).map (Fin.ofNat b)).reverse = d :: u.reverse := by
      rw [← hu, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hd_eq : d = Fin.ofNat b ((Nat.digits b n).getLast hne) := by
      simp [d, List.getLast_map]
    have hd_val : d.val ≠ 0 := by
      rw [hd_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hlast_lt]
      exact hlast_ne
    rw [hrev, mem_accepts_canonicalDigitsDFA_iff]
    exact Or.inr ⟨d, u.reverse, rfl, hd_val⟩

/-- Length of `canonicalDigitsWord b n` for `1 ≤ n` and `2 ≤ b`. -/
theorem length_canonicalDigitsWord_eq {b n : ℕ} [NeZero b] (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (canonicalDigitsWord b n).length = Nat.log b n + 1 := by
  rw [canonicalDigitsWord_def, List.length_reverse, List.length_map]
  have h1 : (Nat.digits b n).length ≤ Nat.log b n + 1 :=
    (Nat.digits_length_le_iff (by omega) n).mpr (Nat.lt_pow_succ_log_self (by omega) n)
  have h2 : Nat.log b n < (Nat.digits b n).length := by
    apply Nat.log_lt_of_lt_pow (by omega)
    exact Nat.lt_base_pow_length_digits (by omega)
  omega

/-- Length bound `(canonicalDigitsWord b n).length ≤ Nat.log b n + 1` for all `n : ℕ`. -/
theorem length_canonicalDigitsWord_le {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    (canonicalDigitsWord b n).length ≤ Nat.log b n + 1 := by
  rw [canonicalDigitsWord_def, List.length_reverse, List.length_map]
  exact (Nat.digits_length_le_iff (by omega) n).mpr (Nat.lt_pow_succ_log_self (by omega) n)

/-- Decoding `canonicalDigitsWord b n` recovers `n`. -/
@[simp, grind =]
theorem ofDigits_canonicalDigitsWord {b : ℕ} [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    Nat.ofDigits b ((canonicalDigitsWord b n).map Fin.val).reverse = n := by
  rw [canonicalDigitsWord_def, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits hb, Nat.ofDigits_digits]

/-- Re-encoding a word accepted by `canonicalDigitsDFA b` recovers the original word. -/
theorem canonicalDigitsWord_ofDigits {b : ℕ} [NeZero b] (hb : 2 ≤ b) {w : List (Fin b)}
    (hw : w ∈ (canonicalDigitsDFA b).accepts) :
    canonicalDigitsWord b (Nat.ofDigits b (w.map Fin.val).reverse) = w := by
  rw [mem_accepts_canonicalDigitsDFA_iff] at hw
  rcases hw with rfl | ⟨d, rest, rfl, hd⟩
  · simp
  · rw [canonicalDigitsWord_def]
    have hdigits : Nat.digits b (((d :: rest).map Fin.val).reverse |> Nat.ofDigits b) =
        ((d :: rest).map Fin.val).reverse := by
      refine Nat.digits_ofDigits b (by omega) _ (fun x hx ↦ ?_) (fun hne ↦ ?_)
      · rw [List.mem_reverse, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.isLt
      · simp only [List.map_cons, List.reverse_cons]
        rw [List.getLast_append_singleton]
        exact hd
    rw [hdigits, List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id (d :: rest)]
    exact List.map_congr_left fun x _ ↦ by simp [Fin.ofNat, Nat.mod_eq_of_lt x.isLt]

/-- Any word over `Fin b` encodes a natural number strictly smaller than `b ^ w.length`. -/
theorem ofDigits_reverse_lt_pow_length {b : ℕ} (hb : 2 ≤ b) (w : List (Fin b)) :
    Nat.ofDigits b (w.map Fin.val).reverse < b ^ w.length := by
  have hlt := Nat.ofDigits_lt_base_pow_length (b := b) (l := (w.map Fin.val).reverse) (by omega)
    (fun x hx ↦ by
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.isLt)
  simpa using hlt

/-- Any word accepted by `canonicalDigitsDFA b` (`2 ≤ b`) representing `n` has length at most
`Nat.log b n + 1`. -/
theorem length_le_log_add_one_of_mem_canonicalDigitsDFA {b : ℕ} (hb : 2 ≤ b)
    {w : List (Fin b)} (hw : w ∈ (canonicalDigitsDFA b).accepts)
    {n : ℕ} (hn : Nat.ofDigits b (w.map Fin.val).reverse = n) :
    w.length ≤ Nat.log b n + 1 := by
  have : NeZero b := ⟨by omega⟩
  rw [← canonicalDigitsWord_ofDigits hb hw, hn]
  exact length_canonicalDigitsWord_le hb n

/-- Equivalence between `ℕ` and the canonical base-`b` representation language
`{w : List (Fin b) // w ∈ (canonicalDigitsDFA b).accepts}` for `2 ≤ b`. -/
def canonicalDigitsEquiv (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    ℕ ≃ {w : List (Fin b) // w ∈ (canonicalDigitsDFA b).accepts} where
  toFun n := ⟨canonicalDigitsWord b n, canonicalDigitsWord_mem_accepts hb n⟩
  invFun w := Nat.ofDigits b (w.val.map Fin.val).reverse
  left_inv n := ofDigits_canonicalDigitsWord hb n
  right_inv w := Subtype.ext (canonicalDigitsWord_ofDigits hb w.property)

/-- Evaluation of `canonicalDigitsEquiv` in the forward direction. -/
@[simp, grind =]
theorem canonicalDigitsEquiv_apply (b : ℕ) [NeZero b] (hb : 2 ≤ b) (n : ℕ) :
    (canonicalDigitsEquiv b hb n : List (Fin b)) = canonicalDigitsWord b n :=
  rfl

/-- Evaluation of `canonicalDigitsEquiv.symm`. -/
@[simp, grind =]
theorem canonicalDigitsEquiv_symm_apply (b : ℕ) [NeZero b] (hb : 2 ≤ b)
    (w : {w : List (Fin b) // w ∈ (canonicalDigitsDFA b).accepts}) :
    (canonicalDigitsEquiv b hb).symm w = Nat.ofDigits b (w.val.map Fin.val).reverse :=
  rfl

end CanonicalDigitsDFA

section SparseDichotomy

/-- A finite-state Boolean `DFAO` over `Fin b` (reading most significant digit first) is sparse if
the product `DFA` `(M.toDFA {true}).prodInter (canonicalDigitsDFA b)` has no cycle branching. -/
def DFAO.IsSparse {b : ℕ} {σ : Type*} [Fintype σ] (M : DFAO (Fin b) σ Bool) : Prop :=
  ¬ ((M.toDFA {true}).prodInter (canonicalDigitsDFA b)).HasCycleBranching

/-- Definitional unfolding of `TauCeti.DFAO.IsSparse`. -/
theorem DFAO.isSparse_def {b : ℕ} {σ : Type*} [Fintype σ] (M : DFAO (Fin b) σ Bool) :
    M.IsSparse = ¬ ((M.toDFA {true}).prodInter (canonicalDigitsDFA b)).HasCycleBranching :=
  rfl

/-- Characterization of `TauCeti.DFAO.IsSparse`. -/
theorem DFAO.isSparse_iff {b : ℕ} {σ : Type*} [Fintype σ] (M : DFAO (Fin b) σ Bool) :
    M.IsSparse ↔ ¬ ((M.toDFA {true}).prodInter (canonicalDigitsDFA b)).HasCycleBranching :=
  Iff.rfl

/-- Computable decision procedure for `TauCeti.DFAO.IsSparse` on finite-state Boolean `DFAO`s
with decidable equality on states (in particular on `M : DFAO (Fin b) (Fin m) Bool`). -/
instance DFAO.instDecidableIsSparse {b : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : DFAO (Fin b) σ Bool) : Decidable M.IsSparse :=
  let M' : DFA (Fin b) σ :=
    { step := M.step
      start := M.start
      accept := {q | M.output q = true} }
  let decToDFA : DecidablePred (· ∈ M'.accept) :=
    fun q ↦ inferInstanceAs (Decidable (M.output q = true))
  let decCanon : DecidablePred (· ∈ (canonicalDigitsDFA b).accept) :=
    fun q ↦ inferInstanceAs (Decidable (q ≠ 2))
  let decProd : DecidablePred (· ∈ (M'.prodInter (canonicalDigitsDFA b)).accept) :=
    @DFA.instDecidableProdInterAccept (Fin b) σ (Fin 3)
      M' (canonicalDigitsDFA b) decToDFA decCanon
  let instNot : Decidable (¬ (M'.prodInter (canonicalDigitsDFA b)).HasCycleBranching) :=
    @instDecidableNot _
      (@DFA.instDecidableHasCycleBranching (Fin b) (σ × Fin 3) _ _ _ _
        (M'.prodInter (canonicalDigitsDFA b)) decProd)
  @decidable_of_iff
    M.IsSparse
    (¬ (M'.prodInter (canonicalDigitsDFA b)).HasCycleBranching)
    (by
      have hM : M' = M.toDFA {true} :=
        DFA.ext (M.toDFA_step _).symm (M.toDFA_start _).symm (by
          ext q
          rw [DFAO.toDFA_accept]
          rfl)
      rw [M.isSparse_def, ← hM])
    instNot

/-- **Sparse automatic census upper bound (Bell–Hare–Shallit Lemma 2.3, sparse side).** If a
finite-state Boolean `DFAO` `M` over `Fin b` (`2 ≤ b`) satisfies `M.IsSparse`, then the counting
function of its MSD-first accepted natural numbers is `O((Real.log n) ^ c)` for some `c : ℕ`. -/
theorem DFAO.IsSparse.isBigO_natCount {b : ℕ} {σ : Type*} [Fintype σ] [NeZero b]
    (hb : 2 ≤ b) {M : DFAO (Fin b) σ Bool} (hM : M.IsSparse) :
    ∃ c : ℕ,
      (fun n : ℕ ↦ ({n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) =
        true}.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c := by
  let D := (M.toDFA {true}).prodInter (canonicalDigitsDFA b)
  obtain ⟨C, c, hpoly⟩ := DFA.card_accepts_length_le_poly (D := D) hM
  refine ⟨c, Asymptotics.IsBigO.of_bound ((C : ℝ) * (3 / Real.log b) ^ c) ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨b, fun n hn ↦ ?_⟩
  let F : Set ℕ := {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}
  let L := Nat.log b n + 1
  have hfin : {w : List (Fin b) | w.length ≤ L ∧ w ∈ D.accepts}.Finite :=
    (finite_list_length_le L).subset fun _ hw ↦ hw.1
  have hnat : F.natCount n ≤ C * (L + 1) ^ c := by
    rw [Set.natCount_def]
    have hinj : Set.ncard (F ∩ Set.Iic n) ≤
        {w : List (Fin b) | w.length ≤ L ∧ w ∈ D.accepts}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun k ↦ canonicalDigitsWord b k) ?_ ?_ hfin
      · intro k hk
        refine ⟨?_, ?_⟩
        · exact (length_canonicalDigitsWord_le hb k).trans
            (Nat.add_le_add_right (Nat.log_mono_right hk.2) 1)
        · rw [DFA.mem_prodInter_accepts_iff, DFAO.mem_accepts_toDFA, Set.mem_singleton_iff]
          exact ⟨hk.1, canonicalDigitsWord_mem_accepts hb k⟩
      · intro k₁ _ k₂ _ hk
        have := congrArg (fun w ↦ Nat.ofDigits b (w.map Fin.val).reverse) hk
        simpa [ofDigits_canonicalDigitsWord hb] using this
    exact hinj.trans (hpoly L)
  have hb_gt_one : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb_gt_one
  have hn_pos : 0 < n := by omega
  have hpow_le : (b : ℝ) ^ Nat.log b n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self b hn_pos.ne'
  have hlog_nat : (Nat.log b n : ℝ) * Real.log b ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h
  have hlog_nat_le : (Nat.log b n : ℝ) ≤ Real.log n / Real.log b :=
    (le_div_iff₀ hlogb_pos).mpr hlog_nat
  have hnatlog_ge_one : 1 ≤ Nat.log b n := Nat.log_pos (by omega) hn
  have hL_le : (L + 1 : ℝ) ≤ (3 / Real.log b) * Real.log n := by
    have h1 : (L + 1 : ℝ) = (Nat.log b n : ℝ) + 2 := by
      simp [L]
      ring
    have h2 : (Nat.log b n : ℝ) + 2 ≤ 3 * (Nat.log b n : ℝ) := by
      have : (1 : ℝ) ≤ Nat.log b n := by exact_mod_cast hnatlog_ge_one
      linarith
    have h3 : 3 * (Nat.log b n : ℝ) ≤ (3 / Real.log b) * Real.log n := by
      calc
        3 * (Nat.log b n : ℝ) ≤ 3 * (Real.log n / Real.log b) := by gcongr
        _ = (3 / Real.log b) * Real.log n := by ring
    exact h1 ▸ h2.trans h3
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hnorm_lhs : ‖(F.natCount n : ℝ)‖ = (F.natCount n : ℝ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnorm_rhs : ‖(Real.log n) ^ c‖ = (Real.log n) ^ c := by
    rw [Real.norm_of_nonneg (pow_nonneg hlogn_nonneg c)]
  rw [hnorm_lhs, hnorm_rhs]
  have hcast : (F.natCount n : ℝ) ≤ (C : ℝ) * ((L + 1 : ℝ)) ^ c := by
    exact_mod_cast hnat
  calc
    (F.natCount n : ℝ) ≤ (C : ℝ) * ((L + 1 : ℝ)) ^ c := hcast
    _ ≤ (C : ℝ) * ((3 / Real.log b) * Real.log n) ^ c := by
      gcongr
    _ = (C : ℝ) * (3 / Real.log b) ^ c * (Real.log n) ^ c := by
      rw [mul_pow]
      ring

/-- **Dense automatic census lower bound (Bell–Hare–Shallit Lemma 2.3, dense side).** If a
finite-state Boolean `DFAO` `M` over `Fin b` (`2 ≤ b`) satisfies `¬ M.IsSparse`, then there exists
`d > 0` such that `(n : ℝ) ^ d` is bounded above by the counting function infinitely often. -/
theorem DFAO.frequently_rpow_le_natCount_of_not_isSparse {b : ℕ} {σ : Type*} [Fintype σ]
    [NeZero b] (hb : 2 ≤ b) {M : DFAO (Fin b) σ Bool} (hM : ¬ M.IsSparse) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ d ≤
        ({n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) =
          true}.natCount n : ℝ) := by
  let D := (M.toDFA {true}).prodInter (canonicalDigitsDFA b)
  have hcb : D.HasCycleBranching := not_not.mp hM
  obtain ⟨pIn, pOut, M₀, hM₀, hpow⟩ := DFA.exists_pow_le_card_accepts_length_eq hcb
  let B : ℝ := (b : ℝ) ^ (M₀ + 1)
  have hB_gt_one : 1 < B := by
    have hnat : 1 < b ^ (M₀ + 1) := one_lt_pow₀ (by omega : 1 < b) (by omega)
    dsimp only [B]
    exact_mod_cast hnat
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt_one
  let d : ℝ := Real.log 2 / Real.log B
  have hd_pos : 0 < d := div_pos (Real.log_pos one_lt_two) hlogB_pos
  refine ⟨d, hd_pos, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  let r := max N (pIn.length + pOut.length)
  let L := pIn.length + r * M₀ + pOut.length
  let n := b ^ L
  have hr_ge_N : N ≤ r := le_max_left _ _
  have hr_ge_len : pIn.length + pOut.length ≤ r := le_max_right _ _
  have hL_ge_N : N ≤ L := by
    have : r ≤ r * M₀ := Nat.le_mul_of_pos_right r hM₀
    omega
  have hn_ge_N : N ≤ n := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ b ^ L := Nat.pow_le_pow_left hb L
    omega
  have hL_le : L ≤ r * (M₀ + 1) := by
    calc
      L = r * M₀ + (pIn.length + pOut.length) := by ring
      _ ≤ r * M₀ + r := Nat.add_le_add_left hr_ge_len _
      _ = r * (M₀ + 1) := by ring
  let F : Set ℕ := {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}
  have h2r_le : 2 ^ r ≤ F.natCount n := by
    refine (hpow r).trans ?_
    rw [Set.natCount_def]
    refine Set.ncard_le_ncard_of_injOn
      (fun w ↦ Nat.ofDigits b (w.map Fin.val).reverse) ?_ ?_
      ((Set.finite_Iic n).subset Set.inter_subset_right)
    · intro w hw
      have hw_acc : w ∈ (canonicalDigitsDFA b).accepts :=
        ((DFA.mem_prodInter_accepts_iff _ _ w).mp hw.2).2
      have hw_dfao : w ∈ (M.toDFA {true}).accepts :=
        ((DFA.mem_prodInter_accepts_iff _ _ w).mp hw.2).1
      have hre : canonicalDigitsWord b (Nat.ofDigits b (w.map Fin.val).reverse) = w :=
        canonicalDigitsWord_ofDigits hb hw_acc
      refine ⟨?_, ?_⟩
      · rw [Set.mem_ofPred_eq, ← canonicalDigitsWord_def, hre]
        simpa [DFAO.mem_accepts_toDFA] using hw_dfao
      · exact (ofDigits_reverse_lt_pow_length hb w).le.trans (by rw [hw.1])
    · intro w₁ hw₁ w₂ hw₂ heq
      dsimp only at heq
      have h₁ := canonicalDigitsWord_ofDigits hb ((DFA.mem_prodInter_accepts_iff _ _ w₁).mp hw₁.2).2
      have h₂ := canonicalDigitsWord_ofDigits hb ((DFA.mem_prodInter_accepts_iff _ _ w₂).mp hw₂.2).2
      calc
        w₁ = canonicalDigitsWord b (Nat.ofDigits b (w₁.map Fin.val).reverse) := h₁.symm
        _ = canonicalDigitsWord b (Nat.ofDigits b (w₂.map Fin.val).reverse) := by rw [heq]
        _ = w₂ := h₂
  have hn_le_Br : (n : ℝ) ≤ B ^ r := by
    have hnat : b ^ L ≤ (b ^ (M₀ + 1)) ^ r := by
      rw [← pow_mul, mul_comm (M₀ + 1) r]
      exact Nat.pow_le_pow_right (by omega) hL_le
    dsimp only [n, B]
    exact_mod_cast hnat
  have hrpow_le : (n : ℝ) ^ d ≤ (2 : ℝ) ^ r := by
    have h1 : (n : ℝ) ^ d ≤ (B ^ r) ^ d :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_Br hd_pos.le
    have h2 : (B ^ r) ^ d = (B ^ d) ^ r := by
      rw [← Real.rpow_natCast B r, ← Real.rpow_natCast (B ^ d) r,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    have hBd : B ^ d = 2 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have : Real.log B * d = Real.log 2 := by
        simp [d]
        field_simp
      rw [this, Real.exp_log two_pos]
    rw [h2, hBd] at h1
    exact h1
  have h2r_cast : (2 : ℝ) ^ r ≤ (F.natCount n : ℝ) := by exact_mod_cast h2r_le
  exact ⟨n, hn_ge_N, hrpow_le.trans h2r_cast⟩

/-- **Bell–Hare–Shallit sparse-vs-exponential census dichotomy for automatic sets (Lemma 2.3).**
For any base `b ≥ 2` and any `b`-automatic subset `F ⊆ ℕ`, either `F.natCount n` is
`O((Real.log n) ^ c)` for some `c : ℕ`, or there exists `d > 0` such that
`(n : ℝ) ^ d ≤ F.natCount n` infinitely often. -/
theorem IsAutomatic.natCount_dichotomy {b : ℕ} [NeZero b] (hb : 2 ≤ b) {F : Set ℕ}
    [DecidablePred (· ∈ F)] (hF : IsAutomatic b fun n ↦ decide (n ∈ F)) :
    (∃ c : ℕ, (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) ∨
    (∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d ≤ (F.natCount n : ℝ)) := by
  classical
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff_exists_dfao_reverse.mp hF
  have hset : {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true} = F := by
    ext n
    rw [Set.mem_ofPred_eq, ← hM n, decide_eq_true_eq]
  by_cases hsp : M.IsSparse
  · left
    simpa [hset] using hsp.isBigO_natCount hb
  · right
    simpa [hset] using DFAO.frequently_rpow_le_natCount_of_not_isSparse hb hsp

end SparseDichotomy

section Witnesses

/-- Computable decidable membership in `{m : ℕ | ∃ k : ℕ, m = 2 ^ k}`. -/
instance instDecidablePredExistsEqPowTwo :
    DecidablePred (fun n : ℕ ↦ ∃ k : ℕ, n = 2 ^ k) :=
  fun n ↦ decidable_of_iff (∃ k ∈ Finset.range (n + 1), n = 2 ^ k)
    ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦
      ⟨k, Finset.mem_range.mpr (by
        have := Nat.lt_two_pow_self (n := k)
        omega), hk⟩⟩

/-- Binary MSD-first `DFAO` recognizing the powers of `2`, `{2 ^ k | k : ℕ}`. -/
def powTwoMsdDFAO : DFAO (Fin 2) (Fin 3) Bool where
  step q d :=
    if q = 0 then (if d = 1 then 1 else 2)
    else if q = 1 then (if d = 0 then 1 else 2)
    else 2
  start := 0
  output q := q == 1

/-- Definitional unfolding of `powTwoMsdDFAO`. -/
theorem powTwoMsdDFAO_def :
    powTwoMsdDFAO =
      { step := fun q d ↦
          if q = 0 then (if d = 1 then 1 else 2)
          else if q = 1 then (if d = 0 then 1 else 2)
          else 2
        start := 0
        output := fun q ↦ q == 1 } :=
  rfl

/-- Initial state of `powTwoMsdDFAO`. -/
@[simp, grind =]
theorem powTwoMsdDFAO_start : powTwoMsdDFAO.start = 0 := rfl

/-- Transition function of `powTwoMsdDFAO`. -/
@[simp, grind =]
theorem powTwoMsdDFAO_step (q : Fin 3) (d : Fin 2) :
    powTwoMsdDFAO.step q d =
      if q = 0 then (if d = 1 then 1 else 2)
      else if q = 1 then (if d = 0 then 1 else 2)
      else 2 := rfl

/-- Output function of `powTwoMsdDFAO`. -/
@[simp, grind =]
theorem powTwoMsdDFAO_output (q : Fin 3) : powTwoMsdDFAO.output q = (q == 1) := rfl

private lemma powTwoMsdDFAO_evalFrom_two (w : List (Fin 2)) :
    powTwoMsdDFAO.evalFrom 2 w = 2 := by
  induction w with
  | nil => exact DFAO.evalFrom_nil _ _
  | cons a w ih =>
    rw [DFAO.evalFrom_cons]
    have hstep : powTwoMsdDFAO.step 2 a = 2 := by simp
    simpa [hstep] using ih

private lemma powTwoMsdDFAO_evalFrom_one_iff (w : List (Fin 2)) :
    powTwoMsdDFAO.evalFrom 1 w = 1 ↔ ∀ d ∈ w, d = 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    fin_cases a
    · simp [DFAO.evalFrom_cons, ih]
    · simp [DFAO.evalFrom_cons, powTwoMsdDFAO_evalFrom_two]

private lemma list_nat_sum_pos_of_one_mem : ∀ l : List ℕ, 1 ∈ l → 0 < l.sum
  | [], h => absurd h (by simp)
  | a :: t, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := list_nat_sum_pos_of_one_mem t ht
      simp only [List.sum_cons]; omega

/-- The automaton `powTwoMsdDFAO` computes `decide (∃ k : ℕ, n = 2 ^ k)` on canonical binary
digits read most significant digit first. -/
theorem powTwoMsdDFAO_eval_eq (n : ℕ) :
    powTwoMsdDFAO.output (powTwoMsdDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) =
      decide (∃ k : ℕ, n = 2 ^ k) := by
  have heq : ∀ w ∈ (canonicalDigitsDFA 2).accepts,
      powTwoMsdDFAO.output (powTwoMsdDFAO.eval w) = true ↔
        ∃ k : ℕ, Nat.ofDigits 2 (w.map Fin.val).reverse = 2 ^ k := by
    intro w hw
    rw [mem_accepts_canonicalDigitsDFA_iff] at hw
    rcases hw with rfl | ⟨d, rest, rfl, hd⟩
    · simp only [DFAO.eval_nil, powTwoMsdDFAO_start, powTwoMsdDFAO_output, List.map_nil,
        List.reverse_nil, Nat.ofDigits_nil]
      constructor
      · intro h; simp at h
      · rintro ⟨k, hk⟩; exact absurd hk (by positivity)
    · have hd1 : d = 1 := by fin_cases d <;> simp_all
      subst hd1
      have hstep0 : powTwoMsdDFAO.step 0 1 = 1 := by simp
      rw [DFAO.eval_cons, powTwoMsdDFAO_start, hstep0, powTwoMsdDFAO_output, beq_iff_eq,
        powTwoMsdDFAO_evalFrom_one_iff]
      constructor
      · intro hzero
        refine ⟨rest.length, ?_⟩
        have hrest_val : (rest.map Fin.val).reverse = List.replicate rest.length 0 := by
          refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
          rw [List.mem_reverse, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          simp [hzero y hy]
        simp [hrest_val, Nat.ofDigits_append, Nat.ofDigits_replicate_zero]
      · rintro ⟨k, hk⟩
        have hk_lt : Nat.ofDigits 2 (rest.map Fin.val).reverse < 2 ^ rest.length :=
          ofDigits_reverse_lt_pow_length (by omega) rest
        have heval : Nat.ofDigits 2 ((1 :: rest).map Fin.val).reverse =
            Nat.ofDigits 2 (rest.map Fin.val).reverse + 2 ^ rest.length := by
          simp [Nat.ofDigits_append]
        have hk_eq : k = rest.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : 2 ^ (k + 1) ≤ 2 ^ rest.length := Nat.pow_le_pow_right (by omega) hlt
            have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          · have h2 : 2 ^ k < 2 ^ (rest.length + 1) := by
              rw [← hk, heval]
              omega
            have : k < rest.length + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
            omega
        subst hk_eq
        have hzero : Nat.ofDigits 2 (rest.map Fin.val).reverse = 0 := by omega
        intro y hy
        by_contra hy0
        have hy1 : y = 1 := by fin_cases y <;> simp_all
        subst hy1
        have hmem : 1 ∈ (rest.map Fin.val).reverse :=
          List.mem_reverse.mpr (List.mem_map.mpr ⟨1, hy, rfl⟩)
        have hpos : 0 < Nat.ofDigits 2 (rest.map Fin.val).reverse :=
          (list_nat_sum_pos_of_one_mem _ hmem).trans_le (Nat.sum_le_ofDigits _ (by omega))
        omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have h1 := heq (canonicalDigitsWord 2 n) (canonicalDigitsWord_mem_accepts (by omega) n)
  rw [ofDigits_canonicalDigitsWord (by omega : 2 ≤ 2) n] at h1
  simpa [canonicalDigitsWord_def] using h1

/-- Positive computable sparsity witness: `powTwoMsdDFAO.IsSparse` holds by `decide`. -/
theorem isSparse_powTwoMsdDFAO : powTwoMsdDFAO.IsSparse := by
  decide

/-- The set `{2 ^ k | k : ℕ}` is `2`-automatic. -/
theorem isAutomatic_powTwoSet :
    IsAutomatic 2 fun n : ℕ ↦ decide (n ∈ {m : ℕ | ∃ k : ℕ, m = 2 ^ k}) := by
  refine isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 3, inferInstance, powTwoMsdDFAO, fun n ↦ ?_⟩
  simpa using (powTwoMsdDFAO_eval_eq n).symm

/-- The counting function of `{2 ^ k | k : ℕ}` is `O((Real.log n) ^ c)` for some `c : ℕ`. -/
theorem isBigO_log_natCount_powTwoSet :
    ∃ c : ℕ, (fun n : ℕ ↦ ({m : ℕ | ∃ k : ℕ, m = 2 ^ k}.natCount n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (Real.log n) ^ c := by
  have hsp := isSparse_powTwoMsdDFAO.isBigO_natCount (by omega : 2 ≤ 2)
  have hset : {n | powTwoMsdDFAO.output (powTwoMsdDFAO.eval
      ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = true} = {m : ℕ | ∃ k : ℕ, m = 2 ^ k} := by
    ext n
    rw [Set.mem_ofPred_eq, powTwoMsdDFAO_eval_eq, decide_eq_true_eq]
    rfl
  rwa [hset] at hsp

/-- Binary MSD-first `DFAO` recognizing `{n : ℕ | Even n}`. -/
def evenMsdDFAO : DFAO (Fin 2) (Fin 2) Bool where
  step _ d := d
  start := 0
  output q := q == 0

/-- Definitional unfolding of `evenMsdDFAO`. -/
theorem evenMsdDFAO_def :
    evenMsdDFAO =
      { step := fun _ d ↦ d
        start := 0
        output := fun q ↦ q == 0 } :=
  rfl

/-- Initial state of `evenMsdDFAO`. -/
@[simp, grind =]
theorem evenMsdDFAO_start : evenMsdDFAO.start = 0 := rfl

/-- Transition function of `evenMsdDFAO`. -/
@[simp, grind =]
theorem evenMsdDFAO_step (q d : Fin 2) : evenMsdDFAO.step q d = d := rfl

/-- Output function of `evenMsdDFAO`. -/
@[simp, grind =]
theorem evenMsdDFAO_output (q : Fin 2) : evenMsdDFAO.output q = (q == 0) := rfl

private lemma evenMsdDFAO_eval_append_singleton (w : List (Fin 2)) (d : Fin 2) :
    evenMsdDFAO.eval (w ++ [d]) = d := by
  simp [DFAO.eval_append_singleton]

/-- The automaton `evenMsdDFAO` computes `decide (Even n)` on canonical binary digits read most
significant digit first. -/
theorem evenMsdDFAO_eval_eq (n : ℕ) :
    evenMsdDFAO.output (evenMsdDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) =
      decide (Even n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hdigits : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
      Nat.digits_eq_cons_digits_div (by omega) hn
    have hrev : ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse =
        ((Nat.digits 2 (n / 2)).map (Fin.ofNat 2)).reverse ++ [Fin.ofNat 2 (n % 2)] := by
      rw [hdigits, List.map_cons, List.reverse_cons]
    rw [hrev, evenMsdDFAO_eval_append_singleton, evenMsdDFAO_output]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, Nat.even_iff]
    simp [Fin.ext_iff]

/-- Negative computable sparsity witness: `¬ evenMsdDFAO.IsSparse` holds by `decide`. -/
theorem not_isSparse_evenMsdDFAO : ¬ evenMsdDFAO.IsSparse := by
  decide

/-- The set `{n : ℕ | Even n}` is `2`-automatic. -/
theorem isAutomatic_evenSet :
    IsAutomatic 2 fun n : ℕ ↦ decide (n ∈ {m : ℕ | Even m}) := by
  refine isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 2, inferInstance, evenMsdDFAO, fun n ↦ ?_⟩
  simpa using (evenMsdDFAO_eval_eq n).symm

/-- The counting function of `{n : ℕ | Even n}` dominates `(n : ℝ) ^ d` infinitely often for some
`d > 0`. -/
theorem frequently_rpow_le_natCount_evenSet :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ d ≤ ({m : ℕ | Even m}.natCount n : ℝ) := by
  have hd := DFAO.frequently_rpow_le_natCount_of_not_isSparse (by omega : 2 ≤ 2)
    not_isSparse_evenMsdDFAO
  have hset : {n | evenMsdDFAO.output (evenMsdDFAO.eval
      ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = true} = {m : ℕ | Even m} := by
    ext n
    rw [Set.mem_ofPred_eq, evenMsdDFAO_eval_eq, decide_eq_true_eq]
    rfl
  rwa [hset] at hd

end Witnesses

end TauCeti

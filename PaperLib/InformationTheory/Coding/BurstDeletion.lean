module

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import PaperLib.Combinatorics.Words.RunLength
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burst Deletion Channels, Schoeny `(2, 1)`-Burst Codes, and Run-Length-Limited Bounds

This module develops coding-theory infrastructure for localized `(t, s)`-burst edit channels,
Schoeny et al.'s `(2, 1)`-burst-correcting Varshamov–Tenengolts code, and binary RLL codes
under standard Lean axioms: `(t, s)`-burst edits, error balls, and single-deletion bridges
(`burstEdit`, `burstBall`, `IsBurstCorrecting`), interval-localized `(2, 1)`-burst uniqueness and
`schoenyTwoOneBurstCode`, binary RLL codes (`rllCode`) with `two_pow_sub_one_le_card_rllCode`, and
concrete non-vacuity and sharpness witnesses.

## References

* Ziyang Lu, Yiwei Zhang, *t-Deletion-s-Insertion-Burst Correcting Codes*, arXiv:2201.10259
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory.Coding

/-! ### `(t, s)`-burst edits, error balls, and single-deletion bridges -/

/-- Apply a `(t, s)`-burst edit to `x : Fin n → α` starting at position `i`: when `i + t ≤ n`,
replace `x[i .. i + t - 1]` with `y : Fin s → α`, keeping `x[0 .. i - 1]` and
`x[i + t .. n - 1]`. -/
def burstEdit {n t s : ℕ} {α : Type*} (x : Fin n → α) (i : ℕ) (y : Fin s → α) :
    Fin (n - t + s) → α := fun j ↦
  have hj : j.val < n - t + s := j.isLt
  if hi : i + t ≤ n then
    if hlt : j.val < i then x ⟨j.val, by omega⟩
    else if hmid : j.val < i + s then y ⟨j.val - i, by omega⟩ else x ⟨j.val + t - s, by omega⟩
  else if h0 : 0 < s then y ⟨0, h0⟩ else x ⟨0, by omega⟩

theorem burstEdit_def {n t s : ℕ} {α : Type*} (x : Fin n → α) (i : ℕ) (y : Fin s → α) :
    burstEdit x i y = fun (j : Fin (n - t + s)) ↦
      have hj : j.val < n - t + s := j.isLt
      if hi : i + t ≤ n then
        if hlt : j.val < i then x ⟨j.val, by omega⟩
        else if hmid : j.val < i + s then y ⟨j.val - i, by omega⟩ else x ⟨j.val + t - s, by omega⟩
      else if h0 : 0 < s then y ⟨0, h0⟩ else x ⟨0, by omega⟩ := by
  unfold burstEdit; rfl

theorem burstEdit_apply_lt {n t s : ℕ} {α : Type*} (x : Fin n → α) (i : ℕ) (y : Fin s → α)
    (hi : i + t ≤ n) {j : Fin (n - t + s)} (hj : j.val < i) :
    burstEdit x i y j = x ⟨j.val, by omega⟩ := by
  rw [burstEdit_def]; simp only [hi, ↓reduceDIte, hj]

theorem burstEdit_apply_mid {n t s : ℕ} {α : Type*} (x : Fin n → α) (i : ℕ) (y : Fin s → α)
    (hi : i + t ≤ n) {j : Fin (n - t + s)} (hlo : i ≤ j.val) (hhi : j.val < i + s) :
    burstEdit x i y j = y ⟨j.val - i, by omega⟩ := by
  rw [burstEdit_def]; simp only [hi, ↓reduceDIte, show ¬ (j.val < i) by omega, hhi]

theorem burstEdit_apply_ge {n t s : ℕ} {α : Type*} (x : Fin n → α) (i : ℕ) (y : Fin s → α)
    (hi : i + t ≤ n) {j : Fin (n - t + s)} (hj : i + s ≤ j.val) :
    burstEdit x i y j = x ⟨j.val + t - s, by omega⟩ := by
  rw [burstEdit_def]
  simp only [hi, ↓reduceDIte, show ¬ (j.val < i) by omega, show ¬ (j.val < i + s) by omega]

theorem burstEdit_elim0_apply_lt {n t : ℕ} {α : Type*} (x : Fin n → α) {i : ℕ}
    (hi : i + t ≤ n) {j : Fin (n - t)} (hj : j.val < i) :
    burstEdit x i (Fin.elim0 : Fin 0 → α) j = x ⟨j.val, by omega⟩ :=
  burstEdit_apply_lt x i Fin.elim0 hi hj

theorem burstEdit_elim0_apply_ge {n t : ℕ} {α : Type*} (x : Fin n → α) {i : ℕ}
    (hi : i + t ≤ n) {j : Fin (n - t)} (hj : i ≤ j.val) :
    burstEdit x i (Fin.elim0 : Fin 0 → α) j = x ⟨j.val + t, by omega⟩ := by
  simpa using burstEdit_apply_ge x i Fin.elim0 hi (j := j) (by omega)

@[simp]
theorem burstEdit_one_zero_eq_deleteAt {n : ℕ} {α : Type*} (x : Fin n → α) (d : Fin n) :
    burstEdit (t := 1) x d.val (Fin.elim0 : Fin 0 → α) = TauCeti.deleteAt x d := by
  ext j; rw [TauCeti.deleteAt_apply]
  rcases lt_or_ge j.val d.val with hj | hj
  · rw [burstEdit_elim0_apply_lt x d.isLt hj]; congr 1; ext; exact (Fin.deleteIdx_of_lt hj).symm
  · rw [burstEdit_elim0_apply_ge x d.isLt hj]; congr 1; ext; exact (Fin.deleteIdx_of_ge hj).symm

/-- The `(t, s)`-burst error ball of `x : Fin n → α`. -/
def burstBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (x : Fin n → α) (t s : ℕ) :
    Finset (Fin (n - t + s) → α) :=
  ((Finset.range (n + 1)).filter (fun i ↦ i + t ≤ n)).biUnion fun i ↦
    Finset.univ.image (fun y : Fin s → α ↦ burstEdit x i y)

theorem burstBall_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (x : Fin n → α)
    (t s : ℕ) :
    burstBall x t s = ((Finset.range (n + 1)).filter (fun i ↦ i + t ≤ n)).biUnion fun i ↦
      Finset.univ.image (fun y : Fin s → α ↦ burstEdit x i y) := by
  unfold burstBall; rfl

@[simp, grind =]
theorem mem_burstBall_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (t s : ℕ) (z : Fin (n - t + s) → α) :
    z ∈ burstBall x t s ↔ ∃ i, i + t ≤ n ∧ ∃ y : Fin s → α, burstEdit x i y = z := by
  rw [burstBall_def, Finset.mem_biUnion]; constructor
  · rintro ⟨i, hi, hz⟩; rw [Finset.mem_filter] at hi; rw [Finset.mem_image] at hz
    rcases hz with ⟨y, _, rfl⟩; exact ⟨i, hi.2, y, rfl⟩
  · rintro ⟨i, hi, y, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩,
      Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩

theorem burstEdit_mem_burstBall {n t s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) {i : ℕ} (hi : i + t ≤ n) (y : Fin s → α) :
    burstEdit x i y ∈ burstBall x t s :=
  (mem_burstBall_iff x t s _).mpr ⟨i, hi, y, rfl⟩

theorem mem_burstBall_one_zero_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (z : Fin (n - 1) → α) :
    z ∈ burstBall x 1 0 ↔ ∃ d : Fin n, TauCeti.deleteAt x d = z := by
  rw [mem_burstBall_iff]; constructor
  · rintro ⟨i, hi, y, rfl⟩; refine ⟨⟨i, by omega⟩, ?_⟩
    rw [← burstEdit_one_zero_eq_deleteAt x ⟨i, by omega⟩, Subsingleton.elim y Fin.elim0]
  · rintro ⟨d, rfl⟩; exact ⟨d.val, d.isLt, Fin.elim0, burstEdit_one_zero_eq_deleteAt x d⟩

/-- Every single deletion of a word of length `n ≥ 2` lies in its `(2, 1)`-burst ball (up to
the canonical length reindexing `n - 2 + 1 = n - 1`). -/
theorem deleteAt_mem_burstBall_two_one {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ n) (x : Fin n → α) (d : Fin n) :
    (TauCeti.deleteAt x d ∘ finCongr (by omega : n - 2 + 1 = n - 1)) ∈ burstBall x 2 1 := by
  rw [mem_burstBall_iff]
  by_cases hd : d.val + 1 < n
  · refine ⟨d.val, by omega, fun _ ↦ x ⟨d.val + 1, hd⟩, funext fun j ↦ ?_⟩
    simp only [Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
    rcases lt_trichotomy j.val d.val with hj | hj | hj
    · rw [burstEdit_apply_lt _ _ _ (by omega) hj]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj)]; simp
    · rw [burstEdit_apply_mid _ _ _ (by omega) (by omega) (by omega)]
      congr 1; ext; rw [Fin.deleteIdx_of_ge (by simpa using hj.symm.le)]; simp [hj]
    · rw [burstEdit_apply_ge _ _ _ (by omega) (by omega)]
      congr 1; ext; rw [Fin.deleteIdx_of_ge (by simpa using hj.le)]; simp
  · have hd_eq : d.val + 1 = n := by have := d.isLt; omega
    refine ⟨n - 2, by omega, fun _ ↦ x ⟨n - 2, by omega⟩, funext fun j ↦ ?_⟩
    have hj_lt : j.val < d.val := by have := j.isLt; omega
    simp only [Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
    rcases lt_or_eq_of_le (by have := j.isLt; omega : j.val ≤ n - 2) with hlt | heq
    · rw [burstEdit_apply_lt _ _ _ (by omega) hlt]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj_lt)]; simp
    · rw [burstEdit_apply_mid _ _ _ (by omega) (by omega) (by omega)]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by simpa using hj_lt)]; simpa using heq.symm

/-- A code `C ⊆ Fin n → α` is `(t, s)`-burst correcting if distinct codewords have disjoint
`(t, s)`-burst error balls. -/
def IsBurstCorrecting {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) (t s : ℕ) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (burstBall c₁ t s) (burstBall c₂ t s)

theorem isBurstCorrecting_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) (t s : ℕ) :
    IsBurstCorrecting C t s ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (burstBall c₁ t s) (burstBall c₂ t s) :=
  Iff.rfl

theorem isBurstCorrecting_iff_unique {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) (t s : ℕ) :
    IsBurstCorrecting C t s ↔ ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ z : Fin (n - t + s) → α,
      z ∈ burstBall c₁ t s → z ∈ burstBall c₂ t s → c₁ = c₂ :=
  ⟨fun h c₁ hc₁ c₂ hc₂ _ hz₁ hz₂ ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (h c₁ hc₁ c₂ hc₂ hne) hz₁ hz₂,
    fun h c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (h c₁ hc₁ c₂ hc₂ z hz₁ hz₂)⟩

theorem IsBurstCorrecting.eq_of_mem_burstBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} {t s : ℕ} (hC : IsBurstCorrecting C t s) {c₁ c₂ : Fin n → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) {z : Fin (n - t + s) → α}
    (hz₁ : z ∈ burstBall c₁ t s) (hz₂ : z ∈ burstBall c₂ t s) : c₁ = c₂ :=
  (isBurstCorrecting_iff_unique C t s).mp hC c₁ hc₁ c₂ hc₂ z hz₁ hz₂

theorem IsBurstCorrecting.subset {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C₁ C₂ : Set (Fin n → α)} {t s : ℕ} (hsub : C₁ ⊆ C₂) (hC₂ : IsBurstCorrecting C₂ t s) :
    IsBurstCorrecting C₁ t s :=
  fun c₁ hc₁ c₂ hc₂ hne ↦ hC₂ c₁ (hsub hc₁) c₂ (hsub hc₂) hne

/-! ### Interval-localized `(2, 1)`-burst uniqueness and Schoeny's code -/

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private lemma hammingNorm_deleteAt_add_val {n : ℕ} (x : Fin n → ZMod 2) (d : Fin n) :
    hammingNorm (TauCeti.deleteAt x d) + (x d).val = hammingNorm x := by
  rw [← TauCeti.sum_val_eq_hammingNorm (TauCeti.deleteAt x d), ← TauCeti.sum_val_eq_hammingNorm x]
  simp only [TauCeti.deleteAt_apply]; exact Fin.sum_univ_deleteIdx (fun i ↦ (x i).val) d

private lemma sum_ite_le_succAbove {m : ℕ} (z : Fin (m + 1) → ZMod 2) (d i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((z (d.succAbove j)).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) := by
  rw [Fin.sum_univ_succAbove
    (fun k : Fin (m + 1) ↦ if i ≤ k then ((z k).val : ℤ) else 0) d, add_comm]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : i ≤ d.succAbove j ↔ if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1 := by
    rcases Fin.lt_or_le j.castSucc d with hjd | hjd
    · rw [Fin.succAbove_of_castSucc_lt _ _ hjd, Fin.lt_def, Fin.val_castSucc] at *
      split_ifs <;> simp only [Fin.le_def, Fin.val_castSucc] at *; omega
    · rw [Fin.succAbove_of_le_castSucc _ _ hjd]; rw [Fin.le_def, Fin.val_castSucc] at hjd
      split_ifs <;> simp only [Fin.le_def, Fin.val_succ] at *; omega
  simp only [hiff]

private lemma tailWeightDiff_deleteAt_summary {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ d₂ : Fin (m + 1)} (hd : d₁ ≤ d₂) (hbit : x d₁ = x' d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    (1 - 2 * ((x' d₂).val : ℤ)) ^ 2 = 1 ∧
      (∀ i : Fin (m + 1), 0 ≤ (1 - 2 * ((x' d₂).val : ℤ)) * TauCeti.tailWeightDiff x x' i) ∧
      0 ≤ (1 - 2 * ((x' d₂).val : ℤ)) * (∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i) ∧
      (1 - 2 * ((x' d₂).val : ℤ)) * (∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i) ≤
        (d₂.val - d₁.val : ℤ) := by
  set σ : ℤ := 1 - 2 * ((x' d₂).val : ℤ)
  have hy : ∀ j : Fin m, ((x (d₁.succAbove j)).val : ℤ) = ((x' (d₂.succAbove j)).val : ℤ) :=
    fun j ↦ by
      have hj := congrFun hdel j; simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hj
      rw [hj]
  have hsub : ∀ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i =
      (∑ k : Fin (m + 1), if i ≤ k then ((x k).val : ℤ) else 0) -
      (∑ k : Fin (m + 1), if i ≤ k then ((x' k).val : ℤ) else 0) := fun i ↦ by
    rw [TauCeti.tailWeightDiff_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hsum_eq : ∀ (i : Fin (m + 1)) (p : ℕ),
      (∑ j : Fin m, if i.val ≤ j.val + p then ((x (d₁.succAbove j)).val : ℤ) else 0) =
      ∑ j : Fin m, if i.val ≤ j.val + p then ((x' (d₂.succAbove j)).val : ℤ) else 0 :=
    fun i p ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
  have hzero : ∀ i : Fin (m + 1), i ≤ d₁ ∨ d₂ < i → TauCeti.tailWeightDiff x x' i = 0 :=
    fun i hi ↦ by
      rw [hsub, sum_ite_le_succAbove x d₁ i, sum_ite_le_succAbove x' d₂ i]
      rcases hi with hi1 | hi2
      · simp only [hi1, ↓reduceIte, hi1.trans hd, hbit]
        have := hsum_eq i 0; simp only [add_zero] at this; omega
      · simp only [not_le_of_gt (hd.trans_lt hi2), ↓reduceIte, not_le_of_gt hi2]
        have := hsum_eq i 1; omega
  have hmid : ∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      TauCeti.tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ) := fun i hi1 hi2 ↦ by
    rw [hsub, sum_ite_le_succAbove x d₁ i, sum_ite_le_succAbove x' d₂ i]
    simp only [not_le_of_gt hi1, ↓reduceIte, hi2]
    let j₀ : Fin m := ⟨i.val - 1, by have := d₂.isLt; omega⟩
    have hj₀_d1 : d₁.succAbove j₀ = i := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [j₀]; omega))]
      exact Fin.ext (by simp [j₀]; omega)
    have hdiff_sum :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((x (d₁.succAbove j)).val : ℤ) else 0) -
        (∑ j : Fin m, if i.val ≤ j.val then ((x' (d₂.succAbove j)).val : ℤ) else 0) =
          ((x i).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · simp [j₀, show i.val ≤ i.val - 1 + 1 by omega,
          show ¬ (i.val ≤ i.val - 1) by omega, hj₀_d1]
      · intro j _ hjj₀; have hne := Fin.val_ne_of_ne hjj₀
        have hiff : i.val ≤ j.val + 1 ↔ i.val ≤ j.val := by simp [j₀] at hne; omega
        rw [hy j]; simp only [hiff, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    omega
  have hσ2 : σ ^ 2 = 1 := by
    rcases zmod_two_cases (x' d₂) with h | h <;> (dsimp only [σ]; rw [h]; decide)
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ d₁ < i ∧ i ≤ d₂
  have hS_card : S.card ≤ d₂.val - d₁.val := by
    have hcard : S.card ≤ (Finset.Ioc d₁.val d₂.val).card := Finset.card_le_card_of_injOn Fin.val
      (fun i hi ↦ by rw [Finset.mem_coe, Finset.mem_filter] at hi; exact Finset.mem_Ioc.mpr hi.2)
      Fin.val_injective.injOn
    simpa [Nat.card_Ioc] using hcard
  have hterm : ∀ i : Fin (m + 1), 0 ≤ σ * TauCeti.tailWeightDiff x x' i ∧
      σ * TauCeti.tailWeightDiff x x' i ≤ if i ∈ S then (1 : ℤ) else 0 := fun i ↦ by
    rcases le_or_gt i d₁ with hi1 | hi1
    · rw [hzero i (Or.inl hi1), mul_zero, ite_eq_right_iff.mpr (by simp [S, not_lt_of_ge hi1])]
      exact ⟨le_rfl, le_rfl⟩
    · rcases le_or_gt i d₂ with hi2 | hi2
      · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hmid i hi1 hi2]
        rcases zmod_two_cases (x' d₂) with h | h <;>
          rcases zmod_two_cases (x i) with hi | hi <;> (dsimp only [σ]; rw [h, hi]; decide)
      · rw [hzero i (Or.inr hi2), mul_zero, ite_eq_right_iff.mpr (by simp [S, not_le_of_gt hi2])]
        exact ⟨le_rfl, le_rfl⟩
  refine ⟨hσ2, fun i ↦ (hterm i).1,
    by rw [Finset.mul_sum]; exact Finset.sum_nonneg fun i _ ↦ (hterm i).1, ?_⟩
  calc σ * ∑ i : Fin (m + 1), TauCeti.tailWeightDiff x x' i
    _ = ∑ i : Fin (m + 1), σ * TauCeti.tailWeightDiff x x' i := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin (m + 1), if i ∈ S then (1 : ℤ) else 0 :=
        Finset.sum_le_sum fun i _ ↦ (hterm i).2
    _ = (S.card : ℤ) := by simp [Finset.sum_ite_mem]
    _ ≤ (d₂.val - d₁.val : ℤ) := (Int.ofNat_le.mpr hS_card).trans_eq (Int.ofNat_sub hd)

private lemma eq_of_deleteAt_eq_of_vtMod_le {n m : ℕ} {x x' : Fin n → ZMod 2}
    (hvt : (TauCeti.vtSyndrome 1 x : ZMod m) = (TauCeti.vtSyndrome 1 x' : ZMod m))
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂) (hgap : d₂.val - d₁.val < m)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) : x = x' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₁.pos.ne'
  have h1 := hammingNorm_deleteAt_add_val x d₁; have h2 := hammingNorm_deleteAt_add_val x' d₂
  rw [hdel] at h1
  have hbit : x d₁ = x' d₂ := by
    have hdvd4 : (4 : ℤ) ∣ ((x d₁).val : ℤ) - ((x' d₂).val : ℤ) := by
      rw [← show (hammingNorm x : ℤ) - (hammingNorm x' : ℤ) =
          ((x d₁).val : ℤ) - ((x' d₂).val : ℤ) by omega]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr hwt)
    have hlt1 := ZMod.val_lt (x d₁); have hlt2 := ZMod.val_lt (x' d₂)
    obtain ⟨q, hq⟩ := hdvd4; exact ZMod.val_injective 2 (by omega)
  obtain ⟨hσ2, hnonneg, hsum_nonneg, hsum_le⟩ := tailWeightDiff_deleteAt_summary hd hbit hdel
  set σ : ℤ := 1 - 2 * ((x' d₂).val : ℤ)
  have hdvd : (m : ℤ) ∣ ∑ i : Fin (k + 1), TauCeti.tailWeightDiff x x' i := by
    have hdiff := TauCeti.vtSyndrome_sub_vtSyndrome_eq 1 x x'
    simp only [Nat.sub_self, pow_zero, mul_one] at hdiff; rw [← hdiff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr hvt)
  have hsum_zero : (∑ i : Fin (k + 1), TauCeti.tailWeightDiff x x' i) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hmul : (m : ℤ) * (σ * q) = σ * ∑ i : Fin (k + 1), TauCeti.tailWeightDiff x x' i := by
      rw [hq]; ring
    have hσq0 : σ * q = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := mul_neg_of_pos_of_neg (by omega : (0 : ℤ) < m) hlt; omega
      · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m) hgt; omega
    have h1 : σ * (σ * q) = σ ^ 2 * q := by ring
    rw [hσq0, mul_zero, hσ2, one_mul] at h1; simp [hq, h1.symm]
  refine TauCeti.eq_of_tailWeightDiff_eq_zero fun i ↦ ?_
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp
    (by rw [← Finset.mul_sum, hsum_zero, mul_zero]) i (Finset.mem_univ i)
  calc TauCeti.tailWeightDiff x x' i
    _ = σ ^ 2 * TauCeti.tailWeightDiff x x' i := by rw [hσ2, one_mul]
    _ = σ * (σ * TauCeti.tailWeightDiff x x' i) := by ring
    _ = 0 := by rw [hi0, mul_zero]

/-- **Interval-localized single-deletion uniqueness**: if two binary words belong to
`{x | (TauCeti.vtSyndrome 1 x : ZMod m) = c ∧ (hammingNorm x : ZMod 4) = d}` and yield the
same word after single deletions in an interval `[lo, lo + P)` with `P ≤ m`, then the words
are equal. -/
theorem eq_of_deleteAt_eq_of_mem_vtMod_interval {n m lo P : ℕ} {c : ZMod m} {d : ZMod 4}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ {w : Fin n → ZMod 2 |
      (TauCeti.vtSyndrome 1 w : ZMod m) = c ∧ (hammingNorm w : ZMod 4) = d})
    (hx' : x' ∈ {w : Fin n → ZMod 2 |
      (TauCeti.vtSyndrome 1 w : ZMod m) = c ∧ (hammingNorm w : ZMod 4) = d})
    (hPm : P ≤ m) {d₁ d₂ : Fin n} (hlo₁ : lo ≤ d₁.val) (hhi₁ : d₁.val < lo + P)
    (hlo₂ : lo ≤ d₂.val) (hhi₂ : d₂.val < lo + P)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) : x = x' := by
  rcases hx with ⟨hvt₁, hwt₁⟩; rcases hx' with ⟨hvt₂, hwt₂⟩
  rcases le_total d₁ d₂ with hd | hd
  · exact eq_of_deleteAt_eq_of_vtMod_le (hvt₁.trans hvt₂.symm) (hwt₁.trans hwt₂.symm)
      hd (by omega) hdel
  · exact (eq_of_deleteAt_eq_of_vtMod_le (hvt₂.trans hvt₁.symm) (hwt₂.trans hwt₁.symm)
      hd (by omega) hdel.symm).symm

private lemma burstEdit_two_one_cases {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 2 ≤ n)
    (y : Fin 1 → ZMod 2) :
    let z : Fin (n - 1) → ZMod 2 := burstEdit x i y ∘ finCongr (by omega : n - 1 = n - 2 + 1)
    (∃ d : Fin n, i ≤ d.val ∧ d.val ≤ i + 1 ∧ z = TauCeti.deleteAt x d) ∨
    (x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ ∧
      z = TauCeti.delSub x ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
  intro z
  let p : Fin n := ⟨i, by omega⟩; let q : Fin n := ⟨i + 1, by omega⟩
  have hp_val : p.val = i := rfl; have hq_val : q.val = i + 1 := rfl
  have hcast : ∀ j : Fin (n - 1),
      (Fin.cast (by omega : n - 1 = n - 2 + 1) j).val = j.val := fun _ ↦ rfl
  have hval : y 0 = x p ∨ y 0 = x q ∨ (x p = x q ∧ y 0 = x p + 1) := by
    rcases zmod_two_cases (y 0) with hy | hy <;> rcases zmod_two_cases (x p) with hp | hp <;>
      rcases zmod_two_cases (x q) with hq | hq <;> (rw [hy, hp, hq]; decide)
  rcases hval with h1 | h2 | ⟨heq, h3⟩
  · left; refine ⟨q, by omega, by omega, funext fun j ↦ ?_⟩
    simp only [z, Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
    rcases lt_trichotomy j.val i with hj | hj | hj
    · rw [burstEdit_apply_lt x i y hi (by rw [hcast]; exact hj)]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by rw [hq_val]; omega)]; rfl
    · rw [burstEdit_apply_mid x i y hi (by rw [hcast]; omega) (by rw [hcast]; omega),
        Subsingleton.elim ⟨_, _⟩ (0 : Fin 1), h1]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by rw [hq_val]; omega), hp_val, hj]
    · rw [burstEdit_apply_ge x i y hi (by rw [hcast]; omega)]
      congr 1; ext; rw [Fin.deleteIdx_of_ge (by rw [hq_val]; omega)]; simp only [hcast]; omega
  · left; refine ⟨p, by omega, by omega, funext fun j ↦ ?_⟩
    simp only [z, Function.comp_apply, finCongr_apply, TauCeti.deleteAt_apply]
    rcases lt_trichotomy j.val i with hj | hj | hj
    · rw [burstEdit_apply_lt x i y hi (by rw [hcast]; exact hj)]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by rw [hp_val]; omega)]; rfl
    · rw [burstEdit_apply_mid x i y hi (by rw [hcast]; omega) (by rw [hcast]; omega),
        Subsingleton.elim ⟨_, _⟩ (0 : Fin 1), h2]
      congr 1; ext; rw [Fin.deleteIdx_of_ge (by rw [hp_val]; omega), hq_val, hj]
    · rw [burstEdit_apply_ge x i y hi (by rw [hcast]; omega)]
      congr 1; ext; rw [Fin.deleteIdx_of_ge (by rw [hp_val]; omega)]; simp only [hcast]; omega
  · right; refine ⟨heq, funext fun j ↦ ?_⟩
    simp only [z, Function.comp_apply, finCongr_apply, TauCeti.delSub_apply]
    rcases lt_trichotomy j.val i with hj | hj | hj
    · rw [burstEdit_apply_lt x i y hi (by rw [hcast]; exact hj), TauCeti.flipAt_apply_ne _
        (Fin.ne_of_val_ne (by rw [Fin.deleteIdx_of_lt (by rw [hq_val]; omega), hp_val]; omega))]
      congr 1; ext; rw [Fin.deleteIdx_of_lt (by rw [hq_val]; omega)]; rfl
    · have hdel_eq : Fin.deleteIdx q j = p :=
        Fin.ext (by rw [Fin.deleteIdx_of_lt (by rw [hq_val]; omega), hp_val, hj])
      rw [burstEdit_apply_mid x i y hi (by rw [hcast]; omega) (by rw [hcast]; omega),
        Subsingleton.elim ⟨_, _⟩ (0 : Fin 1), hdel_eq, TauCeti.flipAt_apply_self, h3]
    · rw [burstEdit_apply_ge x i y hi (by rw [hcast]; omega), TauCeti.flipAt_apply_ne _
        (Fin.ne_of_val_ne (by rw [Fin.deleteIdx_of_ge (by rw [hq_val]; omega), hp_val]; omega))]
      congr 1; ext
      rw [Fin.deleteIdx_of_ge (by rw [hq_val]; omega)]; simp only [hcast]; omega

private lemma burstEdit_two_one_zmod_four_disjoint {n : ℕ} {x x' : Fin n → ZMod 2}
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    {d₁ : Fin n} {p₂ q₂ : Fin n} (hne₂ : q₂ ≠ p₂) (heq₂ : x' p₂ = x' q₂)
    (z : Fin (n - 1) → ZMod 2)
    (hz1 : z = TauCeti.deleteAt x d₁) (hz2 : z = TauCeti.delSub x' q₂ p₂) : False := by
  have hdel := hammingNorm_deleteAt_add_val x d₁
  have hsub := TauCeti.int_hammingNorm_sub_delSub x' hne₂
  rw [← hz1] at hdel; rw [← hz2] at hsub
  have h1 : ((hammingNorm x : ZMod 4) - (hammingNorm z : ZMod 4)) = ((x d₁).val : ZMod 4) := by
    have hz4 : ((hammingNorm z + (x d₁).val : ℕ) : ZMod 4) = (hammingNorm x : ZMod 4) :=
      congrArg Nat.cast hdel
    push_cast at hz4; linear_combination -hz4
  have h2 : ((hammingNorm x' : ZMod 4) - (hammingNorm z : ZMod 4)) =
      ((x' q₂).val : ZMod 4) + 2 * ((x' p₂).val : ZMod 4) - 1 := by
    have hsub4 : (((hammingNorm x' : ℤ) - (hammingNorm z : ℤ) : ℤ) : ZMod 4) =
        (((x' q₂).val : ℤ) + 2 * ((x' p₂).val : ℤ) - 1 : ZMod 4) :=
      by exact_mod_cast congrArg (Int.cast (R := ZMod 4)) hsub
    push_cast at hsub4; exact hsub4
  rw [← hwt, h1, ← heq₂] at h2
  rcases zmod_two_cases (x d₁) with ha | ha <;>
    rcases zmod_two_cases (x' p₂) with hb | hb <;> (rw [ha, hb] at h2; revert h2; decide)

private lemma eq_of_delSub_adj_eq_lt {n m : ℕ} {x x' : Fin n → ZMod 2}
    (hvt : (TauCeti.vtSyndrome 1 x : ZMod m) = (TauCeti.vtSyndrome 1 x' : ZMod m))
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    {i₁ i₂ : ℕ} (hi₁ : i₁ + 2 ≤ n) (hi₂ : i₂ + 2 ≤ n) (hlt : i₁ < i₂)
    (hgap : 2 * (i₂ - i₁) < m) (hx₁ : x ⟨i₁, by omega⟩ = x ⟨i₁ + 1, by omega⟩)
    (hx₂ : x' ⟨i₂, by omega⟩ = x' ⟨i₂ + 1, by omega⟩)
    (hE : TauCeti.delSub x ⟨i₁ + 1, by omega⟩ ⟨i₁, by omega⟩ =
      TauCeti.delSub x' ⟨i₂ + 1, by omega⟩ ⟨i₂, by omega⟩) : False := by
  obtain ⟨k, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); subst hn
  let p₁ : Fin (k + 1) := ⟨i₁, by omega⟩; let q₁ : Fin (k + 1) := ⟨i₁ + 1, by omega⟩
  let p₂ : Fin (k + 1) := ⟨i₂, by omega⟩; let q₂ : Fin (k + 1) := ⟨i₂ + 1, by omega⟩
  have hne₁ : q₁ ≠ p₁ := Fin.ne_of_val_ne (by simp [p₁, q₁])
  have hne₂ : q₂ ≠ p₂ := Fin.ne_of_val_ne (by simp [p₂, q₂])
  obtain ⟨hq_eq, hp_eq, _⟩ := TauCeti.eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  let u := TauCeti.flipAt x p₁; let u' := TauCeti.flipAt x' p₂
  have hu_q : u q₁ = u' q₂ := by
    simp only [u, u', TauCeti.flipAt_apply_ne _ hne₁, TauCeti.flipAt_apply_ne _ hne₂]; exact hq_eq
  obtain ⟨hσ2, _, hsum_nonneg, hsum_le⟩ :=
    tailWeightDiff_deleteAt_summary (Fin.le_def.mpr (by simp [q₁, q₂]; omega)) hu_q hE
  set σ : ℤ := 1 - 2 * ((u' q₂).val : ℤ)
  have huq_b : u' q₂ = x p₁ := by
    rw [← hu_q]; simp only [u, TauCeti.flipAt_apply_ne _ hne₁]; exact hx₁.symm
  have hvt_diff : (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) =
      (∑ j : Fin (k + 1), TauCeti.tailWeightDiff u u' j) + ((i₂ : ℤ) - (i₁ : ℤ)) * σ := by
    have hu_sum := TauCeti.vtSyndrome_sub_vtSyndrome_eq 1 u u'
    simp only [Nat.sub_self, pow_zero, mul_one] at hu_sum; dsimp only [u, u'] at hu_sum
    have hf1 := TauCeti.vtSyndrome_flipAt_sub x p₁
    have hf2 := TauCeti.vtSyndrome_flipAt_sub x' p₂
    rw [← huq_b] at hf1; rw [hp_eq.symm, ← huq_b] at hf2
    rw [show (p₁.val : ℤ) = i₁ from rfl] at hf1
    rw [show (p₂.val : ℤ) = i₂ from rfl] at hf2; linarith
  obtain ⟨q, hq⟩ : (m : ℤ) ∣ (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr hvt)
  have hσD : (m : ℤ) * (σ * q) =
      σ * (∑ j : Fin (k + 1), TauCeti.tailWeightDiff u u' j) + ((i₂ : ℤ) - (i₁ : ℤ)) := by
    calc (m : ℤ) * (σ * q) =
          σ * ((TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 x' : ℤ)) := by rw [hq]; ring
      _ = σ * (∑ j : Fin (k + 1), TauCeti.tailWeightDiff u u' j) + ((i₂ : ℤ) - (i₁ : ℤ)) := by
          rw [hvt_diff]; linear_combination ((i₂ : ℤ) - (i₁ : ℤ)) * hσ2
  have hq2_sub : (q₂.val : ℤ) - (q₁.val : ℤ) = (i₂ : ℤ) - (i₁ : ℤ) := by simp [q₁, q₂]
  have hq_ge : 1 ≤ σ * q := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (by omega : σ * q ≤ 0); omega
  have := le_mul_of_one_le_right (Int.natCast_nonneg m) hq_ge; omega

/-- **Interval-localized `(2, 1)`-burst uniqueness**: if two binary words belong to
`{x | (TauCeti.vtSyndrome 1 x : ZMod m) = c ∧ (hammingNorm x : ZMod 4) = d}` and undergo
`(2, 1)`-bursts at positions `i₁, i₂ ∈ [lo, lo + P)` producing the same output word, where
`2 ≤ P` and `2 * P - 1 ≤ m`, then the two words are equal. -/
theorem eq_of_burstEdit_two_one_eq_of_mem_vtMod_interval {n m lo P : ℕ} {c : ZMod m} {d : ZMod 4}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ {w : Fin n → ZMod 2 |
      (TauCeti.vtSyndrome 1 w : ZMod m) = c ∧ (hammingNorm w : ZMod 4) = d})
    (hx' : x' ∈ {w : Fin n → ZMod 2 |
      (TauCeti.vtSyndrome 1 w : ZMod m) = c ∧ (hammingNorm w : ZMod 4) = d})
    (hP : 2 ≤ P) (hPm : 2 * P - 1 ≤ m) {i₁ i₂ : ℕ} (hi₁ : i₁ + 2 ≤ n) (hi₂ : i₂ + 2 ≤ n)
    (hlo₁ : lo ≤ i₁) (hhi₁ : i₁ < lo + P) (hlo₂ : lo ≤ i₂) (hhi₂ : i₂ < lo + P)
    {y₁ y₂ : Fin 1 → ZMod 2}
    (hburst : burstEdit (t := 2) x i₁ y₁ = burstEdit (t := 2) x' i₂ y₂) : x = x' := by
  have hz_eq : (burstEdit (t := 2) x i₁ y₁ ∘ finCongr (by omega : n - 1 = n - 2 + 1)) =
      (burstEdit (t := 2) x' i₂ y₂ ∘ finCongr (by omega : n - 1 = n - 2 + 1)) := by rw [hburst]
  rcases hx with ⟨hvt₁, hwt₁⟩; rcases hx' with ⟨hvt₂, hwt₂⟩
  rcases burstEdit_two_one_cases x hi₁ y₁ with ⟨d₁, hd₁_lo, hd₁_hi, hz1⟩ | ⟨hx₁, hz1⟩ <;>
    rcases burstEdit_two_one_cases x' hi₂ y₂ with ⟨d₂, hd₂_lo, hd₂_hi, hz2⟩ | ⟨hx₂, hz2⟩
  · have hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂ := by rw [← hz1, hz_eq, hz2]
    rcases le_total d₁ d₂ with hd | hd
    · exact eq_of_deleteAt_eq_of_vtMod_le (hvt₁.trans hvt₂.symm) (hwt₁.trans hwt₂.symm)
        hd (by omega) hdel
    · exact (eq_of_deleteAt_eq_of_vtMod_le (hvt₂.trans hvt₁.symm) (hwt₂.trans hwt₁.symm)
        hd (by omega) hdel.symm).symm
  · exact absurd (burstEdit_two_one_zmod_four_disjoint (hwt₁.trans hwt₂.symm)
      (Fin.ne_of_val_ne (by simp)) hx₂ _ hz1 (hz_eq.trans hz2)) False.elim
  · exact absurd (burstEdit_two_one_zmod_four_disjoint (hwt₂.trans hwt₁.symm)
      (Fin.ne_of_val_ne (by simp)) hx₁ _ hz2 (hz_eq.symm.trans hz1)) False.elim
  · have hE : TauCeti.delSub x ⟨i₁ + 1, by omega⟩ ⟨i₁, by omega⟩ =
        TauCeti.delSub x' ⟨i₂ + 1, by omega⟩ ⟨i₂, by omega⟩ := by rw [← hz1, hz_eq, hz2]
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (eq_of_delSub_adj_eq_lt (hvt₁.trans hvt₂.symm) (hwt₁.trans hwt₂.symm)
        hi₁ hi₂ hlt (by omega) hx₁ hx₂ hE) False.elim
    · obtain ⟨_, hp_eq, _⟩ := TauCeti.eq_of_delSub_eq_of_hammingNorm_modEq
        (hwt₁.trans hwt₂.symm) (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)) hE
      ext j; have hj_lt : j.val < n := j.isLt
      rcases lt_or_ge j.val i₁ with hj | hj
      · have hj' := congrFun hburst ⟨j.val, by omega⟩
        rw [burstEdit_apply_lt x i₁ y₁ hi₁ hj,
          burstEdit_apply_lt x' i₁ y₂ hi₂ hj] at hj'; exact hj'
      · rcases lt_or_ge (i₁ + 1) j.val with hj2 | hj2
        · have hj' := congrFun hburst ⟨j.val - 1, by omega⟩
          rw [burstEdit_apply_ge x i₁ y₁ hi₁ (by simp; omega),
            burstEdit_apply_ge x' i₁ y₂ hi₂ (by simp; omega)] at hj'
          simpa [show j.val - 1 + 2 - 1 = j.val by omega] using hj'
        · rcases eq_or_lt_of_le hj with hj_eq | hj_gt
          · rw [show j = ⟨i₁, by omega⟩ from Fin.ext hj_eq.symm]; exact hp_eq
          · rw [show j = ⟨i₁ + 1, by omega⟩ from Fin.ext (by simp; omega), ← hx₁, ← hx₂]
            exact hp_eq
    · exact absurd (eq_of_delSub_adj_eq_lt (hvt₂.trans hvt₁.symm) (hwt₂.trans hwt₁.symm)
        hi₂ hi₁ hgt (by omega) hx₂ hx₁ hE.symm) False.elim

/-- Schoeny et al.'s `(2, 1)`-burst-correcting Varshamov–Tenengolts code of length `n` with
VT syndrome `a : ZMod (2 * n - 1)` and Hamming-weight residue `b : ZMod 4`. -/
def schoenyTwoOneBurstCode (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) :
    Set (Fin n → ZMod 2) :=
  {x | (TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)) = a ∧ (hammingNorm x : ZMod 4) = b}

theorem schoenyTwoOneBurstCode_def (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) :
    schoenyTwoOneBurstCode n a b =
      {x | (TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)) = a ∧ (hammingNorm x : ZMod 4) = b} := by
  unfold schoenyTwoOneBurstCode; rfl

@[simp, grind =]
theorem mem_schoenyTwoOneBurstCode_iff {n : ℕ} (a : ZMod (2 * n - 1)) (b : ZMod 4)
    (x : Fin n → ZMod 2) :
    x ∈ schoenyTwoOneBurstCode n a b ↔
      (TauCeti.vtSyndrome 1 x : ZMod (2 * n - 1)) = a ∧ (hammingNorm x : ZMod 4) = b := by
  rw [schoenyTwoOneBurstCode_def, Set.mem_ofPred_eq]

/-- Schoeny et al.'s code `schoenyTwoOneBurstCode n a b` corrects every `(2, 1)`-burst error. -/
theorem schoenyTwoOneBurstCode_isBurstCorrecting (n : ℕ) (a : ZMod (2 * n - 1)) (b : ZMod 4) :
    IsBurstCorrecting (schoenyTwoOneBurstCode n a b) 2 1 := by
  rw [isBurstCorrecting_iff_unique]; intro c₁ hc₁ c₂ hc₂ z hz₁ hz₂
  rw [mem_burstBall_iff] at hz₁ hz₂
  rcases hz₁ with ⟨i₁, hi₁, y₁, rfl⟩; rcases hz₂ with ⟨i₂, hi₂, y₂, hburst⟩
  rw [mem_schoenyTwoOneBurstCode_iff] at hc₁ hc₂
  exact eq_of_burstEdit_two_one_eq_of_mem_vtMod_interval (n := n) (m := 2 * n - 1) (lo := 0)
    (P := n) hc₁ hc₂ (by omega) le_rfl hi₁ hi₂ (Nat.zero_le _) (by omega) (Nat.zero_le _)
    (by omega) hburst.symm

/-- Schoeny et al.'s code `schoenyTwoOneBurstCode n a b` also corrects every single deletion. -/
theorem schoenyTwoOneBurstCode_single_deletion_unique {n : ℕ} {a : ZMod (2 * n - 1)} {b : ZMod 4}
    {x y : Fin n → ZMod 2} (hx : x ∈ schoenyTwoOneBurstCode n a b)
    (hy : y ∈ schoenyTwoOneBurstCode n a b) {d₁ d₂ : Fin n}
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) : x = y := by
  rw [mem_schoenyTwoOneBurstCode_iff] at hx hy
  exact eq_of_deleteAt_eq_of_mem_vtMod_interval (n := n) (m := 2 * n - 1) (lo := 0) (P := n)
    hx hy (by have := d₁.pos; omega) (Nat.zero_le _) (by simp) (Nat.zero_le _) (by simp) hdel

/-! ### Binary run-length-limited (RLL) codes and the `2^(n - 1)` union bound -/

/-- The binary run-length-limited (RLL) code of length `n` with maximum run length `L`. -/
def rllCode (n L : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦
    List.HasMaxRun (0 : ZMod 2) L (List.ofFn x) ∧ List.HasMaxRun (1 : ZMod 2) L (List.ofFn x)

theorem rllCode_def (n L : ℕ) :
    rllCode n L = Finset.univ.filter fun x ↦
      List.HasMaxRun (0 : ZMod 2) L (List.ofFn x) ∧
        List.HasMaxRun (1 : ZMod 2) L (List.ofFn x) := by
  unfold rllCode; rfl

@[simp, grind =]
theorem mem_rllCode_iff {n L : ℕ} {x : Fin n → ZMod 2} :
    x ∈ rllCode n L ↔
      List.HasMaxRun (0 : ZMod 2) L (List.ofFn x) ∧
        List.HasMaxRun (1 : ZMod 2) L (List.ofFn x) := by
  rw [rllCode_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private lemma le_leadingRun_iff {α : Type*} [DecidableEq α] (a : α) (k : ℕ) (ω : List α) :
    k ≤ List.leadingRun a ω ↔ ∀ j < k, ω[j]? = some a := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih => cases ω with
    | nil => rw [List.leadingRun_nil]; exact ⟨fun h ↦ absurd h (Nat.not_succ_le_zero k),
        fun h ↦ by have h0 := h 0 (Nat.succ_pos k); simp at h0⟩
    | cons b ω' =>
      rw [List.leadingRun_cons]; by_cases hb : b = a
      · subst hb; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.succ_le_succ_iff, ih]
        exact ⟨fun h j hj ↦ match j with | 0 => by simp | j' + 1 => by simp [h j' (by omega)],
          fun h j hj ↦ by simpa using h (j + 1) (Nat.succ_lt_succ hj)⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
        exact ⟨fun h ↦ absurd h (Nat.not_succ_le_zero k),
          fun h ↦ by have h0 := h 0 (Nat.succ_pos k); simp [hb] at h0⟩

private lemma le_longestRun_iff {α : Type*} [DecidableEq α] (a : α) (k : ℕ) (ω : List α) :
    k ≤ List.longestRun a ω ↔ ∃ i : ℕ, ∀ j < k, ω[i + j]? = some a := by
  induction ω with
  | nil => rw [List.longestRun_nil]; exact ⟨fun hk ↦ ⟨0, fun j hj ↦ by omega⟩,
      fun ⟨_, hi⟩ ↦ by by_contra hk; have h0 := hi 0 (by omega); simp at h0⟩
  | cons b ω' ih =>
    rw [List.longestRun_cons, le_max_iff, le_leadingRun_iff, ih]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, fun j hj ↦ by simpa using h0 j hj⟩)
        (fun ⟨i, hi⟩ ↦ ⟨i + 1, fun j hj ↦ by simpa [Nat.succ_add] using hi j hj⟩),
      fun ⟨i, hi⟩ ↦ match i with
        | 0 => Or.inl fun j hj ↦ by simpa using hi j hj
        | i' + 1 => Or.inr ⟨i', fun j hj ↦ by simpa [Nat.succ_add] using hi j hj⟩⟩

/-- A word `x : Fin n → α` satisfies `List.HasMaxRun a L (List.ofFn x)` if and only if no
contiguous block of `L + 1` coordinates of `x` consists entirely of `a`. -/
theorem hasMaxRun_ofFn_iff {n L : ℕ} {α : Type*} [DecidableEq α] (a : α) (x : Fin n → α) :
    List.HasMaxRun a L (List.ofFn x) ↔
      ∀ (i : ℕ) (hi : i + (L + 1) ≤ n), ¬ ∀ k : Fin (L + 1), x ⟨i + k.val, by omega⟩ = a := by
  rw [List.hasMaxRun_def, ← not_lt, Nat.lt_iff_add_one_le, le_longestRun_iff]; constructor
  · intro h i hi hall; apply h; refine ⟨i, fun j hj ↦ ?_⟩
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    exact congrArg some (hall ⟨j, hj⟩)
  · rintro h ⟨i, hi⟩
    have hlen : i + (L + 1) ≤ n := by
      have hL := hi L (Nat.lt_succ_self L); by_contra hnot
      rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega)] at hL; cases hL
    refine h i hlen fun k ↦ ?_; have hk := hi k.val k.isLt
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; have := k.isLt; omega),
      List.getElem_ofFn] at hk
    exact Option.some.inj hk

/-- A binary word belongs to `rllCode n L` if and only if it contains no `L + 1` consecutive
equal symbols. -/
theorem mem_rllCode_iff_no_const_run {n L : ℕ} {x : Fin n → ZMod 2} :
    x ∈ rllCode n L ↔
      ∀ (i : ℕ) (hi : i + (L + 1) ≤ n),
        ¬ ∀ k : Fin (L + 1), x ⟨i + k.val, by omega⟩ = x ⟨i, by omega⟩ := by
  rw [mem_rllCode_iff, hasMaxRun_ofFn_iff, hasMaxRun_ofFn_iff]
  exact ⟨fun ⟨h0, h1⟩ i hi hall ↦ (zmod_two_cases (x ⟨i, by omega⟩)).elim
      (fun ha ↦ h0 i hi fun k ↦ (hall k).trans ha) (fun ha ↦ h1 i hi fun k ↦ (hall k).trans ha),
    fun h ↦ ⟨fun i hi hall ↦ h i hi fun k ↦ by
        rw [hall k, show x ⟨i, by omega⟩ = 0 from by simpa using hall 0],
      fun i hi hall ↦ h i hi fun k ↦ by
        rw [hall k, show x ⟨i, by omega⟩ = 1 from by simpa using hall 0]⟩⟩

private lemma card_constRunWords_le (n L i : ℕ) (hi : i + (L + 1) ≤ n) (a : ZMod 2) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
      ∀ k : Fin (L + 1), x ⟨i + k.val, by omega⟩ = a).card ≤ 2 ^ (n - (L + 1)) := by
  let S : Finset (Fin n) := Finset.univ.image fun k : Fin (L + 1) ↦ ⟨i + k.val, by omega⟩
  have hS_card : S.card = L + 1 := by
    rw [Finset.card_image_of_injective _ fun k₁ k₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega), Finset.card_univ, Fintype.card_fin]
  let B := Finset.univ.filter fun x : Fin n → ZMod 2 ↦
    ∀ k : Fin (L + 1), x ⟨i + k.val, by omega⟩ = a
  let f : (Fin n → ZMod 2) → (↥(Sᶜ : Finset (Fin n)) → ZMod 2) := fun x j ↦ x j.val
  have hinj : Set.InjOn f B := by
    intro x hx y hy hxy; rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy; ext j
    by_cases hj : j ∈ S
    · rw [Finset.mem_image] at hj; rcases hj with ⟨k, _, rfl⟩
      exact (hx.2 k).trans (hy.2 k).symm
    · exact congrFun hxy ⟨j, Finset.mem_compl.mpr hj⟩
  calc B.card ≤ (Finset.univ : Finset (↥(Sᶜ : Finset (Fin n)) → ZMod 2)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 2 ^ (n - (L + 1)) := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
          Finset.card_compl, Fintype.card_fin, hS_card]

/-- General RLL cardinality lower bound: whenever `1 ≤ n` and `4 * n ≤ 2 ^ L`, at least
`2 ^ (n - 1)` binary words of length `n` have maximum run length at most `L`. -/
theorem two_pow_sub_one_le_card_rllCode_of_le (n L : ℕ) (hn : 1 ≤ n) (hL : 4 * n ≤ 2 ^ L) :
    2 ^ (n - 1) ≤ (rllCode n L).card := by
  by_cases hlen : n < L + 1
  · have huniv : rllCode n L = Finset.univ := by
      ext x; simp only [mem_rllCode_iff, Finset.mem_univ, iff_true]
      constructor <;> rw [List.hasMaxRun_def] <;>
        exact (List.longestRun_le_length _ _).trans (by simp; omega)
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
  · push Not at hlen
    have hL2 : 2 ≤ L := by
      by_contra hlt; have : 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega); omega
    let bad := Finset.univ \ rllCode n L
    have hsum : (rllCode n L).card + bad.card = 2 ^ n := by
      have hle : (rllCode n L).card ≤ 2 ^ n := (Finset.card_le_univ _).trans_eq
        (by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card])
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]; omega
    let idxSet := Finset.range (n - L) ×ˢ (Finset.univ : Finset (ZMod 2))
    let B : ℕ × ZMod 2 → Finset (Fin n → ZMod 2) := fun p ↦
      if hp : p.1 + (L + 1) ≤ n then
        Finset.univ.filter fun x : Fin n → ZMod 2 ↦
          ∀ k : Fin (L + 1), x ⟨p.1 + k.val, by omega⟩ = p.2
      else ∅
    have hbad_sub : bad ⊆ idxSet.biUnion B := by
      intro x hx; rw [Finset.mem_sdiff, mem_rllCode_iff_no_const_run] at hx
      have hnot := hx.2; push Not at hnot; rcases hnot with ⟨i, hi, hall⟩
      refine Finset.mem_biUnion.mpr ⟨(i, x ⟨i, by omega⟩),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩, ?_⟩
      simp only [B, hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hall
    have hbad_le : bad.card ≤ (n - L) * 2 * 2 ^ (n - (L + 1)) := by
      calc bad.card ≤ (idxSet.biUnion B).card := Finset.card_le_card hbad_sub
        _ ≤ ∑ p ∈ idxSet, (B p).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ idxSet, 2 ^ (n - (L + 1)) := Finset.sum_le_sum fun p hp ↦ by
            have hp1 : p.1 + (L + 1) ≤ n := by
              have hmem := (Finset.mem_product.mp hp).1; rw [Finset.mem_range] at hmem; omega
            simp only [B, hp1, ↓reduceDIte]; exact card_constRunWords_le n L p.1 hp1 p.2
        _ = (n - L) * 2 * 2 ^ (n - (L + 1)) := by
            simp [idxSet, Finset.card_product, Finset.card_range, ZMod.card]
    have hbad_le_pow : bad.card ≤ 2 ^ (n - 2) := by
      have hmul : 2 * ((n - L) * 2 * 2 ^ (n - (L + 1))) ≤ 2 * 2 ^ (n - 2) := by
        calc 2 * ((n - L) * 2 * 2 ^ (n - (L + 1))) = 4 * (n - L) * 2 ^ (n - (L + 1)) := by ring
          _ ≤ 4 * n * 2 ^ (n - (L + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le n L))
          _ ≤ 2 ^ L * 2 ^ (n - (L + 1)) := Nat.mul_le_mul_right _ hL
          _ = 2 ^ (1 + (n - 2)) := by rw [← Nat.pow_add]; congr 1; omega
          _ = 2 * 2 ^ (n - 2) := by rw [Nat.pow_add, pow_one]
      exact hbad_le.trans (Nat.le_of_mul_le_mul_left hmul (by omega))
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [show 2 * 2 ^ (n - 1) = 2 ^ (1 + (n - 1)) by rw [Nat.pow_add, pow_one]]; congr 1; omega
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n - 2 ≤ n - 1); omega

/-- Exponential ceiling bound `4 * n < 2 ^ (⌊log₂ n⌋ + 3)` for every `n ≥ 1`. -/
theorem four_mul_lt_two_pow_logb_add_three {n : ℕ} (hn : 1 ≤ n) :
    4 * n < 2 ^ (Nat.floor (Real.logb 2 n) + 3) := by
  have hrpow_lt : (2 : ℝ) ^ Real.logb 2 (n : ℝ) <
      (2 : ℝ) ^ ((Nat.floor (Real.logb 2 (n : ℝ)) : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one _)
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn),
    ← Nat.cast_add_one, Real.rpow_natCast] at hrpow_lt
  have hnat_lt : n < 2 ^ (Nat.floor (Real.logb 2 n) + 1) := by exact_mod_cast hrpow_lt
  calc 4 * n < 4 * 2 ^ (Nat.floor (Real.logb 2 n) + 1) := by omega
    _ = 2 ^ (Nat.floor (Real.logb 2 n) + 3) := by rw [Nat.pow_add, Nat.pow_add]; ring

/-- Union-bound cardinality theorem for binary RLL codes: at least half of all binary words of
length `n ≥ 1` (`2 ^ (n - 1)`) have maximum run length at most `⌊log₂ n⌋ + 3`. -/
theorem two_pow_sub_one_le_card_rllCode (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ (rllCode n (Nat.floor (Real.logb 2 n) + 3)).card :=
  two_pow_sub_one_le_card_rllCode_of_le n (Nat.floor (Real.logb 2 n) + 3) hn
    (four_mul_lt_two_pow_logb_add_three hn).le

/-! ### Concrete witnesses and hypothesis sharpness -/

/-- Positive non-vacuity witness for `schoenyTwoOneBurstCode`. -/
theorem schoenyTwoOneBurstCode_five_witness :
    let x : Fin 5 → ZMod 2 := ![0, 1, 0, 1, 0]
    let y : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 1]
    x ∈ schoenyTwoOneBurstCode 5 6 2 ∧ y ∈ schoenyTwoOneBurstCode 5 6 2 ∧
      x ≠ y ∧ Disjoint (burstBall x 2 1) (burstBall y 2 1) := by
  intro x y
  have hx : x ∈ schoenyTwoOneBurstCode 5 6 2 := by
    rw [mem_schoenyTwoOneBurstCode_iff, TauCeti.vtSyndrome_one_eq,
      ← TauCeti.sum_val_eq_hammingNorm, Fin.sum_univ_five, Fin.sum_univ_five]; decide
  have hy : y ∈ schoenyTwoOneBurstCode 5 6 2 := by
    rw [mem_schoenyTwoOneBurstCode_iff, TauCeti.vtSyndrome_one_eq,
      ← TauCeti.sum_val_eq_hammingNorm, Fin.sum_univ_five, Fin.sum_univ_five]; decide
  have hne : x ≠ y := by intro h; have h0 := congrFun h 0; revert h0; decide
  exact ⟨hx, hy, hne, schoenyTwoOneBurstCode_isBurstCorrecting 5 6 2 x hx y hy hne⟩

/-- Sharpness witness showing `ZMod 4` cannot be weakened to `ZMod 2` in
`schoenyTwoOneBurstCode`. -/
theorem schoenyTwoOneBurstCode_mod_four_sharpness_witness :
    let x : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    let y : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
    (TauCeti.vtSyndrome 1 x : ZMod 7) = (TauCeti.vtSyndrome 1 y : ZMod 7) ∧
      (hammingNorm x : ZMod 2) = (hammingNorm y : ZMod 2) ∧ x ≠ y ∧
      (![0, 0, 0] : Fin 3 → ZMod 2) ∈ burstBall x 2 1 ∧
      (![0, 0, 0] : Fin 3 → ZMod 2) ∈ burstBall y 2 1 := by
  intro x y
  have hball : ∀ z : Fin 4 → ZMod 2, z 0 = 0 → z 1 = 0 →
      (![0, 0, 0] : Fin 3 → ZMod 2) ∈ burstBall z 2 1 := fun z hz0 hz1 ↦ by
    rw [mem_burstBall_iff]; refine ⟨2, by omega, ![0], funext fun j ↦ ?_⟩
    fin_cases j
    · rw [burstEdit_apply_lt z 2 ![0] (by omega) (by decide)]; exact hz0
    · rw [burstEdit_apply_lt z 2 ![0] (by omega) (by decide)]; exact hz1
    · rw [burstEdit_apply_mid z 2 ![0] (by omega) (by decide) (by decide)]; decide
  refine ⟨?_, ?_, ?_, hball x rfl rfl, hball y rfl rfl⟩
  · rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq,
      Fin.sum_univ_four, Fin.sum_univ_four]; decide
  · rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
      Fin.sum_univ_four, Fin.sum_univ_four]; decide
  · intro h; have h2 := congrFun h 2; revert h2; decide

/-- Concrete witness for binary RLL codes at length `n = 4`. -/
theorem rllCode_four_witness :
    (![0, 1, 0, 1] : Fin 4 → ZMod 2) ∈ rllCode 4 1 ∧
      (![0, 0, 1, 0] : Fin 4 → ZMod 2) ∉ rllCode 4 1 ∧
      2 ^ 3 ≤ (rllCode 4 (Nat.floor (Real.logb 2 4) + 3)).card := by
  refine ⟨by rw [mem_rllCode_iff]; decide, by rw [mem_rllCode_iff]; decide,
    two_pow_sub_one_le_card_rllCode 4 (by omega)⟩

end InformationTheory.Coding

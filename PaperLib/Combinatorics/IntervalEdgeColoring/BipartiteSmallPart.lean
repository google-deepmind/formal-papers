module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic

import PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic
import Mathlib.Tactic.FinCases

/-!
# Interval Colorability of Bipartite Graphs with One Small Part

This module proves that every nonempty finite bipartite simple graph with at least one part of
cardinality at most `3` admits an interval edge coloring
(`SimpleGraph.isIntervalColorable_of_isBipartiteWith_card_le_three`).

## Main declarations

- `SimpleGraph.isIntervalColorable_of_isBipartiteWith_card_le_three`:
  interval colorability of every nonempty finite bipartite graph with one part of cardinality at
  most `3`.

## References

* Maria Axenovich, Michael Zheng, *Interval colorings of graphs -- coordinated and unstable
  no-wait schedules*, arXiv:2205.05947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 3. Bipartite Graphs with One Part of Size at Most `3` -/

section BipartiteCardLeThree

variable {V : Type*}

private def fin3Mask {V : Type*} (G : SimpleGraph V) (A : Set V) [Fintype A]
    [DecidableRel G.Adj] (φ : A ↪ Fin 3) (b : V) : Finset (Fin 3) :=
  Finset.univ.filter fun c : Fin 3 ↦ ∃ a : A, φ a = c ∧ G.Adj b a.val

private lemma card_fin3Mask_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Set V} (hbip : G.IsBipartiteWith A B) [Fintype A]
    (φ : A ↪ Fin 3) {b : V} (hb : b ∈ B) :
    (fin3Mask G A φ b).card = G.degree b := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun w hw ↦ φ ⟨w, hbip.mem_of_mem_adj' hb ((mem_neighborFinset G b w).mp hw).symm⟩)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨w, hbip.mem_of_mem_adj' hb ((mem_neighborFinset G b w).mp hw).symm⟩, rfl,
      (mem_neighborFinset G b w).mp hw⟩)
    (fun w₁ _ w₂ _ heq ↦ congrArg Subtype.val (φ.injective heq))
    (fun c hc ↦ ?_)
  obtain ⟨a, ha, hadj⟩ := (Finset.mem_filter.mp hc).2
  exact ⟨a.val, (mem_neighborFinset G b a.val).mpr hadj, by simp [ha]⟩

private lemma fin3Mask_card_two_cases (S : Finset (Fin 3)) (h : S.card = 2) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by
  revert S h; decide

private lemma fin3Mask_card_three_eq (S : Finset (Fin 3)) (h : S.card = 3) :
    S = {0, 1, 2} := by
  revert S h; decide

private lemma fin3Mask_comp_perm {V : Type*} {G : SimpleGraph V} {A : Set V} [Fintype A]
    [DecidableRel G.Adj] (φ : A ↪ Fin 3) (σ : Equiv.Perm (Fin 3)) (b : V) :
    fin3Mask G A (φ.trans σ.toEmbedding) b = (fin3Mask G A φ b).map σ.toEmbedding := by
  ext c
  simp only [fin3Mask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Function.Embedding.trans_apply]
  exact ⟨fun ⟨a, ha, hadj⟩ ↦ ⟨φ a, ⟨a, rfl, hadj⟩, ha⟩,
    fun ⟨_, ⟨a, rfl, hadj⟩, hd⟩ ↦ ⟨a, hd, hadj⟩⟩

private inductive BipartiteThreeTag (m₁ k m₃ m₂ : ℕ) : Type
  | b01Lo (i : Fin m₁)
  | b01Hi (i : Fin k)
  | b02 (i : Fin k)
  | b12Hi (i : Fin k)
  | b012 (j : Fin m₃)
  | b12Lo (r : Fin m₂)
  deriving DecidableEq

private def BipartiteThreeTag.has0 {m₁ k m₃ m₂ : ℕ} : BipartiteThreeTag m₁ k m₃ m₂ → Prop
  | .b01Lo _ | .b01Hi _ | .b02 _ | .b012 _ => True
  | .b12Hi _ | .b12Lo _ => False

private def BipartiteThreeTag.has1 {m₁ k m₃ m₂ : ℕ} : BipartiteThreeTag m₁ k m₃ m₂ → Prop
  | .b01Lo _ | .b01Hi _ | .b12Hi _ | .b012 _ | .b12Lo _ => True
  | .b02 _ => False

private def BipartiteThreeTag.has2 {m₁ k m₃ m₂ : ℕ} : BipartiteThreeTag m₁ k m₃ m₂ → Prop
  | .b02 _ | .b12Hi _ | .b012 _ | .b12Lo _ => True
  | .b01Lo _ | .b01Hi _ => False

private def colorTag {m₁ k m₃ m₂ : ℕ} (t : BipartiteThreeTag m₁ k m₃ m₂) (c : Fin 3) : ℕ :=
  match t with
  | .b01Lo i => i.val + 1 + c.val
  | .b01Hi i => m₁ + 2 * i.val + 1 + c.val
  | .b02 i => m₁ + 2 * i.val + 2 + c.val / 2
  | .b12Hi i => m₁ + 2 * i.val + 2 + c.val
  | .b012 j => m₁ + 2 * k + j.val + 1 + c.val
  | .b12Lo r => m₁ + 2 * k + m₃ + r.val + 1 + c.val

private def BipartiteThreeTag.lo {m₁ k m₃ m₂ : ℕ} : BipartiteThreeTag m₁ k m₃ m₂ → ℕ
  | .b01Lo i => i.val + 1
  | .b01Hi i => m₁ + 2 * i.val + 1
  | .b02 i => m₁ + 2 * i.val + 2
  | .b12Hi i => m₁ + 2 * i.val + 3
  | .b012 j => m₁ + 2 * k + j.val + 1
  | .b12Lo r => m₁ + 2 * k + m₃ + r.val + 2

private def BipartiteThreeTag.hi {m₁ k m₃ m₂ : ℕ} : BipartiteThreeTag m₁ k m₃ m₂ → ℕ
  | .b01Lo i => i.val + 2
  | .b01Hi i => m₁ + 2 * i.val + 2
  | .b02 i => m₁ + 2 * i.val + 3
  | .b12Hi i => m₁ + 2 * i.val + 4
  | .b012 j => m₁ + 2 * k + j.val + 3
  | .b12Lo r => m₁ + 2 * k + m₃ + r.val + 3

private lemma colorTag_eq_has_inj {m₁ k m₃ m₂ : ℕ} {t : BipartiteThreeTag m₁ k m₃ m₂}
    {c₁ c₂ : Fin 3}
    (h₁ : (c₁ = 0 ∧ t.has0) ∨ (c₁ = 1 ∧ t.has1) ∨ (c₁ = 2 ∧ t.has2))
    (h₂ : (c₂ = 0 ∧ t.has0) ∨ (c₂ = 1 ∧ t.has1) ∨ (c₂ = 2 ∧ t.has2))
    (heq : colorTag t c₁ = colorTag t c₂) : c₁ = c₂ := by
  cases t <;> fin_cases c₁ <;> fin_cases c₂
  all_goals
    simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2,
      colorTag] at h₁ h₂ heq
  all_goals
    first
    | rfl
    | exact absurd h₁ (by decide)
    | exact absurd h₂ (by decide)
    | omega

private lemma colorTag_mem_Icc_iff {m₁ k m₃ m₂ : ℕ} (t : BipartiteThreeTag m₁ k m₃ m₂) (z : ℕ) :
    (∃ c : Fin 3, ((c = 0 ∧ t.has0) ∨ (c = 1 ∧ t.has1) ∨ (c = 2 ∧ t.has2)) ∧ colorTag t c = z) ↔
      z ∈ Set.Icc t.lo t.hi := by
  cases t with
  | b01Lo i =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1,
        BipartiteThreeTag.has2, colorTag] at hc h <;> first | exact absurd hc (by decide) | omega
    · have hz : z = i.val + 1 ∨ z = i.val + 2 := by omega
      rcases hz with rfl | rfl
      · exact ⟨0, Or.inl ⟨rfl, trivial⟩, rfl⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, trivial⟩), rfl⟩
  | b01Hi i =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1,
        BipartiteThreeTag.has2, colorTag] at hc h <;> first | exact absurd hc (by decide) | omega
    · have hz : z = m₁ + 2 * i.val + 1 ∨ z = m₁ + 2 * i.val + 2 := by omega
      rcases hz with rfl | rfl
      · exact ⟨0, Or.inl ⟨rfl, trivial⟩, rfl⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, trivial⟩), rfl⟩
  | b02 i =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1,
        BipartiteThreeTag.has2, colorTag] at hc h <;> first | exact absurd hc (by decide) | omega
    · have hz : z = m₁ + 2 * i.val + 2 ∨ z = m₁ + 2 * i.val + 3 := by omega
      rcases hz with rfl | rfl
      · exact ⟨0, Or.inl ⟨rfl, trivial⟩, rfl⟩
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, trivial⟩), rfl⟩
  | b12Hi i =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1,
        BipartiteThreeTag.has2, colorTag] at hc h <;> first | exact absurd hc (by decide) | omega
    · have hz : z = m₁ + 2 * i.val + 3 ∨ z = m₁ + 2 * i.val + 4 := by omega
      rcases hz with rfl | rfl
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, trivial⟩), rfl⟩
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, trivial⟩), rfl⟩
  | b012 j =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> dsimp only [colorTag] at h <;> omega
    · have hz : z = m₁ + 2 * k + j.val + 1 ∨ z = m₁ + 2 * k + j.val + 2 ∨
          z = m₁ + 2 * k + j.val + 3 := by omega
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, Or.inl ⟨rfl, trivial⟩, rfl⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, trivial⟩), rfl⟩
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, trivial⟩), rfl⟩
  | b12Lo r =>
    simp only [BipartiteThreeTag.lo, BipartiteThreeTag.hi, Set.mem_Icc]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
    · fin_cases c <;> simp only [BipartiteThreeTag.has0, BipartiteThreeTag.has1,
        BipartiteThreeTag.has2, colorTag] at hc h <;> first | exact absurd hc (by decide) | omega
    · have hz : z = m₁ + 2 * k + m₃ + r.val + 2 ∨ z = m₁ + 2 * k + m₃ + r.val + 3 := by omega
      rcases hz with rfl | rfl
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, trivial⟩), rfl⟩
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, trivial⟩), rfl⟩

private lemma colorTag_zero_mem {m₁ k m₃ m₂ : ℕ} {t : BipartiteThreeTag m₁ k m₃ m₂}
    (ht : t.has0) : colorTag t 0 ∈ Set.Ico 1 (1 + m₁ + 2 * k + m₃) := by
  cases t <;> simp only [BipartiteThreeTag.has0, colorTag, Fin.val_zero] at ht ⊢ <;>
    (rw [Set.mem_Ico]; omega)

private lemma colorTag_zero_inj {m₁ k m₃ m₂ : ℕ} {t₁ t₂ : BipartiteThreeTag m₁ k m₃ m₂}
    (h₁ : t₁.has0) (h₂ : t₂.has0) (heq : colorTag t₁ 0 = colorTag t₂ 0) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;>
    simp only [BipartiteThreeTag.has0, colorTag, Fin.val_zero] at h₁ h₂ heq <;>
    first | exact congrArg _ (Fin.ext (by omega)) | omega

private lemma colorTag_zero_surj {m₁ k m₃ m₂ : ℕ} {z : ℕ}
    (hz : z ∈ Set.Ico 1 (1 + m₁ + 2 * k + m₃)) :
    ∃ t : BipartiteThreeTag m₁ k m₃ m₂, t.has0 ∧ colorTag t 0 = z := by
  rw [Set.mem_Ico] at hz
  let p : ℕ := z - 1
  by_cases hp1 : p < m₁
  · exact ⟨.b01Lo ⟨p, hp1⟩, trivial, by simp only [colorTag, Fin.val_zero, p]; omega⟩
  · by_cases hp2 : p < m₁ + 2 * k
    · by_cases heven : (p - m₁) % 2 = 0
      · exact ⟨.b01Hi ⟨(p - m₁) / 2, by omega⟩, trivial,
          by simp only [colorTag, Fin.val_zero, p]; omega⟩
      · exact ⟨.b02 ⟨(p - m₁ - 1) / 2, by omega⟩, trivial,
          by simp only [colorTag, Fin.val_zero, p]; omega⟩
    · exact ⟨.b012 ⟨p - (m₁ + 2 * k), by omega⟩, trivial,
        by simp only [colorTag, Fin.val_zero, p]; omega⟩

private lemma colorTag_one_mem {m₁ k m₃ m₂ : ℕ} {t : BipartiteThreeTag m₁ k m₃ m₂}
    (ht : t.has1) : colorTag t 1 ∈ Set.Ico 2 (2 + m₁ + 2 * k + m₃ + m₂) := by
  cases t <;> simp only [BipartiteThreeTag.has1, colorTag, Fin.val_one] at ht ⊢ <;>
    (rw [Set.mem_Ico]; omega)

private lemma colorTag_one_inj {m₁ k m₃ m₂ : ℕ} {t₁ t₂ : BipartiteThreeTag m₁ k m₃ m₂}
    (h₁ : t₁.has1) (h₂ : t₂.has1) (heq : colorTag t₁ 1 = colorTag t₂ 1) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;>
    simp only [BipartiteThreeTag.has1, colorTag, Fin.val_one] at h₁ h₂ heq <;>
    first | exact congrArg _ (Fin.ext (by omega)) | omega

private lemma colorTag_one_surj {m₁ k m₃ m₂ : ℕ} {z : ℕ}
    (hz : z ∈ Set.Ico 2 (2 + m₁ + 2 * k + m₃ + m₂)) :
    ∃ t : BipartiteThreeTag m₁ k m₃ m₂, t.has1 ∧ colorTag t 1 = z := by
  rw [Set.mem_Ico] at hz
  let p : ℕ := z - 2
  by_cases hp1 : p < m₁
  · exact ⟨.b01Lo ⟨p, hp1⟩, trivial, by simp only [colorTag, Fin.val_one, p]; omega⟩
  · by_cases hp2 : p < m₁ + 2 * k
    · by_cases heven : (p - m₁) % 2 = 0
      · exact ⟨.b01Hi ⟨(p - m₁) / 2, by omega⟩, trivial,
          by simp only [colorTag, Fin.val_one, p]; omega⟩
      · exact ⟨.b12Hi ⟨(p - m₁ - 1) / 2, by omega⟩, trivial,
          by simp only [colorTag, Fin.val_one, p]; omega⟩
    · by_cases hp3 : p < m₁ + 2 * k + m₃
      · exact ⟨.b012 ⟨p - (m₁ + 2 * k), by omega⟩, trivial,
          by simp only [colorTag, Fin.val_one, p]; omega⟩
      · exact ⟨.b12Lo ⟨p - (m₁ + 2 * k + m₃), by omega⟩, trivial,
          by simp only [colorTag, Fin.val_one, p]; omega⟩

private lemma colorTag_two_mem {m₁ k m₃ m₂ : ℕ} {t : BipartiteThreeTag m₁ k m₃ m₂}
    (ht : t.has2) : colorTag t 2 ∈ Set.Ico (m₁ + 3) (m₁ + 3 + 2 * k + m₃ + m₂) := by
  cases t <;> simp only [BipartiteThreeTag.has2, colorTag, Fin.val_two] at ht ⊢ <;>
    (rw [Set.mem_Ico]; omega)

private lemma colorTag_two_inj {m₁ k m₃ m₂ : ℕ} {t₁ t₂ : BipartiteThreeTag m₁ k m₃ m₂}
    (h₁ : t₁.has2) (h₂ : t₂.has2) (heq : colorTag t₁ 2 = colorTag t₂ 2) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;>
    simp only [BipartiteThreeTag.has2, colorTag, Fin.val_two] at h₁ h₂ heq <;>
    first | exact congrArg _ (Fin.ext (by omega)) | omega

private lemma colorTag_two_surj {m₁ k m₃ m₂ : ℕ} {z : ℕ}
    (hz : z ∈ Set.Ico (m₁ + 3) (m₁ + 3 + 2 * k + m₃ + m₂)) :
    ∃ t : BipartiteThreeTag m₁ k m₃ m₂, t.has2 ∧ colorTag t 2 = z := by
  rw [Set.mem_Ico] at hz
  let p : ℕ := z - (m₁ + 3)
  by_cases hp2 : p < 2 * k
  · by_cases heven : p % 2 = 0
    · exact ⟨.b02 ⟨p / 2, by omega⟩, trivial, by simp only [colorTag, Fin.val_two, p]; omega⟩
    · exact ⟨.b12Hi ⟨(p - 1) / 2, by omega⟩, trivial,
        by simp only [colorTag, Fin.val_two, p]; omega⟩
  · by_cases hp3 : p < 2 * k + m₃
    · exact ⟨.b012 ⟨p - 2 * k, by omega⟩, trivial, by simp only [colorTag, Fin.val_two, p]; omega⟩
    · exact ⟨.b12Lo ⟨p - (2 * k + m₃), by omega⟩, trivial,
        by simp only [colorTag, Fin.val_two, p]; omega⟩

private lemma isIntervalColorable_of_fin3_tag_counts [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G ≠ ⊥) {A B : Set V} [Fintype A]
    (hbip : G.IsBipartiteWith A B) (φ : A ↪ Fin 3)
    {S₀₁ S₀₂ S₁₂ S₀₁₂ : Finset V} {m₁ k m₃ m₂ : ℕ}
    (hS₀₁ : #S₀₁ = m₁ + k) (hS₀₂ : #S₀₂ = k) (hS₁₂ : #S₁₂ = k + m₂) (hS₀₁₂ : #S₀₁₂ = m₃)
    (hS_sub : ∀ b, (b ∈ S₀₁ ∨ b ∈ S₀₂ ∨ b ∈ S₁₂ ∨ b ∈ S₀₁₂) → b ∈ B)
    (hS_disj : ∀ b : V,
      (b ∈ S₀₁ → b ∉ S₀₂ ∧ b ∉ S₁₂ ∧ b ∉ S₀₁₂) ∧
      (b ∈ S₀₂ → b ∉ S₁₂ ∧ b ∉ S₀₁₂) ∧
      (b ∈ S₁₂ → b ∉ S₀₁₂))
    (hmask₀₁ : ∀ b ∈ S₀₁, fin3Mask G A φ b = {0, 1})
    (hmask₀₂ : ∀ b ∈ S₀₂, fin3Mask G A φ b = {0, 2})
    (hmask₁₂ : ∀ b ∈ S₁₂, fin3Mask G A φ b = {1, 2})
    (hmask₀₁₂ : ∀ b ∈ S₀₁₂, fin3Mask G A φ b = {0, 1, 2})
    (hmem_S : ∀ {b : V}, b ∈ B → ¬ G.IsIsolated b → b ∈ S₀₁ ∨ b ∈ S₀₂ ∨ b ∈ S₁₂ ∨ b ∈ S₀₁₂) :
    G.IsIntervalColorable := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let e₀₁ : S₀₁ ≃ Fin (m₁ + k) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀₁])
  let e₀₂ : S₀₂ ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀₂])
  let e₁₂ : S₁₂ ≃ Fin (k + m₂) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₁₂])
  let e₀₁₂ : S₀₁₂ ≃ Fin m₃ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀₁₂])
  let tag (b : V) : Option (BipartiteThreeTag m₁ k m₃ m₂) :=
    if hb : b ∈ S₀₁ then
      let idx := (e₀₁ ⟨b, hb⟩).val
      if h : idx < m₁ then some (.b01Lo ⟨idx, h⟩) else some (.b01Hi ⟨idx - m₁, by omega⟩)
    else if hb : b ∈ S₀₂ then some (.b02 (e₀₂ ⟨b, hb⟩))
    else if hb : b ∈ S₁₂ then
      let idx := (e₁₂ ⟨b, hb⟩).val
      if h : idx < k then some (.b12Hi ⟨idx, h⟩) else some (.b12Lo ⟨idx - k, by omega⟩)
    else if hb : b ∈ S₀₁₂ then some (.b012 (e₀₁₂ ⟨b, hb⟩))
    else none
  let untag : BipartiteThreeTag m₁ k m₃ m₂ → V
    | .b01Lo i => (e₀₁.symm ⟨i.val, by omega⟩).val
    | .b01Hi i => (e₀₁.symm ⟨m₁ + i.val, by omega⟩).val
    | .b02 i => (e₀₂.symm i).val
    | .b12Hi i => (e₁₂.symm ⟨i.val, by omega⟩).val
    | .b012 j => (e₀₁₂.symm j).val
    | .b12Lo r => (e₁₂.symm ⟨k + r.val, by omega⟩).val
  have htag_left_inv : ∀ {b : V} {t : BipartiteThreeTag m₁ k m₃ m₂},
      tag b = some t → untag t = b := by
    intro b t ht
    dsimp only [tag] at ht
    split_ifs at ht with h1 hlt1 h2 h3 hlt3 h4
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      have he : (⟨(e₀₁ ⟨b, h1⟩).val, by omega⟩ : Fin (m₁ + k)) = e₀₁ ⟨b, h1⟩ := Fin.ext rfl
      rw [he, e₀₁.symm_apply_apply]
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      have he : (⟨m₁ + ((e₀₁ ⟨b, h1⟩).val - m₁), by omega⟩ : Fin (m₁ + k)) = e₀₁ ⟨b, h1⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [he, e₀₁.symm_apply_apply]
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      rw [e₀₂.symm_apply_apply]
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      have he : (⟨(e₁₂ ⟨b, h3⟩).val, by omega⟩ : Fin (k + m₂)) = e₁₂ ⟨b, h3⟩ := Fin.ext rfl
      rw [he, e₁₂.symm_apply_apply]
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      have he : (⟨k + ((e₁₂ ⟨b, h3⟩).val - k), by omega⟩ : Fin (k + m₂)) = e₁₂ ⟨b, h3⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [he, e₁₂.symm_apply_apply]
    · obtain rfl := Option.some.inj ht.symm
      dsimp only [untag]
      rw [e₀₁₂.symm_apply_apply]
  have htag_right_inv : ∀ t : BipartiteThreeTag m₁ k m₃ m₂,
      untag t ∈ B ∧ tag (untag t) = some t := by
    intro t
    cases t with
    | b01Lo i =>
      have hb : untag (.b01Lo i) ∈ S₀₁ := (e₀₁.symm ⟨i.val, by omega⟩).property
      have he : (e₀₁ ⟨_, hb⟩).val = i.val := by simp [untag]
      refine ⟨hS_sub _ (Or.inl hb), ?_⟩
      dsimp only [tag]
      rw [dite_eq_left hb, dite_eq_left (by omega : (e₀₁ ⟨_, hb⟩).val < m₁)]
      congr 2; exact Fin.ext he
    | b01Hi i =>
      have hb : untag (.b01Hi i) ∈ S₀₁ := (e₀₁.symm ⟨m₁ + i.val, by omega⟩).property
      have he : (e₀₁ ⟨_, hb⟩).val = m₁ + i.val := by simp [untag]
      refine ⟨hS_sub _ (Or.inl hb), ?_⟩
      dsimp only [tag]
      rw [dite_eq_left hb, dite_eq_right (by omega : ¬ (e₀₁ ⟨_, hb⟩).val < m₁)]
      congr 2; ext; simp [he]
    | b02 i =>
      have hb : untag (.b02 i) ∈ S₀₂ := (e₀₂.symm i).property
      have hn1 : untag (.b02 i) ∉ S₀₁ := fun h ↦ (hS_disj _).1 h |>.1 hb
      have he : e₀₂ ⟨_, hb⟩ = i := e₀₂.apply_symm_apply i
      refine ⟨hS_sub _ (Or.inr (Or.inl hb)), ?_⟩
      dsimp only [tag]
      rw [dite_eq_right hn1, dite_eq_left hb, he]
    | b12Hi i =>
      have hb : untag (.b12Hi i) ∈ S₁₂ := (e₁₂.symm ⟨i.val, by omega⟩).property
      have hn1 : untag (.b12Hi i) ∉ S₀₁ := fun h ↦ (hS_disj _).1 h |>.2.1 hb
      have hn2 : untag (.b12Hi i) ∉ S₀₂ := fun h ↦ (hS_disj _).2.1 h |>.1 hb
      have he : (e₁₂ ⟨_, hb⟩).val = i.val := by simp [untag]
      refine ⟨hS_sub _ (Or.inr (Or.inr (Or.inl hb))), ?_⟩
      dsimp only [tag]
      rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hb,
        dite_eq_left (by omega : (e₁₂ ⟨_, hb⟩).val < k)]
      congr 2; exact Fin.ext he
    | b012 j =>
      have hb : untag (.b012 j) ∈ S₀₁₂ := (e₀₁₂.symm j).property
      have hn1 : untag (.b012 j) ∉ S₀₁ := fun h ↦ (hS_disj _).1 h |>.2.2 hb
      have hn2 : untag (.b012 j) ∉ S₀₂ := fun h ↦ (hS_disj _).2.1 h |>.2 hb
      have hn3 : untag (.b012 j) ∉ S₁₂ := fun h ↦ (hS_disj _).2.2 h hb
      have he : e₀₁₂ ⟨_, hb⟩ = j := e₀₁₂.apply_symm_apply j
      refine ⟨hS_sub _ (Or.inr (Or.inr (Or.inr hb))), ?_⟩
      dsimp only [tag]
      rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_left hb, he]
    | b12Lo r =>
      have hb : untag (.b12Lo r) ∈ S₁₂ := (e₁₂.symm ⟨k + r.val, by omega⟩).property
      have hn1 : untag (.b12Lo r) ∉ S₀₁ := fun h ↦ (hS_disj _).1 h |>.2.1 hb
      have hn2 : untag (.b12Lo r) ∉ S₀₂ := fun h ↦ (hS_disj _).2.1 h |>.1 hb
      have he : (e₁₂ ⟨_, hb⟩).val = k + r.val := by simp [untag]
      refine ⟨hS_sub _ (Or.inr (Or.inr (Or.inl hb))), ?_⟩
      dsimp only [tag]
      rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hb,
        dite_eq_right (by omega : ¬ (e₁₂ ⟨_, hb⟩).val < k)]
      congr 2; ext; simp [he]
  have htag_inj : ∀ {b₁ b₂ : V} {t : BipartiteThreeTag m₁ k m₃ m₂},
      tag b₁ = some t → tag b₂ = some t → b₁ = b₂ :=
    fun h₁ h₂ ↦ (htag_left_inv h₁).symm.trans (htag_left_inv h₂)
  have htag_surj : ∀ t : BipartiteThreeTag m₁ k m₃ m₂, ∃ b ∈ B, tag b = some t :=
    fun t ↦ ⟨untag t, htag_right_inv t⟩
  have hadj_iff_mask : ∀ {b : V} {a : A}, G.Adj b a.val ↔ φ a ∈ fin3Mask G A φ b := by
    intro b a
    simp only [fin3Mask, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hadj ↦ ⟨a, rfl, hadj⟩, fun ⟨a', ha', hadj⟩ ↦ (φ.injective ha') ▸ hadj⟩
  have hfin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have htag_mask : ∀ {b : V} {t : BipartiteThreeTag m₁ k m₃ m₂}, tag b = some t →
      ∀ c : Fin 3, c ∈ fin3Mask G A φ b ↔
        (c = 0 ∧ t.has0) ∨ (c = 1 ∧ t.has1) ∨ (c = 2 ∧ t.has2) := by
    intro b t ht c
    dsimp only [tag] at ht
    split_ifs at ht with h1 hlt1 h2 h3 hlt3 h4
    · rw [hmask₀₁ b h1, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
    · rw [hmask₀₁ b h1, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
    · rw [hmask₀₂ b h2, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
    · rw [hmask₁₂ b h3, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
    · rw [hmask₁₂ b h3, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
    · rw [hmask₀₁₂ b h4, ← Option.some.inj ht]
      rcases hfin3 c with rfl | rfl | rfl <;>
        simp [BipartiteThreeTag.has0, BipartiteThreeTag.has1, BipartiteThreeTag.has2]
  have htag_adj : ∀ {b : V} {t : BipartiteThreeTag m₁ k m₃ m₂} (ht : tag b = some t) {a : A},
      G.Adj b a.val ↔
        (φ a = 0 ∧ t.has0) ∨ (φ a = 1 ∧ t.has1) ∨ (φ a = 2 ∧ t.has2) :=
    fun ht a ↦ hadj_iff_mask.trans (htag_mask ht (φ a))
  have htag_of_adj : ∀ {b : V} (hb : b ∈ B) (hnot : ¬ G.IsIsolated b),
      ∃ t, tag b = some t := fun hb hnot ↦ by
    dsimp only [tag]
    rcases hmem_S hb hnot with h | h | h | h
    · rw [dite_eq_left h]; split_ifs <;> exact ⟨_, rfl⟩
    · rw [dite_eq_right (fun h' ↦ (hS_disj _).1 h' |>.1 h), dite_eq_left h]; exact ⟨_, rfl⟩
    · rw [dite_eq_right (fun h' ↦ (hS_disj _).1 h' |>.2.1 h),
        dite_eq_right (fun h' ↦ (hS_disj _).2.1 h' |>.1 h), dite_eq_left h]
      split_ifs <;> exact ⟨_, rfl⟩
    · rw [dite_eq_right (fun h' ↦ (hS_disj _).1 h' |>.2.2 h),
        dite_eq_right (fun h' ↦ (hS_disj _).2.1 h' |>.2 h),
        dite_eq_right (fun h' ↦ (hS_disj _).2.2 h' h), dite_eq_left h]
      exact ⟨_, rfl⟩
  let colorBC (b : V) (c : Fin 3) : ℕ :=
    match tag b with
    | some t => colorTag t c
    | none => 0
  let Cfun : ∀ u v : V, G.Adj u v → ℕ := fun u v _ ↦
    if hu : u ∈ A then colorBC v (φ ⟨u, hu⟩)
    else if hv : v ∈ A then colorBC u (φ ⟨v, hv⟩)
    else 0
  have hsym : ∀ (u v : V) (h : G.Adj u v), Cfun v u h.symm = Cfun u v h := by
    intro u v h
    dsimp only [Cfun]
    rcases hbip.mem_of_adj h with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have hvA : v ∉ A := Set.disjoint_right.mp hbip.disjoint hvB
      rw [dite_eq_right hvA, dite_eq_left huA, dite_eq_left huA]
    · have huA : u ∉ A := Set.disjoint_right.mp hbip.disjoint huB
      rw [dite_eq_left hvA, dite_eq_right huA, dite_eq_left hvA]
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk Cfun hsym
  have hC_get_AB : ∀ {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hadj : G.Adj a b),
      C.get a b hadj = colorBC b (φ ⟨a, ha⟩) := fun ha _ _ ↦ by
    simp only [C, EdgeLabeling.get_mk, Cfun]
    exact dite_eq_left ha
  have hC_get_BA : ∀ {b a : V} (hb : b ∈ B) (ha : a ∈ A) (hadj : G.Adj b a),
      C.get b a hadj = colorBC b (φ ⟨a, ha⟩) := fun hb ha hadj ↦ by
    rw [EdgeLabeling.get_comm]; exact hC_get_AB ha hb hadj.symm
  have hB_prop : ∀ b ∈ B, (∀ w₁ w₂ (h₁ : G.Adj b w₁) (h₂ : G.Adj b w₂),
      C.get b w₁ h₁ = C.get b w₂ h₂ → w₁ = w₂) ∧
      Set.OrdConnected (C.incidentColorSet b) := by
    intro b hb
    by_cases hiso : G.IsIsolated b
    · refine ⟨fun w₁ _ h₁ _ _ ↦ (hiso w₁ h₁).elim, ?_⟩
      rw [(C.incidentColorSet_eq_empty_iff b).mpr hiso]; exact Set.ordConnected_empty
    · obtain ⟨t, ht⟩ := htag_of_adj hb hiso
      have hcol_b : ∀ {a : A} (hadj : G.Adj b a.val), C.get b a.val hadj = colorTag t (φ a) :=
        fun {a} hadj ↦ by rw [hC_get_BA hb a.property hadj]; simp [colorBC, ht]
      refine ⟨fun w₁ w₂ h₁ h₂ heq ↦ ?_, ?_⟩
      · have hw₁A : w₁ ∈ A := hbip.mem_of_mem_adj' hb h₁.symm
        have hw₂A : w₂ ∈ A := hbip.mem_of_mem_adj' hb h₂.symm
        rw [hcol_b (a := ⟨w₁, hw₁A⟩) h₁, hcol_b (a := ⟨w₂, hw₂A⟩) h₂] at heq
        exact congrArg Subtype.val (φ.injective (colorTag_eq_has_inj
          ((htag_adj ht).mp h₁) ((htag_adj ht).mp h₂) heq))
      · have hinc : C.incidentColorSet b = Set.Icc t.lo t.hi := by
          ext z
          rw [← colorTag_mem_Icc_iff]
          simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hwA : w ∈ A := hbip.mem_of_mem_adj' hb hw.symm
            exact ⟨φ ⟨w, hwA⟩, (htag_adj ht).mp hw, (hcol_b (a := ⟨w, hwA⟩) hw).symm⟩
          · rintro ⟨c, hc, rfl⟩
            obtain ⟨a, ha, hadj⟩ := (Finset.mem_filter.mp ((htag_mask ht c).mpr hc)).2
            exact ⟨a.val, hadj, by rw [hcol_b hadj, ha]⟩
        rw [hinc]
        exact Set.ordConnected_Icc
  have hadj_tag_of_A : ∀ {a : A} {w : V}, G.Adj a.val w →
      ∃ t, tag w = some t ∧
        ((φ a = 0 ∧ t.has0) ∨ (φ a = 1 ∧ t.has1) ∨ (φ a = 2 ∧ t.has2)) := by
    intro a w haw
    obtain ⟨t, ht⟩ := htag_of_adj (hbip.mem_of_mem_adj a.property haw) haw.symm.not_isIsolated_left
    exact ⟨t, ht, (htag_adj ht).mp haw.symm⟩
  have hA_prop : ∀ a : A, (∀ w₁ w₂ (h₁ : G.Adj a.val w₁) (h₂ : G.Adj a.val w₂),
      C.get a.val w₁ h₁ = C.get a.val w₂ h₂ → w₁ = w₂) ∧
      ((φ a = 0 → C.incidentColorSet a.val = Set.Ico 1 (1 + m₁ + 2 * k + m₃)) ∧
       (φ a = 1 → C.incidentColorSet a.val = Set.Ico 2 (2 + m₁ + 2 * k + m₃ + m₂)) ∧
       (φ a = 2 → C.incidentColorSet a.val = Set.Ico (m₁ + 3) (m₁ + 3 + 2 * k + m₃ + m₂))) := by
    intro a
    have hfin : ∀ c : Fin 3, φ a = c →
        (∀ w₁ w₂ (h₁ : G.Adj a.val w₁) (h₂ : G.Adj a.val w₂),
          C.get a.val w₁ h₁ = C.get a.val w₂ h₂ → w₁ = w₂) ∧
        (C.incidentColorSet a.val =
          if c.val = 0 then Set.Ico 1 (1 + m₁ + 2 * k + m₃)
          else if c.val = 1 then Set.Ico 2 (2 + m₁ + 2 * k + m₃ + m₂)
          else Set.Ico (m₁ + 3) (m₁ + 3 + 2 * k + m₃ + m₂)) := by
      intro c hc
      fin_cases c
      · refine ⟨fun w₁ w₂ h₁ h₂ heq ↦ ?_, ?_⟩
        · obtain ⟨t₁, ht₁, hm₁⟩ := hadj_tag_of_A h₁
          obtain ⟨t₂, ht₂, hm₂⟩ := hadj_tag_of_A h₂
          rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₁) h₁,
            hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₂) h₂, hc] at heq
          simp only [colorBC, ht₁, ht₂] at heq
          exact htag_inj ht₁
            (colorTag_zero_inj (by simpa [hc] using hm₁) (by simpa [hc] using hm₂) heq ▸ ht₂)
        · dsimp only; rw [ite_eq_left rfl]; ext z; simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨t, ht, hm⟩ := hadj_tag_of_A hw
            rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hw) hw, hc]
            simpa [colorBC, ht] using colorTag_zero_mem (by simpa [hc] using hm)
          · intro hz
            obtain ⟨t, ht0, hcol⟩ := colorTag_zero_surj hz
            obtain ⟨b, _, hb⟩ := htag_surj t
            have hadj : G.Adj a.val b := ((htag_adj hb).mpr (Or.inl ⟨hc, ht0⟩)).symm
            exact ⟨b, hadj, (by
              rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hadj) hadj, hc]
              simpa [colorBC, hb] using hcol)⟩
      · refine ⟨fun w₁ w₂ h₁ h₂ heq ↦ ?_, ?_⟩
        · obtain ⟨t₁, ht₁, hm₁⟩ := hadj_tag_of_A h₁
          obtain ⟨t₂, ht₂, hm₂⟩ := hadj_tag_of_A h₂
          rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₁) h₁,
            hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₂) h₂, hc] at heq
          simp only [colorBC, ht₁, ht₂] at heq
          exact htag_inj ht₁
            (colorTag_one_inj (by simpa [hc] using hm₁) (by simpa [hc] using hm₂) heq ▸ ht₂)
        · dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]
          ext z; simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨t, ht, hm⟩ := hadj_tag_of_A hw
            rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hw) hw, hc]
            simpa [colorBC, ht] using colorTag_one_mem (by simpa [hc] using hm)
          · intro hz
            obtain ⟨t, ht1, hcol⟩ := colorTag_one_surj hz
            obtain ⟨b, _, hb⟩ := htag_surj t
            have hadj : G.Adj a.val b := ((htag_adj hb).mpr (Or.inr (Or.inl ⟨hc, ht1⟩))).symm
            exact ⟨b, hadj, (by
              rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hadj) hadj, hc]
              simpa [colorBC, hb] using hcol)⟩
      · refine ⟨fun w₁ w₂ h₁ h₂ heq ↦ ?_, ?_⟩
        · obtain ⟨t₁, ht₁, hm₁⟩ := hadj_tag_of_A h₁
          obtain ⟨t₂, ht₂, hm₂⟩ := hadj_tag_of_A h₂
          rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₁) h₁,
            hC_get_AB a.property (hbip.mem_of_mem_adj a.property h₂) h₂, hc] at heq
          simp only [colorBC, ht₁, ht₂] at heq
          exact htag_inj ht₁
            (colorTag_two_inj (by simpa [hc] using hm₁) (by simpa [hc] using hm₂) heq ▸ ht₂)
        · dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          ext z; simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨t, ht, hm⟩ := hadj_tag_of_A hw
            rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hw) hw, hc]
            simpa [colorBC, ht] using colorTag_two_mem (by simpa [hc] using hm)
          · intro hz
            obtain ⟨t, ht2, hcol⟩ := colorTag_two_surj hz
            obtain ⟨b, _, hb⟩ := htag_surj t
            have hadj : G.Adj a.val b := ((htag_adj hb).mpr (Or.inr (Or.inr ⟨hc, ht2⟩))).symm
            exact ⟨b, hadj, (by
              rw [hC_get_AB a.property (hbip.mem_of_mem_adj a.property hadj) hadj, hc]
              simpa [colorBC, hb] using hcol)⟩
    refine ⟨(hfin (φ a) rfl).1, fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · simpa [h0] using (hfin 0 h0).2
    · simpa [h1] using (hfin 1 h1).2
    · simpa [h2] using (hfin 2 h2).2
  have hproper : G.IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    rcases hbip.mem_of_adj h₁ with ⟨hvA, _⟩ | ⟨hvB, _⟩
    · exact (hA_prop ⟨v, hvA⟩).1 w₁ w₂ h₁ h₂ heq
    · exact (hB_prop v hvB).1 w₁ w₂ h₁ h₂ heq
  have hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v) := by
    intro v
    by_cases hvA : v ∈ A
    · rcases hfin3 (φ ⟨v, hvA⟩) with h0 | h1 | h2
      · rw [(hA_prop ⟨v, hvA⟩).2.1 h0]; exact Set.ordConnected_Ico
      · rw [(hA_prop ⟨v, hvA⟩).2.2.1 h1]; exact Set.ordConnected_Ico
      · rw [(hA_prop ⟨v, hvA⟩).2.2.2 h2]; exact Set.ordConnected_Ico
    · by_cases hvB : v ∈ B
      · exact (hB_prop v hvB).2
      · have hiso : G.IsIsolated v := fun w hw ↦
          (hbip.mem_of_adj hw).elim (fun h ↦ hvA h.1) (fun h ↦ hvB h.1)
        rw [(C.incidentColorSet_eq_empty_iff v).mpr hiso]; exact Set.ordConnected_empty
  have hex_edge : 0 < m₁ + 2 * k + m₃ + m₂ := by
    rw [← edgeSet_nonempty] at hne
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    obtain ⟨b, hbB, hbnot⟩ : ∃ b ∈ B, ¬ G.IsIsolated b := by
      rcases hbip.mem_of_adj huv with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact ⟨v, hvB, huv.not_isIsolated_right⟩
      · exact ⟨u, huB, huv.not_isIsolated_left⟩
    rcases hmem_S hbB hbnot with h | h | h | h
    · have : 0 < m₁ + k := hS₀₁ ▸ Finset.card_pos.mpr ⟨b, h⟩; omega
    · have : 0 < k := hS₀₂ ▸ Finset.card_pos.mpr ⟨b, h⟩; omega
    · have : 0 < k + m₂ := hS₁₂ ▸ Finset.card_pos.mpr ⟨b, h⟩; omega
    · have : 0 < m₃ := hS₀₁₂ ▸ Finset.card_pos.mpr ⟨b, h⟩; omega
  have hrange_sub : Set.range C ⊆
      Set.Ico 1 (1 + m₁ + 2 * k + m₃) ∪
      Set.Ico 2 (2 + m₁ + 2 * k + m₃ + m₂) ∪
      Set.Ico (m₁ + 3) (m₁ + 3 + 2 * k + m₃ + m₂) := by
    rintro _ ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    obtain ⟨a, ha⟩ : ∃ a : A, C ⟨s(u, v), he⟩ ∈ C.incidentColorSet a.val := by
      rcases hbip.mem_of_adj huv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact ⟨⟨u, huA⟩, ⟨v, huv, rfl⟩⟩
      · exact ⟨⟨v, hvA⟩, ⟨u, huv.symm, by simp [EdgeLabeling.get_eq, Sym2.eq_swap]⟩⟩
    rcases hfin3 (φ a) with h0 | h1 | h2
    · rw [(hA_prop a).2.1 h0] at ha; exact Or.inl (Or.inl ha)
    · rw [(hA_prop a).2.2.1 h1] at ha; exact Or.inl (Or.inr ha)
    · rw [(hA_prop a).2.2.2 h2] at ha; exact Or.inr ha
  have hwitness_of_tag : ∀ {t : BipartiteThreeTag m₁ k m₃ m₂} {c : Fin 3},
      ((c = 0 ∧ t.has0) ∨ (c = 1 ∧ t.has1) ∨ (c = 2 ∧ t.has2)) →
      ∃ a : A, φ a = c := fun {t} {c} hc ↦ by
    obtain ⟨b, _, hbtag⟩ := htag_surj t
    have hmem := (htag_mask hbtag c).mpr hc
    obtain ⟨a, ha, _⟩ := (Finset.mem_filter.mp hmem).2
    exact ⟨a, ha⟩
  have hwitness_0 : 0 < m₁ + k + m₃ → ∃ a : A, φ a = 0 := fun hpos ↦ by
    by_cases h1 : 0 < m₁
    · exact hwitness_of_tag (t := .b01Lo ⟨0, h1⟩) (Or.inl ⟨rfl, trivial⟩)
    · by_cases h2 : 0 < k
      · exact hwitness_of_tag (t := .b02 ⟨0, h2⟩) (Or.inl ⟨rfl, trivial⟩)
      · exact hwitness_of_tag (t := .b012 ⟨0, by omega⟩) (Or.inl ⟨rfl, trivial⟩)
  have hwitness_1 : 0 < m₁ + k + m₃ + m₂ → ∃ a : A, φ a = 1 := fun hpos ↦ by
    by_cases h1 : 0 < m₁
    · exact hwitness_of_tag (t := .b01Lo ⟨0, h1⟩) (Or.inr (Or.inl ⟨rfl, trivial⟩))
    · by_cases h2 : 0 < k
      · exact hwitness_of_tag (t := .b01Hi ⟨0, h2⟩) (Or.inr (Or.inl ⟨rfl, trivial⟩))
      · by_cases h3 : 0 < m₃
        · exact hwitness_of_tag (t := .b012 ⟨0, h3⟩) (Or.inr (Or.inl ⟨rfl, trivial⟩))
        · exact hwitness_of_tag (t := .b12Lo ⟨0, by omega⟩) (Or.inr (Or.inl ⟨rfl, trivial⟩))
  have hwitness_2 : 0 < k + m₃ + m₂ → ∃ a : A, φ a = 2 := fun hpos ↦ by
    by_cases h1 : 0 < k
    · exact hwitness_of_tag (t := .b02 ⟨0, h1⟩) (Or.inr (Or.inr ⟨rfl, trivial⟩))
    · by_cases h2 : 0 < m₃
      · exact hwitness_of_tag (t := .b012 ⟨0, h2⟩) (Or.inr (Or.inr ⟨rfl, trivial⟩))
      · exact hwitness_of_tag (t := .b12Lo ⟨0, by omega⟩) (Or.inr (Or.inr ⟨rfl, trivial⟩))
  have hinc_sub_range : ∀ v : V, C.incidentColorSet v ⊆ Set.range C := fun v c hc ↦ by
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact ⟨⟨s(v, w), hw⟩, rfl⟩
  by_cases hcase1 : m₁ + k + m₃ = 0
  · have hm1 : m₁ = 0 := by omega
    have hk0 : k = 0 := by omega
    have hm3 : m₃ = 0 := by omega
    have hm2 : 0 < m₂ := by omega
    obtain ⟨a₁, ha₁⟩ := hwitness_1 (by omega)
    obtain ⟨a₂, ha₂⟩ := hwitness_2 (by omega)
    refine ⟨m₂ + 1, by omega, C, hproper, ⟨2, ?_⟩, hord⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      have hz' := hrange_sub hz
      rw [hm1, hk0, hm3] at hz'
      simp only [Set.mem_union, Set.mem_Ico] at hz' ⊢; omega
    · intro z hz
      rw [Set.mem_Ico] at hz
      by_cases hzm : z < 2 + m₂
      · refine hinc_sub_range a₁.val ?_
        rw [(hA_prop a₁).2.2.1 ha₁, Set.mem_Ico]; omega
      · refine hinc_sub_range a₂.val ?_
        rw [(hA_prop a₂).2.2.2 ha₂, Set.mem_Ico]; omega
  · by_cases hcase2 : k + m₃ + m₂ = 0
    · have hk0 : k = 0 := by omega
      have hm3 : m₃ = 0 := by omega
      have hm2 : m₂ = 0 := by omega
      have hm1 : 0 < m₁ := by omega
      obtain ⟨a₀, ha₀⟩ := hwitness_0 (by omega)
      obtain ⟨a₁, ha₁⟩ := hwitness_1 (by omega)
      refine ⟨m₁ + 1, by omega, C, hproper, ⟨1, ?_⟩, hord⟩
      refine Set.Subset.antisymm ?_ ?_
      · intro z hz
        have hz' := hrange_sub hz
        rw [hk0, hm3, hm2] at hz'
        simp only [Set.mem_union, Set.mem_Ico] at hz' ⊢; omega
      · intro z hz
        rw [Set.mem_Ico] at hz
        by_cases hzm : z < 1 + m₁
        · refine hinc_sub_range a₀.val ?_
          rw [(hA_prop a₀).2.1 ha₀, Set.mem_Ico]; omega
        · refine hinc_sub_range a₁.val ?_
          rw [(hA_prop a₁).2.2.1 ha₁, Set.mem_Ico]; omega
    · obtain ⟨a₀, ha₀⟩ := hwitness_0 (by omega)
      obtain ⟨a₁, ha₁⟩ := hwitness_1 (by omega)
      obtain ⟨a₂, ha₂⟩ := hwitness_2 (by omega)
      refine ⟨m₁ + 2 + 2 * k + m₃ + m₂, by omega, C, hproper, ⟨1, ?_⟩, hord⟩
      refine Set.Subset.antisymm ?_ ?_
      · intro z hz
        have hz' := hrange_sub hz
        simp only [Set.mem_union, Set.mem_Ico] at hz' ⊢; omega
      · intro z hz
        rw [Set.mem_Ico] at hz
        by_cases hz0 : z < 1 + m₁ + 2 * k + m₃
        · refine hinc_sub_range a₀.val ?_
          rw [(hA_prop a₀).2.1 ha₀, Set.mem_Ico]; omega
        · by_cases hz1 : z < 2 + m₁ + 2 * k + m₃ + m₂
          · refine hinc_sub_range a₁.val ?_
            rw [(hA_prop a₁).2.2.1 ha₁, Set.mem_Ico]; omega
          · refine hinc_sub_range a₂.val ?_
            rw [(hA_prop a₂).2.2.2 ha₂, Set.mem_Ico]; omega

private lemma isIntervalColorable_of_isBipartiteWith_card_le_three_no_deg_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hA : A.ncard ≤ 3) (hdeg : ∀ b ∈ B, G.degree b ≠ 1) :
    G.IsIntervalColorable := by
  classical
  have hcardA : Fintype.card A ≤ 3 := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let φ₀ : A ↪ Fin 3 :=
    ⟨fun a ↦ ⟨(Fintype.equivFin A a).val, (Fintype.equivFin A a).isLt.trans_le hcardA⟩,
      fun _ _ h ↦ (Fintype.equivFin A).injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  let P₀₁ : Finset (Fin 3) := {0, 1}
  let P₀₂ : Finset (Fin 3) := {0, 2}
  let P₁₂ : Finset (Fin 3) := {1, 2}
  let P₀₁₂ : Finset (Fin 3) := {0, 1, 2}
  let Bfin : Finset V := Finset.univ.filter (· ∈ B)
  let cnt0 : Finset (Fin 3) → ℕ := fun P ↦ #(Bfin.filter fun b ↦ fin3Mask G A φ₀ b = P)
  let σ : Equiv.Perm (Fin 3) :=
    if cnt0 P₀₂ ≤ cnt0 P₀₁ ∧ cnt0 P₀₂ ≤ cnt0 P₁₂ then 1
    else if cnt0 P₀₁ ≤ cnt0 P₁₂ then Equiv.swap 1 2
    else Equiv.swap 0 1
  let φ : A ↪ Fin 3 := φ₀.trans σ.toEmbedding
  let S₀₁ : Finset V := Bfin.filter fun b ↦ fin3Mask G A φ b = P₀₁
  let S₀₂ : Finset V := Bfin.filter fun b ↦ fin3Mask G A φ b = P₀₂
  let S₁₂ : Finset V := Bfin.filter fun b ↦ fin3Mask G A φ b = P₁₂
  let S₀₁₂ : Finset V := Bfin.filter fun b ↦ fin3Mask G A φ b = P₀₁₂
  have hmap_card : ∀ P Q : Finset (Fin 3), P.map σ.toEmbedding = Q →
      #(Bfin.filter fun b ↦ fin3Mask G A φ b = Q) = cnt0 P := by
    intro P Q hPQ
    dsimp only [cnt0]
    congr 1
    ext b
    simp only [Finset.mem_filter, φ, fin3Mask_comp_perm]
    refine and_congr_right fun _ ↦ ?_
    rw [← hPQ]
    exact (Finset.map_injective σ.toEmbedding).eq_iff
  have hk_le : #S₀₂ ≤ #S₀₁ ∧ #S₀₂ ≤ #S₁₂ := by
    dsimp only [S₀₂, S₀₁, S₁₂]
    by_cases h1 : cnt0 P₀₂ ≤ cnt0 P₀₁ ∧ cnt0 P₀₂ ≤ cnt0 P₁₂
    · have hσ : σ = 1 := ite_eq_left h1
      rw [hmap_card P₀₂ P₀₂ (by rw [hσ]; decide),
        hmap_card P₀₁ P₀₁ (by rw [hσ]; decide),
        hmap_card P₁₂ P₁₂ (by rw [hσ]; decide)]
      exact h1
    · by_cases h2 : cnt0 P₀₁ ≤ cnt0 P₁₂
      · have hσ : σ = Equiv.swap 1 2 := by dsimp only [σ]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hmap_card P₀₁ P₀₂ (by rw [hσ]; decide),
          hmap_card P₀₂ P₀₁ (by rw [hσ]; decide),
          hmap_card P₁₂ P₁₂ (by rw [hσ]; decide)]
        exact ⟨(by omega : cnt0 P₀₁ ≤ cnt0 P₀₂), h2⟩
      · have hσ : σ = Equiv.swap 0 1 := by dsimp only [σ]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hmap_card P₁₂ P₀₂ (by rw [hσ]; decide),
          hmap_card P₀₁ P₀₁ (by rw [hσ]; decide),
          hmap_card P₀₂ P₁₂ (by rw [hσ]; decide)]
        exact ⟨by omega, by omega⟩
  refine isIntervalColorable_of_fin3_tag_counts hne hbip φ
    (S₀₁ := S₀₁) (S₀₂ := S₀₂) (S₁₂ := S₁₂) (S₀₁₂ := S₀₁₂)
    (m₁ := #S₀₁ - #S₀₂) (k := #S₀₂) (m₃ := #S₀₁₂) (m₂ := #S₁₂ - #S₀₂)
    (by omega) rfl (by omega) rfl ?_ ?_
    (fun b hb ↦ (Finset.mem_filter.mp hb).2) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
    (fun b hb ↦ (Finset.mem_filter.mp hb).2) (fun b hb ↦ (Finset.mem_filter.mp hb).2) ?_
  · rintro b (h | h | h | h) <;> exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  · intro b
    refine ⟨fun h1 ↦ ⟨fun h2 ↦ ?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩,
      fun h2 ↦ ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩, fun h3 h4 ↦ ?_⟩
    · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
    · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h3).2) (by decide)
    · exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h4).2) (by decide)
    · exact absurd ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h3).2) (by decide)
    · exact absurd ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h4).2) (by decide)
    · exact absurd ((Finset.mem_filter.mp h3).2.symm.trans (Finset.mem_filter.mp h4).2) (by decide)
  · intro b hb hnot
    have hdeg_pos : 0 < G.degree b := by
      obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr hnot
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (mem_neighborFinset G b w).mpr hw⟩
    have hcard_le : (fin3Mask G A φ b).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (by decide)
    have hcard_eq : (fin3Mask G A φ b).card = G.degree b := card_fin3Mask_eq_degree hbip φ hb
    have hne1 : G.degree b ≠ 1 := hdeg b hb
    have htwo_three : (fin3Mask G A φ b).card = 2 ∨ (fin3Mask G A φ b).card = 3 := by omega
    have hbB : b ∈ Bfin := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    rcases htwo_three with h2 | h3
    · rcases fin3Mask_card_two_cases _ h2 with h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbB, h⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hbB, h⟩))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hbB, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hbB, fin3Mask_card_three_eq _ h3⟩)))

/-- Every nonempty finite bipartite simple graph with one part of cardinality at most `3` is
interval colorable. -/
theorem isIntervalColorable_of_isBipartiteWith_card_le_three [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) {A B : Set V} (hbip : G.IsBipartiteWith A B) (hA : A.ncard ≤ 3) :
    G.IsIntervalColorable := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  suffices h : ∀ m : ℕ, ∀ G : SimpleGraph V,
      G ≠ ⊥ → G.IsBipartiteWith A B → G.edgeSet.ncard = m → G.IsIntervalColorable from
    h G.edgeSet.ncard G hne hbip rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hGne hGbip hm
    by_cases hdeg1 : ∃ b ∈ B, G.degree b = 1
    · obtain ⟨b, _, hbdeg⟩ := hdeg1
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hbdeg
      obtain ⟨a, ha_ns⟩ := hbdeg
      have hba : G.Adj b a :=
        (mem_neighborFinset G b a).mp (by rw [ha_ns]; exact Finset.mem_singleton_self a)
      let G' := G.deleteEdges {s(a, b)}
      have hiso : G'.IsIsolated b := fun w hw ↦ by
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hw
        have hwa : w = a := by
          rw [← Finset.mem_singleton, ← ha_ns, mem_neighborFinset]; exact hw.1
        subst hwa; exact hw.2 Sym2.eq_swap
      have hG_eq : G = G' ⊔ fromEdgeSet {s(a, b)} := by
        ext x y
        rw [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
        refine ⟨fun hxy ↦ if heq : s(x, y) = s(a, b) then Or.inr ⟨heq, hxy.ne⟩
          else Or.inl ⟨hxy, heq⟩, ?_⟩
        rintro (⟨hxy, _⟩ | ⟨heq, _⟩)
        · exact hxy
        · rw [← mem_edgeSet, heq, mem_edgeSet]; exact hba.symm
      have hlt : G'.edgeSet.ncard < m := by
        rw [← hm, ← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩)
        · rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono (deleteEdges_le {s(a, b)}) he
        · have hmem : s(a, b) ∈ G'.edgeFinset := by
            rw [heq, mem_edgeFinset]; exact hba.symm
          simp [G', mem_edgeFinset, mem_edgeSet] at hmem
      have hG'bip : G'.IsBipartiteWith A B :=
        ⟨hGbip.disjoint, fun _ _ hxy ↦ hGbip.mem_of_adj (deleteEdges_le _ hxy)⟩
      have hG'_col : G' = ⊥ ∨ G'.IsIntervalColorable := by
        by_cases hbot : G' = ⊥
        · exact Or.inl hbot
        · exact Or.inr (ih G'.edgeSet.ncard hlt G' hbot hG'bip rfl)
      rw [hG_eq]
      exact isIntervalColorable_sup_fromEdgeSet_singleton_of_eq_bot_or hG'_col hba.ne' hiso
    · push Not at hdeg1
      exact isIntervalColorable_of_isBipartiteWith_card_le_three_no_deg_one hGne hGbip hA hdeg1

end BipartiteCardLeThree

end SimpleGraph

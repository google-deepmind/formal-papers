/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Neighbourhoods in a knot with short antipaths

When both antipaths of a knot have length one, the knot is fully explicit. The structure
`ShortAntipathKnot` records such a knot with named ends. This file reads off, from the definition of
a knot, the neighbours of each of the eight ends in the other three lists. For example, the
neighbours of `a₁` in `P₂ ∪ Q₁ ∪ Q₂` are exactly `x₁` and `x₂`. These facts are used to identify the
six branches of the line graph carried by the knot.

## Main definitions

* `ShortAntipathKnot`: a knot with named ends and antipaths of length one

## Main results

* `ShortAntipathKnot.nbrs_a₁`: the neighbours of `a₁`
* `ShortAntipathKnot.nbrs_x₁`: the neighbours of `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A knot `(P₁, P₂, Q₁, Q₂)` with named ends, where `P₁` runs from `a₁` to `b₁`, `P₂` from `a₂` to
`b₂`, `Q₁` from `x₁` to `y₁` and `Q₂` from `x₂` to `y₂`, and both antipaths have length one. -/
structure ShortAntipathKnot (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V) : Prop where
  knot : IsKnot G P₁ P₂ Q₁ Q₂
  isPathFrom_P₁ : IsPathFrom G P₁ a₁ b₁
  isPathFrom_P₂ : IsPathFrom G P₂ a₂ b₂
  isAntipathFrom_Q₁ : IsAntipathFrom G Q₁ x₁ y₁
  isAntipathFrom_Q₂ : IsAntipathFrom G Q₂ x₂ y₂
  pathLength_Q₁ : pathLength Q₁ = 1
  pathLength_Q₂ : pathLength Q₂ = 1

namespace ShortAntipathKnot

variable {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}

/-- `Q₁` is the two-element list `[x₁, y₁]`. -/
private theorem q₁_eq (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : Q₁ = [x₁,
    y₁] :=
  anti_eq_pair_of_length_one h.isAntipathFrom_Q₁ h.pathLength_Q₁

/-- `Q₂` is the two-element list `[x₂, y₂]`. -/
private theorem q₂_eq (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : Q₂ = [x₂,
    y₂] :=
  anti_eq_pair_of_length_one h.isAntipathFrom_Q₂ h.pathLength_Q₂

/-- The vertex set of `Q₁` is `{x₁, y₁}`. -/
private theorem q₁_set (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {v : V | v ∈ Q₁} = ({x₁, y₁} : Set V) := by rw [h.q₁_eq]; ext v; simp

/-- The vertex set of `Q₂` is `{x₂, y₂}`. -/
private theorem q₂_set (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {v : V | v ∈ Q₂} = ({x₂, y₂} : Set V) := by rw [h.q₂_eq]; ext v; simp

/-- The two ends `a₁` and `b₁` of `P₁` are distinct. -/
theorem a₁_ne_b₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : a₁ ≠ b₁ := by
  obtain ⟨-, -, -, -, -, -, h1, -⟩ :=
    knot_labels h.knot h.isPathFrom_P₁ h.isPathFrom_P₂ h.isAntipathFrom_Q₁ h.isAntipathFrom_Q₂
  exact isPathFrom_ends_ne h.isPathFrom_P₁ h1

/-- The two ends `a₂` and `b₂` of `P₂` are distinct. -/
theorem a₂_ne_b₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : a₂ ≠ b₂ := by
  obtain ⟨-, -, -, -, -, -, -, h2, -⟩ :=
    knot_labels h.knot h.isPathFrom_P₁ h.isPathFrom_P₂ h.isAntipathFrom_Q₁ h.isAntipathFrom_Q₂
  exact isPathFrom_ends_ne h.isPathFrom_P₂ h2

/-- The two ends `x₁` and `y₁` of `Q₁` are distinct. -/
theorem x₁_ne_y₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : x₁ ≠ y₁ :=
  isPathFrom_ends_ne (G := Gᶜ) h.isAntipathFrom_Q₁ (by rw [h.pathLength_Q₁])

/-- The two ends `x₂` and `y₂` of `Q₂` are distinct. -/
theorem x₂_ne_y₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : x₂ ≠ y₂ :=
  isPathFrom_ends_ne (G := Gᶜ) h.isAntipathFrom_Q₂ (by rw [h.pathLength_Q₂])

/-- The end `a₁` lies on `P₁`. -/
theorem a₁_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : a₁ ∈ P₁ :=
  (isPathFrom_ends_mem h.isPathFrom_P₁).1
/-- The end `b₁` lies on `P₁`. -/
theorem b₁_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : b₁ ∈ P₁ :=
  (isPathFrom_ends_mem h.isPathFrom_P₁).2
/-- The end `a₂` lies on `P₂`. -/
theorem a₂_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : a₂ ∈ P₂ :=
  (isPathFrom_ends_mem h.isPathFrom_P₂).1
/-- The end `b₂` lies on `P₂`. -/
theorem b₂_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : b₂ ∈ P₂ :=
  (isPathFrom_ends_mem h.isPathFrom_P₂).2
/-- The end `x₁` lies on `Q₁`. -/
theorem x₁_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : x₁ ∈ Q₁ := by
  rw [h.q₁_eq]; simp
/-- The end `y₁` lies on `Q₁`. -/
theorem y₁_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : y₁ ∈ Q₁ := by
  rw [h.q₁_eq]; simp
/-- The end `x₂` lies on `Q₂`. -/
theorem x₂_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : x₂ ∈ Q₂ := by
  rw [h.q₂_eq]; simp
/-- The end `y₂` lies on `Q₂`. -/
theorem y₂_mem (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) : y₂ ∈ Q₂ := by
  rw [h.q₂_eq]; simp

/-- The eight clauses of the definition of a knot, with the given end labels. -/
private theorem dict (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    G.IsAntiCompleteBetween {v : V | v ∈ P₁} {v : V | v ∈ P₂} ∧
    G.IsCompleteBetween {v : V | v ∈ Q₁} {v : V | v ∈ Q₂} ∧
    (∀ u ∈ P₁, ∀ w ∈ ({x₁, y₁} : Set V),
      (G.Adj u w ↔ ((u = a₁ ∧ w = x₁) ∨ (u = b₁ ∧ w = y₁)))) ∧
    (∀ u ∈ P₁, ∀ w ∈ ({x₂, y₂} : Set V),
      (G.Adj u w ↔ ((u = a₁ ∧ w = x₂) ∨ (u = b₁ ∧ w = y₂)))) ∧
    (∀ u ∈ P₂, ∀ w ∈ ({x₁, y₁} : Set V),
      (G.Adj u w ↔ ((u = a₂ ∧ w = x₁) ∨ (u = b₂ ∧ w = y₁)))) ∧
    (∀ u ∈ P₂, ∀ w ∈ ({x₂, y₂} : Set V),
      (G.Adj u w ↔ ((u = a₂ ∧ w = y₂) ∨ (u = b₂ ∧ w = x₂)))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, anti, comp, e11, e12, e21, e22, -⟩ :=
    knot_labels h.knot h.isPathFrom_P₁ h.isPathFrom_P₂ h.isAntipathFrom_Q₁ h.isAntipathFrom_Q₂
  exact ⟨anti, comp, e11, e12, e21, e22⟩

/-- The four lists of the knot are pairwise disjoint. -/
theorem disj (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    (∀ v ∈ P₁, v ∉ P₂) ∧ (∀ v ∈ P₁, v ∉ Q₁) ∧ (∀ v ∈ P₁, v ∉ Q₂) ∧
    (∀ v ∈ P₂, v ∉ Q₁) ∧ (∀ v ∈ P₂, v ∉ Q₂) ∧ (∀ v ∈ Q₁, v ∉ Q₂) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ :=
    knot_labels h.knot h.isPathFrom_P₁ h.isPathFrom_P₂ h.isAntipathFrom_Q₁ h.isAntipathFrom_Q₂
  exact ⟨d1, d2, d3, d4, d5, d6⟩

/-- A vertex of `P₁` or `P₂` is different from every vertex of `Q₁` or `Q₂`. -/
theorem ne_p_q (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) {u w : V}
    (hu : u ∈ P₁ ∨ u ∈ P₂) (hw : w ∈ Q₁ ∨ w ∈ Q₂) : u ≠ w := by
  obtain ⟨-, d2, d3, d4, d5, -⟩ := h.disj
  rintro rfl
  rcases hu with hu | hu <;> rcases hw with hw | hw
  exacts [d2 u hu hw, d3 u hu hw, d4 u hu hw, d5 u hu hw]

/-- A vertex of `P₁` is not a vertex of `P₂`. -/
private theorem ne_p₁_p₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) {u w : V}
    (hu : u ∈ P₁) (hw : w ∈ P₂) : u ≠ w := by
  obtain ⟨d1, -⟩ := h.disj
  rintro rfl; exact d1 u hu hw

/-- A vertex of `Q₁` is different from every vertex of `Q₂`. -/
theorem ne_q₁_q₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) {u w : V}
    (hu : u ∈ Q₁) (hw : w ∈ Q₂) : u ≠ w := by
  obtain ⟨-, -, -, -, -, d6⟩ := h.disj
  rintro rfl; exact d6 u hu hw

/-! ### The four path-end neighbourhoods -/

/-- The neighbours of `a₁` in `P₂ ∪ Q₁ ∪ Q₂` are exactly `x₁` and `x₂`. -/
theorem nbrs_a₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj a₁ w}
      = ({x₁, x₂} : Set V) := by
  obtain ⟨anti, -, e11, e12, -, -⟩ := h.dict
  have hab := h.a₁_ne_b₁
  have hxy₁ := h.x₁_ne_y₁
  have hxy₂ := h.x₂_ne_y₂
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set, h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · exact absurd hadj (anti h.a₁_mem hw)
    · rcases hw with rfl | rfl
      · exact Or.inl rfl
      · rcases (e11 a₁ h.a₁_mem w (by simp)).mp hadj with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hc.symm hxy₁
        · exact absurd hc hab
    · rcases hw with rfl | rfl
      · exact Or.inr rfl
      · rcases (e12 a₁ h.a₁_mem w (by simp)).mp hadj with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hc.symm hxy₂
        · exact absurd hc hab
  · intro hw
    rcases hw with rfl | rfl
    · refine ⟨?_, (e11 a₁ h.a₁_mem w (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact Or.inl (Or.inr (by rw [h.q₁_set]; exact Or.inl rfl))
    · refine ⟨?_, (e12 a₁ h.a₁_mem w (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact Or.inr (by rw [h.q₂_set]; exact Or.inl rfl)

/-- The neighbours of `b₁` in `P₂ ∪ Q₁ ∪ Q₂` are exactly `y₁` and `y₂`. -/
theorem nbrs_b₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj b₁ w}
      = ({y₁, y₂} : Set V) := by
  obtain ⟨anti, -, e11, e12, -, -⟩ := h.dict
  have hab := h.a₁_ne_b₁
  have hxy₁ := h.x₁_ne_y₁
  have hxy₂ := h.x₂_ne_y₂
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set, h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · exact absurd hadj (anti h.b₁_mem hw)
    · rcases hw with rfl | rfl
      · rcases (e11 b₁ h.b₁_mem w (by simp)).mp hadj with ⟨hc, -⟩ | ⟨-, hc⟩
        · exact absurd hc.symm hab
        · exact absurd hc hxy₁
      · exact Or.inl rfl
    · rcases hw with rfl | rfl
      · rcases (e12 b₁ h.b₁_mem w (by simp)).mp hadj with ⟨hc, -⟩ | ⟨-, hc⟩
        · exact absurd hc.symm hab
        · exact absurd hc hxy₂
      · exact Or.inr rfl
  · intro hw
    rcases hw with rfl | rfl
    · refine ⟨?_, (e11 b₁ h.b₁_mem w (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      exact Or.inl (Or.inr (by rw [h.q₁_set]; exact Or.inr rfl))
    · refine ⟨?_, (e12 b₁ h.b₁_mem w (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      exact Or.inr (by rw [h.q₂_set]; exact Or.inr rfl)

/-- The neighbours of `a₂` in `P₁ ∪ Q₁ ∪ Q₂` are exactly `x₁` and `y₂`. -/
theorem nbrs_a₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj a₂ w}
      = ({x₁, y₂} : Set V) := by
  obtain ⟨anti, -, -, -, e21, e22⟩ := h.dict
  have hab := h.a₂_ne_b₂
  have hxy₁ := h.x₁_ne_y₁
  have hxy₂ := h.x₂_ne_y₂
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set, h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · exact absurd hadj.symm (anti hw h.a₂_mem)
    · rcases hw with rfl | rfl
      · exact Or.inl rfl
      · rcases (e21 a₂ h.a₂_mem w (by simp)).mp hadj with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hc.symm hxy₁
        · exact absurd hc hab
    · rcases hw with rfl | rfl
      · rcases (e22 a₂ h.a₂_mem w (by simp)).mp hadj with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hc hxy₂
        · exact absurd hc hab
      · exact Or.inr rfl
  · intro hw
    rcases hw with rfl | rfl
    · refine ⟨?_, (e21 a₂ h.a₂_mem w (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact Or.inl (Or.inr (by rw [h.q₁_set]; exact Or.inl rfl))
    · refine ⟨?_, (e22 a₂ h.a₂_mem w (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact Or.inr (by rw [h.q₂_set]; exact Or.inr rfl)

/-- The neighbours of `b₂` in `P₁ ∪ Q₁ ∪ Q₂` are exactly `y₁` and `x₂`. -/
theorem nbrs_b₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj b₂ w}
      = ({y₁, x₂} : Set V) := by
  obtain ⟨anti, -, -, -, e21, e22⟩ := h.dict
  have hab := h.a₂_ne_b₂
  have hxy₁ := h.x₁_ne_y₁
  have hxy₂ := h.x₂_ne_y₂
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set, h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · exact absurd hadj.symm (anti hw h.b₂_mem)
    · rcases hw with rfl | rfl
      · rcases (e21 b₂ h.b₂_mem w (by simp)).mp hadj with ⟨hc, -⟩ | ⟨-, hc⟩
        · exact absurd hc.symm hab
        · exact absurd hc hxy₁
      · exact Or.inl rfl
    · rcases hw with rfl | rfl
      · exact Or.inr rfl
      · rcases (e22 b₂ h.b₂_mem w (by simp)).mp hadj with ⟨hc, -⟩ | ⟨-, hc⟩
        · exact absurd hc.symm hab
        · exact absurd hc.symm hxy₂
  · intro hw
    rcases hw with rfl | rfl
    · refine ⟨?_, (e21 b₂ h.b₂_mem w (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      exact Or.inl (Or.inr (by rw [h.q₁_set]; exact Or.inr rfl))
    · refine ⟨?_, (e22 b₂ h.b₂_mem w (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      exact Or.inr (by rw [h.q₂_set]; exact Or.inl rfl)

/-! ### The four antipath-end neighbourhoods -/

/-- The neighbours of `x₁` in `P₁ ∪ P₂ ∪ Q₂` are exactly `a₁`, `a₂`, `x₂` and `y₂`. -/
theorem nbrs_x₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj x₁ w}
      = ({a₁, a₂, x₂, y₂} : Set V) := by
  obtain ⟨-, comp, e11, -, e21, -⟩ := h.dict
  have hxy₁ := h.x₁_ne_y₁
  have hcx : ∀ u ∈ ({x₂, y₂} : Set V), G.Adj x₁ u := by
    intro u hu
    exact comp h.x₁_mem (by rw [h.q₂_set]; exact hu)
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · rcases (e11 w hw x₁ (by simp)).mp hadj.symm with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact Or.inl hc
      · exact absurd hc hxy₁
    · rcases (e21 w hw x₁ (by simp)).mp hadj.symm with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact Or.inr (Or.inl hc)
      · exact absurd hc hxy₁
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl h.a₁_mem),
        ((e11 w h.a₁_mem x₁ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inl (Or.inr h.a₂_mem),
        ((e21 w h.a₂_mem x₁ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inr (by rw [h.q₂_set]; exact Or.inl rfl), hcx w (Or.inl rfl)⟩
    · exact ⟨Or.inr (by rw [h.q₂_set]; exact Or.inr rfl), hcx w (Or.inr rfl)⟩

/-- The neighbours of `y₁` in `P₁ ∪ P₂ ∪ Q₂` are exactly `b₁`, `b₂`, `x₂` and `y₂`. -/
theorem nbrs_y₁ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂}) : Set V) | G.Adj y₁ w}
      = ({b₁, b₂, x₂, y₂} : Set V) := by
  obtain ⟨-, comp, e11, -, e21, -⟩ := h.dict
  have hxy₁ := h.x₁_ne_y₁
  have hcy : ∀ u ∈ ({x₂, y₂} : Set V), G.Adj y₁ u := by
    intro u hu
    exact comp h.y₁_mem (by rw [h.q₂_set]; exact hu)
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₂_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · rcases (e11 w hw y₁ (by simp)).mp hadj.symm with ⟨-, hc⟩ | ⟨hc, -⟩
      · exact absurd hc.symm hxy₁
      · exact Or.inl hc
    · rcases (e21 w hw y₁ (by simp)).mp hadj.symm with ⟨-, hc⟩ | ⟨hc, -⟩
      · exact absurd hc.symm hxy₁
      · exact Or.inr (Or.inl hc)
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl h.b₁_mem),
        ((e11 w h.b₁_mem y₁ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inl (Or.inr h.b₂_mem),
        ((e21 w h.b₂_mem y₁ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inr (by rw [h.q₂_set]; exact Or.inl rfl), hcy w (Or.inl rfl)⟩
    · exact ⟨Or.inr (by rw [h.q₂_set]; exact Or.inr rfl), hcy w (Or.inr rfl)⟩

/-- The neighbours of `x₂` in `P₁ ∪ P₂ ∪ Q₁` are exactly `a₁`, `b₂`, `x₁` and `y₁`. -/
theorem nbrs_x₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁}) : Set V) | G.Adj x₂ w}
      = ({a₁, b₂, x₁, y₁} : Set V) := by
  obtain ⟨-, comp, -, e12, -, e22⟩ := h.dict
  have hxy₂ := h.x₂_ne_y₂
  have hcx : ∀ u ∈ ({x₁, y₁} : Set V), G.Adj x₂ u := by
    intro u hu
    exact (comp (by rw [h.q₁_set]; exact hu) h.x₂_mem).symm
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · rcases (e12 w hw x₂ (by simp)).mp hadj.symm with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact Or.inl hc
      · exact absurd hc hxy₂
    · rcases (e22 w hw x₂ (by simp)).mp hadj.symm with ⟨-, hc⟩ | ⟨hc, -⟩
      · exact absurd hc hxy₂
      · exact Or.inr (Or.inl hc)
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl h.a₁_mem),
        ((e12 w h.a₁_mem x₂ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inl (Or.inr h.b₂_mem),
        ((e22 w h.b₂_mem x₂ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inr (by rw [h.q₁_set]; exact Or.inl rfl), hcx w (Or.inl rfl)⟩
    · exact ⟨Or.inr (by rw [h.q₁_set]; exact Or.inr rfl), hcx w (Or.inr rfl)⟩

/-- The neighbours of `y₂` in `P₁ ∪ P₂ ∪ Q₁` are exactly `b₁`, `a₂`, `x₁` and `y₁`. -/
theorem nbrs_y₂ (h : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂) :
    {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁}) : Set V) | G.Adj y₂ w}
      = ({b₁, a₂, x₁, y₁} : Set V) := by
  obtain ⟨-, comp, -, e12, -, e22⟩ := h.dict
  have hxy₂ := h.x₂_ne_y₂
  have hcy : ∀ u ∈ ({x₁, y₁} : Set V), G.Adj y₂ u := by
    intro u hu
    exact (comp (by rw [h.q₁_set]; exact hu) h.y₂_mem).symm
  ext w
  constructor
  · rintro ⟨hw, hadj⟩
    rw [h.q₁_set] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hw with (hw | hw) | hw
    · rcases (e12 w hw y₂ (by simp)).mp hadj.symm with ⟨-, hc⟩ | ⟨hc, -⟩
      · exact absurd hc.symm hxy₂
      · exact Or.inl hc
    · rcases (e22 w hw y₂ (by simp)).mp hadj.symm with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact Or.inr (Or.inl hc)
      · exact absurd hc.symm hxy₂
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl h.b₁_mem),
        ((e12 w h.b₁_mem y₂ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inl (Or.inr h.a₂_mem),
        ((e22 w h.a₂_mem y₂ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm⟩
    · exact ⟨Or.inr (by rw [h.q₁_set]; exact Or.inl rfl), hcy w (Or.inl rfl)⟩
    · exact ⟨Or.inr (by rw [h.q₁_set]; exact Or.inr rfl), hcy w (Or.inr rfl)⟩

end ShortAntipathKnot

end PaperLib.PerfectGraph

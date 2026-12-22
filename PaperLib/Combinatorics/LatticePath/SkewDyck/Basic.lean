/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists

/-!
# Marked Ordered Trees, Decorated Dyck Paths, and Skew Dyck Paths

Core types, structural invariants, and step correspondences for marked ordered trees, decorated
Dyck paths, and skew Dyck paths (Deutsch–Munarini–Rinaldi 2010; Kemp 1990).

## Main declarations

- `Combinatorics.MarkedOrderedTree`, `Combinatorics.NonLeafMarkedTree`: mutual inductive types
  for marked ordered trees and non-leaf marked ordered trees, with structural `DecidableEq`.
- `size`, `height`, `levelCount`, `sum_levelCount_eq_size`, `deepestNodes`: basic tree invariants.
- `Combinatorics.DecoratedDyckStep`, `Combinatorics.DecoratedDyckPath`: balanced `{up, downBlack,
  downRed}` lattice paths staying nonnegative and avoiding adjacent `[up, downRed]` and
  `[downRed, up]` pairs.
- `Combinatorics.SkewDyckStep`, `Combinatorics.SkewDyckPath`: balanced `{up, downRight,
  downLeft}` lattice paths staying nonnegative and avoiding adjacent `[up, downLeft]` and
  `[downLeft, up]` pairs.
- `semilength`, `heightAt`, `maxHeight`, `IsPeak`, `peakCountAt`,
  `Combinatorics.decoratedDyckPathEquivSkewDyckPath`: canonical equivalence and metric transport.

## References

* Helmut Prodinger, *Deepest nodes in marked ordered trees*, arXiv:2202.05455 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Marked ordered trees and decidable equality -/

mutual
  /-- A marked ordered tree: a single `leaf`, or a `node` wrapping a non-leaf marked tree. -/
  inductive MarkedOrderedTree : Type
    | leaf : MarkedOrderedTree
    | node : NonLeafMarkedTree → MarkedOrderedTree
    deriving Repr

  /-- A non-leaf marked ordered tree: `unmarked head tail` or `marked left right`. -/
  inductive NonLeafMarkedTree : Type
    | unmarked (head : MarkedOrderedTree) (tail : List MarkedOrderedTree) : NonLeafMarkedTree
    | marked (left : List MarkedOrderedTree) (right : NonLeafMarkedTree) : NonLeafMarkedTree
    deriving Repr
end

mutual
  /-- Structural decidable equality on marked ordered trees. -/
  @[expose] def decEqMarkedOrderedTree : (a b : MarkedOrderedTree) → Decidable (a = b)
    | .leaf, .leaf => isTrue rfl
    | .leaf, .node _ | .node _, .leaf => isFalse (fun h ↦ by cases h)
    | .node t₁, .node t₂ => match decEqNonLeafMarkedTree t₁ t₂ with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun h' ↦ by cases h'; exact h rfl)

  /-- Structural decidable equality on non-leaf marked ordered trees. -/
  @[expose] def decEqNonLeafMarkedTree : (a b : NonLeafMarkedTree) → Decidable (a = b)
    | .unmarked h₁ t₁, .unmarked h₂ t₂ =>
      match decEqMarkedOrderedTree h₁ h₂, decEqMarkedOrderedTreeList t₁ t₂ with
      | isTrue hh, isTrue ht => isTrue (hh ▸ ht ▸ rfl)
      | isFalse hh, _ => isFalse (fun h ↦ by cases h; exact hh rfl)
      | _, isFalse ht => isFalse (fun h ↦ by cases h; exact ht rfl)
    | .unmarked _ _, .marked _ _ | .marked _ _, .unmarked _ _ => isFalse (fun h ↦ by cases h)
    | .marked l₁ r₁, .marked l₂ r₂ =>
      match decEqMarkedOrderedTreeList l₁ l₂, decEqNonLeafMarkedTree r₁ r₂ with
      | isTrue hl, isTrue hr => isTrue (hl ▸ hr ▸ rfl)
      | isFalse hl, _ => isFalse (fun h ↦ by cases h; exact hl rfl)
      | _, isFalse hr => isFalse (fun h ↦ by cases h; exact hr rfl)

  /-- Structural decidable equality on lists of marked ordered trees. -/
  @[expose] def decEqMarkedOrderedTreeList : (a b : List MarkedOrderedTree) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (fun h ↦ by cases h)
    | x :: xs, y :: ys =>
      match decEqMarkedOrderedTree x y, decEqMarkedOrderedTreeList xs ys with
      | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
      | isFalse hx, _ => isFalse (fun h ↦ by cases h; exact hx rfl)
      | _, isFalse hxs => isFalse (fun h ↦ by cases h; exact hxs rfl)
end

/-- Computable decidable equality on `MarkedOrderedTree`. -/
instance instDecidableEqMarkedOrderedTree : DecidableEq MarkedOrderedTree :=
  decEqMarkedOrderedTree

/-- Computable decidable equality on `NonLeafMarkedTree`. -/
instance instDecidableEqNonLeafMarkedTree : DecidableEq NonLeafMarkedTree :=
  decEqNonLeafMarkedTree

mutual
  private theorem tree_ind_aux (P : MarkedOrderedTree → Prop) (Q : NonLeafMarkedTree → Prop)
      (hl : P .leaf) (hn : ∀ t, Q t → P (.node t))
      (hu : ∀ h t, P h → (∀ c ∈ t, P c) → Q (.unmarked h t))
      (hm : ∀ l r, (∀ c ∈ l, P c) → Q r → Q (.marked l r)) : ∀ T, P T
    | .leaf => hl
    | .node t => hn t (nonLeaf_ind_aux P Q hl hn hu hm t)

  private theorem nonLeaf_ind_aux (P : MarkedOrderedTree → Prop) (Q : NonLeafMarkedTree → Prop)
      (hl : P .leaf) (hn : ∀ t, Q t → P (.node t))
      (hu : ∀ h t, P h → (∀ c ∈ t, P c) → Q (.unmarked h t))
      (hm : ∀ l r, (∀ c ∈ l, P c) → Q r → Q (.marked l r)) : ∀ t, Q t
    | .unmarked h t => hu h t (tree_ind_aux P Q hl hn hu hm h) (list_ind_aux P Q hl hn hu hm t)
    | .marked l r => hm l r (list_ind_aux P Q hl hn hu hm l) (nonLeaf_ind_aux P Q hl hn hu hm r)

  private theorem list_ind_aux (P : MarkedOrderedTree → Prop) (Q : NonLeafMarkedTree → Prop)
      (hl : P .leaf) (hn : ∀ t, Q t → P (.node t))
      (hu : ∀ h t, P h → (∀ c ∈ t, P c) → Q (.unmarked h t))
      (hm : ∀ l r, (∀ c ∈ l, P c) → Q r → Q (.marked l r)) :
      ∀ l : List MarkedOrderedTree, ∀ c ∈ l, P c
    | [], _ => fun h ↦ by cases h
    | x :: xs, c => fun h ↦ match List.mem_cons.mp h with
      | Or.inl hcx => hcx ▸ tree_ind_aux P Q hl hn hu hm x
      | Or.inr hxs => list_ind_aux P Q hl hn hu hm xs c hxs
end

/-- Simultaneous structural induction principle for `MarkedOrderedTree` and
`NonLeafMarkedTree`. -/
theorem MarkedOrderedTree.rec_mutual (P : MarkedOrderedTree → Prop) (Q : NonLeafMarkedTree → Prop)
    (hl : P .leaf) (hn : ∀ t, Q t → P (.node t))
    (hu : ∀ h t, P h → (∀ c ∈ t, P c) → Q (.unmarked h t))
    (hm : ∀ l r, (∀ c ∈ l, P c) → Q r → Q (.marked l r)) : (∀ T, P T) ∧ (∀ t, Q t) :=
  ⟨tree_ind_aux P Q hl hn hu hm, nonLeaf_ind_aux P Q hl hn hu hm⟩

/-! ### Size, height, level counts, and deepest nodes -/

mutual
  /-- Number of vertices in a marked ordered tree. -/
  @[expose] def MarkedOrderedTree.size : MarkedOrderedTree → ℕ
    | .leaf => 1
    | .node t => t.size

  /-- Number of vertices in a non-leaf marked ordered tree. -/
  @[expose] def NonLeafMarkedTree.size : NonLeafMarkedTree → ℕ
    | .unmarked head tail => 1 + head.size + MarkedOrderedTree.sizeList tail
    | .marked left right => 1 + MarkedOrderedTree.sizeList left + right.size

  /-- Total vertex count of a list of marked ordered trees. -/
  @[expose] def MarkedOrderedTree.sizeList : List MarkedOrderedTree → ℕ
    | [] => 0
    | c :: cs => c.size + MarkedOrderedTree.sizeList cs
end

private theorem sizeList_eq : ∀ l : List MarkedOrderedTree,
    MarkedOrderedTree.sizeList l = (l.map MarkedOrderedTree.size).sum
  | [] => rfl
  | c :: cs => by rw [MarkedOrderedTree.sizeList, List.map_cons, List.sum_cons, sizeList_eq cs]

@[simp, grind =] theorem MarkedOrderedTree.size_leaf : MarkedOrderedTree.leaf.size = 1 := rfl

@[simp, grind =] theorem MarkedOrderedTree.size_node (t : NonLeafMarkedTree) :
    (MarkedOrderedTree.node t).size = t.size := rfl

@[simp, grind =] theorem NonLeafMarkedTree.size_unmarked (head : MarkedOrderedTree)
    (tail : List MarkedOrderedTree) : (NonLeafMarkedTree.unmarked head tail).size =
      1 + head.size + (tail.map MarkedOrderedTree.size).sum := by
  rw [NonLeafMarkedTree.size, sizeList_eq]

@[simp, grind =] theorem NonLeafMarkedTree.size_marked (left : List MarkedOrderedTree)
    (right : NonLeafMarkedTree) : (NonLeafMarkedTree.marked left right).size =
      1 + (left.map MarkedOrderedTree.size).sum + right.size := by
  rw [NonLeafMarkedTree.size, sizeList_eq]

private theorem size_pos_and_two_le :
    (∀ T : MarkedOrderedTree, 0 < T.size) ∧ (∀ t : NonLeafMarkedTree, 2 ≤ t.size) := by
  apply MarkedOrderedTree.rec_mutual (fun T ↦ 0 < T.size) (fun t ↦ 2 ≤ t.size)
  · decide
  · intro t ht; rw [MarkedOrderedTree.size_node]; omega
  · intro _ _ _ _; rw [NonLeafMarkedTree.size_unmarked]; omega
  · intro _ _ _ _; rw [NonLeafMarkedTree.size_marked]; omega

/-- Every marked ordered tree has at least one vertex. -/
theorem MarkedOrderedTree.size_pos (T : MarkedOrderedTree) : 0 < T.size := size_pos_and_two_le.1 T

/-- Every non-leaf marked ordered tree has at least two vertices. -/
theorem NonLeafMarkedTree.two_le_size (t : NonLeafMarkedTree) : 2 ≤ t.size :=
  size_pos_and_two_le.2 t

mutual
  /-- Vertex length of a longest root-to-leaf path in a marked ordered tree. -/
  @[expose] def MarkedOrderedTree.height : MarkedOrderedTree → ℕ
    | .leaf => 1
    | .node t => t.height

  /-- Vertex length of a longest root-to-leaf path in a non-leaf marked ordered tree. -/
  @[expose] def NonLeafMarkedTree.height : NonLeafMarkedTree → ℕ
    | .unmarked head tail => 1 + max head.height (MarkedOrderedTree.heightList tail)
    | .marked left right => 1 + max (MarkedOrderedTree.heightList left) right.height

  /-- Maximum height across a list of marked ordered trees (`0` when empty). -/
  @[expose] def MarkedOrderedTree.heightList : List MarkedOrderedTree → ℕ
    | [] => 0
    | c :: cs => max c.height (MarkedOrderedTree.heightList cs)
end

private theorem heightList_eq : ∀ l : List MarkedOrderedTree,
    MarkedOrderedTree.heightList l = (l.map MarkedOrderedTree.height).foldr max 0
  | [] => rfl
  | c :: cs => by
    simp only [MarkedOrderedTree.heightList, List.map_cons, List.foldr_cons]; rw [heightList_eq cs]

@[simp, grind =] theorem MarkedOrderedTree.height_leaf : MarkedOrderedTree.leaf.height = 1 := rfl

@[simp, grind =] theorem MarkedOrderedTree.height_node (t : NonLeafMarkedTree) :
    (MarkedOrderedTree.node t).height = t.height := rfl

@[simp, grind =] theorem NonLeafMarkedTree.height_unmarked (head : MarkedOrderedTree)
    (tail : List MarkedOrderedTree) : (NonLeafMarkedTree.unmarked head tail).height =
      1 + max head.height ((tail.map MarkedOrderedTree.height).foldr max 0) := by
  rw [NonLeafMarkedTree.height, heightList_eq]

@[simp, grind =] theorem NonLeafMarkedTree.height_marked (left : List MarkedOrderedTree)
    (right : NonLeafMarkedTree) : (NonLeafMarkedTree.marked left right).height =
      1 + max ((left.map MarkedOrderedTree.height).foldr max 0) right.height := by
  rw [NonLeafMarkedTree.height, heightList_eq]

private theorem height_pos_and_two_le :
    (∀ T : MarkedOrderedTree, 1 ≤ T.height) ∧ (∀ t : NonLeafMarkedTree, 2 ≤ t.height) := by
  apply MarkedOrderedTree.rec_mutual (fun T ↦ 1 ≤ T.height) (fun t ↦ 2 ≤ t.height)
  · decide
  · intro t ht; rw [MarkedOrderedTree.height_node]; omega
  · intro _ _ _ _; rw [NonLeafMarkedTree.height_unmarked]; omega
  · intro _ _ _ _; rw [NonLeafMarkedTree.height_marked]; omega

/-- Every marked ordered tree has height at least `1`. -/
theorem MarkedOrderedTree.height_pos (T : MarkedOrderedTree) : 1 ≤ T.height :=
  height_pos_and_two_le.1 T

/-- Every non-leaf marked ordered tree has height at least `2`. -/
theorem NonLeafMarkedTree.two_le_height (t : NonLeafMarkedTree) : 2 ≤ t.height :=
  height_pos_and_two_le.2 t

private theorem height_le_size_both :
    (∀ T : MarkedOrderedTree, T.height ≤ T.size) ∧
      (∀ t : NonLeafMarkedTree, t.height ≤ t.size) := by
  have hlist : ∀ l : List MarkedOrderedTree, (∀ c ∈ l, c.height ≤ c.size) →
      (l.map MarkedOrderedTree.height).foldr max 0 ≤ (l.map MarkedOrderedTree.size).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      have h1 := hl c List.mem_cons_self
      have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx)); omega
  apply MarkedOrderedTree.rec_mutual (fun T ↦ T.height ≤ T.size) (fun t ↦ t.height ≤ t.size)
  · decide
  · intro t ht; rw [MarkedOrderedTree.height_node, MarkedOrderedTree.size_node]; exact ht
  · intro head tail _ htail; have h1 := hlist tail htail
    rw [NonLeafMarkedTree.height_unmarked, NonLeafMarkedTree.size_unmarked]; omega
  · intro left right hleft _; have h1 := hlist left hleft
    rw [NonLeafMarkedTree.height_marked, NonLeafMarkedTree.size_marked]; omega

/-- The height of a marked ordered tree never exceeds its vertex count. -/
theorem MarkedOrderedTree.height_le_size (T : MarkedOrderedTree) : T.height ≤ T.size :=
  height_le_size_both.1 T

/-- The height of a non-leaf marked ordered tree never exceeds its vertex count. -/
theorem NonLeafMarkedTree.height_le_size (t : NonLeafMarkedTree) : t.height ≤ t.size :=
  height_le_size_both.2 t

mutual
  /-- Number of vertices on level `k` of a marked ordered tree (root at level `1`). -/
  @[expose] def MarkedOrderedTree.levelCount : MarkedOrderedTree → ℕ → ℕ
    | .leaf, 0 => 0
    | .leaf, 1 => 1
    | .leaf, _ + 2 => 0
    | .node t, k => t.levelCount k

  /-- Number of vertices on level `k` of a non-leaf marked ordered tree. -/
  @[expose] def NonLeafMarkedTree.levelCount : NonLeafMarkedTree → ℕ → ℕ
    | _, 0 => 0
    | _, 1 => 1
    | .unmarked head tail, k + 2 =>
      head.levelCount (k + 1) + MarkedOrderedTree.levelCountList tail (k + 1)
    | .marked left right, k + 2 =>
      MarkedOrderedTree.levelCountList left (k + 1) + right.levelCount (k + 1)

  /-- Total level-`k` vertex count across a list of marked ordered trees. -/
  @[expose] def MarkedOrderedTree.levelCountList : List MarkedOrderedTree → ℕ → ℕ
    | [], _ => 0
    | c :: cs, k => c.levelCount k + MarkedOrderedTree.levelCountList cs k
end

private theorem levelCountList_eq (l : List MarkedOrderedTree) (k : ℕ) :
    MarkedOrderedTree.levelCountList l k = (l.map (fun c ↦ c.levelCount k)).sum := by
  induction l with
  | nil => rfl
  | cons c cs ih => rw [MarkedOrderedTree.levelCountList, List.map_cons, List.sum_cons, ih]

@[simp, grind =] theorem NonLeafMarkedTree.levelCount_zero (t : NonLeafMarkedTree) :
    t.levelCount 0 = 0 := by cases t <;> rfl

@[simp, grind =] theorem NonLeafMarkedTree.levelCount_one (t : NonLeafMarkedTree) :
    t.levelCount 1 = 1 := by cases t <;> rfl

@[simp, grind =] theorem MarkedOrderedTree.levelCount_zero (T : MarkedOrderedTree) :
    T.levelCount 0 = 0 := by cases T with | leaf => rfl | node t => exact t.levelCount_zero

@[simp, grind =] theorem MarkedOrderedTree.levelCount_one (T : MarkedOrderedTree) :
    T.levelCount 1 = 1 := by cases T with | leaf => rfl | node t => exact t.levelCount_one

@[simp, grind =] theorem MarkedOrderedTree.levelCount_leaf_add_two (k : ℕ) :
    MarkedOrderedTree.leaf.levelCount (k + 2) = 0 := rfl

@[simp, grind =] theorem MarkedOrderedTree.levelCount_node (t : NonLeafMarkedTree) (k : ℕ) :
    (MarkedOrderedTree.node t).levelCount k = t.levelCount k := rfl

@[simp, grind =] theorem NonLeafMarkedTree.levelCount_unmarked_add_two
    (head : MarkedOrderedTree) (tail : List MarkedOrderedTree) (k : ℕ) :
    (NonLeafMarkedTree.unmarked head tail).levelCount (k + 2) =
      head.levelCount (k + 1) + (tail.map (fun c ↦ c.levelCount (k + 1))).sum := by
  rw [NonLeafMarkedTree.levelCount, levelCountList_eq]

@[simp, grind =] theorem NonLeafMarkedTree.levelCount_marked_add_two
    (left : List MarkedOrderedTree) (right : NonLeafMarkedTree) (k : ℕ) :
    (NonLeafMarkedTree.marked left right).levelCount (k + 2) =
      (left.map (fun c ↦ c.levelCount (k + 1))).sum + right.levelCount (k + 1) := by
  rw [NonLeafMarkedTree.levelCount, levelCountList_eq]

private theorem max_lt_of_one_add_lt {a b n : ℕ} (h : 1 + max a b < n + 1) : max a b < n := by
  omega

private theorem le_of_foldr_max_lt {xs : List ℕ} {m : ℕ} (h : xs.foldr max 0 < m + 1) :
    ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    simp only [List.foldr_cons] at h
    have hm1 := le_max_left a (as.foldr max 0); have hm2 := le_max_right a (as.foldr max 0)
    intro x hx; rcases List.mem_cons.mp hx with rfl | has <;> [omega; exact ih (by omega) x has]

private theorem exists_child_ge_of_list_max_ge {l : List MarkedOrderedTree} {m : ℕ} (hm : 1 ≤ m)
    (h : m ≤ (l.map MarkedOrderedTree.height).foldr max 0) : ∃ c ∈ l, m ≤ c.height := by
  induction l with
  | nil => simp at h; omega
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons] at h
    rcases le_or_gt m a.height with ha | ha
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have hm1 := le_max_left a.height ((as.map MarkedOrderedTree.height).foldr max 0)
      have hm2 := le_max_right a.height ((as.map MarkedOrderedTree.height).foldr max 0)
      obtain ⟨c, hc, hmc⟩ := ih (by omega); exact ⟨c, List.mem_cons_of_mem a hc, hmc⟩

private theorem list_sum_eq_zero_of {α : Type*} (f : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self,
      list_sum_eq_zero_of f xs (fun y hy ↦ h y (List.mem_cons_of_mem x hy))]

private theorem levelCount_add_two_eq_zero :
    ∀ (m : ℕ) (T : MarkedOrderedTree), T.height < m + 2 → T.levelCount (m + 2) = 0
  | 0, T, hT => by cases T with
    | leaf => rfl
    | node t => have := t.two_le_height; rw [MarkedOrderedTree.height_node] at hT; omega
  | m + 1, T, hT => by cases T with
    | leaf => rfl
    | node t => cases t with
      | unmarked head tail =>
        simp only [MarkedOrderedTree.height_node, NonLeafMarkedTree.height_unmarked,
          MarkedOrderedTree.levelCount_node, NonLeafMarkedTree.levelCount_unmarked_add_two] at hT ⊢
        have hmax := max_lt_of_one_add_lt hT
        rw [levelCount_add_two_eq_zero m head (lt_of_le_of_lt (le_max_left _ _) hmax),
          list_sum_eq_zero_of _ tail (fun c hc ↦ levelCount_add_two_eq_zero m c
            (Nat.lt_succ_iff.mpr (le_of_foldr_max_lt
              (lt_of_le_of_lt (le_max_right _ _) hmax) c.height (List.mem_map_of_mem hc))))]
      | marked left right =>
        simp only [MarkedOrderedTree.height_node, NonLeafMarkedTree.height_marked,
          MarkedOrderedTree.levelCount_node, NonLeafMarkedTree.levelCount_marked_add_two] at hT ⊢
        have hmax := max_lt_of_one_add_lt hT
        have hr := levelCount_add_two_eq_zero m (.node right)
          (by rw [MarkedOrderedTree.height_node]; exact lt_of_le_of_lt (le_max_right _ _) hmax)
        rw [MarkedOrderedTree.levelCount_node] at hr
        rw [list_sum_eq_zero_of _ left (fun c hc ↦ levelCount_add_two_eq_zero m c
          (Nat.lt_succ_iff.mpr (le_of_foldr_max_lt
            (lt_of_le_of_lt (le_max_left _ _) hmax) c.height (List.mem_map_of_mem hc)))), hr]

/-- Level counts vanish strictly above the height of a marked ordered tree. -/
theorem MarkedOrderedTree.levelCount_eq_zero_of_height_lt {T : MarkedOrderedTree} {k : ℕ}
    (hk : T.height < k) : T.levelCount k = 0 := by
  rcases k with _ | _ | m
  · exact T.levelCount_zero
  · have := T.height_pos; omega
  · exact levelCount_add_two_eq_zero m T hk

private theorem le_or_le_of_add_one_le_one_add_max {a b m : ℕ} (h : m + 1 + 1 ≤ 1 + max a b) :
    m + 1 ≤ a ∨ m + 1 ≤ b := by omega

private theorem levelCount_succ_pos :
    ∀ (m : ℕ) (T : MarkedOrderedTree), m + 1 ≤ T.height → 0 < T.levelCount (m + 1)
  | 0, T, _ => by simp
  | m + 1, T, hT => by
    have hsum : ∀ l : List MarkedOrderedTree,
        m + 1 ≤ (l.map MarkedOrderedTree.height).foldr max 0 →
        0 < (l.map (fun c ↦ c.levelCount (m + 1))).sum := fun l hl ↦ by
      obtain ⟨c, hc, hmc⟩ := exists_child_ge_of_list_max_ge (by omega : 1 ≤ m + 1) hl
      have := levelCount_succ_pos m c hmc
      have := List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun x : MarkedOrderedTree ↦ x.levelCount (m + 1)) hc)
      omega
    cases T with
    | leaf => rw [MarkedOrderedTree.height_leaf] at hT; omega
    | node t => cases t with
      | unmarked head tail =>
        simp only [MarkedOrderedTree.height_node, NonLeafMarkedTree.height_unmarked,
          MarkedOrderedTree.levelCount_node, NonLeafMarkedTree.levelCount_unmarked_add_two] at hT ⊢
        rcases le_or_le_of_add_one_le_one_add_max hT with hh | ht
        · have := levelCount_succ_pos m head hh; omega
        · have := hsum tail ht; omega
      | marked left right =>
        simp only [MarkedOrderedTree.height_node, NonLeafMarkedTree.height_marked,
          MarkedOrderedTree.levelCount_node, NonLeafMarkedTree.levelCount_marked_add_two] at hT ⊢
        rcases le_or_le_of_add_one_le_one_add_max hT with hl | hr
        · have := hsum left hl; omega
        · have ih := levelCount_succ_pos m (.node right)
            (by rw [MarkedOrderedTree.height_node]; exact hr)
          rw [MarkedOrderedTree.levelCount_node] at ih; omega

/-- Every level from `1` up to `T.height` contains at least one vertex. -/
theorem MarkedOrderedTree.levelCount_pos_of_pos_of_le_height {T : MarkedOrderedTree} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.height) : 0 < T.levelCount k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; exact levelCount_succ_pos m T hk2

/-- For any positive level `h`, level `h + 1` is empty if and only if `T.height ≤ h`. -/
theorem MarkedOrderedTree.levelCount_succ_eq_zero_iff_height_le (T : MarkedOrderedTree)
    {h : ℕ} (hh : 1 ≤ h) : T.levelCount (h + 1) = 0 ↔ T.height ≤ h := by
  refine ⟨fun hz ↦ ?_, fun hle ↦ T.levelCount_eq_zero_of_height_lt (by omega)⟩
  by_contra hlt
  have := T.levelCount_pos_of_pos_of_le_height (by omega : 1 ≤ h + 1) (by omega); omega

private theorem sum_Icc_shift_eq (M : ℕ) (g f : ℕ → ℕ) (h : ∀ m, g (m + 2) = f (m + 1)) :
    ∑ k ∈ Finset.Icc 1 (M + 1), g k = g 1 + ∑ j ∈ Finset.Icc 1 M, f j := by
  have hIcc : Finset.Icc 1 (M + 1) = insert 1 ((Finset.Icc 1 M).image (· + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
    · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | _
      · exact Or.inl rfl
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ heq ↦ by omega)]
  congr 1; exact Finset.sum_congr rfl (fun j hj ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
    exact h m)

private theorem sum_Icc_levelCount_eq_size_of_le :
    (∀ T : MarkedOrderedTree, ∀ N, T.height ≤ N → ∑ k ∈ Finset.Icc 1 N, T.levelCount k = T.size) ∧
    (∀ t : NonLeafMarkedTree, ∀ N,
      t.height ≤ N → ∑ k ∈ Finset.Icc 1 N, t.levelCount k = t.size) := by
  have hmap : ∀ (l : List MarkedOrderedTree) (M : ℕ),
      (∀ c ∈ l, ∑ j ∈ Finset.Icc 1 M, c.levelCount j = c.size) →
      ∑ j ∈ Finset.Icc 1 M, (l.map (fun c ↦ c.levelCount j)).sum =
        (l.map MarkedOrderedTree.size).sum := fun l M hl ↦ by
    induction l with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [hl c List.mem_cons_self, ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx))]
  apply MarkedOrderedTree.rec_mutual
    (fun T ↦ ∀ N, T.height ≤ N → ∑ k ∈ Finset.Icc 1 N, T.levelCount k = T.size)
    (fun t ↦ ∀ N, t.height ≤ N → ∑ k ∈ Finset.Icc 1 N, t.levelCount k = t.size)
  · intro N hN; rw [MarkedOrderedTree.height_leaf] at hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_Icc_shift_eq M _ (fun _ ↦ 0) (fun _ ↦ rfl), MarkedOrderedTree.levelCount_one,
      MarkedOrderedTree.size_leaf, Finset.sum_const_zero]; rfl
  · intro t ht N hN; rw [MarkedOrderedTree.height_node] at hN; exact ht N hN
  · intro head tail hh htail N hN
    have := (NonLeafMarkedTree.unmarked head tail).two_le_height
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [NonLeafMarkedTree.height_unmarked] at hN
    have hmax : max head.height ((tail.map MarkedOrderedTree.height).foldr max 0) ≤ M := by omega
    rw [sum_Icc_shift_eq M _ (fun j ↦ head.levelCount j + (tail.map (fun c ↦ c.levelCount j)).sum)
      (NonLeafMarkedTree.levelCount_unmarked_add_two head tail), NonLeafMarkedTree.levelCount_one,
      NonLeafMarkedTree.size_unmarked, Finset.sum_add_distrib,
      hh M (le_trans (le_max_left _ _) hmax),
      hmap tail M (fun c hc ↦ htail c hc M (le_of_foldr_max_lt
        (Nat.lt_succ_of_le (le_trans (le_max_right _ _) hmax))
        c.height (List.mem_map_of_mem hc)))]; omega
  · intro left right hleft hr N hN
    have := (NonLeafMarkedTree.marked left right).two_le_height
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [NonLeafMarkedTree.height_marked] at hN
    have hmax :
        max ((left.map MarkedOrderedTree.height).foldr max 0) right.height ≤ M := by omega
    rw [sum_Icc_shift_eq M _
      (fun j ↦ (left.map (fun c ↦ c.levelCount j)).sum + right.levelCount j)
      (NonLeafMarkedTree.levelCount_marked_add_two left right), NonLeafMarkedTree.levelCount_one,
      NonLeafMarkedTree.size_marked, Finset.sum_add_distrib,
      hr M (le_trans (le_max_right _ _) hmax),
      hmap left M (fun c hc ↦ hleft c hc M (le_of_foldr_max_lt
        (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hmax))
        c.height (List.mem_map_of_mem hc)))]; omega

/-- Summing level counts from level `1` to `T.height` recovers the total vertex count `T.size`. -/
theorem MarkedOrderedTree.sum_levelCount_eq_size (T : MarkedOrderedTree) :
    ∑ k ∈ Finset.Icc 1 T.height, T.levelCount k = T.size :=
  sum_Icc_levelCount_eq_size_of_le.1 T T.height le_rfl

/-- Number of vertices on the deepest level `T.height` of a marked ordered tree. -/
@[expose] def MarkedOrderedTree.deepestNodes (T : MarkedOrderedTree) : ℕ := T.levelCount T.height

/-- Unfolding lemma expressing `T.deepestNodes` as `T.levelCount T.height`. -/
@[grind =] theorem MarkedOrderedTree.deepestNodes_def (T : MarkedOrderedTree) :
    T.deepestNodes = T.levelCount T.height := rfl

/-- The single-leaf tree has `1` deepest node. -/
@[simp, grind =] theorem MarkedOrderedTree.deepestNodes_leaf :
    MarkedOrderedTree.leaf.deepestNodes = 1 := rfl

/-- Every marked ordered tree has at least one deepest-level vertex. -/
theorem MarkedOrderedTree.deepestNodes_pos (T : MarkedOrderedTree) : 0 < T.deepestNodes :=
  T.levelCount_pos_of_pos_of_le_height T.height_pos le_rfl

/-- The number of deepest-level vertices never exceeds the total vertex count. -/
theorem MarkedOrderedTree.deepestNodes_le_size (T : MarkedOrderedTree) :
    T.deepestNodes ≤ T.size := by
  rw [MarkedOrderedTree.deepestNodes_def, ← T.sum_levelCount_eq_size]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨T.height_pos, le_rfl⟩)

/-! ### Decorated Dyck paths and skew Dyck paths -/

/-- Elementary step of a decorated Dyck path: up `(1, 1)`, black down `(1, -1)`, or red down
`(1, -1)`. -/
inductive DecoratedDyckStep : Type
  | up | downBlack | downRed
  deriving DecidableEq, Repr

/-- A decorated Dyck path: balanced word over `{up, downBlack, downRed}` with nonnegative prefix
heights and no adjacent `[up, downRed]` or `[downRed, up]` pairs. -/
@[ext] structure DecoratedDyckPath : Type where
  /-- Underlying list of decorated Dyck steps. -/
  toList : List DecoratedDyckStep
  /-- Total number of `up` steps equals total number of down steps (`downBlack` plus `downRed`). -/
  count_up_eq : toList.count .up = toList.count .downBlack + toList.count .downRed
  /-- Every prefix of `toList` stays at nonnegative height. -/
  prefix_nonneg : ∀ p, p <+: toList → p.count .downBlack + p.count .downRed ≤ p.count .up
  /-- No `up` step is immediately followed by a `downRed` step. -/
  no_up_downRed : ¬ ([.up, .downRed] <:+: toList)
  /-- No `downRed` step is immediately followed by an `up` step. -/
  no_downRed_up : ¬ ([.downRed, .up] <:+: toList)
  deriving DecidableEq

/-- Elementary step of a skew Dyck path: up `(1, 1)`, down-right `(1, -1)`, or down-left
`(-1, -1)`. -/
inductive SkewDyckStep : Type
  | up | downRight | downLeft
  deriving DecidableEq, Repr

/-- A skew Dyck path: balanced word over `{up, downRight, downLeft}` staying at nonnegative
heights and avoiding adjacent `[up, downLeft]` and `[downLeft, up]` pairs. -/
@[ext] structure SkewDyckPath : Type where
  /-- Underlying list of skew Dyck steps. -/
  toList : List SkewDyckStep
  /-- Total number of `up` steps equals total number of down steps (`downRight` plus `downLeft`). -/
  count_up_eq : toList.count .up = toList.count .downRight + toList.count .downLeft
  /-- Every prefix of `toList` stays at nonnegative height. -/
  prefix_nonneg : ∀ p, p <+: toList → p.count .downRight + p.count .downLeft ≤ p.count .up
  /-- No `up` step is immediately followed by a `downLeft` step. -/
  no_up_downLeft : ¬ ([.up, .downLeft] <:+: toList)
  /-- No `downLeft` step is immediately followed by an `up` step. -/
  no_downLeft_up : ¬ ([.downLeft, .up] <:+: toList)
  deriving DecidableEq

/-- Predicate checking whether index `i` is a peak (`up` followed by a down step) in a decorated
step word. -/
@[expose] def isDecPeakAt (l : List DecoratedDyckStep) (i : ℕ) : Bool :=
  match l[i]?, l[i + 1]? with
  | some .up, some .downBlack => true
  | some .up, some .downRed => true
  | _, _ => false

/-- Unfolding lemma for `isDecPeakAt`. -/
theorem isDecPeakAt_def (l : List DecoratedDyckStep) (i : ℕ) :
    isDecPeakAt l i = match l[i]?, l[i + 1]? with
      | some .up, some .downBlack => true
      | some .up, some .downRed => true
      | _, _ => false := rfl

/-- Semilength (number of up steps) of a decorated Dyck path. -/
@[expose] def DecoratedDyckPath.semilength (p : DecoratedDyckPath) : ℕ := p.toList.count .up

/-- Vertex height of a decorated Dyck path after `k` steps. -/
@[expose] def DecoratedDyckPath.heightAt (p : DecoratedDyckPath) (k : ℕ) : ℕ :=
  (p.toList.take k).count .up -
    ((p.toList.take k).count .downBlack + (p.toList.take k).count .downRed)

/-- Maximum vertex height attained by a decorated Dyck path. -/
@[expose] def DecoratedDyckPath.maxHeight (p : DecoratedDyckPath) : ℕ :=
  ((List.range (p.toList.length + 1)).map p.heightAt).foldr max 0

/-- Predicate asserting that index `i` is a peak (`up` followed by a down step) of `p`. -/
@[expose] def DecoratedDyckPath.IsPeak (p : DecoratedDyckPath) (i : ℕ) : Prop :=
  isDecPeakAt p.toList i = true

/-- Decidable peak predicate on `DecoratedDyckPath`. -/
instance instDecidableIsPeakDecoratedDyckPath (p : DecoratedDyckPath) (i : ℕ) :
    Decidable (p.IsPeak i) :=
  inferInstanceAs (Decidable (isDecPeakAt p.toList i = true))

/-- Number of peaks of a decorated Dyck path at height `h`. -/
@[expose] def DecoratedDyckPath.peakCountAt (p : DecoratedDyckPath) (h : ℕ) : ℕ :=
  ((List.range p.toList.length).filter
    (fun i ↦ isDecPeakAt p.toList i && decide (p.heightAt (i + 1) = h))).length

/-- Predicate checking whether index `i` is a peak (`up` followed by a down step) in a skew step
word. -/
@[expose] def isSkewPeakAt (l : List SkewDyckStep) (i : ℕ) : Bool :=
  match l[i]?, l[i + 1]? with
  | some .up, some .downRight => true
  | some .up, some .downLeft => true
  | _, _ => false

/-- Semilength (number of up steps) of a skew Dyck path. -/
@[expose] def SkewDyckPath.semilength (p : SkewDyckPath) : ℕ := p.toList.count .up

/-- Vertex height of a skew Dyck path after `k` steps. -/
@[expose] def SkewDyckPath.heightAt (p : SkewDyckPath) (k : ℕ) : ℕ :=
  (p.toList.take k).count .up -
    ((p.toList.take k).count .downRight + (p.toList.take k).count .downLeft)

/-- Maximum vertex height attained by a skew Dyck path. -/
@[expose] def SkewDyckPath.maxHeight (p : SkewDyckPath) : ℕ :=
  ((List.range (p.toList.length + 1)).map p.heightAt).foldr max 0

/-- Predicate asserting that index `i` is a peak (`up` followed by a down step) of `p`. -/
@[expose] def SkewDyckPath.IsPeak (p : SkewDyckPath) (i : ℕ) : Prop :=
  isSkewPeakAt p.toList i = true

/-- Decidable peak predicate on `SkewDyckPath`. -/
instance instDecidableIsPeakSkewDyckPath (p : SkewDyckPath) (i : ℕ) :
    Decidable (p.IsPeak i) :=
  inferInstanceAs (Decidable (isSkewPeakAt p.toList i = true))

/-- Number of peaks of a skew Dyck path at height `h`. -/
@[expose] def SkewDyckPath.peakCountAt (p : SkewDyckPath) (h : ℕ) : ℕ :=
  ((List.range p.toList.length).filter
    (fun i ↦ isSkewPeakAt p.toList i && decide (p.heightAt (i + 1) = h))).length

/-! ### Step correspondence between decorated and skew Dyck paths -/

/-- Step relabeling from decorated Dyck steps to skew Dyck steps. -/
@[expose] def DecoratedDyckStep.toSkew : DecoratedDyckStep → SkewDyckStep
  | .up => .up
  | .downBlack => .downRight
  | .downRed => .downLeft

/-- Step relabeling from skew Dyck steps to decorated Dyck steps. -/
@[expose] def SkewDyckStep.toDecorated : SkewDyckStep → DecoratedDyckStep
  | .up => .up
  | .downRight => .downBlack
  | .downLeft => .downRed

private theorem toSkew_injective : Function.Injective DecoratedDyckStep.toSkew := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private theorem toDecorated_injective : Function.Injective SkewDyckStep.toDecorated := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private theorem map_toDecorated_toSkew : ∀ l : List DecoratedDyckStep,
    (l.map DecoratedDyckStep.toSkew).map SkewDyckStep.toDecorated = l
  | [] => rfl
  | s :: l => by
    cases s <;> simp [DecoratedDyckStep.toSkew, SkewDyckStep.toDecorated, map_toDecorated_toSkew l]

private theorem map_toSkew_toDecorated : ∀ l : List SkewDyckStep,
    (l.map SkewDyckStep.toDecorated).map DecoratedDyckStep.toSkew = l
  | [] => rfl
  | s :: l => by
    cases s <;> simp [DecoratedDyckStep.toSkew, SkewDyckStep.toDecorated, map_toSkew_toDecorated l]

private theorem count_map_toSkew_up (l : List DecoratedDyckStep) :
    (l.map DecoratedDyckStep.toSkew).count .up = l.count .up :=
  List.count_map_of_injective l _ toSkew_injective .up

private theorem count_map_toSkew_downRight (l : List DecoratedDyckStep) :
    (l.map DecoratedDyckStep.toSkew).count .downRight = l.count .downBlack :=
  List.count_map_of_injective l _ toSkew_injective .downBlack

private theorem count_map_toSkew_downLeft (l : List DecoratedDyckStep) :
    (l.map DecoratedDyckStep.toSkew).count .downLeft = l.count .downRed :=
  List.count_map_of_injective l _ toSkew_injective .downRed

private theorem infix_two_iff_exists_getElem? {α : Type*} (a b : α) (l : List α) :
    [a, b] <:+: l ↔ ∃ i : ℕ, l[i]? = some a ∧ l[i + 1]? = some b := by
  constructor
  · rintro ⟨s, t, rfl⟩; refine ⟨s.length, by simp, ?_⟩
    have h1 := List.getElem?_append_right (l₁ := s) (l₂ := [a, b] ++ t) (Nat.le_succ s.length)
    rw [List.append_assoc]; simp
  · rintro ⟨i, hi1, hi2⟩; refine ⟨l.take i, l.drop (i + 2), ?_⟩
    have hmid : (l.drop i).take 2 = [a, b] := by
      have h0 : (l.drop i)[0]? = some a := by simpa using hi1
      have h1 : (l.drop i)[1]? = some b := by simpa [Nat.add_comm 1 i] using hi2
      rcases hd : l.drop i with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp_all
    have hsplit : l.drop i = [a, b] ++ l.drop (i + 2) := by
      have htd := List.take_append_drop 2 (l.drop i); rw [hmid, List.drop_drop] at htd
      exact htd.symm
    rw [List.append_assoc, ← hsplit, List.take_append_drop]

private theorem infix_two_map_iff {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (a b : α) (l : List α) : [f a, f b] <:+: l.map f ↔ [a, b] <:+: l := by
  rw [infix_two_iff_exists_getElem?, infix_two_iff_exists_getElem?]; constructor
  · rintro ⟨i, hi1, hi2⟩; rw [List.getElem?_map, Option.map_eq_some_iff] at hi1 hi2
    obtain ⟨x, hx1, hx2⟩ := hi1; obtain ⟨y, hy1, hy2⟩ := hi2
    exact ⟨i, hx1 ▸ congrArg some (hf hx2), hy1 ▸ congrArg some (hf hy2)⟩
  · rintro ⟨i, hi1, hi2⟩
    exact ⟨i, by simp [List.getElem?_map, hi1], by simp [List.getElem?_map, hi2]⟩

private theorem map_step_bal_and_pre {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (u d₁ d₂ : α) (l : List α)
    (hbal : l.count u = l.count d₁ + l.count d₂)
    (hpre : ∀ q, q <+: l → q.count d₁ + q.count d₂ ≤ q.count u) :
    (l.map f).count (f u) = (l.map f).count (f d₁) + (l.map f).count (f d₂) ∧
    (∀ q, q <+: l.map f → q.count (f d₁) + q.count (f d₂) ≤ q.count (f u)) := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [List.count_map_of_injective l f hf, List.count_map_of_injective l f hf,
      List.count_map_of_injective l f hf, hbal]
  · obtain ⟨q₀, hq₀, rfl⟩ := List.prefix_map_iff.mp hq
    rw [List.count_map_of_injective q₀ f hf, List.count_map_of_injective q₀ f hf,
      List.count_map_of_injective q₀ f hf]; exact hpre q₀ hq₀

/-- Maps a decorated Dyck path to a skew Dyck path by turning red down steps into down-left
steps. -/
@[expose] def DecoratedDyckPath.toSkewDyckPath (p : DecoratedDyckPath) : SkewDyckPath where
  toList := p.toList.map DecoratedDyckStep.toSkew
  count_up_eq := by
    exact (map_step_bal_and_pre DecoratedDyckStep.toSkew toSkew_injective
      .up .downBlack .downRed p.toList p.count_up_eq p.prefix_nonneg).1
  prefix_nonneg := by
    exact (map_step_bal_and_pre DecoratedDyckStep.toSkew toSkew_injective
      .up .downBlack .downRed p.toList p.count_up_eq p.prefix_nonneg).2
  no_up_downLeft := by
    exact (infix_two_map_iff _ toSkew_injective .up .downRed p.toList).not.mpr p.no_up_downRed
  no_downLeft_up := by
    exact (infix_two_map_iff _ toSkew_injective .downRed .up p.toList).not.mpr p.no_downRed_up

/-- Maps a skew Dyck path to a decorated Dyck path by turning down-left steps into red down
steps. -/
@[expose] def SkewDyckPath.toDecoratedDyckPath (p : SkewDyckPath) : DecoratedDyckPath where
  toList := p.toList.map SkewDyckStep.toDecorated
  count_up_eq := by
    exact (map_step_bal_and_pre SkewDyckStep.toDecorated toDecorated_injective
      .up .downRight .downLeft p.toList p.count_up_eq p.prefix_nonneg).1
  prefix_nonneg := by
    exact (map_step_bal_and_pre SkewDyckStep.toDecorated toDecorated_injective
      .up .downRight .downLeft p.toList p.count_up_eq p.prefix_nonneg).2
  no_up_downRed := by
    exact (infix_two_map_iff _ toDecorated_injective .up .downLeft p.toList).not.mpr
      p.no_up_downLeft
  no_downRed_up := by
    exact (infix_two_map_iff _ toDecorated_injective .downLeft .up p.toList).not.mpr
      p.no_downLeft_up

/-- Underlying step list of `p.toSkewDyckPath`. -/
@[simp, grind =] theorem DecoratedDyckPath.toList_toSkewDyckPath (p : DecoratedDyckPath) :
    p.toSkewDyckPath.toList = p.toList.map DecoratedDyckStep.toSkew := rfl

/-- Underlying step list of `p.toDecoratedDyckPath`. -/
@[simp, grind =] theorem SkewDyckPath.toList_toDecoratedDyckPath (p : SkewDyckPath) :
    p.toDecoratedDyckPath.toList = p.toList.map SkewDyckStep.toDecorated := rfl

/-- Canonical bijection between decorated Dyck paths and skew Dyck paths. -/
@[expose] def decoratedDyckPathEquivSkewDyckPath : DecoratedDyckPath ≃ SkewDyckPath where
  toFun := DecoratedDyckPath.toSkewDyckPath
  invFun := SkewDyckPath.toDecoratedDyckPath
  left_inv p := by ext1; simp [-List.map_map, map_toDecorated_toSkew]
  right_inv p := by ext1; simp [-List.map_map, map_toSkew_toDecorated]

/-- Forward application of `decoratedDyckPathEquivSkewDyckPath`. -/
@[simp, grind =] theorem decoratedDyckPathEquivSkewDyckPath_apply (p : DecoratedDyckPath) :
    decoratedDyckPathEquivSkewDyckPath p = p.toSkewDyckPath := rfl

/-- Inverse application of `decoratedDyckPathEquivSkewDyckPath`. -/
@[simp, grind =] theorem decoratedDyckPathEquivSkewDyckPath_symm_apply (p : SkewDyckPath) :
    decoratedDyckPathEquivSkewDyckPath.symm p = p.toDecoratedDyckPath := rfl

/-- Semilength is preserved under `DecoratedDyckPath.toSkewDyckPath`. -/
@[simp] theorem semilength_toSkewDyckPath (p : DecoratedDyckPath) :
    p.toSkewDyckPath.semilength = p.semilength := by
  simp only [SkewDyckPath.semilength, DecoratedDyckPath.semilength,
    DecoratedDyckPath.toList_toSkewDyckPath]
  exact count_map_toSkew_up p.toList

/-- Vertex height is preserved under `DecoratedDyckPath.toSkewDyckPath`. -/
@[simp] theorem heightAt_toSkewDyckPath (p : DecoratedDyckPath) (k : ℕ) :
    p.toSkewDyckPath.heightAt k = p.heightAt k := by
  simp only [SkewDyckPath.heightAt, DecoratedDyckPath.heightAt,
    DecoratedDyckPath.toList_toSkewDyckPath, ← List.map_take]
  rw [count_map_toSkew_up, count_map_toSkew_downRight, count_map_toSkew_downLeft]

/-- Maximum height is preserved under `DecoratedDyckPath.toSkewDyckPath`. -/
@[simp] theorem maxHeight_toSkewDyckPath (p : DecoratedDyckPath) :
    p.toSkewDyckPath.maxHeight = p.maxHeight := by
  simp only [SkewDyckPath.maxHeight, DecoratedDyckPath.maxHeight,
    DecoratedDyckPath.toList_toSkewDyckPath, List.length_map]
  congr 1; exact List.map_congr_left (fun k _ ↦ heightAt_toSkewDyckPath p k)

/-- Peak count at height `h` is preserved under `DecoratedDyckPath.toSkewDyckPath`. -/
@[simp] theorem peakCountAt_toSkewDyckPath (p : DecoratedDyckPath) (h : ℕ) :
    p.toSkewDyckPath.peakCountAt h = p.peakCountAt h := by
  have hpk : ∀ l i, isSkewPeakAt (l.map DecoratedDyckStep.toSkew) i = isDecPeakAt l i := by
    intro l i; simp only [isSkewPeakAt, isDecPeakAt, List.getElem?_map]
    cases l[i]? with
    | none => rfl
    | some s => cases s <;> cases l[i + 1]? with | none => rfl | some t => cases t <;> rfl
  rw [SkewDyckPath.peakCountAt, DecoratedDyckPath.peakCountAt]
  have hlen : p.toSkewDyckPath.toList.length = p.toList.length := by simp
  rw [hlen]; congr 1; refine List.filter_congr (fun i _ ↦ ?_)
  have h1 : isSkewPeakAt p.toSkewDyckPath.toList i = isDecPeakAt p.toList i := by
    simpa using hpk p.toList i
  simp only [h1, heightAt_toSkewDyckPath]

end Combinatorics

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Tree.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# 0-1 Trees and Boolean-Catalan Numbers

This module develops the combinatorics and generating-function theory of **0-1 planar binary
trees** and the **Boolean-Catalan numbers** $a_n$ (OEIS A071356, shifted by 1). A 0-1 tree is a
planar binary tree whose binary internal nodes (nodes with two non-leaf children) are labeled with
a Boolean value `some b` (`b : Bool`), while internal nodes with at least one leaf child carry
`none`.

## Main declarations

* `BinaryTree.IsZeroOneTree`, `BinaryTree.ZeroOneTree`, `BinaryTree.numBinaryNodes`: predicate and
  subtype for 0-1 planar binary trees, computable decidability, and binary-node count.
* `BinaryTree.zeroOneTreesOfShape`, `BinaryTree.card_zeroOneTreesOfShape`: finite fiber of 0-1
  trees over a fixed planar binary tree shape `s`, having cardinality `2 ^ s.numBinaryNodes`.
* `BinaryTree.zeroOneTreesOfNumNodesEq`, `BinaryTree.mem_zeroOneTreesOfNumNodesEq_iff`,
  `BinaryTree.zeroOneTreesOfNumNodesEq_card_succ`: recursive finite enumeration of 0-1 trees on
  `n` internal nodes and its quadratic convolution recurrence.
* `Nat.booleanCatalan`, `Nat.booleanCatalan_succ_succ`, `Nat.booleanCatalan_pos`: the
  Boolean-Catalan sequence $a_0 = 0$, $a_1 = 1$,
  $a_{n+2} = 2 a_{n+1} + 2 \sum_{i=2}^{n+1} a_{i-1} a_{n+2-i}$.
* `BinaryTree.card_zeroOneTreesOfNumNodesEq_succ`,
  `BinaryTree.card_zeroOneTreesOfNumNodesEq_of_pos`: exact enumeration showing that
  `(zeroOneTreesOfNumNodesEq n).card = Nat.booleanCatalan n` for all $n \ge 1$.
* `PowerSeries.booleanCatalanSeries`, `PowerSeries.booleanCatalanSeries_eq`,
  `PowerSeries.booleanCatalanSeriesQ`, `PowerSeries.booleanCatalanSeriesQ_sq_identity`,
  `PowerSeries.eq_booleanCatalanSeriesQ_of_functional_eq`: formal ordinary generating function
  $A(X) = X + 2 X A(X) + 2 X A(X)^2$ and its uniqueness over $\mathbb{Q}$.
* `Real.summable_booleanCatalan_real`, `Real.tsum_booleanCatalan_eq`: absolute convergence for
  $|z| < (\sqrt{2} - 1) / 2$ and the closed-form evaluation
  $\sum_{n=0}^{\infty} a_n z^n = (1 - 2 z - \sqrt{1 - 4 z - 4 z^2}) / (4 z)$.

## References

* Miklos Bona, *Stack-sorting preimages and 0-1-trees*, arXiv:2505.18295 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Finset

namespace BinaryTree

/-! ### 0-1 planar binary trees and binary-node counts -/

private theorem numNodes_eq_zero_iff_nil {α : Type*} {t : BinaryTree α} :
    t.numNodes = 0 ↔ t = .nil := by
  cases t <;> simp

/-- A planar binary tree `t : BinaryTree (Option Bool)` is a *0-1 tree* if every internal node
whose left and right subtrees are both non-`nil` carries a binary label `some b` (`b : Bool`),
while every internal node with at least one `nil` child carries `none`. -/
@[expose]
def IsZeroOneTree : BinaryTree (Option Bool) → Prop
  | .nil => True
  | .node b l r =>
    (if l ≠ .nil ∧ r ≠ .nil then b.isSome = true else b = none) ∧
      IsZeroOneTree l ∧ IsZeroOneTree r

@[simp]
theorem isZeroOneTree_nil : IsZeroOneTree .nil := trivial

theorem isZeroOneTree_nil_iff : IsZeroOneTree .nil ↔ True := Iff.rfl

@[simp, grind =]
theorem isZeroOneTree_node_iff (b : Option Bool) (l r : BinaryTree (Option Bool)) :
    IsZeroOneTree (.node b l r) ↔
      (if l ≠ .nil ∧ r ≠ .nil then b.isSome = true else b = none) ∧
        IsZeroOneTree l ∧ IsZeroOneTree r :=
  Iff.rfl

/-- Recursive decision procedure for `BinaryTree.IsZeroOneTree`. -/
@[expose]
def decidableIsZeroOneTree : ∀ t : BinaryTree (Option Bool), Decidable (IsZeroOneTree t)
  | .nil => isTrue trivial
  | .node b l r =>
    have := decidableIsZeroOneTree l
    have := decidableIsZeroOneTree r
    decidable_of_iff
      ((if l ≠ .nil ∧ r ≠ .nil then b.isSome = true else b = none) ∧
        IsZeroOneTree l ∧ IsZeroOneTree r)
      (isZeroOneTree_node_iff b l r).symm

/-- Computable decidability of the 0-1 tree predicate. -/
instance : DecidablePred IsZeroOneTree := decidableIsZeroOneTree

/-- The subtype of 0-1 planar binary trees. -/
abbrev ZeroOneTree : Type := { t : BinaryTree (Option Bool) // t.IsZeroOneTree }

/-- The empty leaf tree as a 0-1 tree. -/
@[expose]
def ZeroOneTree.nil : ZeroOneTree := ⟨.nil, trivial⟩

/-- The single-vertex corolla as a 0-1 tree. -/
@[expose]
def ZeroOneTree.corolla : ZeroOneTree := ⟨.node none .nil .nil, by simp⟩

instance : Nonempty ZeroOneTree := ⟨ZeroOneTree.nil⟩

instance : Nontrivial ZeroOneTree :=
  ⟨⟨ZeroOneTree.nil, ZeroOneTree.corolla, by
    simp [ZeroOneTree.nil, ZeroOneTree.corolla, Subtype.ext_iff]⟩⟩

/-- The number of binary internal nodes of a planar binary tree `t`, i.e., internal nodes
whose left and right subtrees are both non-`nil`. -/
@[expose]
def numBinaryNodes {α : Type*} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r =>
    (match l, r with
      | .node _ _ _, .node _ _ _ => 1
      | _, _ => 0) + l.numBinaryNodes + r.numBinaryNodes

@[simp, grind =]
theorem numBinaryNodes_nil {α : Type*} :
    (nil : BinaryTree α).numBinaryNodes = 0 := rfl

@[simp, grind =]
theorem numBinaryNodes_node {α : Type*} (a : α) (l r : BinaryTree α) :
    (node a l r).numBinaryNodes =
      (match l, r with
        | .node _ _ _, .node _ _ _ => 1
        | _, _ => 0) + l.numBinaryNodes + r.numBinaryNodes := rfl

/-- The number of binary internal nodes never exceeds the total number of internal nodes. -/
theorem numBinaryNodes_le_numNodes {α : Type*} (t : BinaryTree α) :
    t.numBinaryNodes ≤ t.numNodes := by
  induction t with
  | nil => simp
  | node _ l r ihl ihr =>
    simp only [numBinaryNodes_node, numNodes]
    cases l <;> cases r <;> dsimp only <;> omega

/-- Every non-leaf planar binary tree has strictly fewer binary internal nodes than total
internal nodes. -/
theorem numBinaryNodes_lt_numNodes {α : Type*} {t : BinaryTree α}
    (ht : t ≠ .nil) : t.numBinaryNodes < t.numNodes := by
  induction t with
  | nil => exact absurd rfl ht
  | node _ l r ihl ihr =>
    simp only [numBinaryNodes_node, numNodes]
    have hl := numBinaryNodes_le_numNodes l
    have hr := numBinaryNodes_le_numNodes r
    cases l <;> cases r <;> dsimp only
    · omega
    · omega
    · omega
    · have := ihl (by simp)
      omega

/-! ### Finite fibers over fixed tree shapes -/

/-- The finite set of all 0-1 trees whose underlying unlabeled shape is `s : BinaryTree Unit`. -/
@[expose]
def zeroOneTreesOfShape : BinaryTree Unit → Finset (BinaryTree (Option Bool))
  | .nil => {.nil}
  | .node _ l r =>
    (zeroOneTreesOfShape l).biUnion fun l' ↦
      (zeroOneTreesOfShape r).biUnion fun r' ↦
        if ¬ l = .nil ∧ ¬ r = .nil then
          {BinaryTree.node (some false) l' r', BinaryTree.node (some true) l' r'}
        else
          {BinaryTree.node none l' r'}

@[simp, grind =]
theorem zeroOneTreesOfShape_nil : zeroOneTreesOfShape .nil = {.nil} := rfl

theorem mem_zeroOneTreesOfShape_iff (s : BinaryTree Unit) (t : BinaryTree (Option Bool)) :
    t ∈ zeroOneTreesOfShape s ↔ t.IsZeroOneTree ∧ t.map (fun _ ↦ ()) = s := by
  induction s generalizing t with
  | nil =>
    cases t <;> simp [zeroOneTreesOfShape, BinaryTree.map]
  | node u l r ihl ihr =>
    cases u
    cases t with
    | nil =>
      simp only [zeroOneTreesOfShape, Finset.mem_biUnion, isZeroOneTree_nil_iff, BinaryTree.map,
        reduceCtorEq, and_false, iff_false, not_exists, not_and]
      intro l' _ r' _
      split_ifs <;> simp
    | node b l₀ r₀ =>
      simp only [zeroOneTreesOfShape, Finset.mem_biUnion, isZeroOneTree_node_iff, BinaryTree.map,
        BinaryTree.node.injEq, ihl, ihr]
      constructor
      · rintro ⟨l', ⟨hl'_zo, rfl⟩, r', ⟨hr'_zo, rfl⟩, hmem⟩
        split_ifs at hmem with h
        · simp only [Finset.mem_insert, Finset.mem_singleton, BinaryTree.node.injEq] at hmem
          rcases hmem with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
          · have hl_ne : l₀ ≠ BinaryTree.nil := by
              intro hnil; exact h.1 (by simp [hnil, BinaryTree.map])
            have hr_ne : r₀ ≠ BinaryTree.nil := by
              intro hnil; exact h.2 (by simp [hnil, BinaryTree.map])
            refine ⟨⟨?_, hl'_zo, hr'_zo⟩, trivial, rfl, rfl⟩
            simp only [ne_eq, hl_ne, hr_ne, not_false_eq_true, and_self, ↓reduceIte]
            subst hb; rfl
          · have hl_ne : l₀ ≠ BinaryTree.nil := by
              intro hnil; exact h.1 (by simp [hnil, BinaryTree.map])
            have hr_ne : r₀ ≠ BinaryTree.nil := by
              intro hnil; exact h.2 (by simp [hnil, BinaryTree.map])
            refine ⟨⟨?_, hl'_zo, hr'_zo⟩, trivial, rfl, rfl⟩
            simp only [ne_eq, hl_ne, hr_ne, not_false_eq_true, and_self, ↓reduceIte]
            subst hb; rfl
        · simp only [Finset.mem_singleton, BinaryTree.node.injEq] at hmem
          rcases hmem with ⟨hb, rfl, rfl⟩
          have hnot : ¬ (l₀ ≠ BinaryTree.nil ∧ r₀ ≠ BinaryTree.nil) := by
            rintro ⟨hl_ne, hr_ne⟩
            apply h
            refine ⟨?_, ?_⟩
            · cases l₀ <;> simp_all [BinaryTree.map]
            · cases r₀ <;> simp_all [BinaryTree.map]
          refine ⟨⟨?_, hl'_zo, hr'_zo⟩, trivial, rfl, rfl⟩
          simp only [ne_eq, hnot, ↓reduceIte]
          exact hb
      · rintro ⟨⟨hb, hl₀_zo, hr₀_zo⟩, _, rfl, rfl⟩
        refine ⟨l₀, ⟨hl₀_zo, rfl⟩, r₀, ⟨hr₀_zo, rfl⟩, ?_⟩
        by_cases hboth : l₀ ≠ BinaryTree.nil ∧ r₀ ≠ BinaryTree.nil
        · simp only [ne_eq, hboth.1, hboth.2, not_false_eq_true, and_self, ↓reduceIte] at hb
          have hmap : ¬ l₀.map (fun _ ↦ ()) = BinaryTree.nil ∧
              ¬ r₀.map (fun _ ↦ ()) = BinaryTree.nil := by
            refine ⟨?_, ?_⟩
            · cases l₀ <;> simp_all [BinaryTree.map]
            · cases r₀ <;> simp_all [BinaryTree.map]
          simp only [hmap.1, hmap.2, not_false_eq_true, and_self, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton, BinaryTree.node.injEq]
          cases b with
          | none => simp at hb
          | some x => cases x <;> simp
        · simp only [ne_eq, hboth, ↓reduceIte] at hb
          have hmap : ¬ (¬ l₀.map (fun _ ↦ ()) = BinaryTree.nil ∧
              ¬ r₀.map (fun _ ↦ ()) = BinaryTree.nil) := by
            rintro ⟨hl_ne, hr_ne⟩
            apply hboth
            refine ⟨?_, ?_⟩
            · cases l₀ <;> simp_all [BinaryTree.map]
            · cases r₀ <;> simp_all [BinaryTree.map]
          simp only [hmap, ↓reduceIte, Finset.mem_singleton, BinaryTree.node.injEq]
          subst hb
          simp

/-- Every unlabeled shape `s` lifts to `2 ^ s.numBinaryNodes` distinct 0-1 trees. -/
theorem card_zeroOneTreesOfShape (s : BinaryTree Unit) :
    (zeroOneTreesOfShape s).card = 2 ^ s.numBinaryNodes := by
  induction s with
  | nil => simp
  | node u l r ihl ihr =>
    simp only [zeroOneTreesOfShape, numBinaryNodes_node]
    rw [Finset.card_biUnion]
    · have hinner : ∀ l' ∈ zeroOneTreesOfShape l,
          ((zeroOneTreesOfShape r).biUnion fun r' ↦
            if ¬ l = .nil ∧ ¬ r = .nil then
              {BinaryTree.node (some false) l' r', BinaryTree.node (some true) l' r'}
            else
              {BinaryTree.node none l' r'}).card =
            (zeroOneTreesOfShape r).card * (if ¬ l = .nil ∧ ¬ r = .nil then 2 else 1) := by
        intro l' _
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (g := fun _ ↦ if ¬ l = .nil ∧ ¬ r = .nil then 2 else 1)]
          · simp
          · intro r' _
            split_ifs
            · rw [Finset.card_pair (by simp)]
            · simp
        · intro r₁ _ r₂ _ hrne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          split_ifs at ht₁ ht₂
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
            rcases ht₁ with rfl | rfl <;> rcases ht₂ with ht₂ | ht₂
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
          · simp only [Finset.mem_singleton] at ht₁ ht₂
            rw [ht₁] at ht₂
            injection ht₂ with _ _ hr_eq
            exact hrne hr_eq
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_const, smul_eq_mul, ihl, ihr]
      cases l <;> cases r <;> simp [pow_add]
      ring
    · intro l₁ _ l₂ _ hlne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_biUnion] at ht₁ ht₂
      rcases ht₁ with ⟨r₁, _, ht₁⟩
      rcases ht₂ with ⟨r₂, _, ht₂⟩
      split_ifs at ht₁ ht₂
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
        rcases ht₁ with rfl | rfl <;> rcases ht₂ with ht₂ | ht₂
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
      · simp only [Finset.mem_singleton] at ht₁ ht₂
        rw [ht₁] at ht₂
        injection ht₂ with _ hl_eq _
        exact hlne hl_eq

/-! ### Recursive enumeration of 0-1 trees by internal-node count -/

/-- The finite set of all 0-1 trees with exactly `n` internal nodes. -/
def zeroOneTreesOfNumNodesEq : ℕ → Finset (BinaryTree (Option Bool))
  | 0 => {.nil}
  | n + 1 =>
    (Finset.range (n + 1)).attach.biUnion fun k ↦
      have _ := Finset.mem_range.mp k.property
      (zeroOneTreesOfNumNodesEq k.val).biUnion fun l ↦
        (zeroOneTreesOfNumNodesEq (n - k.val)).biUnion fun r ↦
          if k.val = 0 ∨ n - k.val = 0 then {BinaryTree.node none l r}
          else {BinaryTree.node (some false) l r, BinaryTree.node (some true) l r}
termination_by n => n
decreasing_by all_goals omega

@[simp, grind =]
theorem zeroOneTreesOfNumNodesEq_zero : zeroOneTreesOfNumNodesEq 0 = {.nil} := by
  rw [zeroOneTreesOfNumNodesEq]

theorem zeroOneTreesOfNumNodesEq_succ (n : ℕ) :
    zeroOneTreesOfNumNodesEq (n + 1) =
      (Finset.range (n + 1)).biUnion fun k ↦
        (zeroOneTreesOfNumNodesEq k).biUnion fun l ↦
          (zeroOneTreesOfNumNodesEq (n - k)).biUnion fun r ↦
            if k = 0 ∨ n - k = 0 then {BinaryTree.node none l r}
            else {BinaryTree.node (some false) l r, BinaryTree.node (some true) l r} := by
  rw [zeroOneTreesOfNumNodesEq]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, l, hl, r, hr, hmem⟩
    exact ⟨k, hk, l, hl, r, hr, hmem⟩
  · rintro ⟨k, hk, l, hl, r, hr, hmem⟩
    exact ⟨k, hk, l, hl, r, hr, hmem⟩

/-- Membership in `zeroOneTreesOfNumNodesEq n` characterizes 0-1 trees with `n` internal nodes. -/
theorem mem_zeroOneTreesOfNumNodesEq_iff (n : ℕ) (t : BinaryTree (Option Bool)) :
    t ∈ zeroOneTreesOfNumNodesEq n ↔ t.IsZeroOneTree ∧ t.numNodes = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      cases t <;> simp [zeroOneTreesOfNumNodesEq_zero]
    | succ m =>
      cases t with
      | nil =>
        simp only [zeroOneTreesOfNumNodesEq_succ, Finset.mem_biUnion, isZeroOneTree_nil_iff,
          numNodes, true_and]
        constructor
        · rintro ⟨k, _, l, _, r, _, hmem⟩
          split_ifs at hmem <;> simp at hmem
        · intro h
          omega
      | node b l r =>
        rw [zeroOneTreesOfNumNodesEq_succ]
        constructor
        · simp only [Finset.mem_biUnion, Finset.mem_range, isZeroOneTree_node_iff, numNodes]
          rintro ⟨k, hk, l', hl', r', hr', hmem⟩
          rw [ih k (Nat.lt_succ_of_le (Nat.le_of_lt_succ hk))] at hl'
          rw [ih (m - k) (by omega)] at hr'
          have hl_zero : k = 0 ↔ l' = BinaryTree.nil := by
            rw [← hl'.2]; exact numNodes_eq_zero_iff_nil
          have hr_zero : m - k = 0 ↔ r' = BinaryTree.nil := by
            rw [← hr'.2]; exact numNodes_eq_zero_iff_nil
          split_ifs at hmem with h0
          · simp only [Finset.mem_singleton, BinaryTree.node.injEq] at hmem
            rcases hmem with ⟨hb, hl_eq, hr_eq⟩
            rw [← hl_eq] at hl'
            rw [← hr_eq] at hr'
            have hnot : ¬ (l ≠ BinaryTree.nil ∧ r ≠ BinaryTree.nil) := by
              rcases h0 with h0 | h0
              · exact fun h ↦ h.1 (hl_eq.trans (hl_zero.mp h0))
              · exact fun h ↦ h.2 (hr_eq.trans (hr_zero.mp h0))
            refine ⟨⟨?_, hl'.1, hr'.1⟩, by omega⟩
            simp only [ne_eq, hnot, ↓reduceIte]
            exact hb
          · simp only [Finset.mem_insert, Finset.mem_singleton, BinaryTree.node.injEq] at hmem
            have hboth : l ≠ BinaryTree.nil ∧ r ≠ BinaryTree.nil := by
              rcases hmem with ⟨_, hl_eq, hr_eq⟩ | ⟨_, hl_eq, hr_eq⟩
              · rw [hl_eq, hr_eq]
                exact ⟨mt hl_zero.mpr (by omega), mt hr_zero.mpr (by omega)⟩
              · rw [hl_eq, hr_eq]
                exact ⟨mt hl_zero.mpr (by omega), mt hr_zero.mpr (by omega)⟩
            rcases hmem with ⟨hb, hl_eq, hr_eq⟩ | ⟨hb, hl_eq, hr_eq⟩
            · rw [← hl_eq] at hl'
              rw [← hr_eq] at hr'
              refine ⟨⟨?_, hl'.1, hr'.1⟩, by omega⟩
              simp only [ne_eq, hboth.1, hboth.2, not_false_eq_true, and_self, ↓reduceIte]
              subst hb; rfl
            · rw [← hl_eq] at hl'
              rw [← hr_eq] at hr'
              refine ⟨⟨?_, hl'.1, hr'.1⟩, by omega⟩
              simp only [ne_eq, hboth.1, hboth.2, not_false_eq_true, and_self, ↓reduceIte]
              subst hb; rfl
        · simp only [isZeroOneTree_node_iff, numNodes]
          rintro ⟨⟨hb, hl_zo, hr_zo⟩, hnum⟩
          simp only [Finset.mem_biUnion, Finset.mem_range]
          refine ⟨l.numNodes, by omega, l, ?_, r, ?_, ?_⟩
          · exact (ih l.numNodes (by omega) l).mpr ⟨hl_zo, rfl⟩
          · have hr_eq : m - l.numNodes = r.numNodes := by omega
            rw [hr_eq]
            exact (ih r.numNodes (by omega) r).mpr ⟨hr_zo, rfl⟩
          · have hl_zero : l.numNodes = 0 ↔ l = BinaryTree.nil := numNodes_eq_zero_iff_nil
            have hr_zero : m - l.numNodes = 0 ↔ r = BinaryTree.nil := by
              have : m - l.numNodes = r.numNodes := by omega
              rw [this]; exact numNodes_eq_zero_iff_nil
            by_cases hboth : l ≠ BinaryTree.nil ∧ r ≠ BinaryTree.nil
            · simp only [ne_eq, hboth.1, hboth.2, not_false_eq_true, and_self, ↓reduceIte] at hb
              have hnot0 : ¬ (l.numNodes = 0 ∨ m - l.numNodes = 0) := by
                rintro (h0 | h0)
                · exact hboth.1 (hl_zero.mp h0)
                · exact hboth.2 (hr_zero.mp h0)
              simp only [hnot0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                BinaryTree.node.injEq]
              cases b with
              | none => simp at hb
              | some x => cases x <;> simp
            · simp only [ne_eq, hboth, ↓reduceIte] at hb
              have h0 : l.numNodes = 0 ∨ m - l.numNodes = 0 := by
                by_cases hl' : l = BinaryTree.nil
                · exact Or.inl (hl_zero.mpr hl')
                · have hr' : r = BinaryTree.nil := by
                    by_contra hr'
                    exact hboth ⟨hl', hr'⟩
                  exact Or.inr (hr_zero.mpr hr')
              simp only [h0, ↓reduceIte, Finset.mem_singleton, BinaryTree.node.injEq]
              subst hb
              simp

/-- The recursive convolution identity for the cardinality of `zeroOneTreesOfNumNodesEq (n + 1)`. -/
theorem zeroOneTreesOfNumNodesEq_card_succ (n : ℕ) :
    (zeroOneTreesOfNumNodesEq (n + 1)).card =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 0 ∨ n - k = 0 then 1 else 2) *
          (zeroOneTreesOfNumNodesEq k).card * (zeroOneTreesOfNumNodesEq (n - k)).card := by
  rw [zeroOneTreesOfNumNodesEq_succ, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.card_biUnion]
    · have hinner : ∀ l ∈ zeroOneTreesOfNumNodesEq k,
          ((zeroOneTreesOfNumNodesEq (n - k)).biUnion fun r ↦
            if k = 0 ∨ n - k = 0 then {BinaryTree.node none l r}
            else {BinaryTree.node (some false) l r, BinaryTree.node (some true) l r}).card =
            (zeroOneTreesOfNumNodesEq (n - k)).card *
              (if k = 0 ∨ n - k = 0 then 1 else 2) := by
        intro l _
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (g := fun _ ↦ if k = 0 ∨ n - k = 0 then 1 else 2)]
          · simp
          · intro r _
            split_ifs
            · simp
            · rw [Finset.card_pair (by simp)]
        · intro r₁ _ r₂ _ hrne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          split_ifs at ht₁ ht₂
          · simp_all
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
            rcases ht₁ with rfl | rfl <;> rcases ht₂ with ht₂ | ht₂
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
            · injection ht₂ with _ _ hr_eq; exact hrne hr_eq
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_const, smul_eq_mul]
      ring
    · intro l₁ _ l₂ _ hlne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_biUnion] at ht₁ ht₂
      rcases ht₁ with ⟨r₁, _, ht₁⟩
      rcases ht₂ with ⟨r₂, _, ht₂⟩
      split_ifs at ht₁ ht₂
      · simp_all
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
        rcases ht₁ with rfl | rfl <;> rcases ht₂ with ht₂ | ht₂
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
        · injection ht₂ with _ hl_eq _; exact hlne hl_eq
  · intro k₁ hk₁ k₂ hk₂ hkne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_biUnion] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, hl₁, r₁, _, ht₁⟩
    rcases ht₂ with ⟨l₂, hl₂, r₂, _, ht₂⟩
    have hl₁_num : l₁.numNodes = k₁ := ((mem_zeroOneTreesOfNumNodesEq_iff k₁ l₁).mp hl₁).2
    have hl₂_num : l₂.numNodes = k₂ := ((mem_zeroOneTreesOfNumNodesEq_iff k₂ l₂).mp hl₂).2
    split_ifs at ht₁ ht₂
    · simp_all
    · simp_all
    · simp_all
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with ht₂ | ht₂
      · injection ht₂ with _ hl_eq _
        exact hkne (hl₁_num.symm.trans ((congrArg numNodes hl_eq).trans hl₂_num))
      · injection ht₂ with _ hl_eq _
        exact hkne (hl₁_num.symm.trans ((congrArg numNodes hl_eq).trans hl₂_num))
      · injection ht₂ with _ hl_eq _
        exact hkne (hl₁_num.symm.trans ((congrArg numNodes hl_eq).trans hl₂_num))
      · injection ht₂ with _ hl_eq _
        exact hkne (hl₁_num.symm.trans ((congrArg numNodes hl_eq).trans hl₂_num))

theorem zeroOneTreesOfNumNodesEq_zero_card : (zeroOneTreesOfNumNodesEq 0).card = 1 := by
  rw [zeroOneTreesOfNumNodesEq_zero, Finset.card_singleton]

end BinaryTree

end

public section

/-! ### Boolean-Catalan numbers -/

namespace Nat

private def booleanCatalanRec : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    2 * booleanCatalanRec (n + 1) +
      2 * ∑ x ∈ (Finset.Icc 2 (n + 1)).attach,
        have _ := Finset.mem_Icc.mp x.property
        booleanCatalanRec (x.val - 1) * booleanCatalanRec (n + 2 - x.val)
termination_by n => n
decreasing_by all_goals omega

/-- The `n`-th Boolean-Catalan number $a_n$ (OEIS A071356, shifted by 1), with $a_0 = 0$, $a_1 = 1$,
and
$$a_{n+2} = 2 a_{n+1} + 2 \sum_{i=2}^{n+1} a_{i-1} a_{n+2-i},$$
counting 0-1 planar binary trees with $n$ internal nodes for every $n \ge 1$. -/
def booleanCatalan : ℕ → ℕ := booleanCatalanRec

private theorem booleanCatalan_eq_rec (n : ℕ) : booleanCatalan n = booleanCatalanRec n := rfl

@[simp, grind =]
theorem booleanCatalan_zero : booleanCatalan 0 = 0 := by
  rw [booleanCatalan_eq_rec, booleanCatalanRec]

@[simp, grind =]
theorem booleanCatalan_one : booleanCatalan 1 = 1 := by
  rw [booleanCatalan_eq_rec, booleanCatalanRec]

/-- Quadratic convolution recurrence for `Nat.booleanCatalan (n + 2)`. -/
theorem booleanCatalan_succ_succ (n : ℕ) :
    booleanCatalan (n + 2) =
      2 * booleanCatalan (n + 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n + 1), booleanCatalan (i - 1) * booleanCatalan (n + 2 - i) := by
  rw [booleanCatalan_eq_rec, booleanCatalanRec]
  simp only [← booleanCatalan_eq_rec]
  congr 2
  exact Finset.sum_attach (Finset.Icc 2 (n + 1))
    (fun y ↦ booleanCatalan (y - 1) * booleanCatalan (n + 2 - y))

/-- Convolution form of the Boolean-Catalan recurrence over `Finset.range (n + 2)`. -/
theorem booleanCatalan_succ_succ_range (n : ℕ) :
    booleanCatalan (n + 2) =
      2 * booleanCatalan (n + 1) +
        2 * ∑ k ∈ Finset.range (n + 2), booleanCatalan k * booleanCatalan (n + 1 - k) := by
  rw [booleanCatalan_succ_succ]
  congr 2
  rw [Finset.sum_range_succ, Nat.sub_self, booleanCatalan_zero, mul_zero, add_zero,
    Finset.sum_range_succ', booleanCatalan_zero, zero_mul, add_zero]
  change ∑ x ∈ Finset.Ico 2 (n + 2), booleanCatalan (x - 1) * booleanCatalan (n + 2 - x) =
    ∑ k ∈ Finset.range n, booleanCatalan (k + 1) * booleanCatalan (n + 1 - (k + 1))
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : n + 2 - 2 = n := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrArg₂ (· * ·)
    (congrArg booleanCatalan (by omega))
    (congrArg booleanCatalan (by omega))

@[simp, grind =]
theorem booleanCatalan_two : booleanCatalan 2 = 2 := by
  rw [booleanCatalan_succ_succ]; simp

@[simp, grind =]
theorem booleanCatalan_three : booleanCatalan 3 = 6 := by
  rw [booleanCatalan_succ_succ]; simp

@[simp, grind =]
theorem booleanCatalan_four : booleanCatalan 4 = 20 := by
  rw [booleanCatalan_succ_succ, Finset.sum_Icc_succ_top (by omega)]; simp

@[simp, grind =]
theorem booleanCatalan_five : booleanCatalan 5 = 72 := by
  rw [booleanCatalan_succ_succ, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]
  simp

@[simp, grind =]
theorem booleanCatalan_six : booleanCatalan 6 = 272 := by
  rw [booleanCatalan_succ_succ, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp

/-- Every Boolean-Catalan number $a_n$ with $n \ge 1$ is strictly positive. -/
theorem booleanCatalan_pos {n : ℕ} (hn : 1 ≤ n) : 0 < booleanCatalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · simp
    · rw [booleanCatalan_succ_succ]
      have h1 : 0 < booleanCatalan (m + 1) := ih (m + 1) (by omega) (by omega)
      omega

end Nat

end

public section

/-! ### Exact enumeration of 0-1 trees by Boolean-Catalan numbers -/

namespace BinaryTree

/-- For every `n : ℕ`, there are `Nat.booleanCatalan (n + 1)` 0-1 trees with `n + 1` internal
nodes. -/
theorem card_zeroOneTreesOfNumNodesEq_succ (n : ℕ) :
    (zeroOneTreesOfNumNodesEq (n + 1)).card = Nat.booleanCatalan (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [zeroOneTreesOfNumNodesEq_card_succ 0]
      simp
    | succ m =>
      rw [zeroOneTreesOfNumNodesEq_card_succ (m + 1), Nat.booleanCatalan_succ_succ_range]
      have htop : (if m + 1 = 0 ∨ m + 1 - (m + 1) = 0 then 1 else 2) = 1 := by
        split_ifs <;> omega
      have hbot : (if (0 : ℕ) = 0 ∨ m + 1 - 0 = 0 then 1 else 2) = 1 := by
        split_ifs <;> omega
      rw [Finset.sum_range_succ, htop, Nat.sub_self, zeroOneTreesOfNumNodesEq_zero_card,
        ih m (by omega)]
      rw [Finset.sum_range_succ', hbot, Nat.sub_zero, zeroOneTreesOfNumNodesEq_zero_card,
        ih m (by omega)]
      simp only [one_mul, mul_one]
      have hmid : ∑ k ∈ Finset.range m,
          (if k + 1 = 0 ∨ m + 1 - (k + 1) = 0 then 1 else 2) *
            (zeroOneTreesOfNumNodesEq (k + 1)).card *
            (zeroOneTreesOfNumNodesEq (m + 1 - (k + 1))).card =
          2 * ∑ k ∈ Finset.range (m + 2),
            Nat.booleanCatalan k * Nat.booleanCatalan (m + 1 - k) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.booleanCatalan_zero, mul_zero, add_zero,
          Finset.sum_range_succ', Nat.booleanCatalan_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < m := Finset.mem_range.mp hk
        have hif : (if k + 1 = 0 ∨ m + 1 - (k + 1) = 0 then 1 else 2) = 2 := by
          by_cases h : k + 1 = 0 ∨ m + 1 - (k + 1) = 0
          · exfalso; rcases h with h | h <;> omega
          · simp only [h, ↓reduceIte]
        rw [hif, ih k (by omega)]
        have hidx : m + 1 - (k + 1) = (m - k - 1) + 1 := by omega
        rw [hidx, ih (m - k - 1) (by omega)]
        ring
      rw [hmid]
      ring

/-- For every `n ≥ 1`, the number of 0-1 trees with `n` internal nodes is `Nat.booleanCatalan n`. -/
theorem card_zeroOneTreesOfNumNodesEq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (zeroOneTreesOfNumNodesEq n).card = Nat.booleanCatalan n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact card_zeroOneTreesOfNumNodesEq_succ m

theorem zeroOneTreesOfNumNodesEq_three_card : (zeroOneTreesOfNumNodesEq 3).card = 6 := by
  rw [card_zeroOneTreesOfNumNodesEq_succ 2, Nat.booleanCatalan_three]

end BinaryTree

/-! ### Formal ordinary generating function -/

namespace PowerSeries

/-- The formal ordinary generating function $A(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{N}[[X]]$
of the Boolean-Catalan numbers. -/
@[expose]
def booleanCatalanSeries : PowerSeries ℕ := PowerSeries.mk Nat.booleanCatalan

@[simp]
theorem coeff_booleanCatalanSeries (n : ℕ) :
    coeff n booleanCatalanSeries = Nat.booleanCatalan n :=
  coeff_mk n _

@[simp]
theorem constantCoeff_booleanCatalanSeries : constantCoeff booleanCatalanSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_booleanCatalanSeries, Nat.booleanCatalan_zero]

/-- The formal functional equation $A(X) = X + 2 X A(X) + 2 X A(X)^2$ in $\mathbb{N}[[X]]$. -/
theorem booleanCatalanSeries_eq :
    booleanCatalanSeries =
      X + 2 * X * booleanCatalanSeries + 2 * X * booleanCatalanSeries ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp [sq, mul_assoc, coeff_succ_X_mul]
  · simp only [coeff_booleanCatalanSeries, map_add, coeff_X]
    have hX : (if m + 1 + 1 = 1 then (1 : ℕ) else 0) = 0 := by simp
    have h1 :
        coeff (m + 2) (2 * X * booleanCatalanSeries) = 2 * Nat.booleanCatalan (m + 1) := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, coeff_booleanCatalanSeries]
    have h2 : coeff (m + 2) (2 * X * booleanCatalanSeries ^ 2) =
        2 * ∑ k ∈ Finset.range (m + 2),
          Nat.booleanCatalan k * Nat.booleanCatalan (m + 1 - k) := by
      rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, sq, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ coeff i booleanCatalanSeries * coeff j booleanCatalanSeries)]
      simp
    rw [hX, zero_add, h1, h2, Nat.booleanCatalan_succ_succ_range]

/-- The rational ordinary generating function of the Boolean-Catalan numbers in
$\mathbb{Q}[[X]]$. -/
@[expose]
def booleanCatalanSeriesQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) booleanCatalanSeries

@[simp]
theorem coeff_booleanCatalanSeriesQ (n : ℕ) :
    coeff n booleanCatalanSeriesQ = (Nat.booleanCatalan n : ℚ) := by
  simp [booleanCatalanSeriesQ]

@[simp]
theorem constantCoeff_booleanCatalanSeriesQ : constantCoeff booleanCatalanSeriesQ = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_booleanCatalanSeriesQ, Nat.booleanCatalan_zero,
    Nat.cast_zero]

/-- The rational generating function satisfies $A(X) = X + 2 X A(X) + 2 X A(X)^2$ in
$\mathbb{Q}[[X]]$. -/
theorem booleanCatalanSeriesQ_eq :
    booleanCatalanSeriesQ =
      X + 2 * X * booleanCatalanSeriesQ + 2 * X * booleanCatalanSeriesQ ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) booleanCatalanSeries_eq
  simp only [map_add, map_mul, map_pow, map_X, map_ofNat] at h
  exact h

/-- The quadratic discriminant identity $(1 - 2 X - 4 X A(X))^2 = 1 - 4 X - 4 X^2$ in
$\mathbb{Q}[[X]]$. -/
theorem booleanCatalanSeriesQ_sq_identity :
    (1 - 2 * X - 4 * X * booleanCatalanSeriesQ) ^ 2 = 1 - 4 * X - 4 * X ^ 2 := by
  linear_combination -(8 * X) * booleanCatalanSeriesQ_eq

/-- Uniqueness of the formal power series solution to $F = X + 2 X F + 2 X F^2$ with zero
constant term over $\mathbb{Q}$. -/
theorem eq_booleanCatalanSeriesQ_of_functional_eq {F : PowerSeries ℚ}
    (h0 : constantCoeff F = 0) (heq : F = X + 2 * X * F + 2 * X * F ^ 2) :
    F = booleanCatalanSeriesQ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [coeff_zero_eq_constantCoeff, h0, ← coeff_zero_eq_constantCoeff,
        coeff_booleanCatalanSeriesQ, Nat.booleanCatalan_zero, Nat.cast_zero]
    · have hF1 : coeff 1 F = 1 := by
        rw [heq]
        simp only [map_add, coeff_X, ↓reduceIte]
        have h1 : coeff 1 (2 * X * F) = 0 := by
          rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, h0,
            mul_zero]
        have h2 : coeff 1 (2 * X * F ^ 2) = 0 := by
          rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, sq, coeff_mul,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff,
            h0]
          ring
        rw [h1, h2]
        ring
      rw [hF1, coeff_booleanCatalanSeriesQ, Nat.booleanCatalan_one, Nat.cast_one]
    · have hFm : coeff (m + 2) F = coeff (m + 2) booleanCatalanSeriesQ := by
        conv_lhs => rw [heq]
        conv_rhs => rw [booleanCatalanSeriesQ_eq]
        simp only [map_add, coeff_X]
        have h1 :
            coeff (m + 2) (2 * X * F) = coeff (m + 2) (2 * X * booleanCatalanSeriesQ) := by
          rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, mul_assoc, coeff_ofNat_mul,
            coeff_succ_X_mul, ih (m + 1) (by omega)]
        have h2 : coeff (m + 2) (2 * X * F ^ 2) =
            coeff (m + 2) (2 * X * booleanCatalanSeriesQ ^ 2) := by
          rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, sq, coeff_mul,
            mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, sq, coeff_mul]
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [ih p.1 (by omega), ih p.2 (by omega)]
        rw [h1, h2]
      exact hFm

end PowerSeries

/-! ### Analytic closed form within the radius of convergence -/

namespace Real

private lemma discriminant_pos_of_abs_lt {z : ℝ} (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    0 < 1 - 4 * z - 4 * z ^ 2 ∧ 0 < 1 - 4 * |z| - 4 * |z| ^ 2 := by
  have h1 : 2 * |z| + 1 < Real.sqrt 2 := by linarith
  have h1_nonneg : 0 ≤ 2 * |z| + 1 := by positivity
  have hsq : (2 * |z| + 1) ^ 2 < (Real.sqrt 2) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg h1_nonneg, abs_of_nonneg (Real.sqrt_nonneg 2)]; exact h1)
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have habs : 0 < 1 - 4 * |z| - 4 * |z| ^ 2 := by linarith [sq_nonneg |z|]
  have hle : z ≤ |z| := le_abs_self z
  have hsq_eq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  refine ⟨?_, habs⟩
  nlinarith

private noncomputable def booleanCatalanBound (r : ℝ) : ℝ :=
  if r = 0 then 0 else (1 - 2 * r - Real.sqrt (1 - 4 * r - 4 * r ^ 2)) / (4 * r)

private lemma booleanCatalanBound_nonneg {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.sqrt 2 - 1) / 2) :
    0 ≤ booleanCatalanBound r := by
  unfold booleanCatalanBound
  split_ifs with h0
  · exact le_rfl
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have hdisc : 0 < 1 - 4 * r - 4 * r ^ 2 :=
      (discriminant_pos_of_abs_lt (z := r) (by rwa [abs_of_nonneg hr0])).1
    have h2r : 0 < 1 - 2 * r := by
      have hsqrt : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hsqrt_le : Real.sqrt (1 - 4 * r - 4 * r ^ 2) ≤ 1 - 2 * r := by
      rw [Real.sqrt_le_left (le_of_lt h2r)]
      nlinarith
    exact div_nonneg (by linarith) (by positivity)

private lemma booleanCatalanBound_eq {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.sqrt 2 - 1) / 2) :
    booleanCatalanBound r =
      r + 2 * r * booleanCatalanBound r + 2 * r * booleanCatalanBound r ^ 2 := by
  unfold booleanCatalanBound
  split_ifs with h0
  · subst h0; ring
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have hdisc : 0 ≤ 1 - 4 * r - 4 * r ^ 2 :=
      le_of_lt (discriminant_pos_of_abs_lt (z := r) (by rwa [abs_of_nonneg hr0])).1
    set s := Real.sqrt (1 - 4 * r - 4 * r ^ 2)
    have hs2 : s ^ 2 = 1 - 4 * r - 4 * r ^ 2 := Real.sq_sqrt hdisc
    have h4r : 4 * r ≠ 0 := by positivity
    set B := (1 - 2 * r - s) / (4 * r)
    have hB : 4 * r * B = 1 - 2 * r - s := mul_div_cancel₀ _ h4r
    have hmul : 8 * r * (r + 2 * r * B + 2 * r * B ^ 2 - B) = 0 := by
      calc 8 * r * (r + 2 * r * B + 2 * r * B ^ 2 - B)
        _ = 8 * r ^ 2 + 4 * r * (4 * r * B) + (4 * r * B) ^ 2 - 2 * (4 * r * B) := by ring
        _ = 8 * r ^ 2 + 4 * r * (1 - 2 * r - s) + (1 - 2 * r - s) ^ 2 - 2 * (1 - 2 * r - s) := by
            rw [hB]
        _ = s ^ 2 - (1 - 4 * r - 4 * r ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr hs2
    exact (eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left (by positivity))).symm

private lemma sum_range_booleanCatalan_le {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.sqrt 2 - 1) / 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, (Nat.booleanCatalan n : ℝ) * r ^ n ≤ booleanCatalanBound r := by
  have hB0 : 0 ≤ booleanCatalanBound r := booleanCatalanBound_nonneg hr0 hr
  have hBeq : booleanCatalanBound r =
      r + 2 * r * booleanCatalanBound r + 2 * r * booleanCatalanBound r ^ 2 :=
    booleanCatalanBound_eq hr0 hr
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | _ | m
    · simp [hB0]
    · simp [hB0]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.booleanCatalan_zero,
        Nat.booleanCatalan_one, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, zero_mul,
        one_mul, zero_add]
      have : 0 ≤ 2 * r * booleanCatalanBound r + 2 * r * booleanCatalanBound r ^ 2 := by
        positivity
      linarith
    · generalize hS_def :
          (∑ n ∈ Finset.range (m + 2), (Nat.booleanCatalan n : ℝ) * r ^ n) = S
      have hS_nonneg : 0 ≤ S := by
        rw [← hS_def]; exact Finset.sum_nonneg fun i _ ↦ by positivity
      have hS_le : S ≤ booleanCatalanBound r := by
        rw [← hS_def]; exact ih (m + 2) (by omega)
      have hsplit : ∑ n ∈ Finset.range (m + 3), (Nat.booleanCatalan n : ℝ) * r ^ n =
          r + ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 2) : ℝ) * r ^ (n + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [zero_add, Nat.booleanCatalan_zero, Nat.booleanCatalan_one, Nat.cast_zero,
          zero_mul, add_zero, Nat.cast_one, pow_one, one_mul]
        rw [add_comm]
      have hterm1 :
          ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 1) : ℝ) * r ^ (n + 1) ≤ S := by
        rw [← hS_def]
        have hsub : ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 1) : ℝ) * r ^ (n + 1) =
            ∑ n ∈ Finset.range (m + 2), (Nat.booleanCatalan n : ℝ) * r ^ n := by
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.booleanCatalan_zero, Nat.cast_zero, zero_mul, add_zero]
        exact le_of_eq hsub
      have hterm2 : ∑ n ∈ Finset.range (m + 1),
          (∑ k ∈ Finset.range (n + 2),
            (Nat.booleanCatalan k : ℝ) * r ^ k *
              ((Nat.booleanCatalan (n + 1 - k) : ℝ) * r ^ (n + 1 - k))) ≤ S ^ 2 := by
        rw [← hS_def, sq, Finset.sum_mul_sum]
        let g : ℕ × ℕ → ℝ := fun p ↦
          (Nat.booleanCatalan p.1 : ℝ) * r ^ p.1 *
            ((Nat.booleanCatalan p.2 : ℝ) * r ^ p.2)
        have hsig : ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 2), g (k, n + 1 - k) =
            ∑ p ∈ (Finset.range (m + 1)).sigma (fun n ↦ Finset.range (n + 2)),
              g (p.2, p.1 + 1 - p.2) := by
          rw [Finset.sum_sigma]
        calc ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 2), g (k, n + 1 - k)
          _ = ∑ p ∈ ((Finset.range (m + 1)).sigma (fun n ↦ Finset.range (n + 2))).image
                (fun p ↦ (p.2, p.1 + 1 - p.2)), g p := by
              rw [hsig, Finset.sum_image]
              intro p₁ hp₁ p₂ hp₂ heq
              cases p₁ with
              | mk a₁ b₁ =>
                cases p₂ with
                | mk a₂ b₂ =>
                  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
                    Prod.mk.injEq] at hp₁ hp₂ heq
                  have ha : a₁ = a₂ := by omega
                  have hb : b₁ = b₂ := heq.1
                  subst ha hb
                  rfl
          _ ≤ ∑ p ∈ (Finset.range (m + 2)) ×ˢ (Finset.range (m + 2)), g p := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by dsimp [g]; positivity)
              intro q hq
              rw [Finset.mem_image] at hq
              rcases hq with ⟨p, hp, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hp
              simp only [Finset.mem_product, Finset.mem_range]
              omega
          _ = ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2), g (i, j) :=
              Finset.sum_product _ _ g
      have hrec : ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 2) : ℝ) * r ^ (n + 2) =
          2 * r * ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 1) : ℝ) * r ^ (n + 1) +
            2 * r * ∑ n ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (n + 2),
                (Nat.booleanCatalan k : ℝ) * r ^ k *
                  ((Nat.booleanCatalan (n + 1 - k) : ℝ) * r ^ (n + 1 - k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Nat.booleanCatalan_succ_succ_range]
        push_cast
        have hpow1 : r ^ (n + 2) = r * r ^ (n + 1) := by ring
        have hpow2 : ∀ k ∈ Finset.range (n + 2),
            r * r ^ (n + 1) = r * (r ^ k * r ^ (n + 1 - k)) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hexp : n + 1 = k + (n + 1 - k) := by omega
          conv_lhs => rw [hexp, pow_add]
        rw [add_mul, hpow1]
        congr 1
        · ring
        · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hpow2 k hk]
          ring
      have hquad : r + 2 * r * S + 2 * r * S ^ 2 ≤ booleanCatalanBound r := by
        have hsq : S ^ 2 ≤ booleanCatalanBound r ^ 2 := by nlinarith
        nlinarith
      calc ∑ n ∈ Finset.range (m + 3), (Nat.booleanCatalan n : ℝ) * r ^ n
        _ = r + ∑ n ∈ Finset.range (m + 1), (Nat.booleanCatalan (n + 2) : ℝ) * r ^ (n + 2) :=
            hsplit
        _ ≤ r + (2 * r * S + 2 * r * S ^ 2) := by
            rw [hrec]
            nlinarith
        _ = r + 2 * r * S + 2 * r * S ^ 2 := by ring
        _ ≤ booleanCatalanBound r := hquad

/-- The Boolean-Catalan power series $\sum_{n=0}^{\infty} a_n z^n$ converges absolutely for every
real $z$ with $|z| < (\sqrt{2} - 1) / 2$. -/
theorem summable_booleanCatalan_real {z : ℝ} (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    Summable fun n ↦ (Nat.booleanCatalan n : ℝ) * z ^ n := by
  have habs : Summable fun n ↦ (Nat.booleanCatalan n : ℝ) * |z| ^ n :=
    summable_of_sum_range_le (fun _ ↦ by positivity)
      (sum_range_booleanCatalan_le (abs_nonneg z) hz)
  have hnorm : Summable fun n ↦ ‖(Nat.booleanCatalan n : ℝ) * z ^ n‖ := by
    convert habs using 1
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact Summable.of_norm hnorm

private lemma tsum_cauchy_shift {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (hanorm : Summable fun n ↦ ‖a n‖) :
    ∑' n, ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k) = (∑' n, a n) ^ 2 := by
  have hall : Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * a (n - k) :=
    Summable.of_norm (summable_norm_sum_mul_range_of_summable_norm hanorm hanorm)
  have h1 : (∑' n, a n) ^ 2 = ∑' n, ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by
    rw [sq]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hanorm hanorm
  have h2 := hall.tsum_eq_zero_add
  have h0 : ∑ k ∈ Finset.range 1, a k * a (0 - k) = 0 := by simp [ha0]
  rw [h1, h2, h0, zero_add]

private lemma tsum_quad_of_rec {a : ℕ → ℝ} {z : ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = z)
    (hanorm : Summable fun n ↦ ‖a n‖)
    (hrec : ∀ n, a (n + 2) = 2 * z * a (n + 1) +
      2 * z * ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k)) :
    (∑' n, a n) = z + 2 * z * (∑' n, a n) + 2 * z * (∑' n, a n) ^ 2 := by
  have hsum : Summable a := Summable.of_norm hanorm
  have hstep1 : Summable fun n ↦ a (n + 1) := (summable_nat_add_iff 1).mpr hsum
  have hall : Summable fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * a (n - k) :=
    Summable.of_norm (summable_norm_sum_mul_range_of_summable_norm hanorm hanorm)
  have hstep2 : Summable fun n ↦ ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k) :=
    (summable_nat_add_iff 1).mpr hall
  have hS_split : (∑' n, a n) = z + ∑' n, a (n + 2) := by
    rw [hsum.tsum_eq_zero_add, hstep1.tsum_eq_zero_add, ha0, ha1, zero_add]
  have hS1 : ∑' n, a (n + 1) = ∑' n, a n := by
    symm
    rw [hsum.tsum_eq_zero_add, ha0, zero_add]
  have htail : ∑' n, a (n + 2) = 2 * z * (∑' n, a n) + 2 * z * (∑' n, a n) ^ 2 := by
    calc ∑' n, a (n + 2)
      _ = ∑' n, (2 * z * a (n + 1) +
            2 * z * ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k)) :=
          tsum_congr hrec
      _ = (∑' n, 2 * z * a (n + 1)) +
            ∑' n, 2 * z * ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k) :=
          (hstep1.mul_left (2 * z)).tsum_add (hstep2.mul_left (2 * z))
      _ = 2 * z * (∑' n, a (n + 1)) +
            2 * z * ∑' n, ∑ k ∈ Finset.range (n + 2), a k * a (n + 1 - k) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = 2 * z * (∑' n, a n) + 2 * z * (∑' n, a n) ^ 2 := by
          rw [hS1, tsum_cauchy_shift ha0 hanorm]
  linarith [hS_split, htail]

private lemma tsum_booleanCatalan_quad {z : ℝ} (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    (∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n) =
      z + 2 * z * (∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n) +
        2 * z * (∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n) ^ 2 := by
  have hsum_norm : Summable fun n ↦ ‖(Nat.booleanCatalan n : ℝ) * z ^ n‖ := by
    convert summable_booleanCatalan_real (z := |z|) (by rwa [abs_abs]) using 1
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  refine tsum_quad_of_rec (by simp) (by simp) hsum_norm fun n ↦ ?_
  rw [Nat.booleanCatalan_succ_succ_range]
  push_cast
  have hpow1 : z ^ (n + 2) = z * z ^ (n + 1) := by ring
  have hpow2 : ∀ k ∈ Finset.range (n + 2),
      z * z ^ (n + 1) = z * (z ^ k * z ^ (n + 1 - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hexp : n + 1 = k + (n + 1 - k) := by omega
    conv_lhs => rw [hexp, pow_add]
  rw [add_mul, hpow1]
  congr 1
  · ring
  · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpow2 k hk]
    ring

/-- Closed-form analytic evaluation of the Boolean-Catalan ordinary generating function for
$0 < |z| < (\sqrt{2} - 1) / 2$. -/
theorem tsum_booleanCatalan_eq {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    ∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n =
      (1 - 2 * z - Real.sqrt (1 - 4 * z - 4 * z ^ 2)) / (4 * z) := by
  have hsum_norm : Summable fun n ↦ ‖(Nat.booleanCatalan n : ℝ) * z ^ n‖ := by
    convert summable_booleanCatalan_real (z := |z|) (by rwa [abs_abs]) using 1
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hquad_raw := tsum_booleanCatalan_quad hz
  have habs_raw : |∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n| ≤ booleanCatalanBound |z| := by
    calc |∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n|
      _ = ‖∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖(Nat.booleanCatalan n : ℝ) * z ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n, (Nat.booleanCatalan n : ℝ) * |z| ^ n := by
          refine tsum_congr fun n ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      _ ≤ booleanCatalanBound |z| :=
          Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
            (sum_range_booleanCatalan_le (abs_nonneg z) hz)
  generalize (∑' n, (Nat.booleanCatalan n : ℝ) * z ^ n) = S at hquad_raw habs_raw ⊢
  have hsq_id : (1 - 2 * z - 4 * z * S) ^ 2 = 1 - 4 * z - 4 * z ^ 2 := by
    linear_combination -(8 * z) * hquad_raw
  have hpos_lhs : 0 < 1 - 2 * z - 4 * z * S := by
    have hzabs : 0 < |z| := abs_pos.mpr hz0
    have hdisc_abs : 0 < 1 - 4 * |z| - 4 * |z| ^ 2 := (discriminant_pos_of_abs_lt hz).2
    have hB_lt : 4 * |z| * booleanCatalanBound |z| < 1 - 2 * |z| := by
      unfold booleanCatalanBound
      split_ifs with h0
      · exact absurd h0 (ne_of_gt hzabs)
      · have hsqrt_pos : 0 < Real.sqrt (1 - 4 * |z| - 4 * |z| ^ 2) := Real.sqrt_pos.mpr hdisc_abs
        have hcancel :
            4 * |z| * ((1 - 2 * |z| - Real.sqrt (1 - 4 * |z| - 4 * |z| ^ 2)) / (4 * |z|)) =
            1 - 2 * |z| - Real.sqrt (1 - 4 * |z| - 4 * |z| ^ 2) :=
          mul_div_cancel₀ _ (by positivity)
        linarith
    have h4zS : 4 * z * S ≤ 4 * |z| * |S| := by
      calc 4 * z * S ≤ |4 * z * S| := le_abs_self _
        _ = 4 * |z| * |S| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hzle : z ≤ |z| := le_abs_self z
    nlinarith
  have hroot : 1 - 2 * z - 4 * z * S = Real.sqrt (1 - 4 * z - 4 * z ^ 2) := by
    rw [← Real.sqrt_sq (le_of_lt hpos_lhs), hsq_id]
  have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  rw [eq_div_iff h4z]
  linarith

end Real

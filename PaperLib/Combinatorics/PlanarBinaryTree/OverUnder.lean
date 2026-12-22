/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.List.Nodup

/-!
# Over and Under Grafting, Spine Decompositions, and Right-Leaf Weights on Planar Binary Trees

This module develops Loday's *over* (`/`) and *under* (`\`) grafting operations on planar binary
trees `BinaryTree Unit`, together with left and right combs, the mirror involution, right-oriented
leaf counts, canonical spine decompositions, unique factorizations into over- and under-irreducible
trees, the unital infinitesimal cocycle identities, and V-shaped trees.

## Main declarations

* `BinaryTree.corolla`, `BinaryTree.NonLeafTree`: the single-vertex corolla `Y` and the subtype
  of non-leaf planar binary trees.
* `BinaryTree.over`, `BinaryTree.under`: Loday's over and under grafting operations, their
  associativity (`over_assoc`, `under_assoc`), duplicial associativity on non-leaf middle trees
  (`over_under_assoc`), non-commutativity witnesses (`over_comm_false`, `under_comm_false`), and
  two-sided cancellativity (`over_left_injective`, `over_right_injective`,
  `under_left_injective`, `under_right_injective`).
* `BinaryTree.leftComb`, `BinaryTree.rightComb`, `BinaryTree.mirror`: left/right comb trees and
  the left-right reflection involution intertwining `over` and `under`.
* `BinaryTree.numRightLeaves`, `BinaryTree.rightLeafExcess`: count of right-oriented leaves and its
  excess above `1`, with exact additivity laws under `over`, `under`, and root grafting.
* `BinaryTree.underDecomp`, `BinaryTree.overDecomp`: duplicate-free canonical enumerations of all
  under- and over-factorizations of a tree, with characterization (`mem_underDecomp_iff`,
  `mem_overDecomp_iff`), coassociativity permutations (`underDecomp_coassoc_perm`,
  `overDecomp_coassoc_perm`), and unital infinitesimal cocycle laws (`underDecomp_under_perm`,
  `overDecomp_over_perm`, `sum_underDecomp_under_add`, `sum_overDecomp_over_add`).
* `BinaryTree.IsUnderPrime`, `BinaryTree.IsOverPrime`, `BinaryTree.underFactorsEquiv`,
  `BinaryTree.overFactorsEquiv`: unique factorization of planar binary trees into under- and
  over-irreducibles, realizing `(BinaryTree Unit, under, nil)` and `(BinaryTree Unit, over, nil)`
  as free monoids.
* `BinaryTree.vTree`, `BinaryTree.IsVTree`: V-shaped trees `(leftComb p) / (Y \ rightComb q)` and
  their bijective characterization.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Exploring Werner Krandick's Binary Tree Jump Statistics*,
  arXiv:2407.12218 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BinaryTree

namespace BinaryTree

/-! ### Corolla and non-leaf trees -/

/-- The single-vertex planar binary tree (the corolla `Y`), with two leaves. -/
def corolla : BinaryTree Unit := .node () .nil .nil

theorem corolla_def : corolla = .nil △ .nil := rfl

@[simp, grind =] theorem numNodes_corolla : corolla.numNodes = 1 := rfl

@[simp, grind =] theorem numLeaves_corolla : corolla.numLeaves = 2 := rfl

@[simp] theorem corolla_ne_nil : corolla ≠ .nil := by simp [corolla]

@[simp] theorem left_corolla : corolla.left = .nil := rfl

@[simp] theorem right_corolla : corolla.right = .nil := rfl

/-- The subtype of non-leaf planar binary trees (trees with at least one internal vertex). -/
abbrev NonLeafTree : Type := { t : BinaryTree Unit // t ≠ .nil }

/-- The corolla as a non-leaf planar binary tree. -/
def NonLeafTree.corolla : NonLeafTree := ⟨BinaryTree.corolla, corolla_ne_nil⟩

/-- `NonLeafTree` is inhabited by the corolla. -/
instance : Nonempty NonLeafTree := ⟨NonLeafTree.corolla⟩

/-- `NonLeafTree` has at least two distinct trees (the corolla and `leftComb 2`). -/
instance : Nontrivial NonLeafTree :=
  ⟨⟨⟨corolla, corolla_ne_nil⟩, ⟨corolla △ .nil, by simp⟩, by simp [corolla]⟩⟩

@[simp, grind =]
theorem numNodes_eq_zero_iff {t : BinaryTree Unit} : t.numNodes = 0 ↔ t = .nil := by
  cases t <;> simp

@[simp, grind =]
theorem numNodes_pos_iff_ne_nil {t : BinaryTree Unit} : 0 < t.numNodes ↔ t ≠ .nil := by
  rw [Nat.pos_iff_ne_zero, ne_eq, numNodes_eq_zero_iff]

@[simp, grind =]
theorem one_le_numNodes_iff_ne_nil {t : BinaryTree Unit} : 1 ≤ t.numNodes ↔ t ≠ .nil :=
  numNodes_pos_iff_ne_nil

/-! ### Loday's over and under grafting operations -/

/-- Loday's *over* grafting `u.over v`: grafts `u` onto the leftmost leaf of `v`. -/
def over : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | u, .nil => u
  | u, .node _ l r => (over u l) △ r

/-- Loday's *under* grafting `u.under v`: grafts `v` onto the rightmost leaf of `u`. -/
def under : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, v => v
  | .node _ l r, v => l △ (under r v)

@[simp, grind =] theorem over_nil (u : BinaryTree Unit) : u.over .nil = u := rfl

@[simp, grind =] theorem over_node (u l r : BinaryTree Unit) : u.over (l △ r) = (u.over l) △ r :=
  rfl

@[simp, grind =] theorem nil_over (v : BinaryTree Unit) : (.nil : BinaryTree Unit).over v = v := by
  induction v using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =] theorem nil_under (v : BinaryTree Unit) : (.nil : BinaryTree Unit).under v = v :=
  rfl

@[simp, grind =] theorem under_node (l r v : BinaryTree Unit) : (l △ r).under v = l △ (r.under v) :=
  rfl

@[simp, grind =] theorem under_nil (u : BinaryTree Unit) : u.under .nil = u := by
  induction u using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =]
theorem numNodes_over (u v : BinaryTree Unit) : (u.over v).numNodes = u.numNodes + v.numNodes := by
  induction v using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl _ => simp only [over_node, numNodes, ihl]; omega

@[simp, grind =]
theorem numNodes_under (u v : BinaryTree Unit) :
    (u.under v).numNodes = u.numNodes + v.numNodes := by
  induction u using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr => simp only [under_node, numNodes, ihr]; omega

@[simp, grind =]
theorem over_eq_nil_iff {u v : BinaryTree Unit} : u.over v = .nil ↔ u = .nil ∧ v = .nil := by
  rw [← numNodes_eq_zero_iff, numNodes_over, Nat.add_eq_zero_iff,
    numNodes_eq_zero_iff, numNodes_eq_zero_iff]

@[simp, grind =]
theorem under_eq_nil_iff {u v : BinaryTree Unit} : u.under v = .nil ↔ u = .nil ∧ v = .nil := by
  rw [← numNodes_eq_zero_iff, numNodes_under, Nat.add_eq_zero_iff,
    numNodes_eq_zero_iff, numNodes_eq_zero_iff]

@[simp] theorem over_corolla (u : BinaryTree Unit) : u.over corolla = u △ .nil := rfl

@[simp] theorem corolla_under (v : BinaryTree Unit) : corolla.under v = .nil △ v := rfl

/-- Root grafting factors as `l △ r = l.over (corolla.under r)`. -/
theorem node_eq_over_corolla_under (l r : BinaryTree Unit) :
    l △ r = l.over (corolla.under r) := rfl

/-- Root grafting factors as `l △ r = (l.over corolla).under r`. -/
theorem node_eq_over_corolla_under' (l r : BinaryTree Unit) :
    l △ r = (l.over corolla).under r := rfl

/-- Associativity of over grafting. -/
theorem over_assoc (x y z : BinaryTree Unit) : (x.over y).over z = x.over (y.over z) := by
  induction z using BinaryTree.unitRecOn <;> simp [*]

/-- Associativity of under grafting. -/
theorem under_assoc (x y z : BinaryTree Unit) : (x.under y).under z = x.under (y.under z) := by
  induction x using BinaryTree.unitRecOn <;> simp [*]

/-- Duplicial associativity: `(x.over y).under z = x.over (y.under z)` whenever the middle tree
`y` is non-leaf. -/
theorem over_under_assoc (x : BinaryTree Unit) {y : BinaryTree Unit} (hy : y ≠ .nil)
    (z : BinaryTree Unit) : (x.over y).under z = x.over (y.under z) := by
  cases y with | nil => exact absurd rfl hy | node u l r => cases u; rfl

/-- Sharpness witness for `over_under_assoc`: duplicial associativity fails when `y = .nil`. -/
theorem over_under_assoc_nil_false :
    ¬ ∀ x z : BinaryTree Unit,
      (x.over .nil).under z = x.over ((.nil : BinaryTree Unit).under z) := fun h ↦ by
  have h0 := h corolla corolla; simp [corolla] at h0

/-- Non-commutativity witness for `over` on `BinaryTree Unit`. -/
theorem over_comm_false : ∃ u v : BinaryTree Unit, u.over v ≠ v.over u :=
  ⟨corolla, .nil △ corolla, by simp [corolla]⟩

/-- Non-commutativity witness for `under` on `BinaryTree Unit`. -/
theorem under_comm_false : ∃ u v : BinaryTree Unit, u.under v ≠ v.under u :=
  ⟨corolla △ .nil, corolla, by simp [corolla]⟩

/-! ### Left and right combs, mirror involution, cancellativity, and right-oriented leaves -/

/-- Left-right mirror reflection of a planar binary tree. -/
def mirror : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node _ l r => (mirror r) △ (mirror l)

@[simp, grind =] theorem mirror_nil : mirror .nil = .nil := rfl

@[simp, grind =] theorem mirror_node (l r : BinaryTree Unit) :
    mirror (l △ r) = (mirror r) △ (mirror l) := rfl

@[simp, grind =] theorem mirror_corolla : mirror corolla = corolla := rfl

@[simp, grind =] theorem mirror_mirror (t : BinaryTree Unit) : t.mirror.mirror = t := by
  induction t using BinaryTree.unitRecOn <;> simp [*]

theorem mirror_involutive : Function.Involutive mirror := mirror_mirror

theorem mirror_injective : Function.Injective mirror := mirror_involutive.injective

@[simp] theorem mirror_inj {u v : BinaryTree Unit} : u.mirror = v.mirror ↔ u = v :=
  mirror_injective.eq_iff

@[simp, grind =] theorem mirror_eq_nil_iff {t : BinaryTree Unit} : t.mirror = .nil ↔ t = .nil :=
  ⟨fun h ↦ mirror_injective (by simpa using h), fun h ↦ by simp [h]⟩

@[simp, grind =]
theorem numNodes_mirror (t : BinaryTree Unit) : t.mirror.numNodes = t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr => simp only [mirror_node, numNodes, ihl, ihr]; omega

/-- Mirror reflection intertwines `over` and `under` in reversed order. -/
theorem mirror_over (u v : BinaryTree Unit) : (u.over v).mirror = v.mirror.under u.mirror := by
  induction v using BinaryTree.unitRecOn <;> simp [*]

/-- Mirror reflection intertwines `under` and `over` in reversed order. -/
theorem mirror_under (u v : BinaryTree Unit) : (u.under v).mirror = v.mirror.over u.mirror := by
  induction u using BinaryTree.unitRecOn <;> simp [*]

/-- Left cancellation / injectivity of `u ↦ u.over v`. -/
theorem over_left_injective (v : BinaryTree Unit) :
    Function.Injective (fun u : BinaryTree Unit ↦ u.over v) := by
  induction v using BinaryTree.unitRecOn with
  | base => exact fun _ _ h ↦ h
  | ind l r ihl _ => exact fun _ _ h ↦ ihl (by simpa [over_node] using h)

/-- Right cancellation / injectivity of `v ↦ u.over v`. -/
theorem over_right_injective (u : BinaryTree Unit) :
    Function.Injective (fun v : BinaryTree Unit ↦ u.over v) := by
  intro v₁ v₂ h
  induction v₁ using BinaryTree.unitRecOn generalizing v₂ with
  | base =>
    have hn : u.numNodes = u.numNodes + v₂.numNodes := by simpa using congrArg numNodes h
    exact (numNodes_eq_zero_iff.mp (by omega)).symm
  | ind l₁ r₁ ihl _ =>
    cases v₂ with
    | nil =>
      have hn : u.numNodes + (l₁.numNodes + r₁.numNodes + 1) = u.numNodes := by
        simpa [Nat.add_assoc] using congrArg numNodes h
      omega
    | node a l₂ r₂ =>
      cases a; simp only [over_node, BinaryTree.node.injEq, true_and] at h; rw [ihl h.1, h.2]

/-- Right cancellation / injectivity of `v ↦ u.under v`. -/
theorem under_right_injective (u : BinaryTree Unit) :
    Function.Injective (fun v : BinaryTree Unit ↦ u.under v) := fun v₁ v₂ h ↦
  mirror_injective <| over_left_injective u.mirror <| by
    dsimp only at h ⊢; rw [← mirror_under, ← mirror_under, h]

/-- Left cancellation / injectivity of `u ↦ u.under v`. -/
theorem under_left_injective (v : BinaryTree Unit) :
    Function.Injective (fun u : BinaryTree Unit ↦ u.under v) := fun u₁ u₂ h ↦
  mirror_injective <| over_right_injective v.mirror <| by
    dsimp only at h ⊢; rw [← mirror_under, ← mirror_under, h]

@[simp] theorem over_left_inj {u₁ u₂ v : BinaryTree Unit} : u₁.over v = u₂.over v ↔ u₁ = u₂ :=
  (over_left_injective v).eq_iff

@[simp] theorem over_right_inj {u v₁ v₂ : BinaryTree Unit} : u.over v₁ = u.over v₂ ↔ v₁ = v₂ :=
  (over_right_injective u).eq_iff

@[simp] theorem under_left_inj {u₁ u₂ v : BinaryTree Unit} : u₁.under v = u₂.under v ↔ u₁ = u₂ :=
  (under_left_injective v).eq_iff

@[simp] theorem under_right_inj {u v₁ v₂ : BinaryTree Unit} : u.under v₁ = u.under v₂ ↔ v₁ = v₂ :=
  (under_right_injective u).eq_iff

/-- The left comb tree with `n` internal vertices. -/
def leftComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => (leftComb n) △ .nil

/-- The right comb tree with `n` internal vertices. -/
def rightComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .nil △ (rightComb n)

@[simp, grind =] theorem leftComb_zero : leftComb 0 = .nil := rfl

@[simp, grind =] theorem leftComb_succ (n : ℕ) : leftComb (n + 1) = (leftComb n) △ .nil := rfl

@[grind =] theorem leftComb_one : leftComb 1 = corolla := rfl

@[simp, grind =] theorem numNodes_leftComb (n : ℕ) : (leftComb n).numNodes = n := by
  induction n <;> simp [*]

@[simp, grind =] theorem leftComb_eq_nil_iff {n : ℕ} : leftComb n = .nil ↔ n = 0 := by
  rw [← numNodes_eq_zero_iff, numNodes_leftComb]

/-- Left combs form an additive homomorphism into `(BinaryTree Unit, over)`. -/
theorem leftComb_add (m n : ℕ) : leftComb (m + n) = (leftComb m).over (leftComb n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, leftComb_succ, leftComb_succ, over_node, ih]

theorem leftComb_injective : Function.Injective leftComb := fun _ _ h ↦ by
  simpa using congrArg numNodes h

@[simp] theorem leftComb_inj {m n : ℕ} : leftComb m = leftComb n ↔ m = n :=
  leftComb_injective.eq_iff

@[simp, grind =] theorem rightComb_zero : rightComb 0 = .nil := rfl

@[simp, grind =] theorem rightComb_succ (n : ℕ) : rightComb (n + 1) = .nil △ (rightComb n) := rfl

@[grind =] theorem rightComb_one : rightComb 1 = corolla := rfl

@[simp, grind =] theorem numNodes_rightComb (n : ℕ) : (rightComb n).numNodes = n := by
  induction n <;> simp [*]

@[simp, grind =] theorem rightComb_eq_nil_iff {n : ℕ} : rightComb n = .nil ↔ n = 0 := by
  rw [← numNodes_eq_zero_iff, numNodes_rightComb]

/-- Right combs form an additive homomorphism into `(BinaryTree Unit, under)`. -/
theorem rightComb_add (m n : ℕ) : rightComb (m + n) = (rightComb m).under (rightComb n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, rightComb_succ, rightComb_succ, under_node, ih]

theorem rightComb_injective : Function.Injective rightComb := fun _ _ h ↦ by
  simpa using congrArg numNodes h

@[simp] theorem rightComb_inj {m n : ℕ} : rightComb m = rightComb n ↔ m = n :=
  rightComb_injective.eq_iff

@[simp] theorem mirror_leftComb (n : ℕ) : (leftComb n).mirror = rightComb n := by
  induction n <;> simp [*]

@[simp] theorem mirror_rightComb (n : ℕ) : (rightComb n).mirror = leftComb n := by
  induction n <;> simp [*]

/-- The number of right-oriented leaves of a planar binary tree (leaves that are the right child
of an internal vertex). Returns `0` on the empty leaf tree `.nil`. -/
def numRightLeaves : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l .nil => numRightLeaves l + 1
  | .node _ l r => numRightLeaves l + numRightLeaves r

@[simp, grind =] theorem numRightLeaves_nil : numRightLeaves .nil = 0 := rfl

@[simp, grind =] theorem numRightLeaves_corolla : numRightLeaves corolla = 1 := rfl

@[simp, grind =] theorem numRightLeaves_node_nil (l : BinaryTree Unit) :
    numRightLeaves (l △ .nil) = numRightLeaves l + 1 := rfl

theorem numRightLeaves_node_of_ne_nil (l : BinaryTree Unit) {r : BinaryTree Unit} (hr : r ≠ .nil) :
    numRightLeaves (l △ r) = numRightLeaves l + numRightLeaves r := by
  cases r with | nil => exact absurd rfl hr | node u _ _ => cases u; rfl

@[simp, grind =]
theorem numRightLeaves_pos_iff_ne_nil {t : BinaryTree Unit} : 0 < t.numRightLeaves ↔ t ≠ .nil := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr =>
    cases r using BinaryTree.unitRecOn with
    | base => simp
    | ind rl rr =>
      have hr : (rl △ rr) ≠ .nil := by simp
      rw [numRightLeaves_node_of_ne_nil l hr]
      have hpos : 0 < (rl △ rr).numRightLeaves := ihr.mpr hr
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]; omega

theorem one_le_numRightLeaves_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) :
    1 ≤ t.numRightLeaves := numRightLeaves_pos_iff_ne_nil.mpr ht

theorem numRightLeaves_le_numNodes (t : BinaryTree Unit) : t.numRightLeaves ≤ t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    cases r using BinaryTree.unitRecOn with
    | base => simp only [numRightLeaves_node_nil, numNodes]; omega
    | ind rl rr =>
      rw [numRightLeaves_node_of_ne_nil l (by simp)]; simp only [numNodes] at ihr ⊢; omega

/-- Exact additivity of `numRightLeaves` under `over` grafting for all trees. -/
@[simp, grind =]
theorem numRightLeaves_over (u v : BinaryTree Unit) :
    (u.over v).numRightLeaves = u.numRightLeaves + v.numRightLeaves := by
  induction v using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl _ =>
    cases r using BinaryTree.unitRecOn with
    | base => simp only [over_node, numRightLeaves_node_nil, ihl]; omega
    | ind rl rr =>
      rw [over_node, numRightLeaves_node_of_ne_nil _ (by simp),
        numRightLeaves_node_of_ne_nil l (by simp), ihl, Nat.add_assoc]

/-- Exact additivity of `numRightLeaves` under `under` grafting for non-leaf trees. -/
theorem numRightLeaves_under {u v : BinaryTree Unit} (hu : u ≠ .nil) (hv : v ≠ .nil) :
    (u.under v).numRightLeaves + 1 = u.numRightLeaves + v.numRightLeaves := by
  induction u using BinaryTree.unitRecOn with
  | base => exact absurd rfl hu
  | ind l r _ ihr =>
    cases r using BinaryTree.unitRecOn with
    | base =>
      rw [under_node, nil_under, numRightLeaves_node_of_ne_nil l hv, numRightLeaves_node_nil]; omega
    | ind rl rr =>
      rw [under_node, numRightLeaves_node_of_ne_nil l (by simp),
        numRightLeaves_node_of_ne_nil l (by simp)]
      have hih := ihr (by simp); omega

@[simp, grind =] theorem numRightLeaves_leftComb (n : ℕ) : (leftComb n).numRightLeaves = n := by
  induction n <;> simp [*]

theorem numRightLeaves_rightComb {n : ℕ} (hn : 0 < n) : (rightComb n).numRightLeaves = 1 := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rightComb_succ, numRightLeaves_node_of_ne_nil .nil (by simp)]
      simpa using ih (Nat.succ_pos k)

/-- The right-leaf excess `t.numRightLeaves - 1`, matching the exponent of `w` in weighted tree
generating series for non-leaf trees `t ≠ .nil`. -/
def rightLeafExcess (t : BinaryTree Unit) : ℕ := t.numRightLeaves - 1

theorem rightLeafExcess_def (t : BinaryTree Unit) : t.rightLeafExcess = t.numRightLeaves - 1 := rfl

theorem rightLeafExcess_add_one {t : BinaryTree Unit} (ht : t ≠ .nil) :
    t.rightLeafExcess + 1 = t.numRightLeaves :=
  Nat.sub_add_cancel (one_le_numRightLeaves_of_ne_nil ht)

@[simp, grind =] theorem rightLeafExcess_nil : rightLeafExcess .nil = 0 := rfl

@[simp, grind =] theorem rightLeafExcess_corolla : rightLeafExcess corolla = 0 := rfl

theorem rightLeafExcess_node_nil {l : BinaryTree Unit} (hl : l ≠ .nil) :
    rightLeafExcess (l △ .nil) = rightLeafExcess l + 1 := by
  have := one_le_numRightLeaves_of_ne_nil hl
  simp only [rightLeafExcess, numRightLeaves_node_nil]; omega

@[simp, grind =]
theorem rightLeafExcess_nil_node (r : BinaryTree Unit) :
    rightLeafExcess (.nil △ r) = rightLeafExcess r := by
  cases r using BinaryTree.unitRecOn with
  | base => rfl
  | ind rl rr =>
    rw [rightLeafExcess, rightLeafExcess, numRightLeaves_node_of_ne_nil .nil (by simp),
      numRightLeaves_nil, Nat.zero_add]

theorem rightLeafExcess_node_of_ne_nil {l r : BinaryTree Unit} (hl : l ≠ .nil) (hr : r ≠ .nil) :
    rightLeafExcess (l △ r) = rightLeafExcess l + rightLeafExcess r + 1 := by
  have := one_le_numRightLeaves_of_ne_nil hl; have := one_le_numRightLeaves_of_ne_nil hr
  simp only [rightLeafExcess, numRightLeaves_node_of_ne_nil l hr]; omega

theorem rightLeafExcess_over {u v : BinaryTree Unit} (hu : u ≠ .nil) (hv : v ≠ .nil) :
    rightLeafExcess (u.over v) = rightLeafExcess u + rightLeafExcess v + 1 := by
  have := one_le_numRightLeaves_of_ne_nil hu; have := one_le_numRightLeaves_of_ne_nil hv
  simp only [rightLeafExcess, numRightLeaves_over]; omega

theorem rightLeafExcess_under {u v : BinaryTree Unit} (hu : u ≠ .nil) (hv : v ≠ .nil) :
    rightLeafExcess (u.under v) = rightLeafExcess u + rightLeafExcess v := by
  have := one_le_numRightLeaves_of_ne_nil hu; have := one_le_numRightLeaves_of_ne_nil hv
  have := numRightLeaves_under hu hv; simp only [rightLeafExcess]; omega

@[simp] theorem rightLeafExcess_leftComb (n : ℕ) : (leftComb n).rightLeafExcess = n - 1 := by
  simp [rightLeafExcess]

@[simp] theorem rightLeafExcess_rightComb (n : ℕ) : (rightComb n).rightLeafExcess = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp only [rightLeafExcess, numRightLeaves_rightComb (Nat.succ_pos k), Nat.sub_self]

/-! ### Canonical spine decompositions and unital infinitesimal cocycle laws -/

/-- Canonical list of all pairs `(u, v)` such that `u.under v = t`, ordered along the right spine
of `t` from `(.nil, t)` to `(t, .nil)`. -/
def underDecomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit)
  | .nil => [(.nil, .nil)]
  | .node _ l r => (.nil, l △ r) :: (underDecomp r).map fun p ↦ (l △ p.1, p.2)

/-- Canonical list of all pairs `(u, v)` such that `u.over v = t`, ordered along the left spine
of `t` from `(.nil, t)` to `(t, .nil)`. -/
def overDecomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit)
  | .nil => [(.nil, .nil)]
  | .node _ l r => ((overDecomp l).map fun p ↦ (p.1, p.2 △ r)) ++ [(l △ r, .nil)]

@[simp, grind =] theorem underDecomp_nil : underDecomp .nil = [(.nil, .nil)] := rfl

@[simp, grind =] theorem underDecomp_node (l r : BinaryTree Unit) :
    underDecomp (l △ r) = (.nil, l △ r) :: (underDecomp r).map fun p ↦ (l △ p.1, p.2) := rfl

@[simp] theorem underDecomp_corolla :
    underDecomp corolla = [(.nil, corolla), (corolla, .nil)] := rfl

@[simp, grind =] theorem overDecomp_nil : overDecomp .nil = [(.nil, .nil)] := rfl

@[simp, grind =] theorem overDecomp_node (l r : BinaryTree Unit) :
    overDecomp (l △ r) = ((overDecomp l).map fun p ↦ (p.1, p.2 △ r)) ++ [(l △ r, .nil)] := rfl

@[simp] theorem overDecomp_corolla :
    overDecomp corolla = [(.nil, corolla), (corolla, .nil)] := rfl

/-- Membership in `t.underDecomp` characterizes all factorizations `p.1.under p.2 = t`. -/
@[simp, grind =]
theorem mem_underDecomp_iff {t : BinaryTree Unit} {p : BinaryTree Unit × BinaryTree Unit} :
    p ∈ t.underDecomp ↔ p.1.under p.2 = t := by
  induction t using BinaryTree.unitRecOn generalizing p with
  | base => rcases p with ⟨u, v⟩; simp
  | ind l r _ ihr =>
    rcases p with ⟨u, v⟩; constructor
    · intro hp
      simp only [underDecomp_node, List.mem_cons, List.mem_map, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨⟨q₁, q₂⟩, hq, rfl, rfl⟩
      · rfl
      · simp [(ihr (p := (q₁, q₂))).mp hq]
    · intro h
      cases u using BinaryTree.unitRecOn with
      | base => simp only [nil_under] at h; simp [h]
      | ind a b =>
        simp only [under_node, BinaryTree.node.injEq, true_and] at h
        rcases h with ⟨rfl, hb⟩
        simp only [underDecomp_node, List.mem_cons, List.mem_map, Prod.mk.injEq,
          BinaryTree.node.injEq, true_and]
        exact Or.inr ⟨(b, v), (ihr (p := (b, v))).mpr hb, rfl, rfl⟩

/-- `t.underDecomp` has no duplicate factorizations. -/
theorem nodup_underDecomp (t : BinaryTree Unit) : t.underDecomp.Nodup := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr =>
    rw [underDecomp_node, List.nodup_cons]
    exact ⟨by simp, ihr.map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h⟩

/-- Membership in `t.overDecomp` characterizes all factorizations `p.1.over p.2 = t`. -/
@[simp, grind =]
theorem mem_overDecomp_iff {t : BinaryTree Unit} {p : BinaryTree Unit × BinaryTree Unit} :
    p ∈ t.overDecomp ↔ p.1.over p.2 = t := by
  induction t using BinaryTree.unitRecOn generalizing p with
  | base => rcases p with ⟨u, v⟩; simp
  | ind l r ihl _ =>
    rcases p with ⟨u, v⟩; constructor
    · intro hp
      simp only [overDecomp_node, List.mem_append, List.mem_map, List.mem_singleton,
        Prod.mk.injEq] at hp
      rcases hp with ⟨⟨q₁, q₂⟩, hq, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [(ihl (p := (q₁, q₂))).mp hq]
      · rfl
    · intro h
      cases v using BinaryTree.unitRecOn with
      | base => simp only [over_nil] at h; simp [h]
      | ind a b =>
        simp only [over_node, BinaryTree.node.injEq, true_and] at h
        rcases h with ⟨ha, rfl⟩
        simp only [overDecomp_node, List.mem_append, List.mem_map, List.mem_singleton,
          Prod.mk.injEq, BinaryTree.node.injEq, true_and]
        exact Or.inl ⟨(u, a), (ihl (p := (u, a))).mpr ha, by simp⟩

/-- `t.overDecomp` has no duplicate factorizations. -/
theorem nodup_overDecomp (t : BinaryTree Unit) : t.overDecomp.Nodup := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl _ =>
    rw [overDecomp_node, List.nodup_append]
    refine ⟨ihl.map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h, List.nodup_singleton _, ?_⟩
    rintro p hp q hq; simp only [List.mem_map] at hp; simp only [List.mem_singleton] at hq
    rcases hp with ⟨⟨a, b⟩, _, rfl⟩; subst hq; simp

theorem nil_self_mem_underDecomp (t : BinaryTree Unit) : (.nil, t) ∈ t.underDecomp := by simp

theorem self_nil_mem_underDecomp (t : BinaryTree Unit) : (t, .nil) ∈ t.underDecomp := by simp

theorem nil_self_mem_overDecomp (t : BinaryTree Unit) : (.nil, t) ∈ t.overDecomp := by simp

theorem self_nil_mem_overDecomp (t : BinaryTree Unit) : (t, .nil) ∈ t.overDecomp := by simp

private lemma erase_self_nil_fst_lt {t : BinaryTree Unit} {p : BinaryTree Unit × BinaryTree Unit}
    {l : List (BinaryTree Unit × BinaryTree Unit)} (hnd : l.Nodup)
    (hp : p ∈ l.erase (t, .nil)) (hsum : p.1.numNodes + p.2.numNodes = t.numNodes)
    (h2 : p.2 = .nil → p.1 = t) : p.1.numNodes < t.numNodes := by
  obtain ⟨hne, _⟩ := (List.Nodup.mem_erase_iff hnd).mp hp
  have := numNodes_pos_iff_ne_nil.mpr (show p.2 ≠ .nil from fun h ↦ hne (Prod.ext (h2 h) h)); omega

private lemma erase_nil_self_snd_lt {t : BinaryTree Unit} {p : BinaryTree Unit × BinaryTree Unit}
    {l : List (BinaryTree Unit × BinaryTree Unit)} (hnd : l.Nodup)
    (hp : p ∈ l.erase (.nil, t)) (hsum : p.1.numNodes + p.2.numNodes = t.numNodes)
    (h1 : p.1 = .nil → p.2 = t) : p.2.numNodes < t.numNodes := by
  obtain ⟨hne, _⟩ := (List.Nodup.mem_erase_iff hnd).mp hp
  have := numNodes_pos_iff_ne_nil.mpr (show p.1 ≠ .nil from fun h ↦ hne (Prod.ext h (h1 h))); omega

/-- Removing `(t, .nil)` from `t.underDecomp` leaves pairs with `p.1.numNodes < t.numNodes`. -/
theorem underDecomp_erase_self_nil_fst_numNodes_lt {t : BinaryTree Unit}
    {p : BinaryTree Unit × BinaryTree Unit} (hp : p ∈ t.underDecomp.erase (t, .nil)) :
    p.1.numNodes < t.numNodes :=
  have hu := mem_underDecomp_iff.mp (List.mem_of_mem_erase hp)
  erase_self_nil_fst_lt (nodup_underDecomp t) hp (by rw [← numNodes_under, hu])
    (fun h ↦ by simpa [h] using hu)

/-- Removing `(.nil, t)` from `t.underDecomp` leaves pairs with `p.2.numNodes < t.numNodes`. -/
theorem underDecomp_erase_nil_self_snd_numNodes_lt {t : BinaryTree Unit}
    {p : BinaryTree Unit × BinaryTree Unit} (hp : p ∈ t.underDecomp.erase (.nil, t)) :
    p.2.numNodes < t.numNodes :=
  have hu := mem_underDecomp_iff.mp (List.mem_of_mem_erase hp)
  erase_nil_self_snd_lt (nodup_underDecomp t) hp (by rw [← numNodes_under, hu])
    (fun h ↦ by simpa [h] using hu)

/-- Removing `(t, .nil)` from `t.overDecomp` leaves pairs with `p.1.numNodes < t.numNodes`. -/
theorem overDecomp_erase_self_nil_fst_numNodes_lt {t : BinaryTree Unit}
    {p : BinaryTree Unit × BinaryTree Unit} (hp : p ∈ t.overDecomp.erase (t, .nil)) :
    p.1.numNodes < t.numNodes :=
  have ho := mem_overDecomp_iff.mp (List.mem_of_mem_erase hp)
  erase_self_nil_fst_lt (nodup_overDecomp t) hp (by rw [← numNodes_over, ho])
    (fun h ↦ by simpa [h] using ho)

/-- Removing `(.nil, t)` from `t.overDecomp` leaves pairs with `p.2.numNodes < t.numNodes`. -/
theorem overDecomp_erase_nil_self_snd_numNodes_lt {t : BinaryTree Unit}
    {p : BinaryTree Unit × BinaryTree Unit} (hp : p ∈ t.overDecomp.erase (.nil, t)) :
    p.2.numNodes < t.numNodes :=
  have ho := mem_overDecomp_iff.mp (List.mem_of_mem_erase hp)
  erase_nil_self_snd_lt (nodup_overDecomp t) hp (by rw [← numNodes_over, ho])
    (fun h ↦ by simpa [h] using ho)

/-- Mirror reflection transforms `underDecomp` into `overDecomp` up to permutation and swapping. -/
theorem overDecomp_mirror_perm (t : BinaryTree Unit) :
    t.mirror.overDecomp.Perm (t.underDecomp.map fun p ↦ (p.2.mirror, p.1.mirror)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_overDecomp _)]
  · rintro ⟨u, v⟩
    simp only [mem_overDecomp_iff, List.mem_map, mem_underDecomp_iff, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨(v.mirror, u.mirror), mirror_injective (by simpa [mirror_under] using h),
      by simp⟩, by rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩; rw [← mirror_under, hab]⟩
  · refine (nodup_underDecomp t).map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ ?_
    simp only [Prod.mk.injEq, mirror_inj] at h; exact Prod.ext h.2 h.1

private theorem decomp_coassoc_perm_aux
    (op : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit)
    (decomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit))
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hmem : ∀ t p, p ∈ decomp t ↔ op p.1 p.2 = t)
    (hnodup : ∀ t, (decomp t).Nodup) (t : BinaryTree Unit) :
    ((decomp t).flatMap fun p ↦ (decomp p.1).map fun q ↦ (q.1, q.2, p.2)).Perm
      ((decomp t).flatMap fun p ↦ (decomp p.2).map fun q ↦ (p.1, q.1, q.2)) := by
  have hL : ((decomp t).flatMap fun p ↦ (decomp p.1).map fun q ↦ (q.1, q.2, p.2)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ (hnodup p.1).map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h,
      (hnodup t).pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦ ?_⟩
    change List.Disjoint _ _; rw [List.disjoint_left]; rintro ⟨a, b, c⟩ h₁ h₂
    simp only [List.mem_map, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨_, _⟩, hq₁, rfl, rfl, rfl⟩; rcases h₂ with ⟨⟨_, _⟩, hq₂, rfl, rfl, hc⟩
    exact hne (Prod.ext (((hmem _ _).mp hq₁).symm.trans ((hmem _ _).mp hq₂)) hc.symm)
  have hR : ((decomp t).flatMap fun p ↦ (decomp p.2).map fun q ↦ (p.1, q.1, q.2)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ (hnodup p.2).map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h,
      (hnodup t).pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦ ?_⟩
    change List.Disjoint _ _; rw [List.disjoint_left]; rintro ⟨a, b, c⟩ h₁ h₂
    simp only [List.mem_map, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨_, _⟩, hq₁, rfl, rfl, rfl⟩; rcases h₂ with ⟨⟨_, _⟩, hq₂, ha, rfl, rfl⟩
    exact hne (Prod.ext ha.symm (((hmem _ _).mp hq₁).symm.trans ((hmem _ _).mp hq₂)))
  rw [List.perm_ext_iff_of_nodup hL hR]; rintro ⟨a, b, c⟩
  simp only [List.mem_flatMap, List.mem_map, hmem, Prod.mk.injEq]
  exact ⟨by rintro ⟨⟨u, v⟩, huv, ⟨a', b'⟩, hab, rfl, rfl, rfl⟩
            exact ⟨(a', op b' v), by rw [← hassoc, hab, huv], (b', v), rfl, rfl, rfl, rfl⟩,
         by rintro ⟨⟨u, v⟩, huv, ⟨b', c'⟩, hbc, rfl, rfl, rfl⟩
            exact ⟨(op u b', c'), by rw [hassoc, hbc, huv], (u, b'), rfl, rfl, rfl, rfl⟩⟩

/-- Coassociativity of `underDecomp` at the list-permutation level. -/
theorem underDecomp_coassoc_perm (t : BinaryTree Unit) :
    (t.underDecomp.flatMap fun p ↦ p.1.underDecomp.map fun q ↦ (q.1, q.2, p.2)).Perm
      (t.underDecomp.flatMap fun p ↦ p.2.underDecomp.map fun q ↦ (p.1, q.1, q.2)) :=
  decomp_coassoc_perm_aux under underDecomp under_assoc (fun _ _ ↦ mem_underDecomp_iff)
    nodup_underDecomp t

/-- Coassociativity of `overDecomp` at the list-permutation level. -/
theorem overDecomp_coassoc_perm (t : BinaryTree Unit) :
    (t.overDecomp.flatMap fun p ↦ p.1.overDecomp.map fun q ↦ (q.1, q.2, p.2)).Perm
      (t.overDecomp.flatMap fun p ↦ p.2.overDecomp.map fun q ↦ (p.1, q.1, q.2)) :=
  decomp_coassoc_perm_aux over overDecomp over_assoc (fun _ _ ↦ mem_overDecomp_iff)
    nodup_overDecomp t

/-- Unital infinitesimal cocycle permutation for `underDecomp`. -/
theorem underDecomp_under_perm (u v : BinaryTree Unit) :
    ((u, v) :: (u.under v).underDecomp).Perm
      ((u.underDecomp.map fun p ↦ (p.1, p.2.under v)) ++
        (v.underDecomp.map fun p ↦ (u.under p.1, p.2))) := by
  induction u using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ ihr =>
    simp only [under_node, underDecomp_node, List.map_cons, List.cons_append]
    refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
    simpa [List.map_append, List.map_map, Function.comp_def] using
      ihr.map (fun p : BinaryTree Unit × BinaryTree Unit ↦ (l △ p.1, p.2))

/-- Unital infinitesimal cocycle permutation for `overDecomp`. -/
theorem overDecomp_over_perm (u v : BinaryTree Unit) :
    ((u, v) :: (u.over v).overDecomp).Perm
      ((u.overDecomp.map fun p ↦ (p.1, p.2.over v)) ++
        (v.overDecomp.map fun p ↦ (u.over p.1, p.2))) := by
  induction v using BinaryTree.unitRecOn with
  | base => simpa using (List.perm_append_singleton (u, .nil) u.overDecomp).symm
  | ind l r ihl _ =>
    simp only [over_node, overDecomp_node, List.map_append, List.map_singleton]
    simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
      (ihl.map (fun p : BinaryTree Unit × BinaryTree Unit ↦ (p.1, p.2 △ r))).append_right
        [((u.over l) △ r, .nil)]

/-- Unital infinitesimal cocycle sum identity for `underDecomp` in any `AddCommMonoid`. -/
theorem sum_underDecomp_under_add {M : Type*} [AddCommMonoid M]
    (f : BinaryTree Unit × BinaryTree Unit → M) (u v : BinaryTree Unit) :
    ((u.under v).underDecomp.map f).sum + f (u, v) =
      (u.underDecomp.map fun p ↦ f (p.1, p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ f (u.under p.1, p.2)).sum := by
  have h := ((underDecomp_under_perm u v).map f).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
    Function.comp_def] at h
  rw [add_comm]; exact h

/-- Unital infinitesimal cocycle sum identity for `overDecomp` in any `AddCommMonoid`. -/
theorem sum_overDecomp_over_add {M : Type*} [AddCommMonoid M]
    (f : BinaryTree Unit × BinaryTree Unit → M) (u v : BinaryTree Unit) :
    ((u.over v).overDecomp.map f).sum + f (u, v) =
      (u.overDecomp.map fun p ↦ f (p.1, p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ f (u.over p.1, p.2)).sum := by
  have h := ((overDecomp_over_perm u v).map f).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
    Function.comp_def] at h
  rw [add_comm]; exact h

/-- Unital infinitesimal cocycle subtraction identity for `underDecomp` in any `AddCommGroup`. -/
theorem sum_underDecomp_under_eq_sub {M : Type*} [AddCommGroup M]
    (f : BinaryTree Unit × BinaryTree Unit → M) (u v : BinaryTree Unit) :
    ((u.under v).underDecomp.map f).sum =
      (u.underDecomp.map fun p ↦ f (p.1, p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ f (u.under p.1, p.2)).sum - f (u, v) :=
  eq_sub_of_add_eq (sum_underDecomp_under_add f u v)

/-- Unital infinitesimal cocycle subtraction identity for `overDecomp` in any `AddCommGroup`. -/
theorem sum_overDecomp_over_eq_sub {M : Type*} [AddCommGroup M]
    (f : BinaryTree Unit × BinaryTree Unit → M) (u v : BinaryTree Unit) :
    ((u.over v).overDecomp.map f).sum =
      (u.overDecomp.map fun p ↦ f (p.1, p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ f (u.over p.1, p.2)).sum - f (u, v) :=
  eq_sub_of_add_eq (sum_overDecomp_over_add f u v)

/-! ### Over-irreducible and under-irreducible trees and free monoid factorizations -/

/-- A planar binary tree is *under-prime* (under-irreducible) if it equals `l.over corolla`. -/
def IsUnderPrime (t : BinaryTree Unit) : Prop := ∃ l : BinaryTree Unit, t = l.over corolla

/-- A planar binary tree is *over-prime* (over-irreducible) if it equals `corolla.under r`. -/
def IsOverPrime (t : BinaryTree Unit) : Prop := ∃ r : BinaryTree Unit, t = corolla.under r

@[simp]
theorem isUnderPrime_iff {t : BinaryTree Unit} :
    IsUnderPrime t ↔ t ≠ .nil ∧ t.right = .nil := by
  refine ⟨by rintro ⟨l, rfl⟩; simp, by
    rintro ⟨ht, hr⟩; cases t with
    | nil => exact absurd rfl ht
    | node u l r => cases u; simp only [right] at hr; subst hr; exact ⟨l, rfl⟩⟩

@[simp]
theorem isOverPrime_iff {t : BinaryTree Unit} :
    IsOverPrime t ↔ t ≠ .nil ∧ t.left = .nil := by
  refine ⟨by rintro ⟨r, rfl⟩; simp, by
    rintro ⟨ht, hl⟩; cases t with
    | nil => exact absurd rfl ht
    | node u l r => cases u; simp only [left] at hl; subst hl; exact ⟨r, rfl⟩⟩

theorem isOverPrime_mirror_iff {t : BinaryTree Unit} : IsOverPrime t.mirror ↔ IsUnderPrime t := by
  cases t with | nil => simp | node u _ _ => cases u; simp

theorem isUnderPrime_mirror_iff {t : BinaryTree Unit} : IsUnderPrime t.mirror ↔ IsOverPrime t := by
  cases t with | nil => simp | node u _ _ => cases u; simp

/-- `IsUnderPrime` is equivalent to irreducibility with respect to `under`. -/
theorem isUnderPrime_iff_irreducible {t : BinaryTree Unit} :
    IsUnderPrime t ↔ t ≠ .nil ∧ ∀ u v : BinaryTree Unit, u.under v = t → u = .nil ∨ v = .nil := by
  rw [isUnderPrime_iff]; constructor
  · rintro ⟨ht, hr⟩; refine ⟨ht, fun u v huv ↦ ?_⟩
    cases t with
    | nil => exact absurd rfl ht
    | node w l r =>
      cases w; simp only [right] at hr; subst hr
      cases u with
      | nil => exact Or.inl rfl
      | node w' _ _ =>
        cases w'; simp only [under_node, BinaryTree.node.injEq, true_and] at huv
        exact Or.inr (under_eq_nil_iff.mp huv.2).2
  · rintro ⟨ht, hirr⟩
    cases t with
    | nil => exact absurd rfl ht
    | node w l r =>
      cases w; have h := hirr (l △ .nil) r rfl
      simp only [reduceCtorEq, false_or] at h; exact ⟨ht, h⟩

/-- `IsOverPrime` is equivalent to irreducibility with respect to `over`. -/
theorem isOverPrime_iff_irreducible {t : BinaryTree Unit} :
    IsOverPrime t ↔ t ≠ .nil ∧ ∀ u v : BinaryTree Unit, u.over v = t → u = .nil ∨ v = .nil := by
  rw [← isUnderPrime_mirror_iff, isUnderPrime_iff_irreducible, ne_eq, mirror_eq_nil_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · simpa [or_comm] using h v.mirror u.mirror (by rw [← mirror_over, huv])
  · simpa [or_comm] using h v.mirror u.mirror (by
      rw [← mirror_under, huv, mirror_mirror])

theorem isUnderPrime_corolla : IsUnderPrime corolla := ⟨.nil, rfl⟩

theorem isOverPrime_corolla : IsOverPrime corolla := ⟨.nil, rfl⟩

theorem not_isUnderPrime_corolla_node_corolla : ¬ IsUnderPrime (corolla △ corolla) := by simp

theorem not_isOverPrime_corolla_node_corolla : ¬ IsOverPrime (corolla △ corolla) := by simp

/-- Splits a planar binary tree along its right spine into the list of left subtrees. -/
def underFactors : BinaryTree Unit → List (BinaryTree Unit)
  | .nil => []
  | .node _ l r => l :: underFactors r

/-- Reconstructs a planar binary tree from its list of right-spine left subtrees. -/
def ofUnderFactors : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | l :: ls => l △ ofUnderFactors ls

@[simp, grind =] theorem underFactors_nil : underFactors .nil = [] := rfl

@[simp, grind =] theorem underFactors_node (l r : BinaryTree Unit) :
    underFactors (l △ r) = l :: underFactors r := rfl

@[simp, grind =] theorem ofUnderFactors_nil : ofUnderFactors [] = .nil := rfl

@[simp, grind =] theorem ofUnderFactors_cons (l : BinaryTree Unit) (ls : List (BinaryTree Unit)) :
    ofUnderFactors (l :: ls) = l △ ofUnderFactors ls := rfl

@[simp, grind =] theorem ofUnderFactors_underFactors (t : BinaryTree Unit) :
    ofUnderFactors (underFactors t) = t := by induction t using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =] theorem underFactors_ofUnderFactors (ls : List (BinaryTree Unit)) :
    underFactors (ofUnderFactors ls) = ls := by induction ls <;> simp [*]

@[simp, grind =] theorem underFactors_under (u v : BinaryTree Unit) :
    (u.under v).underFactors = u.underFactors ++ v.underFactors := by
  induction u using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =] theorem ofUnderFactors_append (ls₁ ls₂ : List (BinaryTree Unit)) :
    ofUnderFactors (ls₁ ++ ls₂) = (ofUnderFactors ls₁).under (ofUnderFactors ls₂) := by
  induction ls₁ <;> simp [*]

@[simp] theorem underFactors_eq_nil_iff {t : BinaryTree Unit} : t.underFactors = [] ↔ t = .nil := by
  cases t with | nil => simp | node u _ _ => cases u; simp

/-- Bijection between planar binary trees and lists of left subtrees along the right spine,
exhibiting `(BinaryTree Unit, under, nil)` as a free monoid. -/
def underFactorsEquiv : BinaryTree Unit ≃ List (BinaryTree Unit) where
  toFun := underFactors
  invFun := ofUnderFactors
  left_inv := ofUnderFactors_underFactors
  right_inv := underFactors_ofUnderFactors

@[simp] theorem underFactorsEquiv_apply (t : BinaryTree Unit) :
    underFactorsEquiv t = underFactors t := rfl

@[simp] theorem underFactorsEquiv_symm_apply (ls : List (BinaryTree Unit)) :
    underFactorsEquiv.symm ls = ofUnderFactors ls := rfl

theorem underDecomp_length (t : BinaryTree Unit) :
    t.underDecomp.length = t.underFactors.length + 1 := by
  induction t using BinaryTree.unitRecOn <;> simp [*]

/-- Splits a planar binary tree along its left spine into the list of right subtrees. -/
def overFactors : BinaryTree Unit → List (BinaryTree Unit)
  | .nil => []
  | .node _ l r => overFactors l ++ [r]

/-- Reconstructs a planar binary tree from its list of left-spine right subtrees. -/
def ofOverFactors : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | r :: rs => (corolla.under r).over (ofOverFactors rs)

@[simp, grind =] theorem overFactors_nil : overFactors .nil = [] := rfl

@[simp, grind =] theorem overFactors_node (l r : BinaryTree Unit) :
    overFactors (l △ r) = overFactors l ++ [r] := rfl

@[simp, grind =] theorem ofOverFactors_nil : ofOverFactors [] = .nil := rfl

@[simp, grind =] theorem ofOverFactors_cons (r : BinaryTree Unit) (rs : List (BinaryTree Unit)) :
    ofOverFactors (r :: rs) = (corolla.under r).over (ofOverFactors rs) := rfl

@[simp, grind =] theorem overFactors_over (u v : BinaryTree Unit) :
    (u.over v).overFactors = u.overFactors ++ v.overFactors := by
  induction v using BinaryTree.unitRecOn <;> simp [*, List.append_assoc]

@[simp, grind =] theorem ofOverFactors_append (ls₁ ls₂ : List (BinaryTree Unit)) :
    ofOverFactors (ls₁ ++ ls₂) = (ofOverFactors ls₁).over (ofOverFactors ls₂) := by
  induction ls₁ <;> simp [*, over_assoc]

@[simp, grind =] theorem ofOverFactors_overFactors (t : BinaryTree Unit) :
    ofOverFactors (overFactors t) = t := by induction t using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =] theorem overFactors_ofOverFactors (ls : List (BinaryTree Unit)) :
    overFactors (ofOverFactors ls) = ls := by induction ls <;> simp [*]

@[simp] theorem overFactors_eq_nil_iff {t : BinaryTree Unit} : t.overFactors = [] ↔ t = .nil := by
  cases t with | nil => simp | node u _ _ => cases u; simp

/-- Bijection between planar binary trees and lists of right subtrees along the left spine,
exhibiting `(BinaryTree Unit, over, nil)` as a free monoid. -/
def overFactorsEquiv : BinaryTree Unit ≃ List (BinaryTree Unit) where
  toFun := overFactors
  invFun := ofOverFactors
  left_inv := ofOverFactors_overFactors
  right_inv := overFactors_ofOverFactors

@[simp] theorem overFactorsEquiv_apply (t : BinaryTree Unit) :
    overFactorsEquiv t = overFactors t := rfl

@[simp] theorem overFactorsEquiv_symm_apply (ls : List (BinaryTree Unit)) :
    overFactorsEquiv.symm ls = ofOverFactors ls := rfl

theorem overDecomp_length (t : BinaryTree Unit) :
    t.overDecomp.length = t.overFactors.length + 1 := by
  induction t using BinaryTree.unitRecOn <;> simp [*]

/-! ### V-shaped trees -/

/-- A planar binary tree is a left comb if it equals `leftComb n` for some `n`. -/
def IsLeftComb (t : BinaryTree Unit) : Prop := ∃ n : ℕ, t = leftComb n

/-- A planar binary tree is a right comb if it equals `rightComb n` for some `n`. -/
def IsRightComb (t : BinaryTree Unit) : Prop := ∃ n : ℕ, t = rightComb n

/-- The V-shaped planar binary tree with `p` left-comb nodes and `q` right-comb nodes attached to
the central corolla: `vTree p q = (leftComb p).over (corolla.under (rightComb q))`. -/
def vTree (p q : ℕ) : BinaryTree Unit := (leftComb p).over (corolla.under (rightComb q))

theorem vTree_def (p q : ℕ) : vTree p q = (leftComb p).over (corolla.under (rightComb q)) := rfl

@[grind =] theorem vTree_eq_node (p q : ℕ) : vTree p q = leftComb p △ rightComb q := rfl

@[simp, grind =] theorem vTree_zero_zero : vTree 0 0 = corolla := rfl

@[simp] theorem vTree_ne_nil (p q : ℕ) : vTree p q ≠ .nil := by simp [vTree_eq_node]

@[simp, grind =] theorem numNodes_vTree (p q : ℕ) : (vTree p q).numNodes = p + q + 1 := by
  simp [vTree_eq_node]

@[simp, grind =]
theorem numRightLeaves_vTree (p q : ℕ) : (vTree p q).numRightLeaves = p + 1 := by
  cases q with
  | zero => simp [vTree_eq_node]
  | succ k =>
    rw [vTree_eq_node, numRightLeaves_node_of_ne_nil _ (by simp), numRightLeaves_leftComb,
      numRightLeaves_rightComb (Nat.succ_pos k)]

@[simp, grind =] theorem rightLeafExcess_vTree (p q : ℕ) : (vTree p q).rightLeafExcess = p := by
  simp only [rightLeafExcess, numRightLeaves_vTree, Nat.add_sub_cancel]

@[simp, grind =] theorem mirror_vTree (p q : ℕ) : (vTree p q).mirror = vTree q p := by
  simp [vTree_eq_node]

/-- Unique recovery of `(p, q)` from the V-shaped tree `vTree p q`. -/
theorem vTree_injective : Function.Injective (Function.uncurry vTree) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  simp only [Function.uncurry, vTree_eq_node, BinaryTree.node.injEq, true_and,
    leftComb_inj, rightComb_inj] at h
  exact Prod.ext h.1 h.2

@[simp]
theorem vTree_inj {p₁ q₁ p₂ q₂ : ℕ} : vTree p₁ q₁ = vTree p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
  ⟨fun h ↦ Prod.mk.inj (vTree_injective (a₁ := (p₁, q₁)) (a₂ := (p₂, q₂)) h),
    fun ⟨hp, hq⟩ ↦ by rw [hp, hq]⟩

/-- Predicate recognizing V-shaped planar binary trees. -/
def IsVTree (t : BinaryTree Unit) : Prop := ∃ p q : ℕ, t = vTree p q

/-- Structural characterization of V-shaped trees. -/
@[simp]
theorem isVTree_iff {t : BinaryTree Unit} :
    IsVTree t ↔ t ≠ .nil ∧ IsLeftComb t.left ∧ IsRightComb t.right := by
  refine ⟨by rintro ⟨p, q, rfl⟩; exact ⟨vTree_ne_nil p q, ⟨p, rfl⟩, ⟨q, rfl⟩⟩, by
    rintro ⟨ht, ⟨p, hl⟩, ⟨q, hr⟩⟩
    cases t with
    | nil => exact absurd rfl ht
    | node u l r =>
      cases u; simp only [left, right] at hl hr; exact ⟨p, q, by simp [hl, hr, vTree_eq_node]⟩⟩

theorem isVTree_corolla : IsVTree corolla := ⟨0, 0, rfl⟩

theorem not_isVTree_nil : ¬ IsVTree .nil := by simp

theorem not_isVTree_non_comb : ¬ IsVTree ((.nil △ corolla) △ .nil) := by
  rintro ⟨p, q, h⟩; simp only [vTree_eq_node, BinaryTree.node.injEq, true_and] at h
  cases p with | zero => simp at h | succ _ => simp [corolla] at h

end BinaryTree

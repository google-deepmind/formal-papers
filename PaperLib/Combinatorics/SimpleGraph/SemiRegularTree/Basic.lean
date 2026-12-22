/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooted Good Binary Trees and Graph Realizations

This module develops the combinatorial theory of rooted full and good binary trees and their
canonical rooted and unrooted graph realizations, proved under standard Lean axioms:

1. **Rooted binary trees (`PaperLib.SimpleGraph.BinaryTree`)**:
   leaf count (`leafCount`), internal node count (`internalCount`), height (`height`), shortest
   root-to-leaf distance (`minLeafDepth`), full binary trees (`fullBinary`, `IsFullBinary`), good
   binary trees (`IsGoodBinary`, satisfying `2^{k-1} < leafCount ≤ 2^k` for `k ≥ 1`), and planar
   subtree-swap isomorphism (`TreeIso`).
2. **Existence and uniqueness of good binary trees**:
   explicit recursive construction `goodBinaryOfLeaves k d` for `2^k < d ≤ 2^{k+1}` and proof that
   good binary trees of height `k + 1` with `d` leaves exist and are unique up to `TreeIso`
   (`exists_isGoodBinary_and_unique_up_to_iso`).
3. **Rooted and unrooted graph realizations**:
   `BinaryTree.Vertices`, `BinaryTree.rootVertex`, `BinaryTree.isLeafVertex`,
   `BinaryTree.toRootedGraph`, `BinaryTree.unrootJoin`, `BinaryTree.UnrootedVertices`, and
   `BinaryTree.toUnrootedGraph`, together with tree and degree theorems for `toRootedGraph`.

## Main definitions

* `PaperLib.SimpleGraph.BinaryTree`, `PaperLib.SimpleGraph.BinaryTree.leafCount`,
  `PaperLib.SimpleGraph.BinaryTree.internalCount`, `PaperLib.SimpleGraph.BinaryTree.height`,
  `PaperLib.SimpleGraph.BinaryTree.minLeafDepth`.
* `PaperLib.SimpleGraph.BinaryTree.fullBinary`, `PaperLib.SimpleGraph.BinaryTree.IsFullBinary`,
  `PaperLib.SimpleGraph.BinaryTree.IsGoodBinary`, `PaperLib.SimpleGraph.BinaryTree.TreeIso`,
  `PaperLib.SimpleGraph.BinaryTree.goodBinaryOfLeaves`.
* `PaperLib.SimpleGraph.BinaryTree.Vertices`, `PaperLib.SimpleGraph.BinaryTree.rootVertex`,
  `PaperLib.SimpleGraph.BinaryTree.isLeafVertex`, `PaperLib.SimpleGraph.BinaryTree.toRootedGraph`,
  `PaperLib.SimpleGraph.BinaryTree.unrootJoin`, `PaperLib.SimpleGraph.BinaryTree.UnrootedVertices`,
  `PaperLib.SimpleGraph.BinaryTree.toUnrootedGraph`.

## Main results

* `PaperLib.SimpleGraph.BinaryTree.isFullBinary_iff_eq_fullBinary`,
  `PaperLib.SimpleGraph.BinaryTree.leafCount_fullBinary`,
  `PaperLib.SimpleGraph.BinaryTree.IsGoodBinary.height_eq`,
  `PaperLib.SimpleGraph.BinaryTree.IsGoodBinary.minLeafDepth_ge`,
  `PaperLib.SimpleGraph.BinaryTree.IsGoodBinary.leafCount_bounds`.
* `PaperLib.SimpleGraph.BinaryTree.isGoodBinary_goodBinaryOfLeaves`,
  `PaperLib.SimpleGraph.BinaryTree.leafCount_goodBinaryOfLeaves`,
  `PaperLib.SimpleGraph.BinaryTree.treeIso_of_isGoodBinary_eq_leafCount`,
  `PaperLib.SimpleGraph.BinaryTree.exists_isGoodBinary_and_unique_up_to_iso`.
* `PaperLib.SimpleGraph.BinaryTree.card_vertices`,
  `PaperLib.SimpleGraph.BinaryTree.isTree_toRootedGraph`,
  `PaperLib.SimpleGraph.BinaryTree.degree_toRootedGraph`,
  `PaperLib.SimpleGraph.BinaryTree.card_filter_isLeafVertex`.

## References

* [W. D. Smith, *How to find Steiner minimal trees in Euclidean d-space*][Smith1992] (1992),
  Algorithmica 7, 137–177, doi:10.1007/BF01758756.
* [P. J. Humphries and T. Wu, *On the neighborhoods of trees*][HumphriesWu2013] (2013),
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3), 721–728,
  doi:10.1109/TCBB.2013.35.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

binary tree, good binary tree, phylogenetic tree, Steiner topology
-/

public section

namespace PaperLib

namespace SimpleGraph

/-! ### 1. Rooted Binary Trees, Full Trees, and Good Binary Trees -/

/-- Inductive type of finite rooted full-branching binary trees (every internal node has two
children). -/
inductive BinaryTree : Type
  | leaf : BinaryTree
  | node (left right : BinaryTree) : BinaryTree
  deriving DecidableEq, Repr

namespace BinaryTree

/-- Number of leaves of a rooted binary tree. -/
@[expose]
def leafCount : BinaryTree → ℕ
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

@[simp]
theorem leafCount_leaf : leaf.leafCount = 1 := by rfl

@[simp]
theorem leafCount_node (l r : BinaryTree) : (node l r).leafCount = l.leafCount + r.leafCount := by
  rfl

/-- Every rooted binary tree has at least one leaf. -/
theorem leafCount_pos : ∀ t : BinaryTree, 0 < t.leafCount
  | .leaf => Nat.zero_lt_one
  | .node l r => Nat.add_pos_left l.leafCount_pos r.leafCount

/-- A binary tree has leaf count `1` if and only if it is `.leaf`. -/
theorem leafCount_eq_one_iff : ∀ {t : BinaryTree}, t.leafCount = 1 ↔ t = .leaf
  | .leaf => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | .node l r => by
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [leafCount_node, reduceCtorEq, iff_false]
    omega

/-- Number of internal `.node` vertices of a rooted binary tree. -/
@[expose]
def internalCount : BinaryTree → ℕ
  | .leaf => 0
  | .node l r => l.internalCount + r.internalCount + 1

@[simp]
theorem internalCount_leaf : leaf.internalCount = 0 := by rfl

@[simp]
theorem internalCount_node (l r : BinaryTree) :
    (node l r).internalCount = l.internalCount + r.internalCount + 1 := by rfl

/-- In every rooted binary tree, `leafCount = internalCount + 1`. -/
theorem leafCount_eq_internalCount_add_one : ∀ t : BinaryTree,
    t.leafCount = t.internalCount + 1
  | .leaf => rfl
  | .node l r => by
    simp only [leafCount_node, internalCount_node,
      l.leafCount_eq_internalCount_add_one, r.leafCount_eq_internalCount_add_one]
    omega

/-- Height (maximum root-to-leaf hop distance) of a rooted binary tree. -/
@[expose]
def height : BinaryTree → ℕ
  | .leaf => 0
  | .node l r => max l.height r.height + 1

@[simp]
theorem height_leaf : leaf.height = 0 := by rfl

@[simp]
theorem height_node (l r : BinaryTree) : (node l r).height = max l.height r.height + 1 := by rfl

/-- Shortest root-to-leaf hop distance of a rooted binary tree. -/
@[expose]
def minLeafDepth : BinaryTree → ℕ
  | .leaf => 0
  | .node l r => min l.minLeafDepth r.minLeafDepth + 1

@[simp]
theorem minLeafDepth_leaf : leaf.minLeafDepth = 0 := by rfl

@[simp]
theorem minLeafDepth_node (l r : BinaryTree) :
    (node l r).minLeafDepth = min l.minLeafDepth r.minLeafDepth + 1 := by rfl

/-- The canonical full binary tree of height `k` with `2^k` leaves. -/
@[expose]
def fullBinary : ℕ → BinaryTree
  | 0 => .leaf
  | k + 1 => .node (fullBinary k) (fullBinary k)

@[simp]
theorem fullBinary_zero : fullBinary 0 = .leaf := by rfl

@[simp]
theorem fullBinary_succ (k : ℕ) :
    fullBinary (k + 1) = .node (fullBinary k) (fullBinary k) := by rfl

/-- Predicate characterizing full binary trees of height `k`. -/
@[expose]
def IsFullBinary : BinaryTree → ℕ → Prop
  | .leaf, 0 => True
  | .leaf, _ + 1 => False
  | .node _ _, 0 => False
  | .node l r, k + 1 => l.IsFullBinary k ∧ r.IsFullBinary k

/-- `t.IsFullBinary k` holds if and only if `t = fullBinary k`. -/
theorem isFullBinary_iff_eq_fullBinary : ∀ {t : BinaryTree} {k : ℕ},
    t.IsFullBinary k ↔ t = fullBinary k
  | .leaf, 0 => ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  | .leaf, _ + 1 => ⟨False.elim, fun h ↦ BinaryTree.noConfusion h⟩
  | .node _ _, 0 => ⟨False.elim, fun h ↦ BinaryTree.noConfusion h⟩
  | .node l r, k + 1 => by
    simp only [IsFullBinary, fullBinary_succ, node.injEq]
    rw [isFullBinary_iff_eq_fullBinary, isFullBinary_iff_eq_fullBinary]

/-- Every `fullBinary k` satisfies `IsFullBinary k`. -/
theorem isFullBinary_fullBinary (k : ℕ) : (fullBinary k).IsFullBinary k :=
  isFullBinary_iff_eq_fullBinary.mpr rfl

/-- Leaf count of `fullBinary k` is `2 ^ k`. -/
@[simp]
theorem leafCount_fullBinary : ∀ k : ℕ, (fullBinary k).leafCount = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [fullBinary_succ, leafCount_fullBinary k, Nat.pow_succ, Nat.mul_two]

/-- Height of `fullBinary k` is `k`. -/
@[simp]
theorem height_fullBinary : ∀ k : ℕ, (fullBinary k).height = k
  | 0 => rfl
  | k + 1 => by simp [fullBinary_succ, height_fullBinary k]

/-- Shortest leaf depth of `fullBinary k` is `k`. -/
@[simp]
theorem minLeafDepth_fullBinary : ∀ k : ℕ, (fullBinary k).minLeafDepth = k
  | 0 => rfl
  | k + 1 => by simp [fullBinary_succ, minLeafDepth_fullBinary k]

/-- Recursive predicate for a *good* binary tree of height `k`:
* height `0`: `.leaf`;
* height `1`: both children are full binary trees of height `0`;
* height `k + 2`: one child is a good binary tree of height `k + 1` and the other child is a full
  binary tree of height `k + 1` or `k` (ensuring height `k + 2` and at most one non-full child). -/
@[expose]
def IsGoodBinary : BinaryTree → ℕ → Prop
  | .leaf, 0 => True
  | .leaf, _ + 1 => False
  | .node _ _, 0 => False
  | .node l r, 1 => l.IsFullBinary 0 ∧ r.IsFullBinary 0
  | .node l r, k + 2 =>
      (l.IsGoodBinary (k + 1) ∧ (r.IsFullBinary (k + 1) ∨ r.IsFullBinary k)) ∨
      (r.IsGoodBinary (k + 1) ∧ (l.IsFullBinary (k + 1) ∨ l.IsFullBinary k))

/-- Every full binary tree of height `k` is a good binary tree of height `k`. -/
theorem IsFullBinary.isGoodBinary : ∀ {t : BinaryTree} {k : ℕ},
    t.IsFullBinary k → t.IsGoodBinary k
  | _, 0, h => by
    rw [isFullBinary_iff_eq_fullBinary.mp h]; trivial
  | _, 1, h => by
    rw [isFullBinary_iff_eq_fullBinary.mp h]
    exact ⟨trivial, trivial⟩
  | _, k + 2, h => by
    rw [isFullBinary_iff_eq_fullBinary.mp h]
    exact Or.inl ⟨(isFullBinary_fullBinary (k + 1)).isGoodBinary,
      Or.inl (isFullBinary_fullBinary (k + 1))⟩

/-- Every good binary tree of parameter `k` has exact height `k`. -/
theorem IsGoodBinary.height_eq : ∀ {t : BinaryTree} {k : ℕ},
    t.IsGoodBinary k → t.height = k
  | .leaf, 0, _ => rfl
  | .leaf, _ + 1, h => False.elim h
  | .node _ _, 0, h => False.elim h
  | .node l r, 1, ⟨hl, hr⟩ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl, isFullBinary_iff_eq_fullBinary.mp hr]
    rfl
  | .node l r, k + 2, h => by
    rcases h with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
    · rw [height_node, hl.height_eq, isFullBinary_iff_eq_fullBinary.mp hr, height_fullBinary,
        max_self]
    · rw [height_node, hl.height_eq, isFullBinary_iff_eq_fullBinary.mp hr, height_fullBinary]
      omega
    · rw [height_node, hr.height_eq, isFullBinary_iff_eq_fullBinary.mp hl, height_fullBinary,
        max_self]
    · rw [height_node, hr.height_eq, isFullBinary_iff_eq_fullBinary.mp hl, height_fullBinary]
      omega

/-- In any good binary tree of height `k`, the shortest root-to-leaf distance is at least
`k - 1`. -/
theorem IsGoodBinary.minLeafDepth_ge : ∀ {t : BinaryTree} {k : ℕ},
    t.IsGoodBinary k → k - 1 ≤ t.minLeafDepth
  | .leaf, 0, _ => le_rfl
  | .leaf, _ + 1, h => False.elim h
  | .node _ _, 0, h => False.elim h
  | .node l r, 1, ⟨hl, hr⟩ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl, isFullBinary_iff_eq_fullBinary.mp hr]
    decide
  | .node l r, k + 2, h => by
    rcases h with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
    · have h1 := hl.minLeafDepth_ge
      rw [minLeafDepth_node, isFullBinary_iff_eq_fullBinary.mp hr, minLeafDepth_fullBinary]
      omega
    · have h1 := hl.minLeafDepth_ge
      rw [minLeafDepth_node, isFullBinary_iff_eq_fullBinary.mp hr, minLeafDepth_fullBinary]
      omega
    · have h1 := hr.minLeafDepth_ge
      rw [minLeafDepth_node, isFullBinary_iff_eq_fullBinary.mp hl, minLeafDepth_fullBinary]
      omega
    · have h1 := hr.minLeafDepth_ge
      rw [minLeafDepth_node, isFullBinary_iff_eq_fullBinary.mp hl, minLeafDepth_fullBinary]
      omega

/-- Every good binary tree of height `k ≥ 1` has strictly more than `2^{k-1}` leaves and at most
`2^k` leaves. -/
theorem IsGoodBinary.leafCount_bounds : ∀ {t : BinaryTree} {k : ℕ},
    1 ≤ k → t.IsGoodBinary k → 2 ^ (k - 1) < t.leafCount ∧ t.leafCount ≤ 2 ^ k
  | .leaf, 0, hk, _ => absurd hk (by decide)
  | .leaf, _ + 1, _, h => False.elim h
  | .node _ _, 0, hk, _ => absurd hk (by decide)
  | .node l r, 1, _, ⟨hl, hr⟩ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl, isFullBinary_iff_eq_fullBinary.mp hr]
    decide
  | .node l r, k + 2, _, h => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub]
    rcases h with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
    · obtain ⟨hl1, hl2⟩ := hl.leafCount_bounds hk1
      have hsub1 : k + 1 - 1 = k := rfl
      rw [hsub1] at hl1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
      exact ⟨by omega, by omega⟩
    · obtain ⟨hl1, hl2⟩ := hl.leafCount_bounds hk1
      have hsub1 : k + 1 - 1 = k := rfl
      rw [hsub1] at hl1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
      exact ⟨by omega, by omega⟩
    · obtain ⟨hr1, hr2⟩ := hr.leafCount_bounds hk1
      have hsub1 : k + 1 - 1 = k := rfl
      rw [hsub1] at hr1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
      exact ⟨by omega, by omega⟩
    · obtain ⟨hr1, hr2⟩ := hr.leafCount_bounds hk1
      have hsub1 : k + 1 - 1 = k := rfl
      rw [hsub1] at hr1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
      exact ⟨by omega, by omega⟩

/-- If a good binary tree of height `k` has `2^k` leaves, it is the full binary tree
`fullBinary k`. -/
theorem IsGoodBinary.eq_fullBinary_of_leafCount_eq : ∀ {t : BinaryTree} {k : ℕ},
    t.IsGoodBinary k → t.leafCount = 2 ^ k → t = fullBinary k
  | .leaf, 0, _, _ => rfl
  | .leaf, _ + 1, h, _ => False.elim h
  | .node _ _, 0, h, _ => False.elim h
  | .node l r, 1, ⟨hl, hr⟩, _ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl, isFullBinary_iff_eq_fullBinary.mp hr]
    rfl
  | .node l r, k + 2, h, hleaf => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hpos_pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rcases h with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
    · obtain ⟨_, hl2⟩ := hl.leafCount_bounds hk1
      have hr_eq := isFullBinary_iff_eq_fullBinary.mp hr
      rw [leafCount_node, hr_eq, leafCount_fullBinary] at hleaf
      have hl_eq := hl.eq_fullBinary_of_leafCount_eq (by omega)
      rw [hl_eq, hr_eq]; rfl
    · obtain ⟨_, hl2⟩ := hl.leafCount_bounds hk1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary] at hleaf
      omega
    · obtain ⟨_, hr2⟩ := hr.leafCount_bounds hk1
      have hl_eq := isFullBinary_iff_eq_fullBinary.mp hl
      rw [leafCount_node, hl_eq, leafCount_fullBinary] at hleaf
      have hr_eq := hr.eq_fullBinary_of_leafCount_eq (by omega)
      rw [hl_eq, hr_eq]; rfl
    · obtain ⟨_, hr2⟩ := hr.leafCount_bounds hk1
      rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary] at hleaf
      omega

/-- Rooted binary tree isomorphism allowing left-right child swaps at any internal node. -/
inductive TreeIso : BinaryTree → BinaryTree → Prop
  | leaf : TreeIso .leaf .leaf
  | node_same {l₁ r₁ l₂ r₂ : BinaryTree} :
      TreeIso l₁ l₂ → TreeIso r₁ r₂ → TreeIso (.node l₁ r₁) (.node l₂ r₂)
  | node_swap {l₁ r₁ l₂ r₂ : BinaryTree} :
      TreeIso l₁ r₂ → TreeIso r₁ l₂ → TreeIso (.node l₁ r₁) (.node l₂ r₂)

theorem TreeIso.refl : ∀ t : BinaryTree, TreeIso t t
  | .leaf => .leaf
  | .node l r => .node_same (TreeIso.refl l) (TreeIso.refl r)

theorem TreeIso.symm : ∀ {t₁ t₂ : BinaryTree}, TreeIso t₁ t₂ → TreeIso t₂ t₁
  | _, _, .leaf => .leaf
  | _, _, .node_same h1 h2 => .node_same h1.symm h2.symm
  | _, _, .node_swap h1 h2 => .node_swap h2.symm h1.symm

theorem TreeIso.trans : ∀ {t₁ t₂ t₃ : BinaryTree},
    TreeIso t₁ t₂ → TreeIso t₂ t₃ → TreeIso t₁ t₃
  | _, _, _, .leaf, .leaf => .leaf
  | _, _, _, .node_same a1 a2, .node_same b1 b2 => .node_same (a1.trans b1) (a2.trans b2)
  | _, _, _, .node_same a1 a2, .node_swap b1 b2 => .node_swap (a1.trans b1) (a2.trans b2)
  | _, _, _, .node_swap a1 a2, .node_same b1 b2 => .node_swap (a1.trans b2) (a2.trans b1)
  | _, _, _, .node_swap a1 a2, .node_swap b1 b2 => .node_same (a1.trans b2) (a2.trans b1)

theorem TreeIso.leafCount_eq : ∀ {t₁ t₂ : BinaryTree},
    TreeIso t₁ t₂ → t₁.leafCount = t₂.leafCount
  | _, _, .leaf => rfl
  | _, _, .node_same h1 h2 => by simp [h1.leafCount_eq, h2.leafCount_eq]
  | _, _, .node_swap h1 h2 => by simp [h1.leafCount_eq, h2.leafCount_eq, Nat.add_comm]

theorem TreeIso.eq_of_eq_fullBinary : ∀ {t : BinaryTree} {k : ℕ},
    TreeIso t (fullBinary k) → t = fullBinary k
  | .leaf, 0, _ => rfl
  | .node _ _, 0, h => nomatch h
  | .leaf, _ + 1, h => nomatch h
  | .node _ _, k + 1, .node_same h1 h2 => by
    rw [h1.eq_of_eq_fullBinary, h2.eq_of_eq_fullBinary]; rfl
  | .node _ _, k + 1, .node_swap h1 h2 => by
    rw [h1.eq_of_eq_fullBinary, h2.eq_of_eq_fullBinary]; rfl

/-- Explicit canonical good binary tree of height `k + 1` on `d` leaves (`2^k < d ≤ 2^{k+1}`). -/
@[expose]
def goodBinaryOfLeaves : ℕ → ℕ → BinaryTree
  | 0, _ => .node .leaf .leaf
  | k + 1, d =>
      if d ≤ 2 ^ (k + 1) + 2 ^ k then
        .node (goodBinaryOfLeaves k (d - 2 ^ k)) (fullBinary k)
      else
        .node (goodBinaryOfLeaves k (d - 2 ^ (k + 1))) (fullBinary (k + 1))

/-- `goodBinaryOfLeaves k d` is a good binary tree of height `k + 1` whenever
`2^k < d ≤ 2^{k+1}`. -/
theorem isGoodBinary_goodBinaryOfLeaves : ∀ {k d : ℕ},
    2 ^ k < d → d ≤ 2 ^ (k + 1) → (goodBinaryOfLeaves k d).IsGoodBinary (k + 1)
  | 0, _, _, _ => ⟨trivial, trivial⟩
  | k + 1, d, h1, h2 => by
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    simp only [goodBinaryOfLeaves]
    split_ifs with hle
    · exact Or.inl ⟨isGoodBinary_goodBinaryOfLeaves (by omega) (by omega),
        Or.inr (isFullBinary_fullBinary k)⟩
    · exact Or.inl ⟨isGoodBinary_goodBinaryOfLeaves (by omega) (by omega),
        Or.inl (isFullBinary_fullBinary (k + 1))⟩

/-- `goodBinaryOfLeaves k d` has `d` leaves whenever `2^k < d ≤ 2^{k+1}`. -/
theorem leafCount_goodBinaryOfLeaves : ∀ {k d : ℕ},
    2 ^ k < d → d ≤ 2 ^ (k + 1) → (goodBinaryOfLeaves k d).leafCount = d
  | 0, d, h1, h2 => by
    have hpow0 : 2 ^ 0 = 1 := rfl
    have hpow1 : 2 ^ 1 = 2 := rfl
    rw [hpow0] at h1
    rw [hpow1] at h2
    have hd : d = 2 := by omega
    subst hd; rfl
  | k + 1, d, h1, h2 => by
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    simp only [goodBinaryOfLeaves]
    split_ifs with hle
    · rw [leafCount_node, leafCount_goodBinaryOfLeaves (by omega) (by omega),
        leafCount_fullBinary]
      omega
    · rw [leafCount_node, leafCount_goodBinaryOfLeaves (by omega) (by omega),
        leafCount_fullBinary]
      omega

/-- Any two good binary trees of height `k + 1` with the same number of leaves are isomorphic. -/
theorem treeIso_of_isGoodBinary_eq_leafCount : ∀ {k : ℕ} {t₁ t₂ : BinaryTree},
    t₁.IsGoodBinary (k + 1) → t₂.IsGoodBinary (k + 1) → t₁.leafCount = t₂.leafCount →
    TreeIso t₁ t₂
  | 0, .leaf, _, h₁, _, _ => False.elim h₁
  | 0, .node _ _, .leaf, _, h₂, _ => False.elim h₂
  | 0, .node l₁ r₁, .node l₂ r₂, ⟨hl₁, hr₁⟩, ⟨hl₂, hr₂⟩, _ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl₁, isFullBinary_iff_eq_fullBinary.mp hr₁,
      isFullBinary_iff_eq_fullBinary.mp hl₂, isFullBinary_iff_eq_fullBinary.mp hr₂]
    exact TreeIso.refl _
  | k + 1, t₁, t₂, h₁, h₂, heq => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hsub1 : k + 1 - 1 = k := rfl
    have hnorm : ∀ t : BinaryTree, t.IsGoodBinary (k + 2) →
        if t.leafCount ≤ 2 ^ (k + 1) + 2 ^ k then
          ∃ g : BinaryTree, g.IsGoodBinary (k + 1) ∧ g.leafCount = t.leafCount - 2 ^ k ∧
            TreeIso t (.node g (fullBinary k))
        else
          ∃ g : BinaryTree, g.IsGoodBinary (k + 1) ∧ g.leafCount = t.leafCount - 2 ^ (k + 1) ∧
            TreeIso t (.node g (fullBinary (k + 1))) := by
      intro t ht
      cases t with
      | leaf => exact False.elim ht
      | node l r =>
        rcases ht with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
        · obtain ⟨hl_gt, hl_le⟩ := hl.leafCount_bounds hk1
          rw [hsub1] at hl_gt
          have hr_eq := isFullBinary_iff_eq_fullBinary.mp hr
          have hnot_le : ¬ (l.leafCount + r.leafCount ≤ 2 ^ (k + 1) + 2 ^ k) := by
            rw [hr_eq, leafCount_fullBinary]; omega
          simp only [leafCount_node, hnot_le, ↓reduceIte]
          refine ⟨l, hl, ?_, hr_eq ▸ TreeIso.refl _⟩
          rw [hr_eq, leafCount_fullBinary]; omega
        · obtain ⟨hl_gt, hl_le⟩ := hl.leafCount_bounds hk1
          rw [hsub1] at hl_gt
          have hr_eq := isFullBinary_iff_eq_fullBinary.mp hr
          have hle_sum : l.leafCount + r.leafCount ≤ 2 ^ (k + 1) + 2 ^ k := by
            rw [hr_eq, leafCount_fullBinary]; omega
          simp only [leafCount_node, hle_sum, ↓reduceIte]
          refine ⟨l, hl, ?_, hr_eq ▸ TreeIso.refl _⟩
          rw [hr_eq, leafCount_fullBinary]; omega
        · obtain ⟨hr_gt, hr_le⟩ := hr.leafCount_bounds hk1
          rw [hsub1] at hr_gt
          have hl_eq := isFullBinary_iff_eq_fullBinary.mp hl
          have hnot_le : ¬ (l.leafCount + r.leafCount ≤ 2 ^ (k + 1) + 2 ^ k) := by
            rw [hl_eq, leafCount_fullBinary]; omega
          simp only [leafCount_node, hnot_le, ↓reduceIte]
          refine ⟨r, hr, ?_, hl_eq ▸ TreeIso.node_swap (TreeIso.refl _) (TreeIso.refl _)⟩
          rw [hl_eq, leafCount_fullBinary]; omega
        · obtain ⟨hr_gt, hr_le⟩ := hr.leafCount_bounds hk1
          rw [hsub1] at hr_gt
          have hl_eq := isFullBinary_iff_eq_fullBinary.mp hl
          have hle_sum : l.leafCount + r.leafCount ≤ 2 ^ (k + 1) + 2 ^ k := by
            rw [hl_eq, leafCount_fullBinary]; omega
          simp only [leafCount_node, hle_sum, ↓reduceIte]
          refine ⟨r, hr, ?_, hl_eq ▸ TreeIso.node_swap (TreeIso.refl _) (TreeIso.refl _)⟩
          rw [hl_eq, leafCount_fullBinary]; omega
    have hn₁ := hnorm t₁ h₁
    have hn₂ := hnorm t₂ h₂
    rw [heq] at hn₁
    by_cases hle : t₂.leafCount ≤ 2 ^ (k + 1) + 2 ^ k
    · simp only [hle, ↓reduceIte] at hn₁ hn₂
      obtain ⟨g₁, hg₁, hlc₁, hiso₁⟩ := hn₁
      obtain ⟨g₂, hg₂, hlc₂, hiso₂⟩ := hn₂
      have hg_iso := treeIso_of_isGoodBinary_eq_leafCount hg₁ hg₂ (hlc₁.trans hlc₂.symm)
      exact hiso₁.trans ((TreeIso.node_same hg_iso (TreeIso.refl _)).trans hiso₂.symm)
    · simp only [hle, ↓reduceIte] at hn₁ hn₂
      obtain ⟨g₁, hg₁, hlc₁, hiso₁⟩ := hn₁
      obtain ⟨g₂, hg₂, hlc₂, hiso₂⟩ := hn₂
      have hg_iso := treeIso_of_isGoodBinary_eq_leafCount hg₁ hg₂ (hlc₁.trans hlc₂.symm)
      exact hiso₁.trans ((TreeIso.node_same hg_iso (TreeIso.refl _)).trans hiso₂.symm)

/-- **Existence and Uniqueness of Good Binary Trees**: for any `k ≥ 0` and `2^k < d ≤ 2^{k+1}`,
there exists a good binary tree of height `k + 1` with `d` leaves, unique up to `TreeIso`. -/
theorem exists_isGoodBinary_and_unique_up_to_iso {k d : ℕ}
    (h1 : 2 ^ k < d) (h2 : d ≤ 2 ^ (k + 1)) :
    ∃ t : BinaryTree, t.IsGoodBinary (k + 1) ∧ t.leafCount = d ∧
      ∀ t' : BinaryTree, t'.IsGoodBinary (k + 1) → t'.leafCount = d → TreeIso t' t :=
  ⟨goodBinaryOfLeaves k d, isGoodBinary_goodBinaryOfLeaves h1 h2,
    leafCount_goodBinaryOfLeaves h1 h2, fun _ ht' hd' ↦
      treeIso_of_isGoodBinary_eq_leafCount ht' (isGoodBinary_goodBinaryOfLeaves h1 h2)
        (hd'.trans (leafCount_goodBinaryOfLeaves h1 h2).symm)⟩

/-! ### 2. Rooted and Unrooted `{1, 3}`-Tree Realizations -/

/-- Vertex type of the rooted tree graph associated to `t : BinaryTree`. -/
@[reducible, expose]
def Vertices : BinaryTree → Type
  | .leaf => Unit
  | .node l r => Unit ⊕ l.Vertices ⊕ r.Vertices

/-- Computable `Fintype` instance on `t.Vertices`. -/
instance instFintypeVertices : ∀ t : BinaryTree, Fintype t.Vertices
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r =>
      let _ := instFintypeVertices l
      let _ := instFintypeVertices r
      inferInstanceAs (Fintype (Unit ⊕ l.Vertices ⊕ r.Vertices))

/-- Computable `DecidableEq` instance on `t.Vertices`. -/
instance instDecidableEqVertices : ∀ t : BinaryTree, DecidableEq t.Vertices
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
      let _ := instDecidableEqVertices l
      let _ := instDecidableEqVertices r
      inferInstanceAs (DecidableEq (Unit ⊕ l.Vertices ⊕ r.Vertices))

/-- Cardinality of `t.Vertices` is `2 * t.leafCount - 1`. -/
theorem card_vertices : ∀ t : BinaryTree, Fintype.card t.Vertices = 2 * t.leafCount - 1
  | .leaf => rfl
  | .node l r => by
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    change Fintype.card (Unit ⊕ l.Vertices ⊕ r.Vertices) = 2 * (l.leafCount + r.leafCount) - 1
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_vertices l, card_vertices r]
    omega

/-- Root vertex of `t.Vertices`. -/
@[expose]
def rootVertex : ∀ t : BinaryTree, t.Vertices
  | .leaf => ()
  | .node _ _ => .inl ()

@[simp]
theorem rootVertex_leaf : leaf.rootVertex = () := by rfl

@[simp]
theorem rootVertex_node (l r : BinaryTree) : (node l r).rootVertex = .inl () := by rfl

/-- Predicate identifying the leaf vertices of `t.Vertices`. -/
@[expose]
def isLeafVertex : ∀ {t : BinaryTree}, t.Vertices → Bool
  | .leaf, () => true
  | .node _ _, .inl () => false
  | .node _ _, .inr (.inl x) => isLeafVertex x
  | .node _ _, .inr (.inr y) => isLeafVertex y

@[simp]
theorem isLeafVertex_leaf (u : Unit) : isLeafVertex (t := .leaf) u = true := by
  cases u; rfl

@[simp]
theorem isLeafVertex_node_inl (l r : BinaryTree) (u : Unit) :
    isLeafVertex (t := .node l r) (.inl u) = false := by
  cases u; rfl

@[simp]
theorem isLeafVertex_node_inr_inl (l r : BinaryTree) (x : l.Vertices) :
    isLeafVertex (t := .node l r) (.inr (.inl x)) = isLeafVertex x := by rfl

@[simp]
theorem isLeafVertex_node_inr_inr (l r : BinaryTree) (y : r.Vertices) :
    isLeafVertex (t := .node l r) (.inr (.inr y)) = isLeafVertex y := by rfl

/-- Adjacency relation of the rooted binary tree `t`. -/
def rootedAdj : ∀ {t : BinaryTree}, t.Vertices → t.Vertices → Prop
  | .leaf, _, _ => False
  | .node l _r, .inl (), .inr (.inl x) => x = l.rootVertex
  | .node l _r, .inr (.inl x), .inl () => x = l.rootVertex
  | .node _l r, .inl (), .inr (.inr y) => y = r.rootVertex
  | .node _l r, .inr (.inr y), .inl () => y = r.rootVertex
  | .node _ _, .inr (.inl x₁), .inr (.inl x₂) => rootedAdj x₁ x₂
  | .node _ _, .inr (.inr y₁), .inr (.inr y₂) => rootedAdj y₁ y₂
  | .node _ _, _, _ => False

private lemma rootedAdj_symm : ∀ (t : BinaryTree) {u v : t.Vertices},
    rootedAdj u v → rootedAdj v u
  | .leaf, _, _, h => False.elim h
  | .node _ _, .inl (), .inr (.inl _), h => h
  | .node _ _, .inr (.inl _), .inl (), h => h
  | .node _ _, .inl (), .inr (.inr _), h => h
  | .node _ _, .inr (.inr _), .inl (), h => h
  | .node l _, .inr (.inl _), .inr (.inl _), h => rootedAdj_symm l h
  | .node _ r, .inr (.inr _), .inr (.inr _), h => rootedAdj_symm r h

private lemma rootedAdj_loopless : ∀ {t : BinaryTree} (u : t.Vertices), ¬ rootedAdj u u
  | .leaf, (), h => h
  | .node _ _, .inl (), h => h
  | .node _ _, .inr (.inl x), h => rootedAdj_loopless x h
  | .node _ _, .inr (.inr y), h => rootedAdj_loopless y h

/-- Rooted simple graph `SimpleGraph t.Vertices` of a `BinaryTree`. -/
def toRootedGraph (t : BinaryTree) : _root_.SimpleGraph t.Vertices where
  Adj := rootedAdj
  symm := ⟨fun _ _ h ↦ rootedAdj_symm t h⟩
  loopless := ⟨rootedAdj_loopless⟩

theorem toRootedGraph_leaf_adj (a b : leaf.Vertices) :
    leaf.toRootedGraph.Adj a b ↔ False := by rfl

theorem toRootedGraph_node_adj_inl_inl (l r : BinaryTree) (u₁ u₂ : Unit) :
    (node l r).toRootedGraph.Adj (.inl u₁) (.inl u₂) ↔ False := by
  cases u₁; cases u₂; rfl

@[simp]
theorem toRootedGraph_node_adj_inl_inr_inl (l r : BinaryTree) (u : Unit) (x : l.Vertices) :
    (node l r).toRootedGraph.Adj (.inl u) (.inr (.inl x)) ↔ x = l.rootVertex := by
  cases u; rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inl_inl (l r : BinaryTree) (x : l.Vertices) (u : Unit) :
    (node l r).toRootedGraph.Adj (.inr (.inl x)) (.inl u) ↔ x = l.rootVertex := by
  cases u; rfl

@[simp]
theorem toRootedGraph_node_adj_inl_inr_inr (l r : BinaryTree) (u : Unit) (y : r.Vertices) :
    (node l r).toRootedGraph.Adj (.inl u) (.inr (.inr y)) ↔ y = r.rootVertex := by
  cases u; rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inr_inl (l r : BinaryTree) (y : r.Vertices) (u : Unit) :
    (node l r).toRootedGraph.Adj (.inr (.inr y)) (.inl u) ↔ y = r.rootVertex := by
  cases u; rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inl_inr_inl (l r : BinaryTree) (x₁ x₂ : l.Vertices) :
    (node l r).toRootedGraph.Adj (.inr (.inl x₁)) (.inr (.inl x₂)) ↔
      l.toRootedGraph.Adj x₁ x₂ := by rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inr_inr_inr (l r : BinaryTree) (y₁ y₂ : r.Vertices) :
    (node l r).toRootedGraph.Adj (.inr (.inr y₁)) (.inr (.inr y₂)) ↔
      r.toRootedGraph.Adj y₁ y₂ := by rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inl_inr_inr (l r : BinaryTree)
    (x : l.Vertices) (y : r.Vertices) :
    (node l r).toRootedGraph.Adj (.inr (.inl x)) (.inr (.inr y)) ↔ False := by rfl

@[simp]
theorem toRootedGraph_node_adj_inr_inr_inr_inl (l r : BinaryTree)
    (y : r.Vertices) (x : l.Vertices) :
    (node l r).toRootedGraph.Adj (.inr (.inr y)) (.inr (.inl x)) ↔ False := by rfl

/-- Every `t.toRootedGraph` is a tree. -/
theorem isTree_toRootedGraph : ∀ t : BinaryTree, t.toRootedGraph.IsTree
  | .leaf => by
    refine (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩
    · exact { preconnected := fun a b ↦ by
                cases a; cases b; exact _root_.SimpleGraph.Reachable.refl (),
              nonempty := ⟨()⟩ }
    · have hempty : IsEmpty (toRootedGraph .leaf).edgeSet :=
        ⟨fun ⟨e, he⟩ ↦ by
          induction e using Sym2.ind with | _ a b => exact False.elim he⟩
      rw [@Nat.card_of_isEmpty _ hempty]
      change 0 + 1 = Nat.card Unit
      simp
  | .node l r => by
    classical
    have hl_tree := isTree_toRootedGraph l
    have hr_tree := isTree_toRootedGraph r
    refine (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩
    · have hinl : ∀ x₁ x₂ : l.Vertices,
          l.toRootedGraph.Reachable x₁ x₂ →
          (node l r).toRootedGraph.Reachable (.inr (.inl x₁)) (.inr (.inl x₂)) := by
        intro x₁ x₂ hr_x
        obtain ⟨wk⟩ := hr_x
        induction wk with
        | nil => exact _root_.SimpleGraph.Reachable.refl _
        | @cons a b _ hab _ ih =>
          have hadj : (node l r).toRootedGraph.Adj (.inr (.inl a)) (.inr (.inl b)) := hab
          exact hadj.reachable.trans ih
      have hinr : ∀ y₁ y₂ : r.Vertices,
          r.toRootedGraph.Reachable y₁ y₂ →
          (node l r).toRootedGraph.Reachable (.inr (.inr y₁)) (.inr (.inr y₂)) := by
        intro y₁ y₂ hr_y
        obtain ⟨wk⟩ := hr_y
        induction wk with
        | nil => exact _root_.SimpleGraph.Reachable.refl _
        | @cons a b _ hab _ ih =>
          have hadj : (node l r).toRootedGraph.Adj (.inr (.inr a)) (.inr (.inr b)) := hab
          exact hadj.reachable.trans ih
      have hroot_all : ∀ v : (node l r).Vertices,
          (node l r).toRootedGraph.Reachable (.inl ()) v := by
        intro v
        rcases v with ⟨⟩ | (x | y)
        · exact _root_.SimpleGraph.Reachable.refl _
        · have h0 : (node l r).toRootedGraph.Adj (.inl ()) (.inr (.inl l.rootVertex)) := rfl
          exact h0.reachable.trans (hinl l.rootVertex x (hl_tree.connected l.rootVertex x))
        · have h0 : (node l r).toRootedGraph.Adj (.inl ()) (.inr (.inr r.rootVertex)) := rfl
          exact h0.reachable.trans (hinr r.rootVertex y (hr_tree.connected r.rootVertex y))
      exact { preconnected := fun a b ↦ (hroot_all a).symm.trans (hroot_all b),
              nonempty := ⟨.inl ()⟩ }
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_of_finset' (node l r).toRootedGraph.edgeFinset
          (fun e ↦ by simp [_root_.SimpleGraph.mem_edgeFinset])]
      have hl_card := hl_tree.card_edgeFinset
      have hr_card := hr_tree.card_edgeFinset
      let EL : Finset (Sym2 (node l r).Vertices) :=
        l.toRootedGraph.edgeFinset.image (Sym2.map fun x ↦ (.inr (.inl x) : (node l r).Vertices))
      let ER : Finset (Sym2 (node l r).Vertices) :=
        r.toRootedGraph.edgeFinset.image (Sym2.map fun y ↦ (.inr (.inr y) : (node l r).Vertices))
      let eL : Sym2 (node l r).Vertices := s(.inl (), .inr (.inl l.rootVertex))
      let eR : Sym2 (node l r).Vertices := s(.inl (), .inr (.inr r.rootVertex))
      have hE_eq : (node l r).toRootedGraph.edgeFinset = insert eL (insert eR (EL ∪ ER)) := by
        ext e
        rw [_root_.SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ a b =>
          rw [_root_.SimpleGraph.mem_edgeSet]
          rcases a with u₁ | (x₁ | y₁) <;> rcases b with u₂ | (x₂ | y₂)
          all_goals (try cases u₁); (try cases u₂)
          · simp only [toRootedGraph_node_adj_inl_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, false_iff, not_or]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact nomatch h2
            · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact nomatch h2
            · rintro ⟨e₀, _, he₀⟩; induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
            · rintro ⟨e₀, _, he₀⟩; induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
          · simp only [toRootedGraph_node_adj_inl_inr_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro rfl; exact Or.inl rfl
            · rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
                · exact Sum.inl.inj (Sum.inr.inj h2)
                · exact nomatch h2
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
                · exact nomatch (Sum.inr.inj h2)
                · exact nomatch h2
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
          · simp only [toRootedGraph_node_adj_inl_inr_inr, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro rfl; exact Or.inr (Or.inl rfl)
            · rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
                · exact nomatch (Sum.inr.inj h2)
                · exact nomatch h2
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
                · exact Sum.inr.inj (Sum.inr.inj h2)
                · exact nomatch h2
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
          · simp only [toRootedGraph_node_adj_inr_inl_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro rfl; exact Or.inl Sym2.eq_swap
            · rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact nomatch h1
                · exact Sum.inl.inj (Sum.inr.inj h1)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact nomatch h1
                · exact nomatch (Sum.inr.inj h1)
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
          · simp only [toRootedGraph_node_adj_inr_inl_inr_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · intro h
              exact Or.inr (Or.inr (Or.inl ⟨s(x₁, x₂), h, rfl⟩))
            · rintro (h | h | ⟨e₀, he₀_m, he₀⟩ | ⟨e₀, _, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
              · induction e₀ using Sym2.ind with | _ u v =>
                rw [_root_.SimpleGraph.mem_edgeSet] at he₀_m
                rcases Sym2.eq_iff.mp he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← Sum.inl.inj (Sum.inr.inj h1), ← Sum.inl.inj (Sum.inr.inj h2)]
                  exact he₀_m
                · rw [← Sum.inl.inj (Sum.inr.inj h1), ← Sum.inl.inj (Sum.inr.inj h2)]
                  exact he₀_m.symm
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  exact nomatch (Sum.inr.inj h)
          · simp only [toRootedGraph_node_adj_inr_inl_inr_inr, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            refine ⟨False.elim, ?_⟩
            rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
            · induction e₀ using Sym2.ind with | _ u v =>
              rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch (Sum.inr.inj h)
            · induction e₀ using Sym2.ind with | _ u v =>
              rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch (Sum.inr.inj h)
          · simp only [toRootedGraph_node_adj_inr_inr_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro rfl; exact Or.inr (Or.inl Sym2.eq_swap)
            · rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact nomatch h1
                · exact nomatch (Sum.inr.inj h1)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact nomatch h1
                · exact Sum.inr.inj (Sum.inr.inj h1)
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
          · simp only [toRootedGraph_node_adj_inr_inr_inr_inl, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            refine ⟨False.elim, ?_⟩
            rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, _, he₀⟩)
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
            · induction e₀ using Sym2.ind with | _ u v =>
              rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch (Sum.inr.inj h)
            · induction e₀ using Sym2.ind with | _ u v =>
              rcases Sym2.eq_iff.mp he₀ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch (Sum.inr.inj h)
          · simp only [toRootedGraph_node_adj_inr_inr_inr_inr, Finset.mem_insert, Finset.mem_union,
              eL, eR, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · intro h
              exact Or.inr (Or.inr (Or.inr ⟨s(y₁, y₂), h, rfl⟩))
            · rintro (h | h | ⟨e₀, _, he₀⟩ | ⟨e₀, he₀_m, he₀⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
              · induction e₀ using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp he₀ with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  exact nomatch (Sum.inr.inj h)
              · induction e₀ using Sym2.ind with | _ u v =>
                rw [_root_.SimpleGraph.mem_edgeSet] at he₀_m
                rcases Sym2.eq_iff.mp he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← Sum.inr.inj (Sum.inr.inj h1), ← Sum.inr.inj (Sum.inr.inj h2)]
                  exact he₀_m
                · rw [← Sum.inr.inj (Sum.inr.inj h1), ← Sum.inr.inj (Sum.inr.inj h2)]
                  exact he₀_m.symm
      have hEL_card : EL.card = l.toRootedGraph.edgeFinset.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦
          Sum.inl.inj (Sum.inr.inj h))
      have hER_card : ER.card = r.toRootedGraph.edgeFinset.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦
          Sum.inr.inj (Sum.inr.inj h))
      have hdisj_LR : Disjoint EL ER := by
        refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch (Sum.inr.inj h)
      have heR_not : eR ∉ EL ∪ ER := by
        simp only [Finset.mem_union, EL, ER, Finset.mem_image, not_or]
        refine ⟨?_, ?_⟩ <;> rintro ⟨e₀, _, heq⟩ <;>
          (induction e₀ using Sym2.ind with | _ u v =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h)
      have heL_not : eL ∉ insert eR (EL ∪ ER) := by
        simp only [Finset.mem_insert, Finset.mem_union, EL, ER, Finset.mem_image, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact nomatch (Sum.inr.inj h)
          · exact nomatch h
        · rintro ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ u v =>
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
        · rintro ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ u v =>
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
      rw [hE_eq, Finset.card_insert_of_notMem heL_not, Finset.card_insert_of_notMem heR_not,
        Finset.card_union_of_disjoint hdisj_LR, hEL_card, hER_card]
      change _ + 1 = Fintype.card (Unit ⊕ l.Vertices ⊕ r.Vertices)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
      omega

/-- Exact vertex degrees in `t.toRootedGraph`:
* at `t.rootVertex`: `0` if `t = .leaf`, `2` if `t = .node l r`;
* at every non-root vertex `v`: `1` if `isLeafVertex v = true`, `3` if `isLeafVertex v = false`. -/
theorem degree_toRootedGraph : ∀ (t : BinaryTree) (v : t.Vertices),
    (by classical exact t.toRootedGraph.degree v) =
      if v = t.rootVertex then
        match t with
        | .leaf => 0
        | .node _ _ => 2
      else if isLeafVertex v then 1 else 3
  | .leaf, v => by
    classical
    cases v
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    have h0 : (toRootedGraph .leaf).neighborFinset () = ∅ := by
      ext x; simp
    rw [h0]
    rfl
  | .node l r, v => by
    classical
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    let fL : l.Vertices → (node l r).Vertices := fun z ↦ .inr (.inl z)
    let fR : r.Vertices → (node l r).Vertices := fun z ↦ .inr (.inr z)
    have hfL : Function.Injective fL := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    have hfR : Function.Injective fR := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    rcases v with u | (x | y)
    · cases u
      have hN : (node l r).toRootedGraph.neighborFinset (.inl () : (node l r).Vertices) =
          {fL l.rootVertex, fR r.rootVertex} := by
        ext z
        rcases z with u' | (x' | y') <;> simp [fL, fR]
      rw [hN, Finset.card_pair (by simp [fL, fR])]
      rfl
    · have hne_root : fL x ≠ (node l r).rootVertex := fun h ↦ nomatch h
      change ((node l r).toRootedGraph.neighborFinset (fL x)).card =
        if fL x = (node l r).rootVertex then 2 else if isLeafVertex (fL x) then 1 else 3
      simp only [hne_root, ↓reduceIte, fL, isLeafVertex_node_inr_inl]
      by_cases hx_root : x = l.rootVertex
      · subst hx_root
        have hN : (node l r).toRootedGraph.neighborFinset (fL l.rootVertex) =
            insert (.inl () : (node l r).Vertices)
              ((l.toRootedGraph.neighborFinset l.rootVertex).image fL) := by
          ext z
          rcases z with u' | (x' | y')
          · cases u'; simp [fL]
          · simp [fL]
          · simp [fL]
        have hnot_mem : (.inl () : (node l r).Vertices) ∉
            (l.toRootedGraph.neighborFinset l.rootVertex).image fL := by
          simp [fL]
        have hdeg_l := degree_toRootedGraph l l.rootVertex
        simp only [↓reduceIte] at hdeg_l
        rw [hN, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hfL,
          _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_l]
        cases l <;> rfl
      · have hN : (node l r).toRootedGraph.neighborFinset (fL x) =
            (l.toRootedGraph.neighborFinset x).image fL := by
          ext z
          rcases z with u' | (x' | y')
          · simp [fL, hx_root]
          · simp [fL]
          · simp [fL]
        have hdeg_l := degree_toRootedGraph l x
        simp only [hx_root, ↓reduceIte] at hdeg_l
        rw [hN, Finset.card_image_of_injective _ hfL,
          _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_l]
    · have hne_root : fR y ≠ (node l r).rootVertex := fun h ↦ nomatch h
      change ((node l r).toRootedGraph.neighborFinset (fR y)).card =
        if fR y = (node l r).rootVertex then 2 else if isLeafVertex (fR y) then 1 else 3
      simp only [hne_root, ↓reduceIte, fR, isLeafVertex_node_inr_inr]
      by_cases hy_root : y = r.rootVertex
      · subst hy_root
        have hN : (node l r).toRootedGraph.neighborFinset (fR r.rootVertex) =
            insert (.inl () : (node l r).Vertices)
              ((r.toRootedGraph.neighborFinset r.rootVertex).image fR) := by
          ext z
          rcases z with u' | (x' | y')
          · cases u'; simp [fR]
          · simp [fR]
          · simp [fR]
        have hnot_mem : (.inl () : (node l r).Vertices) ∉
            (r.toRootedGraph.neighborFinset r.rootVertex).image fR := by
          simp [fR]
        have hdeg_r := degree_toRootedGraph r r.rootVertex
        simp only [↓reduceIte] at hdeg_r
        rw [hN, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hfR,
          _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_r]
        cases r <;> rfl
      · have hN : (node l r).toRootedGraph.neighborFinset (fR y) =
            (r.toRootedGraph.neighborFinset y).image fR := by
          ext z
          rcases z with u' | (x' | y')
          · simp [fR, hy_root]
          · simp [fR]
          · simp [fR]
        have hdeg_r := degree_toRootedGraph r y
        simp only [hy_root, ↓reduceIte] at hdeg_r
        rw [hN, Finset.card_image_of_injective _ hfR,
          _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_r]

/-- Number of vertices `v : t.Vertices` with `isLeafVertex v = true` equals `t.leafCount`. -/
theorem card_filter_isLeafVertex : ∀ t : BinaryTree,
    (Finset.univ.filter (fun v : t.Vertices ↦ isLeafVertex v = true)).card = t.leafCount
  | .leaf => rfl
  | .node l r => by
    let FL := Finset.univ.filter (fun x : l.Vertices ↦ isLeafVertex x = true)
    let FR := Finset.univ.filter (fun y : r.Vertices ↦ isLeafVertex y = true)
    have hsplit : (Finset.univ.filter (fun v : (node l r).Vertices ↦ isLeafVertex v = true)) =
        (FL.image fun x ↦ (.inr (.inl x) : (node l r).Vertices)) ∪
          (FR.image fun y ↦ (.inr (.inr y) : (node l r).Vertices)) := by
      ext v
      rcases v with u | (x | y) <;> simp [FL, FR]
    have hdisj : Disjoint (FL.image fun x ↦ (.inr (.inl x) : (node l r).Vertices))
        (FR.image fun y ↦ (.inr (.inr y) : (node l r).Vertices)) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2
      exact nomatch (Sum.inr.inj h)
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      card_filter_isLeafVertex l, card_filter_isLeafVertex r, leafCount_node]

/-- Unrooted `{1, 3}`-tree obtained by joining the roots of `l` and `r` with an edge (equivalently,
removing the root of `.node l r` and reconnecting its two children). -/
def unrootJoin (l r : BinaryTree) : _root_.SimpleGraph (l.Vertices ⊕ r.Vertices) where
  Adj a b :=
    match a, b with
    | .inl x₁, .inl x₂ => l.toRootedGraph.Adj x₁ x₂
    | .inr y₁, .inr y₂ => r.toRootedGraph.Adj y₁ y₂
    | .inl x, .inr y => x = l.rootVertex ∧ y = r.rootVertex
    | .inr y, .inl x => x = l.rootVertex ∧ y = r.rootVertex
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl x => exact l.toRootedGraph.loopless.irrefl x h
    | inr y => exact r.toRootedGraph.loopless.irrefl y h⟩

@[simp]
theorem unrootJoin_adj_inl_inl (l r : BinaryTree) (x₁ x₂ : l.Vertices) :
    (unrootJoin l r).Adj (.inl x₁) (.inl x₂) ↔ l.toRootedGraph.Adj x₁ x₂ := by rfl

@[simp]
theorem unrootJoin_adj_inr_inr (l r : BinaryTree) (y₁ y₂ : r.Vertices) :
    (unrootJoin l r).Adj (.inr y₁) (.inr y₂) ↔ r.toRootedGraph.Adj y₁ y₂ := by rfl

@[simp]
theorem unrootJoin_adj_inl_inr (l r : BinaryTree) (x : l.Vertices) (y : r.Vertices) :
    (unrootJoin l r).Adj (.inl x) (.inr y) ↔ x = l.rootVertex ∧ y = r.rootVertex := by rfl

@[simp]
theorem unrootJoin_adj_inr_inl (l r : BinaryTree) (y : r.Vertices) (x : l.Vertices) :
    (unrootJoin l r).Adj (.inr y) (.inl x) ↔ x = l.rootVertex ∧ y = r.rootVertex := by rfl

/-- Vertex type of the unrooted graph of `t : BinaryTree` (`l.Vertices ⊕ r.Vertices` for
`.node l r`, `Unit` for `.leaf`). -/
@[reducible, expose]
def UnrootedVertices : BinaryTree → Type
  | .leaf => Unit
  | .node l r => l.Vertices ⊕ r.Vertices

instance instFintypeUnrootedVertices : ∀ t : BinaryTree, Fintype t.UnrootedVertices
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r => inferInstanceAs (Fintype (l.Vertices ⊕ r.Vertices))

instance instDecidableEqUnrootedVertices : ∀ t : BinaryTree, DecidableEq t.UnrootedVertices
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node l r => inferInstanceAs (DecidableEq (l.Vertices ⊕ r.Vertices))

/-- Unrooted graph of `t : BinaryTree`, removing the root of `.node l r` and connecting its two
children by an edge. -/
@[expose]
def toUnrootedGraph : (t : BinaryTree) → _root_.SimpleGraph t.UnrootedVertices
  | .leaf => ⊥
  | .node l r => unrootJoin l r

@[simp]
theorem toUnrootedGraph_node (l r : BinaryTree) :
    (node l r).toUnrootedGraph = unrootJoin l r := by rfl

end BinaryTree

private theorem nonvacuity_good_binary_three :
    ∃ t : BinaryTree, t.IsGoodBinary 2 ∧ t.leafCount = 3 :=
  ⟨BinaryTree.goodBinaryOfLeaves 1 3,
    BinaryTree.isGoodBinary_goodBinaryOfLeaves (by decide) (by decide),
    BinaryTree.leafCount_goodBinaryOfLeaves (by decide) (by decide)⟩

end SimpleGraph

end PaperLib

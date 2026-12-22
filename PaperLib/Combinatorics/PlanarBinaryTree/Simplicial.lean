/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Almost-Simplicial Operators and Simplicial Homology of Planar Binary Trees

This module develops Frabetti's almost-simplicial structure on rooted planar binary trees
`BinaryTree Unit` (Alessandra Frabetti, *Simplicial properties of the set of planar binary trees*,
J. Algebraic Combin. 13 (2001), no. 1, 41--65) and its simplicial chain homology over an arbitrary
commutative ring `R`:

* `BinaryTree.leafFace`, `BinaryTree.leafDegen`, `BinaryTree.extraDegen`: leaf-erasing face maps
  $d_i$, leaf-bifurcating degeneracy maps $s_j$, and the extra degeneracy $h(t) = \mathrm{nil}
  \triangle t$, with vertex-count laws on `BinaryTree.treesOfNumNodesEq`.
* `BinaryTree.leafFace_leafFace`, `BinaryTree.leafFace_leafDegen_lt`,
  `BinaryTree.leafFace_leafDegen_eq`, `BinaryTree.leafFace_leafDegen_succ`,
  `BinaryTree.leafFace_leafDegen_gt`, `BinaryTree.leafDegen_leafDegen`,
  `BinaryTree.leafDegen_diag_ne`, `BinaryTree.leafDegen_zero_diag_ne`: Frabetti's almost-simplicial
  identities and the systematic failure of the diagonal degeneracy law $s_j s_j \ne s_{j+1} s_j$.
* `BinaryTree.simplicialBoundary`, `BinaryTree.extraDegenLin`,
  `BinaryTree.treeHomogeneousSubmodule`, `BinaryTree.treeAugmentation`, `BinaryTree.treeUnitLin`:
  the alternating boundary $\partial$, extra-degeneracy homotopy $h$, homogeneous degree-`n` chain
  submodules, augmentation $\varepsilon$, and unit inclusion $\eta$ on `BinaryTree Unit →₀ R`.
* `BinaryTree.simplicialBoundary_comp_self`,
  `BinaryTree.simplicialBoundary_extraDegenLin_single_add`,
  `BinaryTree.simplicialBoundary_comp_extraDegenLin_add_unit_aug`,
  `BinaryTree.treeHomologyZeroEquiv`, `BinaryTree.totalSimplicialHomologyEquiv`: $\partial^2 = 0$,
  positive-degree acyclicity, the augmented contracting homotopy $\partial h + h \partial +
  \eta \varepsilon = \mathrm{id}$, and $H_0(\mathcal{T}; R) \simeq_R R$.

## Main declarations

* `BinaryTree.leafFace`, `BinaryTree.leafDegen`, `BinaryTree.extraDegen`
* `BinaryTree.leafFace_leafFace`, `BinaryTree.leafDegen_leafDegen`, `BinaryTree.leafDegen_diag_ne`
* `BinaryTree.simplicialBoundary`, `BinaryTree.extraDegenLin`,
  `BinaryTree.treeHomogeneousSubmodule`, `BinaryTree.treeAugmentation`, `BinaryTree.treeUnitLin`
* `BinaryTree.treeCycleSubmodule`, `BinaryTree.treeBoundarySubmodule`,
  `BinaryTree.treeHomologyZeroEquiv`, `BinaryTree.totalSimplicialHomologyEquiv`

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BinaryTree

namespace BinaryTree

universe u

/-! ### Leaf-erasing face operators -/

/-- Frabetti's `i`-th leaf-erasing face operator $d_i$ on rooted planar binary trees: for a
non-leaf tree `t` with `n = t.numNodes` internal vertices (and `n + 1` leaves numbered `0, ..., n`
from left to right), `leafFace i t` erases leaf `i` and smooths its incident internal vertex. -/
def leafFace (i : ℕ) : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node _ l r =>
    if i ≤ l.numNodes then
      if l = .nil then r else leafFace i l △ r
    else
      if r = .nil then l else l △ leafFace (i - (l.numNodes + 1)) r

@[simp, grind =] theorem leafFace_nil (i : ℕ) : leafFace i .nil = .nil := by rfl

/-- Recursive unfolding of `BinaryTree.leafFace` on a grafted node `l △ r`. -/
theorem leafFace_node_def (i : ℕ) (l r : BinaryTree Unit) :
    leafFace i (l △ r) =
      if i ≤ l.numNodes then (if l = .nil then r else leafFace i l △ r)
      else (if r = .nil then l else l △ leafFace (i - (l.numNodes + 1)) r) := by rfl

@[simp, grind =] theorem leafFace_nil_left_zero (r : BinaryTree Unit) :
    leafFace 0 (.nil △ r) = r := by rfl

/-- Left-subtree recursion for `BinaryTree.leafFace` when `l ≠ .nil` and `i ≤ l.numNodes`. -/
@[simp]
theorem leafFace_node_left {l : BinaryTree Unit} (hl : l ≠ .nil) (r : BinaryTree Unit) {i : ℕ}
    (hi : i ≤ l.numNodes) : leafFace i (l △ r) = leafFace i l △ r := by
  simp [leafFace, hi, hl]

@[simp, grind =] theorem leafFace_nil_right (l : BinaryTree Unit) :
    leafFace (l.numNodes + 1) (l △ .nil) = l := by simp [leafFace]

/-- Erasing at any index `i ≥ l.numNodes + 1` on `l △ .nil` smooths the root to `l`. -/
theorem leafFace_nil_right_of_ge {l : BinaryTree Unit} {i : ℕ} (hi : l.numNodes + 1 ≤ i) :
    leafFace i (l △ .nil) = l := by
  have hnot : ¬ i ≤ l.numNodes := by omega
  simp [leafFace, hnot]

/-- Right-subtree recursion for `BinaryTree.leafFace` when `r ≠ .nil` and `l.numNodes + 1 ≤ i`. -/
@[simp]
theorem leafFace_node_right (l : BinaryTree Unit) {r : BinaryTree Unit} (hr : r ≠ .nil) {i : ℕ}
    (hi : l.numNodes + 1 ≤ i) : leafFace i (l △ r) = l △ leafFace (i - (l.numNodes + 1)) r := by
  have hnot : ¬ i ≤ l.numNodes := by omega
  simp [leafFace, hnot, hr]

@[simp, grind =] theorem leafFace_corolla_zero : leafFace 0 corolla = .nil := by rfl

@[simp, grind =] theorem leafFace_corolla_one : leafFace 1 corolla = .nil := by rfl

private lemma numNodes_leafFace_add_one {t : BinaryTree Unit} (ht : t ≠ .nil) (i : ℕ) :
    (leafFace i t).numNodes + 1 = t.numNodes := by
  induction t using BinaryTree.unitRecOn generalizing i with
  | base => exact absurd rfl ht
  | ind l r ihl ihr =>
    rw [leafFace_node_def]
    split_ifs with hle hl hr
    · subst hl; simp
    · have := ihl hl i; simp; omega
    · subst hr; simp
    · have := ihr hr (i - (l.numNodes + 1)); simp; omega

/-- Every leaf-erasing face reduces the internal vertex count of a non-leaf tree by `1`. -/
theorem numNodes_leafFace {t : BinaryTree Unit} (ht : 1 ≤ t.numNodes) (i : ℕ) :
    (leafFace i t).numNodes = t.numNodes - 1 := by
  have h := numNodes_leafFace_add_one (one_le_numNodes_iff_ne_nil.mp ht) i; omega

/-- `BinaryTree.leafFace` maps `treesOfNumNodesEq (n + 1)` into `treesOfNumNodesEq n`. -/
theorem leafFace_mem_treesOfNumNodesEq {n : ℕ} {t : BinaryTree Unit}
    (ht : t ∈ treesOfNumNodesEq (n + 1)) (i : ℕ) : leafFace i t ∈ treesOfNumNodesEq n := by
  rw [mem_treesOfNumNodesEq] at ht ⊢
  rw [numNodes_leafFace (by omega) i, ht]; omega

/-! ### Leaf-bifurcating degeneracy operators and extra degeneracy -/

/-- Frabetti's `j`-th leaf-bifurcating degeneracy operator $s_j$ on rooted planar binary trees,
replacing the `j`-th leaf of `t` with the single-vertex `corolla`. -/
def leafDegen (j : ℕ) : BinaryTree Unit → BinaryTree Unit
  | .nil => corolla
  | .node _ l r =>
    if j ≤ l.numNodes then leafDegen j l △ r else l △ leafDegen (j - (l.numNodes + 1)) r

@[simp, grind =] theorem leafDegen_nil (j : ℕ) : leafDegen j .nil = corolla := by rfl

/-- Recursive unfolding of `BinaryTree.leafDegen` on a grafted node `l △ r`. -/
theorem leafDegen_node_def (j : ℕ) (l r : BinaryTree Unit) :
    leafDegen j (l △ r) =
      if j ≤ l.numNodes then leafDegen j l △ r
      else l △ leafDegen (j - (l.numNodes + 1)) r := by rfl

/-- Left-subtree recursion for `BinaryTree.leafDegen` when `j ≤ l.numNodes`. -/
@[simp]
theorem leafDegen_node_left (l r : BinaryTree Unit) {j : ℕ} (hj : j ≤ l.numNodes) :
    leafDegen j (l △ r) = leafDegen j l △ r := by simp [leafDegen, hj]

/-- Right-subtree recursion for `BinaryTree.leafDegen` when `l.numNodes + 1 ≤ j`. -/
@[simp]
theorem leafDegen_node_right (l r : BinaryTree Unit) {j : ℕ} (hj : l.numNodes + 1 ≤ j) :
    leafDegen j (l △ r) = l △ leafDegen (j - (l.numNodes + 1)) r := by
  have hnot : ¬ j ≤ l.numNodes := by omega
  simp [leafDegen, hnot]

/-- Every leaf-bifurcating degeneracy increases the internal vertex count by `1`. -/
@[simp, grind =]
theorem numNodes_leafDegen (j : ℕ) (t : BinaryTree Unit) :
    (leafDegen j t).numNodes = t.numNodes + 1 := by
  induction t using BinaryTree.unitRecOn generalizing j with
  | base => simp
  | ind l r ihl ihr =>
    rw [leafDegen_node_def]; split_ifs with hj
    · simp only [numNodes, ihl]; omega
    · simp only [numNodes, ihr]; omega

@[simp]
theorem leafDegen_ne_nil (j : ℕ) (t : BinaryTree Unit) : leafDegen j t ≠ .nil := by
  rw [← one_le_numNodes_iff_ne_nil, numNodes_leafDegen]; omega

/-- `BinaryTree.leafDegen` maps `treesOfNumNodesEq n` into `treesOfNumNodesEq (n + 1)`. -/
theorem leafDegen_mem_treesOfNumNodesEq {n : ℕ} {t : BinaryTree Unit}
    (ht : t ∈ treesOfNumNodesEq n) (j : ℕ) : leafDegen j t ∈ treesOfNumNodesEq (n + 1) := by
  rw [mem_treesOfNumNodesEq] at ht ⊢; simp [ht]

/-- Frabetti's extra degeneracy operator $h(t) = \mathrm{nil} \triangle t = Y \backslash t$,
attaching a new left leaf at a fresh root above `t`. -/
def extraDegen (t : BinaryTree Unit) : BinaryTree Unit := .nil △ t

/-- Function-level unfolding of `BinaryTree.extraDegen`. -/
theorem extraDegen_def : extraDegen = fun t ↦ .nil △ t := by rfl

/-- Pointwise unfolding of `BinaryTree.extraDegen`. -/
theorem extraDegen_apply (t : BinaryTree Unit) : extraDegen t = .nil △ t := by rfl

/-- `BinaryTree.extraDegen` agrees with Loday's `corolla.under`. -/
theorem extraDegen_eq_corolla_under (t : BinaryTree Unit) : extraDegen t = corolla.under t := by
  rfl

@[simp, grind =] theorem extraDegen_nil : extraDegen .nil = corolla := by rfl

@[simp, grind =]
theorem numNodes_extraDegen (t : BinaryTree Unit) : (extraDegen t).numNodes = t.numNodes + 1 := by
  simp [extraDegen]

@[simp]
theorem extraDegen_ne_nil (t : BinaryTree Unit) : extraDegen t ≠ .nil := by simp [extraDegen]

/-- `BinaryTree.extraDegen` is injective. -/
theorem extraDegen_injective : Function.Injective extraDegen := fun _ _ h ↦ by
  simpa [extraDegen] using h

@[simp]
theorem extraDegen_inj {t₁ t₂ : BinaryTree Unit} : extraDegen t₁ = extraDegen t₂ ↔ t₁ = t₂ :=
  extraDegen_injective.eq_iff

/-- `d_0(h(t)) = t` for every planar binary tree `t`. -/
@[simp, grind =]
theorem leafFace_zero_extraDegen (t : BinaryTree Unit) : leafFace 0 (extraDegen t) = t := by rfl

/-- `d_{j+1}(h(t)) = h(d_j(t))` for every non-leaf planar binary tree `t ≠ .nil`. -/
@[simp]
theorem leafFace_succ_extraDegen {t : BinaryTree Unit} (ht : t ≠ .nil) (j : ℕ) :
    leafFace (j + 1) (extraDegen t) = extraDegen (leafFace j t) := by
  simp [extraDegen, leafFace_node_right .nil ht]

/-- Sharpness witness for `leafFace_succ_extraDegen`: at `t = .nil`,
`d_1(h(.nil)) = .nil ≠ corolla = h(d_0(.nil))`. -/
theorem leafFace_one_extraDegen_nil_ne :
    leafFace 1 (extraDegen .nil) ≠ extraDegen (leafFace 0 .nil) := by
  simp [corolla_ne_nil.symm]

/-! ### Frabetti's almost-simplicial identities -/

private lemma eq_corolla_of_numNodes_eq_one {t : BinaryTree Unit} (ht : t.numNodes = 1) :
    t = corolla := by
  cases t with
  | nil => simp at ht
  | node u l r =>
    cases u; simp only [numNodes] at ht
    have hl0 : l = .nil := numNodes_eq_zero_iff.mp (by omega)
    have hr0 : r = .nil := numNodes_eq_zero_iff.mp (by omega)
    rw [hl0, hr0, corolla_def]

/-- **Simplicial face identity** (Frabetti): for `i < j ≤ t.numNodes`,
`d_i(d_j(t)) = d_{j - 1}(d_i(t))`. -/
theorem leafFace_leafFace {t : BinaryTree Unit} {i j : ℕ} (hij : i < j) (hj : j ≤ t.numNodes) :
    leafFace i (leafFace j t) = leafFace (j - 1) (leafFace i t) := by
  induction t using BinaryTree.unitRecOn generalizing i j with
  | base => simp at hj; omega
  | ind l r ihl ihr =>
    simp only [numNodes] at hj
    by_cases hjl : j ≤ l.numNodes
    · have hl_pos : 1 ≤ l.numNodes := by omega
      have hl_ne : l ≠ .nil := one_le_numNodes_iff_ne_nil.mp hl_pos
      rw [leafFace_node_left hl_ne r hjl, leafFace_node_left hl_ne r (by omega)]
      by_cases hl1 : l.numNodes = 1
      · have hlc : l = corolla := eq_corolla_of_numNodes_eq_one hl1
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hlc hi0 hj1; simp
      · have hfj : (leafFace j l).numNodes = l.numNodes - 1 := numNodes_leafFace hl_pos j
        have hfi : (leafFace i l).numNodes = l.numNodes - 1 := numNodes_leafFace hl_pos i
        rw [leafFace_node_left (one_le_numNodes_iff_ne_nil.mp (by omega)) r (by omega),
          leafFace_node_left (one_le_numNodes_iff_ne_nil.mp (by omega)) r (by omega),
          ihl hij hjl]
    · by_cases hil : i ≤ l.numNodes
      · have hjl' : l.numNodes + 1 ≤ j := by omega
        by_cases hl : l = .nil
        · subst hl
          have hi0 : i = 0 := by simpa using hil
          subst hi0
          by_cases hr : r = .nil
          · subst hr
            have hj1 : j = 1 := by simpa using le_antisymm hj hjl'
            subst hj1; rfl
          · rw [leafFace_node_right .nil hr (by omega), leafFace_nil_left_zero,
              leafFace_nil_left_zero]; simp
        · have hl_pos : 1 ≤ l.numNodes := one_le_numNodes_iff_ne_nil.mpr hl
          have hfi : (leafFace i l).numNodes = l.numNodes - 1 := numNodes_leafFace hl_pos i
          by_cases hr : r = .nil
          · subst hr
            rw [leafFace_nil_right_of_ge hjl', leafFace_node_left hl .nil hil,
              leafFace_nil_right_of_ge (by omega)]
          · rw [leafFace_node_right l hr hjl', leafFace_node_left hl _ hil,
              leafFace_node_left hl r hil, leafFace_node_right _ hr (by omega),
              show j - 1 - ((leafFace i l).numNodes + 1) = j - (l.numNodes + 1) by omega]
      · have hil' : l.numNodes + 1 ≤ i := by omega
        have hjl' : l.numNodes + 1 ≤ j := by omega
        have hr_pos : 1 ≤ r.numNodes := by omega
        have hr_ne : r ≠ .nil := one_le_numNodes_iff_ne_nil.mp hr_pos
        rw [leafFace_node_right l hr_ne hjl', leafFace_node_right l hr_ne hil']
        set i' := i - (l.numNodes + 1)
        set j' := j - (l.numNodes + 1)
        have hj1_ge : l.numNodes + 1 ≤ j - 1 := by omega
        by_cases hr1 : r.numNodes = 1
        · rw [eq_corolla_of_numNodes_eq_one hr1, show i' = 0 by omega, show j' = 1 by omega]
          simp [leafFace_nil_right_of_ge hil', leafFace_nil_right_of_ge hj1_ge]
        · have hfj : (leafFace j' r).numNodes = r.numNodes - 1 := numNodes_leafFace hr_pos j'
          have hfi : (leafFace i' r).numNodes = r.numNodes - 1 := numNodes_leafFace hr_pos i'
          rw [leafFace_node_right l (one_le_numNodes_iff_ne_nil.mp (by omega)) hil',
            leafFace_node_right l (one_le_numNodes_iff_ne_nil.mp (by omega)) hj1_ge,
            show j - 1 - (l.numNodes + 1) = j' - 1 by omega, ihr (by omega) (by omega)]

/-- **First face-degeneracy identity**: `d_j(s_j(t)) = t`. -/
@[simp, grind =]
theorem leafFace_leafDegen_eq (j : ℕ) (t : BinaryTree Unit) :
    leafFace j (leafDegen j t) = t := by
  induction t using BinaryTree.unitRecOn generalizing j with
  | base =>
    rcases eq_or_ne j 0 with rfl | hj
    · rfl
    · exact leafFace_nil_right_of_ge (by simpa using Nat.one_le_iff_ne_zero.mpr hj)
  | ind l r ihl ihr =>
    by_cases hj : j ≤ l.numNodes
    · rw [leafDegen_node_left l r hj,
        leafFace_node_left (leafDegen_ne_nil j l) r (by simp; omega), ihl]
    · have hj' : l.numNodes + 1 ≤ j := by omega
      rw [leafDegen_node_right l r hj', leafFace_node_right l (leafDegen_ne_nil _ r) hj', ihr]

/-- **Second face-degeneracy identity**: `d_{j + 1}(s_j(t)) = t`. -/
@[simp, grind =]
theorem leafFace_leafDegen_succ (j : ℕ) (t : BinaryTree Unit) :
    leafFace (j + 1) (leafDegen j t) = t := by
  induction t using BinaryTree.unitRecOn generalizing j with
  | base => exact leafFace_nil_right_of_ge (by simp)
  | ind l r ihl ihr =>
    by_cases hj : j ≤ l.numNodes
    · rw [leafDegen_node_left l r hj,
        leafFace_node_left (leafDegen_ne_nil j l) r (by simp; omega), ihl]
    · have hj' : l.numNodes + 1 ≤ j := by omega
      rw [leafDegen_node_right l r hj',
        leafFace_node_right l (leafDegen_ne_nil _ r) (by omega),
        show j + 1 - (l.numNodes + 1) = j - (l.numNodes + 1) + 1 by omega, ihr]

/-- **Lower face-degeneracy identity**: for `i < j ≤ t.numNodes`,
`d_i(s_j(t)) = s_{j - 1}(d_i(t))`. -/
theorem leafFace_leafDegen_lt {t : BinaryTree Unit} {i j : ℕ} (hij : i < j)
    (hj : j ≤ t.numNodes) :
    leafFace i (leafDegen j t) = leafDegen (j - 1) (leafFace i t) := by
  induction t using BinaryTree.unitRecOn generalizing i j with
  | base => simp at hj; omega
  | ind l r ihl ihr =>
    simp only [numNodes] at hj
    by_cases hjl : j ≤ l.numNodes
    · have hl_pos : 1 ≤ l.numNodes := by omega
      have hl_ne : l ≠ .nil := one_le_numNodes_iff_ne_nil.mp hl_pos
      have hfi : (leafFace i l).numNodes = l.numNodes - 1 := numNodes_leafFace hl_pos i
      rw [leafDegen_node_left l r hjl,
        leafFace_node_left (leafDegen_ne_nil j l) r (by simp; omega),
        leafFace_node_left hl_ne r (by omega), leafDegen_node_left _ r (by omega), ihl hij hjl]
    · by_cases hil : i ≤ l.numNodes
      · have hjl' : l.numNodes + 1 ≤ j := by omega
        by_cases hl : l = .nil
        · subst hl
          have hi0 : i = 0 := by simpa using hil
          subst hi0
          rw [leafDegen_node_right .nil r (by omega), leafFace_nil_left_zero,
            leafFace_nil_left_zero]; simp
        · have hl_pos : 1 ≤ l.numNodes := one_le_numNodes_iff_ne_nil.mpr hl
          have hfi : (leafFace i l).numNodes = l.numNodes - 1 := numNodes_leafFace hl_pos i
          rw [leafDegen_node_right l r hjl', leafFace_node_left hl _ hil,
            leafFace_node_left hl r hil, leafDegen_node_right _ r (by omega),
            show j - 1 - ((leafFace i l).numNodes + 1) = j - (l.numNodes + 1) by omega]
      · have hil' : l.numNodes + 1 ≤ i := by omega
        have hjl' : l.numNodes + 1 ≤ j := by omega
        have hr_ne : r ≠ .nil := one_le_numNodes_iff_ne_nil.mp (by omega)
        rw [leafDegen_node_right l r hjl',
          leafFace_node_right l (leafDegen_ne_nil _ r) hil',
          leafFace_node_right l hr_ne hil', leafDegen_node_right l _ (by omega),
          show j - 1 - (l.numNodes + 1) = j - (l.numNodes + 1) - 1 by omega,
          ihr (by omega) (by omega)]

/-- **Upper face-degeneracy identity**: for `j + 1 < i ≤ t.numNodes + 1`,
`d_i(s_j(t)) = s_j(d_{i - 1}(t))`. -/
theorem leafFace_leafDegen_gt {t : BinaryTree Unit} {i j : ℕ} (hji : j + 1 < i)
    (hi : i ≤ t.numNodes + 1) :
    leafFace i (leafDegen j t) = leafDegen j (leafFace (i - 1) t) := by
  induction t using BinaryTree.unitRecOn generalizing i j with
  | base => simp at hi; omega
  | ind l r ihl ihr =>
    simp only [numNodes] at hi
    by_cases hil : i ≤ l.numNodes + 1
    · have hjl : j ≤ l.numNodes := by omega
      have hl_pos : 1 ≤ l.numNodes := by omega
      have hl_ne : l ≠ .nil := one_le_numNodes_iff_ne_nil.mp hl_pos
      have hfi : (leafFace (i - 1) l).numNodes = l.numNodes - 1 :=
        numNodes_leafFace hl_pos (i - 1)
      rw [leafDegen_node_left l r hjl,
        leafFace_node_left (leafDegen_ne_nil j l) r (by simp; omega),
        leafFace_node_left hl_ne r (by omega), leafDegen_node_left _ r (by omega), ihl hji hil]
    · by_cases hjl : j ≤ l.numNodes
      · have hi1 : l.numNodes + 1 ≤ i - 1 := by omega
        rw [leafDegen_node_left l r hjl]
        by_cases hr : r = .nil
        · subst hr
          rw [leafFace_nil_right_of_ge (by simp; omega), leafFace_nil_right_of_ge hi1]
        · rw [leafFace_node_right _ hr (by simp; omega),
            show i - ((leafDegen j l).numNodes + 1) = i - 1 - (l.numNodes + 1) by simp; omega,
            leafFace_node_right l hr hi1, leafDegen_node_left l _ hjl]
      · have hjl' : l.numNodes + 1 ≤ j := by omega
        have hr_ne : r ≠ .nil := one_le_numNodes_iff_ne_nil.mp (by omega)
        rw [leafDegen_node_right l r hjl',
          leafFace_node_right l (leafDegen_ne_nil _ r) (by omega),
          leafFace_node_right l hr_ne (by omega), leafDegen_node_right l _ hjl',
          show i - 1 - (l.numNodes + 1) = i - (l.numNodes + 1) - 1 by omega,
          ihr (by omega) (by omega)]

/-- **Strict degeneracy identity** (Frabetti): for `i < j ≤ t.numNodes`,
`s_i(s_j(t)) = s_{j + 1}(s_i(t))`. -/
theorem leafDegen_leafDegen {t : BinaryTree Unit} {i j : ℕ} (hij : i < j)
    (hj : j ≤ t.numNodes) :
    leafDegen i (leafDegen j t) = leafDegen (j + 1) (leafDegen i t) := by
  induction t using BinaryTree.unitRecOn generalizing i j with
  | base => simp at hj; omega
  | ind l r ihl ihr =>
    simp only [numNodes] at hj
    by_cases hjl : j ≤ l.numNodes
    · rw [leafDegen_node_left l r hjl, leafDegen_node_left _ r (by simp; omega),
        leafDegen_node_left l r (by omega), leafDegen_node_left _ r (by simp; omega), ihl hij hjl]
    · by_cases hil : i ≤ l.numNodes
      · rw [leafDegen_node_right l r (by omega), leafDegen_node_left l _ hil,
          leafDegen_node_left l r hil, leafDegen_node_right _ r (by simp; omega),
          show j + 1 - ((leafDegen i l).numNodes + 1) = j - (l.numNodes + 1) by simp]
      · rw [leafDegen_node_right l r (by omega), leafDegen_node_right l _ (by omega),
          leafDegen_node_right l r (by omega), leafDegen_node_right l _ (by omega),
          show j + 1 - (l.numNodes + 1) = j - (l.numNodes + 1) + 1 by omega,
          ihr (by omega) (by omega)]

/-- **Failure of the diagonal degeneracy identity**: for every `j ≤ t.numNodes`,
`s_j(s_j(t)) ≠ s_{j + 1}(s_j(t))` (planar binary trees form an almost-simplicial set rather
than a genuine simplicial set). -/
theorem leafDegen_diag_ne {t : BinaryTree Unit} {j : ℕ} (hj : j ≤ t.numNodes) :
    leafDegen j (leafDegen j t) ≠ leafDegen (j + 1) (leafDegen j t) := by
  induction t using BinaryTree.unitRecOn generalizing j with
  | base =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0; simp [leafDegen, corolla_def]
  | ind l r ihl ihr =>
    simp only [numNodes] at hj
    by_cases hjl : j ≤ l.numNodes
    · rw [leafDegen_node_left l r hjl, leafDegen_node_left _ r (by simp; omega),
        leafDegen_node_left _ r (by simp; omega)]
      exact fun h ↦ ihl hjl (by simpa using h)
    · have hjl' : l.numNodes + 1 ≤ j := by omega
      rw [leafDegen_node_right l r hjl', leafDegen_node_right l _ hjl',
        leafDegen_node_right l _ (by omega),
        show j + 1 - (l.numNodes + 1) = j - (l.numNodes + 1) + 1 by omega]
      exact fun h ↦ ihr (j := j - (l.numNodes + 1)) (by omega) (by simpa using h)

/-- Concrete diagonal degeneracy non-equality on `.nil` at `j = 0`:
`s_0(s_0(.nil)) = corolla △ .nil ≠ .nil △ corolla = s_1(s_0(.nil))`. -/
theorem leafDegen_zero_diag_ne :
    leafDegen 0 (leafDegen 0 .nil) ≠ leafDegen 1 (leafDegen 0 .nil) :=
  leafDegen_diag_ne (Nat.zero_le _)

/-! ### Simplicial chain boundary, contracting homotopy, and homology -/

section Chains

variable (R : Type u) [CommRing R]

/-- The alternating simplicial boundary operator $\partial$ on `BinaryTree Unit →₀ R`, sending
`.nil` to `0` and each non-leaf tree `t` with `n = t.numNodes` internal vertices to
$\sum_{i = 0}^{n} (-1)^i [d_i(t)]$. -/
def simplicialBoundary : (BinaryTree Unit →₀ R) →ₗ[R] (BinaryTree Unit →₀ R) :=
  Finsupp.linearCombination R fun t ↦
    if t = .nil then 0
    else ∑ i ∈ Finset.range (t.numNodes + 1), (-1 : R) ^ i • Finsupp.single (leafFace i t) 1

/-- Definitional unfolding of `BinaryTree.simplicialBoundary`. -/
theorem simplicialBoundary_def :
    simplicialBoundary R =
      Finsupp.linearCombination R fun t ↦
        if t = .nil then 0
        else ∑ i ∈ Finset.range (t.numNodes + 1),
          (-1 : R) ^ i • Finsupp.single (leafFace i t) 1 := by rfl

/-- The `R`-linear extra-degeneracy homotopy $h$ induced by `BinaryTree.extraDegen`. -/
def extraDegenLin : (BinaryTree Unit →₀ R) →ₗ[R] (BinaryTree Unit →₀ R) :=
  Finsupp.lmapDomain R R extraDegen

/-- Definitional unfolding of `BinaryTree.extraDegenLin`. -/
theorem extraDegenLin_def : extraDegenLin R = Finsupp.lmapDomain R R extraDegen := by rfl

/-- The homogeneous degree-`n` chain submodule of `BinaryTree Unit →₀ R`, supported on planar
binary trees with `t.numNodes = n`. -/
def treeHomogeneousSubmodule (n : ℕ) : Submodule R (BinaryTree Unit →₀ R) :=
  Finsupp.supported R R {t : BinaryTree Unit | t.numNodes = n}

/-- Definitional unfolding of `BinaryTree.treeHomogeneousSubmodule`. -/
theorem treeHomogeneousSubmodule_def (n : ℕ) :
    treeHomogeneousSubmodule R n =
      Finsupp.supported R R {t : BinaryTree Unit | t.numNodes = n} := by rfl

/-- Augmentation linear map $\varepsilon : (BinaryTree Unit →₀ R) →ₗ[R] R$ extracting the
degree-`0` (`.nil`) coefficient. -/
def treeAugmentation : (BinaryTree Unit →₀ R) →ₗ[R] R :=
  FunLike.evalLinearMap R (BinaryTree Unit →₀ R) .nil

/-- Definitional unfolding of `BinaryTree.treeAugmentation`. -/
theorem treeAugmentation_def :
    treeAugmentation R = FunLike.evalLinearMap R (BinaryTree Unit →₀ R) .nil := by rfl

/-- Unit inclusion linear map $\eta : R →ₗ[R] (BinaryTree Unit →₀ R)$ sending `r` to
`Finsupp.single .nil r`. -/
def treeUnitLin : R →ₗ[R] (BinaryTree Unit →₀ R) := Finsupp.lsingle .nil

/-- Definitional unfolding of `BinaryTree.treeUnitLin`. -/
theorem treeUnitLin_def : treeUnitLin R = Finsupp.lsingle .nil := by rfl

/-- The submodule $Z_n(\mathcal{T}; R)$ of homogeneous degree-`n` simplicial cycles. -/
def treeCycleSubmodule (n : ℕ) : Submodule R (BinaryTree Unit →₀ R) :=
  treeHomogeneousSubmodule R n ⊓ LinearMap.ker (simplicialBoundary R)

/-- Definitional unfolding of `BinaryTree.treeCycleSubmodule`. -/
theorem treeCycleSubmodule_def (n : ℕ) :
    treeCycleSubmodule R n =
      treeHomogeneousSubmodule R n ⊓ LinearMap.ker (simplicialBoundary R) := by rfl

/-- The submodule $B_n(\mathcal{T}; R) = \partial(C_{n+1}(\mathcal{T}; R))$ of homogeneous
degree-`n` simplicial boundaries. -/
def treeBoundarySubmodule (n : ℕ) : Submodule R (BinaryTree Unit →₀ R) :=
  Submodule.map (simplicialBoundary R) (treeHomogeneousSubmodule R (n + 1))

/-- Definitional unfolding of `BinaryTree.treeBoundarySubmodule`. -/
theorem treeBoundarySubmodule_def (n : ℕ) :
    treeBoundarySubmodule R n =
      Submodule.map (simplicialBoundary R) (treeHomogeneousSubmodule R (n + 1)) := by rfl

end Chains

section ChainLemmas

variable {R : Type u} [CommRing R]

/-- Pointwise unfolding of `BinaryTree.extraDegenLin`. -/
theorem extraDegenLin_apply (x : BinaryTree Unit →₀ R) :
    extraDegenLin R x = Finsupp.mapDomain extraDegen x := by rfl

@[simp, grind =]
theorem extraDegenLin_single (t : BinaryTree Unit) (r : R) :
    extraDegenLin R (Finsupp.single t r) = Finsupp.single (extraDegen t) r := by
  simp [extraDegenLin]

/-- Support characterization of `BinaryTree.treeHomogeneousSubmodule`. -/
theorem mem_treeHomogeneousSubmodule_iff {n : ℕ} {x : BinaryTree Unit →₀ R} :
    x ∈ treeHomogeneousSubmodule R n ↔ ∀ t ∈ x.support, t.numNodes = n := by rfl

/-- Coordinate characterization of `BinaryTree.treeHomogeneousSubmodule`. -/
theorem mem_treeHomogeneousSubmodule_iff_apply {n : ℕ} {x : BinaryTree Unit →₀ R} :
    x ∈ treeHomogeneousSubmodule R n ↔ ∀ t : BinaryTree Unit, t.numNodes ≠ n → x t = 0 := by
  simpa [treeHomogeneousSubmodule] using
    (Finsupp.mem_supported' R (s := {t : BinaryTree Unit | t.numNodes = n}) x)

/-- Basis elements of vertex count `n` lie in `treeHomogeneousSubmodule R n`. -/
theorem single_mem_treeHomogeneousSubmodule {t : BinaryTree Unit} {n : ℕ}
    (ht : t.numNodes = n) (r : R) : Finsupp.single t r ∈ treeHomogeneousSubmodule R n :=
  Finsupp.single_mem_supported R r ht

@[simp, grind =]
theorem treeAugmentation_apply (x : BinaryTree Unit →₀ R) :
    treeAugmentation R x = x .nil := by rfl

/-- Evaluation of `treeAugmentation` on `.nil`. -/
theorem treeAugmentation_single_nil (r : R) :
    treeAugmentation R (Finsupp.single .nil r) = r := by simp

/-- `treeAugmentation` vanishes on every non-leaf generator `t ≠ .nil`. -/
theorem treeAugmentation_single_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) (r : R) :
    treeAugmentation R (Finsupp.single t r) = 0 := by simp [ht.symm]

@[simp, grind =]
theorem treeUnitLin_apply (r : R) : treeUnitLin R r = Finsupp.single .nil r := by rfl

variable (R) in
@[simp]
theorem treeAugmentation_comp_treeUnitLin :
    (treeAugmentation R).comp (treeUnitLin R) = LinearMap.id :=
  LinearMap.ext_ring <| by simp

@[simp, grind =]
theorem simplicialBoundary_single_nil (r : R) :
    simplicialBoundary R (Finsupp.single .nil r) = 0 := by simp [simplicialBoundary]

/-- Explicit alternating face formula for `simplicialBoundary` on a non-leaf basis element. -/
theorem simplicialBoundary_single_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) :
    simplicialBoundary R (Finsupp.single t 1) =
      ∑ i ∈ Finset.range (t.numNodes + 1), (-1 : R) ^ i • Finsupp.single (leafFace i t) 1 := by
  simp [simplicialBoundary, ht]

/-- Scalar-multiple formula for `simplicialBoundary` on a non-leaf tree `t ≠ .nil`. -/
theorem simplicialBoundary_single_smul_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) (r : R) :
    simplicialBoundary R (Finsupp.single t r) =
      r • ∑ i ∈ Finset.range (t.numNodes + 1),
        (-1 : R) ^ i • Finsupp.single (leafFace i t) 1 := by
  simp [simplicialBoundary, ht]

@[simp, grind =]
theorem simplicialBoundary_single_corolla :
    simplicialBoundary R (Finsupp.single corolla 1) = 0 := by
  rw [simplicialBoundary_single_of_ne_nil corolla_ne_nil, numNodes_corolla,
    Finset.sum_range_succ, Finset.sum_range_one]; simp

private lemma map_eq_sum_support {M : Type*} [AddCommMonoid M] [Module R M]
    (f : (BinaryTree Unit →₀ R) →ₗ[R] M) (x : BinaryTree Unit →₀ R) :
    f x = ∑ t ∈ x.support, x t • f (Finsupp.single t 1) := by
  conv_lhs => rw [← x.sum_single]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `simplicialBoundary` maps homogeneous chains of degree `n + 1` into degree `n`. -/
theorem simplicialBoundary_mem_homogeneous {n : ℕ} {x : BinaryTree Unit →₀ R}
    (hx : x ∈ treeHomogeneousSubmodule R (n + 1)) :
    simplicialBoundary R x ∈ treeHomogeneousSubmodule R n := by
  rw [map_eq_sum_support]
  refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
  have htn : t.numNodes = n + 1 := hx ht
  rw [simplicialBoundary_single_of_ne_nil (one_le_numNodes_iff_ne_nil.mp (by omega))]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact single_mem_treeHomogeneousSubmodule (by rw [numNodes_leafFace (by omega), htn]; omega) 1

/-- `extraDegenLin` maps homogeneous chains of degree `n` into degree `n + 1`. -/
theorem extraDegenLin_mem_homogeneous {n : ℕ} {x : BinaryTree Unit →₀ R}
    (hx : x ∈ treeHomogeneousSubmodule R n) :
    extraDegenLin R x ∈ treeHomogeneousSubmodule R (n + 1) := by
  rw [map_eq_sum_support]
  refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
  have htn : t.numNodes = n := hx ht
  rw [extraDegenLin_single]
  exact single_mem_treeHomogeneousSubmodule (by simp [htn]) 1

/-- `simplicialBoundary` vanishes on `treeHomogeneousSubmodule R 0`. -/
theorem simplicialBoundary_eq_zero_of_mem_homogeneous_zero {x : BinaryTree Unit →₀ R}
    (hx : x ∈ treeHomogeneousSubmodule R 0) : simplicialBoundary R x = 0 := by
  rw [map_eq_sum_support]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [numNodes_eq_zero_iff.mp (hx ht), simplicialBoundary_single_nil, smul_zero]

variable (R) in
/-- The augmentation $\varepsilon$ vanishes on boundaries: $\varepsilon \circ \partial = 0$. -/
@[simp]
theorem treeAugmentation_comp_simplicialBoundary :
    (treeAugmentation R).comp (simplicialBoundary R) = 0 := by
  refine Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rcases eq_or_ne t .nil with rfl | ht
  · simp
  · by_cases ht1 : t.numNodes = 1
    · rw [eq_corolla_of_numNodes_eq_one ht1]; simp
    · have ht_pos : 1 ≤ t.numNodes := one_le_numNodes_iff_ne_nil.mpr ht
      rw [simplicialBoundary_single_of_ne_nil ht, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfi_ne : leafFace i t ≠ .nil := by
        rw [← one_le_numNodes_iff_ne_nil, numNodes_leafFace ht_pos]; omega
      simp [treeAugmentation_single_of_ne_nil hfi_ne]

/-- The augmentation $\varepsilon$ vanishes on every boundary $\partial(x)$. -/
@[grind =]
theorem treeAugmentation_simplicialBoundary (x : BinaryTree Unit →₀ R) :
    treeAugmentation R (simplicialBoundary R x) = 0 :=
  DFunLike.congr_fun (treeAugmentation_comp_simplicialBoundary R) x

variable (R) in
/-- **Chain complex property**: $\partial \circ \partial = 0$ on `BinaryTree Unit →₀ R`. -/
@[simp]
theorem simplicialBoundary_comp_self :
    (simplicialBoundary R).comp (simplicialBoundary R) = 0 := by
  refine Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rcases eq_or_ne t .nil with rfl | ht
  · simp
  · by_cases ht1 : t.numNodes = 1
    · rw [eq_corolla_of_numNodes_eq_one ht1]; simp
    · have ht_pos : 1 ≤ t.numNodes := one_le_numNodes_iff_ne_nil.mpr ht
      set n := t.numNodes
      rw [simplicialBoundary_single_of_ne_nil ht, map_sum]
      have hinner : ∀ j ∈ Finset.range (n + 1),
          simplicialBoundary R ((-1 : R) ^ j • Finsupp.single (leafFace j t) 1) =
            ∑ i ∈ Finset.range n,
              ((-1 : R) ^ (i + j)) • Finsupp.single (leafFace i (leafFace j t)) 1 := by
        intro j _
        have hfj_num : (leafFace j t).numNodes = n - 1 := numNodes_leafFace ht_pos j
        have hfj_ne : leafFace j t ≠ .nil := one_le_numNodes_iff_ne_nil.mp (by omega)
        rw [map_smul, simplicialBoundary_single_of_ne_nil hfj_ne, hfj_num,
          show n - 1 + 1 = n by omega, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, pow_add, mul_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm, ← Finset.sum_product']
      set S := Finset.range n ×ˢ Finset.range (n + 1)
      let f : ℕ × ℕ → (BinaryTree Unit →₀ R) := fun p ↦
        ((-1 : R) ^ (p.1 + p.2)) • Finsupp.single (leafFace p.1 (leafFace p.2 t)) 1
      change ∑ p ∈ S, f p = 0
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ ↦ p.1 < p.2) f]
      have hbij : ∑ p ∈ S.filter (fun p : ℕ × ℕ ↦ p.1 < p.2), f p =
          -(∑ q ∈ S.filter (fun q : ℕ × ℕ ↦ ¬ q.1 < q.2), f q) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun p _ ↦ (p.2 - 1, p.1))
          (fun p hp ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            simp only [S, Finset.mem_filter, Prod.mk.injEq] at hp₁ hp₂ heq; ext <;> omega)
          (fun q hq ↦ ⟨(q.2, q.1 + 1), by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
            omega, by ext <;> simp⟩)
          (fun p hp ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            dsimp only [f]
            rw [leafFace_leafFace hp.2 (by omega),
              show p.1 + p.2 = (p.2 - 1 + p.1) + 1 by omega, pow_succ, mul_neg_one, neg_smul])
      rw [hbij, neg_add_cancel]

@[simp, grind =]
theorem simplicialBoundary_simplicialBoundary (x : BinaryTree Unit →₀ R) :
    simplicialBoundary R (simplicialBoundary R x) = 0 :=
  DFunLike.congr_fun (simplicialBoundary_comp_self R) x

/-- **Positive-degree contracting homotopy on generators**: for every non-leaf tree `t ≠ .nil`,
$\partial(h([t])) + h(\partial([t])) = [t]$. -/
theorem simplicialBoundary_extraDegenLin_single_add {t : BinaryTree Unit} (ht : t ≠ .nil) :
    simplicialBoundary R (extraDegenLin R (Finsupp.single t 1)) +
      extraDegenLin R (simplicialBoundary R (Finsupp.single t 1)) = Finsupp.single t 1 := by
  rw [extraDegenLin_single, simplicialBoundary_single_of_ne_nil (extraDegen_ne_nil t),
    numNodes_extraDegen, Finset.sum_range_succ', pow_zero, one_smul, leafFace_zero_extraDegen,
    simplicialBoundary_single_of_ne_nil ht, map_sum]
  have hcancel :
      (∑ j ∈ Finset.range (t.numNodes + 1),
          (-1 : R) ^ (j + 1) • Finsupp.single (leafFace (j + 1) (extraDegen t)) 1) +
        (∑ j ∈ Finset.range (t.numNodes + 1),
          extraDegenLin R ((-1 : R) ^ j • Finsupp.single (leafFace j t) 1)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [leafFace_succ_extraDegen ht, map_smul, extraDegenLin_single, pow_succ, mul_neg_one,
      neg_smul, neg_add_cancel]
  rw [add_comm _ (Finsupp.single t 1), add_assoc, hcancel, add_zero]

/-- **Positive-degree contracting homotopy**: for every `n ≥ 1` and every homogeneous degree-`n`
chain `x ∈ treeHomogeneousSubmodule R n`, $\partial(h(x)) + h(\partial(x)) = x$. -/
theorem simplicialBoundary_extraDegenLin_add_of_mem_homogeneous {n : ℕ} (hn : 1 ≤ n)
    {x : BinaryTree Unit →₀ R} (hx : x ∈ treeHomogeneousSubmodule R n) :
    simplicialBoundary R (extraDegenLin R x) + extraDegenLin R (simplicialBoundary R x) = x := by
  let H := (simplicialBoundary R).comp (extraDegenLin R) +
    (extraDegenLin R).comp (simplicialBoundary R)
  let idR : (BinaryTree Unit →₀ R) →ₗ[R] (BinaryTree Unit →₀ R) := LinearMap.id
  change H x = idR x
  rw [map_eq_sum_support H x, map_eq_sum_support idR x]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t.numNodes = n := hx ht
  have ht_ne : t ≠ .nil := one_le_numNodes_iff_ne_nil.mp (by omega)
  exact congrArg (x t • ·) (simplicialBoundary_extraDegenLin_single_add ht_ne)

/-- **Positive-degree acyclicity**: every cycle `x ∈ treeHomogeneousSubmodule R n` of degree
`n ≥ 1` is the boundary of `extraDegenLin R x`. -/
theorem eq_simplicialBoundary_extraDegenLin_of_cycle {n : ℕ} (hn : 1 ≤ n)
    {x : BinaryTree Unit →₀ R} (hx : x ∈ treeHomogeneousSubmodule R n)
    (hcycle : simplicialBoundary R x = 0) :
    x = simplicialBoundary R (extraDegenLin R x) := by
  simpa [hcycle] using (simplicialBoundary_extraDegenLin_add_of_mem_homogeneous hn hx).symm

variable (R) in
/-- **Augmented contracting homotopy** on all of `BinaryTree Unit →₀ R`:
$\partial \circ h + h \circ \partial + \eta \circ \varepsilon = \mathrm{id}$. -/
theorem simplicialBoundary_comp_extraDegenLin_add_unit_aug :
    (simplicialBoundary R).comp (extraDegenLin R) +
      (extraDegenLin R).comp (simplicialBoundary R) +
      (treeUnitLin R).comp (treeAugmentation R) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  rcases eq_or_ne t .nil with rfl | ht
  · simp
  · rw [simplicialBoundary_extraDegenLin_single_add ht, treeAugmentation_single_of_ne_nil ht,
      map_zero, add_zero]

/-- Pointwise form of the augmented contracting homotopy:
$\partial(h(x)) + h(\partial(x)) + \eta(\varepsilon(x)) = x$. -/
theorem simplicialBoundary_extraDegenLin_add_unit_aug_apply (x : BinaryTree Unit →₀ R) :
    simplicialBoundary R (extraDegenLin R x) + extraDegenLin R (simplicialBoundary R x) +
      treeUnitLin R (treeAugmentation R x) = x :=
  DFunLike.congr_fun (simplicialBoundary_comp_extraDegenLin_add_unit_aug R) x

variable (R) in
/-- **Degree-`0` homotopy vanishing**:
$(\partial \circ h + h \circ \partial)([\mathrm{nil}]) = 0$. -/
theorem simplicialHomotopy_single_nil :
    ((simplicialBoundary R).comp (extraDegenLin R) +
      (extraDegenLin R).comp (simplicialBoundary R)) (Finsupp.single .nil 1) = 0 := by simp

variable (R) in
/-- **Degree-`0` obstruction**: over any nontrivial commutative ring `R`, the unaugmented
homotopy $\partial \circ h + h \circ \partial$ fails to equal the identity at `.nil`. -/
theorem simplicialHomotopy_single_nil_ne [Nontrivial R] :
    ((simplicialBoundary R).comp (extraDegenLin R) +
      (extraDegenLin R).comp (simplicialBoundary R)) (Finsupp.single .nil 1) ≠
      Finsupp.single .nil 1 := by
  rw [simplicialHomotopy_single_nil]
  intro h
  exact (zero_ne_one' R) (by simpa using congrArg (fun f : BinaryTree Unit →₀ R ↦ f .nil) h)

variable (R) in
/-- Over any nontrivial commutative ring `R`, `Finsupp.single .nil 1` is not a boundary. -/
theorem single_nil_notMem_range_simplicialBoundary [Nontrivial R] :
    Finsupp.single .nil (1 : R) ∉ LinearMap.range (simplicialBoundary R) := by
  rintro ⟨y, hy⟩
  have h0 : treeAugmentation R (simplicialBoundary R y) = 0 :=
    treeAugmentation_simplicialBoundary y
  rw [hy] at h0; simp at h0

@[simp, grind =]
theorem mem_treeCycleSubmodule_iff {n : ℕ} {x : BinaryTree Unit →₀ R} :
    x ∈ treeCycleSubmodule R n ↔
      x ∈ treeHomogeneousSubmodule R n ∧ simplicialBoundary R x = 0 := by rfl

/-- Membership characterization of `BinaryTree.treeBoundarySubmodule`. -/
theorem mem_treeBoundarySubmodule_iff {n : ℕ} {y : BinaryTree Unit →₀ R} :
    y ∈ treeBoundarySubmodule R n ↔
      ∃ x ∈ treeHomogeneousSubmodule R (n + 1), simplicialBoundary R x = y := Submodule.mem_map

variable (R) in
/-- Every degree-`n` boundary is a cycle: $B_n(\mathcal{T}; R) \le Z_n(\mathcal{T}; R)$. -/
theorem treeBoundarySubmodule_le_treeCycleSubmodule (n : ℕ) :
    treeBoundarySubmodule R n ≤ treeCycleSubmodule R n := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨simplicialBoundary_mem_homogeneous hx, simplicialBoundary_simplicialBoundary x⟩

variable (R) in
/-- **Positive-degree exactness**: $B_n(\mathcal{T}; R) = Z_n(\mathcal{T}; R)$ for all `n ≥ 1`. -/
theorem treeBoundarySubmodule_eq_treeCycleSubmodule {n : ℕ} (hn : 1 ≤ n) :
    treeBoundarySubmodule R n = treeCycleSubmodule R n := by
  refine le_antisymm (treeBoundarySubmodule_le_treeCycleSubmodule R n) ?_
  rintro x ⟨hx_hom, hx_ker⟩
  exact ⟨extraDegenLin R x, extraDegenLin_mem_homogeneous hx_hom,
    (eq_simplicialBoundary_extraDegenLin_of_cycle hn hx_hom hx_ker).symm⟩

variable (R) in
/-- Every degree-`0` chain is a cycle: $Z_0(\mathcal{T}; R) = C_0(\mathcal{T}; R)$. -/
@[simp]
theorem treeCycleSubmodule_zero :
    treeCycleSubmodule R 0 = treeHomogeneousSubmodule R 0 := by
  ext x; simp only [mem_treeCycleSubmodule_iff, and_iff_left_iff_imp]
  exact simplicialBoundary_eq_zero_of_mem_homogeneous_zero

variable (R) in
/-- There are no nonzero degree-`0` boundaries: $B_0(\mathcal{T}; R) = \bot$. -/
@[simp]
theorem treeBoundarySubmodule_zero :
    treeBoundarySubmodule R 0 = ⊥ := by
  rw [eq_bot_iff]; rintro y ⟨x, hx, rfl⟩
  rw [map_eq_sum_support]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [eq_corolla_of_numNodes_eq_one (hx ht), simplicialBoundary_single_corolla, smul_zero]

/-- `treeUnitLin R r` is a degree-`0` cycle for every `r : R`. -/
theorem treeUnitLin_mem_treeCycleSubmodule_zero (r : R) :
    treeUnitLin R r ∈ treeCycleSubmodule R 0 := by
  rw [mem_treeCycleSubmodule_iff, treeUnitLin_apply]
  exact ⟨single_mem_treeHomogeneousSubmodule (by rfl) r, simplicialBoundary_single_nil r⟩

/-- `treeUnitLin R r` lies in `LinearMap.ker (simplicialBoundary R)` for every `r : R`. -/
theorem treeUnitLin_mem_ker_simplicialBoundary (r : R) :
    treeUnitLin R r ∈ LinearMap.ker (simplicialBoundary R) := by simp

private lemma eq_treeUnitLin_treeAugmentation_of_mem_zero {x : BinaryTree Unit →₀ R}
    (hx : x ∈ treeHomogeneousSubmodule R 0) : treeUnitLin R (treeAugmentation R x) = x := by
  ext t; rcases eq_or_ne t .nil with rfl | ht
  · simp
  · simp [ht.symm, (mem_treeHomogeneousSubmodule_iff_apply.mp hx) t
      (by simpa [numNodes_eq_zero_iff] using ht)]

variable (R) in
/-- **`R`-linear isomorphism $H_0(\mathcal{T}; R) \simeq_R R$** identifying degree-`0` simplicial
cycles modulo degree-`0` boundaries with `R` via `treeAugmentation` and `treeUnitLin`. -/
def treeHomologyZeroEquiv :
    (↥(treeCycleSubmodule R 0) ⧸
      (treeBoundarySubmodule R 0).comap (treeCycleSubmodule R 0).subtype) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ ((treeAugmentation R).comp (treeCycleSubmodule R 0).subtype) (by
      intro x hx
      rw [Submodule.mem_comap, treeBoundarySubmodule_zero, Submodule.mem_bot] at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hx, map_zero]))
    ((Submodule.mkQ _).comp
      (LinearMap.codRestrict (treeCycleSubmodule R 0) (treeUnitLin R)
        treeUnitLin_mem_treeCycleSubmodule_zero))
    (LinearMap.ext_ring <| by change treeAugmentation R (treeUnitLin R 1) = 1; simp)
    (LinearMap.ext fun q ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk
        (⟨treeUnitLin R (treeAugmentation R x),
          treeUnitLin_mem_treeCycleSubmodule_zero (treeAugmentation R x)⟩ :
          ↥(treeCycleSubmodule R 0)) =
        Submodule.Quotient.mk (⟨x, hx⟩ : ↥(treeCycleSubmodule R 0))
      congr 1; ext1; exact eq_treeUnitLin_treeAugmentation_of_mem_zero hx.1)

@[simp]
theorem treeHomologyZeroEquiv_mk (x : treeCycleSubmodule R 0) :
    treeHomologyZeroEquiv R (Submodule.Quotient.mk x) = treeAugmentation R x.val := by rfl

@[simp]
theorem treeHomologyZeroEquiv_symm_apply (r : R) :
    (treeHomologyZeroEquiv R).symm r =
      Submodule.Quotient.mk ⟨treeUnitLin R r, treeUnitLin_mem_treeCycleSubmodule_zero r⟩ := by rfl

variable (R) in
/-- **`R`-linear isomorphism $\ker(\partial) / \mathrm{im}(\partial) \simeq_R R$** identifying the
total simplicial homology of `BinaryTree Unit →₀ R` with `R`. -/
def totalSimplicialHomologyEquiv :
    (↥(LinearMap.ker (simplicialBoundary R)) ⧸
      (LinearMap.range (simplicialBoundary R)).comap
        (LinearMap.ker (simplicialBoundary R)).subtype) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ ((treeAugmentation R).comp (LinearMap.ker (simplicialBoundary R)).subtype)
      (by
        rintro x ⟨y, hy⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hy, treeAugmentation_simplicialBoundary]))
    ((Submodule.mkQ _).comp
      (LinearMap.codRestrict (LinearMap.ker (simplicialBoundary R)) (treeUnitLin R)
        treeUnitLin_mem_ker_simplicialBoundary))
    (LinearMap.ext_ring <| by change treeAugmentation R (treeUnitLin R 1) = 1; simp)
    (LinearMap.ext fun q ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk
        (⟨treeUnitLin R (treeAugmentation R z),
          treeUnitLin_mem_ker_simplicialBoundary (treeAugmentation R z)⟩ :
          ↥(LinearMap.ker (simplicialBoundary R))) =
        Submodule.Quotient.mk (⟨z, hz⟩ : ↥(LinearMap.ker (simplicialBoundary R)))
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      refine ⟨-extraDegenLin R z, ?_⟩
      change simplicialBoundary R (-extraDegenLin R z) = treeUnitLin R (treeAugmentation R z) - z
      have h := simplicialBoundary_extraDegenLin_add_unit_aug_apply z
      have hz0 : simplicialBoundary R z = 0 := hz
      rw [hz0, map_zero, add_zero] at h
      rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add, add_comm]
      exact h.symm)

@[simp]
theorem totalSimplicialHomologyEquiv_mk (z : LinearMap.ker (simplicialBoundary R)) :
    totalSimplicialHomologyEquiv R (Submodule.Quotient.mk z) = treeAugmentation R z.val := by rfl

@[simp]
theorem totalSimplicialHomologyEquiv_symm_apply (r : R) :
    (totalSimplicialHomologyEquiv R).symm r =
      Submodule.Quotient.mk ⟨treeUnitLin R r, treeUnitLin_mem_ker_simplicialBoundary r⟩ := by rfl

end ChainLemmas

end BinaryTree

end

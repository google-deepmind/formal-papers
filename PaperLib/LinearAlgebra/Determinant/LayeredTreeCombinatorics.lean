/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Rooted Layered Trees, Threshold Subsets, and Sibling Exponents

This module develops the combinatorial foundation for rooted layered trees and their monomial
exponent ideals:

1. **Rooted layered trees (`Matrix.LayeredTree`)**: trees on `n + 1` layers `0, 1, ..., n` with
   positive layer widths `width i` and surjective parent maps `parent i` from layer `i + 1` to
   layer `i`, equipped with child fibers `children`, maximum branching `maxBranching`,
   leaf-to-layer ancestors `ancestor`, and layer-to-layer ancestors `ancestorTo`.
2. **Threshold subsets, counting, and monomial exponent ideals (`Matrix.LayeredTree.thresholdSet`,
   `Matrix.LayeredTree.monomialExponents`)**: backward-recursive vertex subsets surviving branching
   thresholds `d : Fin n → ℕ`, exact summation identities across threshold boxes
   (`Matrix.LayeredTree.sum_card_thresholdSet_eq_width_last`), cardinality matching
   `T.monomialExponents.card = T.width (Fin.last n)`, and downward closure
   (`Matrix.LayeredTree.isLowerSet_monomialExponents`).
3. **Truncated two-root trees and sibling exponents (`Matrix.LayeredTree.SameParent`,
   `Matrix.LayeredTree.truncatedTree`, `Matrix.LayeredTree.siblingExponent`)**: sibling
   equivalence, restriction of `T` to the two-root subtree beneath distinct vertices `p ≠ q` at
   layer `j`, and equivalence between monomial-count and threshold-count characterizations of
   `T.siblingExponent i p q`.

## Main declarations

* `Matrix.LayeredTree`, `Matrix.LayeredTree.children`, `Matrix.LayeredTree.card_children_pos`,
  `Matrix.LayeredTree.disjoint_children`, `Matrix.LayeredTree.biUnion_children`,
  `Matrix.LayeredTree.maxBranching`, `Matrix.LayeredTree.ancestor`,
  `Matrix.LayeredTree.ancestor_last`, `Matrix.LayeredTree.parent_ancestor`,
  `Matrix.LayeredTree.ancestorTo`
* `Matrix.LayeredTree.thresholdSet`, `Matrix.LayeredTree.thresholdSet_last`,
  `Matrix.LayeredTree.thresholdSet_castSucc`, `Matrix.LayeredTree.thresholdSet_antitone`,
  `Matrix.LayeredTree.thresholdSet_eq_univ_of_le_one`,
  `Matrix.LayeredTree.thresholdSet_eq_empty_of_maxBranching_lt`,
  `Matrix.LayeredTree.sum_card_thresholdSet_step`,
  `Matrix.LayeredTree.sum_card_thresholdSet_eq_width_last`
* `Matrix.LayeredTree.monomialExponents`, `Matrix.LayeredTree.mem_monomialExponents`,
  `Matrix.LayeredTree.card_monomialExponents`, `Matrix.LayeredTree.isLowerSet_monomialExponents`
* `Matrix.LayeredTree.SameParent`, `Matrix.LayeredTree.truncatedTree`,
  `Matrix.LayeredTree.siblingExponent`, `Matrix.LayeredTree.siblingExponent_last`,
  `Matrix.LayeredTree.siblingExponent_castSucc`,
  `Matrix.LayeredTree.siblingExponent_eq_card_filter_eq_one`,
  `Matrix.LayeredTree.siblingExponent_eq_card_thresholdSet_eq_two`,
  `Matrix.LayeredTree.one_le_siblingExponent`

## References

* Garreth Kemp, Sanjaye Ramgoolam, *Gauge-string duality, monomial bases and graph
  determinants*, arXiv:2603.05259 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

/-! ### Part 1: Rooted Layered Trees -/

/-- A rooted layered tree with `n + 1` layers `0, 1, ..., n`, positive layer widths, and
surjective parent maps from each layer `i + 1` to layer `i`. -/
@[ext]
structure LayeredTree (n : ℕ) where
  /-- Number of vertices at each layer `i : Fin (n + 1)`. -/
  width : Fin (n + 1) → ℕ
  /-- Every layer is nonempty. -/
  width_pos : ∀ i, 0 < width i
  /-- Parent map from layer `i + 1` to layer `i`. -/
  parent : (i : Fin n) → Fin (width i.succ) → Fin (width i.castSucc)
  /-- Every vertex in layer `i` has at least one child in layer `i + 1`. -/
  parent_surjective : ∀ i : Fin n, Function.Surjective (parent i)

namespace LayeredTree

section TreeBasics

variable {n : ℕ} (T : LayeredTree n)

/-- Cast a vertex index along an equality of layer indices. -/
def castLayer {i₁ i₂ : Fin (n + 1)} (h : i₁ = i₂) : Fin (T.width i₁) → Fin (T.width i₂) :=
  Fin.cast (congrArg T.width h)

@[simp]
theorem castLayer_rfl {i : Fin (n + 1)} (v : Fin (T.width i)) : T.castLayer rfl v = v := rfl

@[simp]
theorem castLayer_trans {i₁ i₂ i₃ : Fin (n + 1)} (h₁₂ : i₁ = i₂) (h₂₃ : i₂ = i₃)
    (v : Fin (T.width i₁)) :
    T.castLayer h₂₃ (T.castLayer h₁₂ v) = T.castLayer (h₁₂.trans h₂₃) v := by
  subst h₁₂ h₂₃; rfl

@[simp]
theorem castLayer_inj {i₁ i₂ : Fin (n + 1)} (h : i₁ = i₂) {v₁ v₂ : Fin (T.width i₁)} :
    T.castLayer h v₁ = T.castLayer h v₂ ↔ v₁ = v₂ := by subst h; rfl

/-- The finite set of children in layer `i + 1` of a vertex `a` in layer `i`. -/
def children (i : Fin n) (a : Fin (T.width i.castSucc)) : Finset (Fin (T.width i.succ)) :=
  Finset.univ.filter fun b ↦ T.parent i b = a

/-- Definitional equation for `LayeredTree.children`. -/
theorem children_def (i : Fin n) (a : Fin (T.width i.castSucc)) :
    T.children i a = Finset.univ.filter fun b ↦ T.parent i b = a := rfl

/-- Membership characterization for `LayeredTree.children`. -/
@[simp, grind =]
theorem mem_children {i : Fin n} {a : Fin (T.width i.castSucc)} {b : Fin (T.width i.succ)} :
    b ∈ T.children i a ↔ T.parent i b = a := by simp [children]

/-- Every vertex has at least one child in the next layer. -/
theorem card_children_pos (i : Fin n) (a : Fin (T.width i.castSucc)) :
    0 < (T.children i a).card := by
  obtain ⟨b, hb⟩ := T.parent_surjective i a
  exact Finset.card_pos.mpr ⟨b, (T.mem_children).mpr hb⟩

/-- Distinct vertices in layer `i` have disjoint child sets in layer `i + 1`. -/
theorem disjoint_children (i : Fin n) {a₁ a₂ : Fin (T.width i.castSucc)} (h : a₁ ≠ a₂) :
    Disjoint (T.children i a₁) (T.children i a₂) := by
  refine Finset.disjoint_left.mpr fun b h₁ h₂ ↦ h ?_
  rw [T.mem_children] at h₁ h₂; exact h₁.symm.trans h₂

/-- The child sets of all vertices in layer `i` partition layer `i + 1`. -/
@[simp]
theorem biUnion_children (i : Fin n) :
    Finset.univ.biUnion (T.children i) = Finset.univ := by ext b; simp

/-- The sum of child-set cardinalities across layer `i` equals the width of layer `i + 1`. -/
theorem sum_card_children (i : Fin n) :
    ∑ a : Fin (T.width i.castSucc), (T.children i a).card = T.width i.succ := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (T.width i.castSucc)))
      (T.children i) := fun _ _ _ _ h ↦ T.disjoint_children i h
  rw [← Finset.card_biUnion hdisj, T.biUnion_children, Finset.card_fin]

/-- Maximum number of children of any vertex in layer `i`. -/
def maxBranching (i : Fin n) : ℕ :=
  Finset.univ.sup fun a ↦ (T.children i a).card

/-- Definitional equation for `LayeredTree.maxBranching`. -/
theorem maxBranching_def (i : Fin n) :
    T.maxBranching i = Finset.univ.sup fun a ↦ (T.children i a).card := rfl

/-- Every vertex in layer `i` has at most `T.maxBranching i` children. -/
theorem card_children_le_maxBranching (i : Fin n) (a : Fin (T.width i.castSucc)) :
    (T.children i a).card ≤ T.maxBranching i :=
  Finset.le_sup (f := fun b ↦ (T.children i b).card) (Finset.mem_univ a)

/-- The maximum branching factor at every edge layer is strictly positive. -/
theorem maxBranching_pos (i : Fin n) : 0 < T.maxBranching i := by
  let a₀ : Fin (T.width i.castSucc) := ⟨0, T.width_pos i.castSucc⟩
  exact lt_of_lt_of_le (T.card_children_pos i a₀) (T.card_children_le_maxBranching i a₀)

/-- There exists a vertex in layer `i` achieving `T.maxBranching i` children. -/
theorem exists_card_children_eq_maxBranching (i : Fin n) :
    ∃ a : Fin (T.width i.castSucc), (T.children i a).card = T.maxBranching i := by
  have hne : (Finset.univ : Finset (Fin (T.width i.castSucc))).Nonempty :=
    ⟨⟨0, T.width_pos i.castSucc⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun a ↦ (T.children i a).card)
  exact ⟨a, ha.symm⟩

/-- The unique ancestor of a leaf `leaf` at layer `i`. -/
def ancestor (leaf : Fin (T.width (Fin.last n))) :
    (i : Fin (n + 1)) → Fin (T.width i) :=
  Fin.reverseInduction leaf fun j x ↦ T.parent j x

/-- Definitional equation for `LayeredTree.ancestor`. -/
theorem ancestor_def (leaf : Fin (T.width (Fin.last n))) :
    T.ancestor leaf = Fin.reverseInduction leaf fun j x ↦ T.parent j x := rfl

/-- The ancestor of a leaf at the leaf layer `Fin.last n` is the leaf itself. -/
@[simp, grind =]
theorem ancestor_last (leaf : Fin (T.width (Fin.last n))) :
    T.ancestor leaf (Fin.last n) = leaf := Fin.reverseInduction_last

/-- Taking the parent of the ancestor at layer `j + 1` gives the ancestor at layer `j`. -/
@[simp, grind =]
theorem parent_ancestor (leaf : Fin (T.width (Fin.last n))) (j : Fin n) :
    T.parent j (T.ancestor leaf j.succ) = T.ancestor leaf j.castSucc :=
  (Fin.reverseInduction_castSucc j).symm

/-- The unique ancestor at layer `i₁` of a vertex `v` at layer `i₂` (`i₁ ≤ i₂`). -/
def ancestorTo {i₁ i₂ : Fin (n + 1)} (h : i₁ ≤ i₂) (v : Fin (T.width i₂)) :
    Fin (T.width i₁) :=
  Fin.reverseInduction (motive := fun k ↦ k ≤ i₂ → Fin (T.width k))
    (fun hlast ↦ T.castLayer (le_antisymm hlast (Fin.le_last i₂)).symm v)
    (fun j ih hj ↦
      if hij : j.castSucc = i₂ then T.castLayer hij.symm v
      else T.parent j (ih (Fin.lt_def.mp (lt_of_le_of_ne hj hij))))
    i₁ h

/-- Definitional equation for `LayeredTree.ancestorTo`. -/
theorem ancestorTo_def {i₁ i₂ : Fin (n + 1)} (h : i₁ ≤ i₂) (v : Fin (T.width i₂)) :
    T.ancestorTo h v =
      Fin.reverseInduction (motive := fun k ↦ k ≤ i₂ → Fin (T.width k))
        (fun hlast ↦ T.castLayer (le_antisymm hlast (Fin.le_last i₂)).symm v)
        (fun j ih hj ↦
          if hij : j.castSucc = i₂ then T.castLayer hij.symm v
          else T.parent j (ih (Fin.lt_def.mp (lt_of_le_of_ne hj hij))))
        i₁ h := rfl

/-- The ancestor of a vertex at its own layer is the vertex itself. -/
@[simp, grind =]
theorem ancestorTo_self {i : Fin (n + 1)} (h : i ≤ i) (v : Fin (T.width i)) :
    T.ancestorTo h v = v := by
  induction i using Fin.reverseInduction with
  | last => rw [ancestorTo, Fin.reverseInduction_last, castLayer_rfl]
  | cast j _ => rw [ancestorTo, Fin.reverseInduction_castSucc, dite_eq_left rfl, castLayer_rfl]

/-- Stepping one layer down on the left of `ancestorTo` pulls out `T.parent`. -/
theorem ancestorTo_succ_left {j : Fin n} {i₂ : Fin (n + 1)} (h : j.succ ≤ i₂)
    (v : Fin (T.width i₂)) :
    T.ancestorTo (le_trans (Fin.castSucc_le_succ j) h) v =
      T.parent j (T.ancestorTo h v) := by
  have hne : j.castSucc ≠ i₂ := ne_of_lt (lt_of_lt_of_le (j.castSucc_lt_succ) h)
  rw [ancestorTo, Fin.reverseInduction_castSucc, dite_eq_right hne]; rfl

/-- One-step layer-to-layer ancestor agrees with `T.parent`. -/
@[simp]
theorem ancestorTo_succ (j : Fin n) (v : Fin (T.width j.succ)) :
    T.ancestorTo (Fin.castSucc_le_succ j) v = T.parent j v := by
  rw [T.ancestorTo_succ_left le_rfl v, T.ancestorTo_self]

/-- Transitivity of layer-to-layer ancestors. -/
theorem ancestorTo_trans {i₁ i₂ i₃ : Fin (n + 1)} (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (v : Fin (T.width i₃)) :
    T.ancestorTo h₁₂ (T.ancestorTo h₂₃ v) = T.ancestorTo (le_trans h₁₂ h₂₃) v := by
  induction i₁ using Fin.reverseInduction with
  | last =>
    have hi₂ := le_antisymm (Fin.le_last i₂) h₁₂
    have hi₃ := le_antisymm (Fin.le_last i₃) (le_trans h₁₂ h₂₃)
    subst hi₂ hi₃; simp
  | cast j ih =>
    by_cases hij : j.castSucc = i₂
    · subst hij; simp
    · have hj2 : j.succ ≤ i₂ := Fin.lt_def.mp (lt_of_le_of_ne h₁₂ hij)
      rw [T.ancestorTo_succ_left hj2, ih hj2, ← T.ancestorTo_succ_left (le_trans hj2 h₂₃)]

private lemma ancestorTo_castLayer_right {i₁ i₂ i₂' : Fin (n + 1)} (h : i₁ ≤ i₂)
    (heq : i₂ = i₂') (v : Fin (T.width i₂)) :
    T.ancestorTo (le_trans h (le_of_eq heq)) (T.castLayer heq v) = T.ancestorTo h v := by
  subst heq; rfl

private lemma ancestorTo_castLayer_left {i₁ i₁' i₂ : Fin (n + 1)} (h : i₁ ≤ i₂)
    (heq : i₁ = i₁') (v : Fin (T.width i₂)) :
    T.ancestorTo (le_trans (le_of_eq heq.symm) h) v = T.castLayer heq (T.ancestorTo h v) := by
  subst heq; rfl

/-- `ancestorTo` from `Fin.last n` agrees with `ancestor`. -/
@[simp]
theorem ancestorTo_last (leaf : Fin (T.width (Fin.last n))) (i : Fin (n + 1)) :
    T.ancestorTo (Fin.le_last i) leaf = T.ancestor leaf i := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih => rw [T.ancestorTo_succ_left (Fin.le_last j.succ), ih, T.parent_ancestor]

/-- Every layer-to-layer ancestor map `ancestorTo h` is surjective. -/
theorem ancestorTo_surjective {i₁ i₂ : Fin (n + 1)} (h : i₁ ≤ i₂) :
    Function.Surjective (T.ancestorTo h) := by
  induction i₁ using Fin.reverseInduction with
  | last =>
    have hi₂ := le_antisymm (Fin.le_last i₂) h
    subst hi₂; exact fun v ↦ ⟨v, T.ancestorTo_self _ v⟩
  | cast j ih =>
    by_cases hij : j.castSucc = i₂
    · subst hij; exact fun v ↦ ⟨v, T.ancestorTo_self _ v⟩
    · have hj2 : j.succ ≤ i₂ := Fin.lt_def.mp (lt_of_le_of_ne h hij)
      intro u
      obtain ⟨w, hw⟩ := T.parent_surjective j u
      obtain ⟨v, hv⟩ := ih hj2 w
      exact ⟨v, by rw [T.ancestorTo_succ_left hj2, hv, hw]⟩

end TreeBasics

/-! ### Part 2: Threshold Subsets, Counting, and Monomial Exponents -/

section Thresholds

variable {n : ℕ} (T : LayeredTree n)

/-- The set of vertices at layer `i` surviving the threshold vector `d : Fin n → ℕ`. -/
def thresholdSet (i : Fin (n + 1)) (d : Fin n → ℕ) : Finset (Fin (T.width i)) :=
  Fin.reverseInduction (motive := fun k ↦ Finset (Fin (T.width k)))
    Finset.univ
    (fun j S ↦ Finset.univ.filter fun a ↦ d j ≤ (T.children j a ∩ S).card)
    i

/-- Definitional equation for `LayeredTree.thresholdSet`. -/
theorem thresholdSet_def (i : Fin (n + 1)) (d : Fin n → ℕ) :
    T.thresholdSet i d =
      Fin.reverseInduction (motive := fun k ↦ Finset (Fin (T.width k)))
        Finset.univ
        (fun j S ↦ Finset.univ.filter fun a ↦ d j ≤ (T.children j a ∩ S).card)
        i := rfl

/-- At the leaf layer `Fin.last n`, `thresholdSet` contains all leaves. -/
@[simp, grind =]
theorem thresholdSet_last (d : Fin n → ℕ) :
    T.thresholdSet (Fin.last n) d = Finset.univ := Fin.reverseInduction_last

/-- Recursive step equation for `thresholdSet` at `j.castSucc`. -/
@[simp, grind =]
theorem thresholdSet_castSucc (j : Fin n) (d : Fin n → ℕ) :
    T.thresholdSet j.castSucc d =
      Finset.univ.filter fun a ↦ d j ≤ (T.children j a ∩ T.thresholdSet j.succ d).card :=
  Fin.reverseInduction_castSucc j

/-- Membership characterization for `thresholdSet` at `j.castSucc`. -/
theorem mem_thresholdSet_castSucc (j : Fin n) (d : Fin n → ℕ)
    (a : Fin (T.width j.castSucc)) :
    a ∈ T.thresholdSet j.castSucc d ↔
      d j ≤ (T.children j a ∩ T.thresholdSet j.succ d).card := by simp [thresholdSet_castSucc]

private lemma castLayer_mem_thresholdSet_iff {i₁ i₂ : Fin (n + 1)} (h : i₁ = i₂)
    (d : Fin n → ℕ) (v : Fin (T.width i₁)) :
    T.castLayer h v ∈ T.thresholdSet i₂ d ↔ v ∈ T.thresholdSet i₁ d := by subst h; rfl

private lemma thresholdSet_eq_univ_of_eq_last {i : Fin (n + 1)} (h : i = Fin.last n)
    (d : Fin n → ℕ) : T.thresholdSet i d = Finset.univ := by subst h; simp

/-- `T.thresholdSet i d` depends only on the coordinates `d j` with `i.val ≤ j.val`. -/
theorem thresholdSet_congr_ge {i : Fin (n + 1)} {d₁ d₂ : Fin n → ℕ}
    (h : ∀ j : Fin n, i.val ≤ j.val → d₁ j = d₂ j) :
    T.thresholdSet i d₁ = T.thresholdSet i d₂ := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    rw [thresholdSet_castSucc, thresholdSet_castSucc,
      ih fun k hk ↦ h k (le_trans (Nat.le_succ _) hk), h j le_rfl]

/-- Raising thresholds shrinks `thresholdSet` (antitonicity). -/
theorem thresholdSet_antitone (i : Fin (n + 1)) {d₁ d₂ : Fin n → ℕ} (h : ∀ j, d₁ j ≤ d₂ j) :
    T.thresholdSet i d₂ ⊆ T.thresholdSet i d₁ := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    intro a ha
    rw [mem_thresholdSet_castSucc] at ha ⊢
    exact le_trans (h j)
      (le_trans ha (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl ih)))

/-- `T.thresholdSet i` is antitone in the threshold tuple `d : Fin n → ℕ`. -/
theorem antitone_thresholdSet (i : Fin (n + 1)) : Antitone (T.thresholdSet i) :=
  fun _ _ h ↦ T.thresholdSet_antitone i h

/-- If all thresholds at or below layer `i` are at most `1`, `thresholdSet i d = Finset.univ`. -/
theorem thresholdSet_eq_univ_of_ge_le_one {i : Fin (n + 1)} {d : Fin n → ℕ}
    (h : ∀ j : Fin n, i.val ≤ j.val → d j ≤ 1) :
    T.thresholdSet i d = Finset.univ := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    ext a
    simp only [mem_thresholdSet_castSucc, ih fun k hk ↦ h k (le_trans (Nat.le_succ _) hk),
      Finset.inter_univ, Finset.mem_univ, iff_true]
    exact le_trans (h j le_rfl) (T.card_children_pos j a)

/-- If every threshold `d j` is at most `1`, then `T.thresholdSet i d = Finset.univ`. -/
theorem thresholdSet_eq_univ_of_le_one (i : Fin (n + 1)) {d : Fin n → ℕ}
    (h : ∀ j : Fin n, d j ≤ 1) :
    T.thresholdSet i d = Finset.univ := T.thresholdSet_eq_univ_of_ge_le_one fun j _ ↦ h j

/-- If `T.maxBranching j < d j`, then `T.thresholdSet j.castSucc d` is empty. -/
theorem thresholdSet_castSucc_eq_empty_of_maxBranching_lt (j : Fin n) {d : Fin n → ℕ}
    (hd : T.maxBranching j < d j) : T.thresholdSet j.castSucc d = ∅ := by
  ext a
  simp only [mem_thresholdSet_castSucc, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_le_of_lt (le_trans (Finset.card_le_card Finset.inter_subset_left)
    (T.card_children_le_maxBranching j a)) hd

/-- If all thresholds at or below layer `i` are at least `1` and some threshold exceeds
`T.maxBranching`, then `T.thresholdSet i d = ∅`. -/
theorem thresholdSet_eq_empty_of_maxBranching_lt {i : Fin (n + 1)} {d : Fin n → ℕ}
    (hd_pos : ∀ k : Fin n, i.val ≤ k.val → 1 ≤ d k)
    (h : ∃ j : Fin n, i.val ≤ j.val ∧ T.maxBranching j < d j) :
    T.thresholdSet i d = ∅ := by
  induction i using Fin.reverseInduction with
  | last => obtain ⟨j, hj, _⟩ := h; exact False.elim (Nat.not_lt_of_ge hj j.isLt)
  | cast k ih =>
    obtain ⟨j, hkj, hlt⟩ := h
    by_cases hjk : j = k
    · subst hjk; exact T.thresholdSet_castSucc_eq_empty_of_maxBranching_lt j hlt
    · have hkj' : k.succ.val ≤ j.val := by
        have hne : k.val ≠ j.val := fun heq ↦ hjk (Fin.ext heq.symm)
        have hle : k.val ≤ j.val := hkj
        simp only [Fin.val_succ]; omega
      have hemp : T.thresholdSet k.succ d = ∅ :=
        ih (fun r hr ↦ hd_pos r (le_trans (Nat.le_succ _) hr)) ⟨j, hkj', hlt⟩
      ext a
      simp only [mem_thresholdSet_castSucc, hemp, Finset.inter_empty, Finset.card_empty,
        Finset.notMem_empty, iff_false, not_le]
      exact hd_pos k le_rfl

/-- At layer `0`, if all thresholds are at least `1` and some `T.maxBranching j < d j`, then
`T.thresholdSet 0 d = ∅`. -/
theorem thresholdSet_zero_eq_empty_of_maxBranching_lt {d : Fin n → ℕ}
    (hd_pos : ∀ k : Fin n, 1 ≤ d k) (h : ∃ j : Fin n, T.maxBranching j < d j) :
    T.thresholdSet 0 d = ∅ :=
  T.thresholdSet_eq_empty_of_maxBranching_lt (fun k _ ↦ hd_pos k)
    (let ⟨j, hj⟩ := h; ⟨j, Nat.zero_le _, hj⟩)

/-- Summing `(T.thresholdSet j.castSucc (Function.update d j t)).card` over `1 ≤ t ≤ M`
(for any `T.maxBranching j ≤ M`) recovers `(T.thresholdSet j.succ d).card`. -/
theorem sum_card_thresholdSet_step_of_le (j : Fin n) (d : Fin n → ℕ) {M : ℕ}
    (hM : T.maxBranching j ≤ M) :
    ∑ t ∈ Finset.Icc 1 M, (T.thresholdSet j.castSucc (Function.update d j t)).card =
      (T.thresholdSet j.succ d).card := by
  let S : Finset (Fin (T.width j.succ)) := T.thresholdSet j.succ d
  let c : Fin (T.width j.castSucc) → ℕ := fun a ↦ (T.children j a ∩ S).card
  have hc_le : ∀ a, c a ≤ M := fun a ↦ le_trans (Finset.card_le_card Finset.inter_subset_left)
    (le_trans (T.card_children_le_maxBranching j a) hM)
  have hterm : ∀ t ∈ Finset.Icc 1 M,
      (T.thresholdSet j.castSucc (Function.update d j t)).card =
        (Finset.univ.filter fun a ↦ t ≤ c a).card := by
    intro t _
    have hS : T.thresholdSet j.succ (Function.update d j t) = S :=
      T.thresholdSet_congr_ge fun k hk ↦
        Function.update_of_ne (fun heq ↦ by subst heq; exact Nat.not_succ_le_self _ hk) t d
    rw [thresholdSet_castSucc, hS]; simp [c]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin (T.width j.castSucc),
      (∑ t ∈ Finset.Icc 1 M, if t ≤ c a then 1 else 0) = c a := by
    intro a
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 M).filter (fun t ↦ t ≤ c a) = Finset.Icc 1 (c a) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; have ha := hc_le a; omega
    rw [hfilt, Nat.card_Icc]; omega
  simp_rw [hinner, c]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (T.width j.castSucc)))
      (fun a ↦ T.children j a ∩ S) := fun _ _ _ _ ha ↦
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (T.disjoint_children j ha))
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext b; simp [S]

/-- Summing `(T.thresholdSet j.castSucc (Function.update d j t)).card` over
`1 ≤ t ≤ T.maxBranching j` equals `(T.thresholdSet j.succ d).card`. -/
theorem sum_card_thresholdSet_step (j : Fin n) (d : Fin n → ℕ) :
    ∑ t ∈ Finset.Icc 1 (T.maxBranching j),
        (T.thresholdSet j.castSucc (Function.update d j t)).card =
      (T.thresholdSet j.succ d).card :=
  T.sum_card_thresholdSet_step_of_le j d le_rfl

private def thresholdBox (i : Fin (n + 1)) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun j : Fin n ↦
    if i.val ≤ j.val then Finset.Icc 1 (T.maxBranching j) else {1}

private lemma mem_thresholdBox {i : Fin (n + 1)} {d : Fin n → ℕ} :
    d ∈ T.thresholdBox i ↔
      ∀ j : Fin n, if i.val ≤ j.val then 1 ≤ d j ∧ d j ≤ T.maxBranching j else d j = 1 := by
  simp only [thresholdBox, Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ by split_ifs <;> simp

private lemma sum_card_thresholdBox (i : Fin (n + 1)) :
    ∑ d ∈ T.thresholdBox i, (T.thresholdSet i d).card = T.width (Fin.last n) := by
  induction i using Fin.reverseInduction with
  | last =>
    have hbox : T.thresholdBox (Fin.last n) = {fun _ ↦ 1} := by
      ext d; rw [mem_thresholdBox, Finset.mem_singleton, funext_iff]
      exact forall_congr' fun j ↦ by simp [j.isLt]
    rw [hbox, Finset.sum_singleton, thresholdSet_last, Finset.card_univ, Fintype.card_fin]
  | cast j ih =>
    rw [← ih]
    have hprod : (∑ d ∈ T.thresholdBox j.castSucc, (T.thresholdSet j.castSucc d).card) =
        ∑ p ∈ T.thresholdBox j.succ ×ˢ Finset.Icc 1 (T.maxBranching j),
          (T.thresholdSet j.castSucc (Function.update p.1 j p.2)).card := by
      refine Finset.sum_nbij'
        (fun d ↦ (Function.update d j 1, d j))
        (fun p : (Fin n → ℕ) × ℕ ↦ Function.update p.1 j p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro d hd
        rw [mem_thresholdBox] at hd
        rw [Finset.mem_product, mem_thresholdBox]
        refine ⟨fun k ↦ ?_, by simpa using hd j⟩
        dsimp only
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          have hne : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq)
          have hk := hd k
          simp only [Fin.val_castSucc, Fin.val_succ] at hk ⊢
          by_cases h1 : j.val + 1 ≤ k.val <;> by_cases h2 : j.val ≤ k.val <;>
            simp_all <;> omega
      · rintro ⟨d, t⟩ hp
        rw [Finset.mem_product, mem_thresholdBox] at hp
        rw [mem_thresholdBox]
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa using Finset.mem_Icc.mp hp.2
        · rw [Function.update_of_ne hkj]
          have hne : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq)
          have hk := hp.1 k
          simp only [Fin.val_castSucc, Fin.val_succ] at hk ⊢
          by_cases h1 : j.val ≤ k.val <;> by_cases h2 : j.val + 1 ≤ k.val <;>
            simp_all <;> omega
      · intro d _
        ext k; by_cases hkj : k = j <;> simp [hkj]
      · rintro ⟨d, t⟩ hp
        rw [Finset.mem_product, mem_thresholdBox] at hp
        have hdj := hp.1 j
        have hnot : ¬ j.succ.val ≤ j.val := by simp
        simp only [hnot, ↓reduceIte] at hdj
        refine Prod.ext (funext fun k ↦ by by_cases hkj : k = j <;> simp [hkj, hdj]) (by simp)
      · intro d _
        dsimp only; congr 2; ext k; by_cases hkj : k = j <;> simp [hkj]
    rw [hprod, Finset.sum_product]
    exact Finset.sum_congr rfl fun d _ ↦ T.sum_card_thresholdSet_step j d

/-- Summing `(T.thresholdSet 0 d).card` over all threshold tuples
`d ∈ Fintype.piFinset (fun j ↦ Finset.Icc 1 (T.maxBranching j))` equals `T.width (Fin.last n)`. -/
theorem sum_card_thresholdSet_eq_width_last :
    ∑ d ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.Icc 1 (T.maxBranching j)),
        (T.thresholdSet 0 d).card =
      T.width (Fin.last n) := by
  have h0 : T.thresholdBox 0 =
      Fintype.piFinset fun j : Fin n ↦ Finset.Icc 1 (T.maxBranching j) := by
    ext d; simp [mem_thresholdBox, Fintype.mem_piFinset]
  rw [← h0]; exact T.sum_card_thresholdBox 0

/-- Generalization of `sum_card_thresholdSet_eq_width_last` to any upper bound `B` with
`∀ j, T.maxBranching j ≤ B j`. -/
theorem sum_card_thresholdSet_eq_width_last_of_le {B : Fin n → ℕ}
    (hB : ∀ j, T.maxBranching j ≤ B j) :
    ∑ d ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.Icc 1 (B j)),
        (T.thresholdSet 0 d).card =
      T.width (Fin.last n) := by
  rw [← T.sum_card_thresholdSet_eq_width_last]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro d hd
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hd ⊢
    exact fun j ↦ ⟨(hd j).1, le_trans (hd j).2 (hB j)⟩
  · intro d hd₁ hd₂
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and, not_le] at hd₁ hd₂
    obtain ⟨j, hj⟩ := hd₂
    rw [T.thresholdSet_zero_eq_empty_of_maxBranching_lt (fun k ↦ (hd₁ k).1) ⟨j, hj (hd₁ j).1⟩,
      Finset.card_empty]

/-- The finite set of monomial exponent tuples `m : Fin (n + 1) → ℕ` associated with `T`,
characterized by `m 0 < (T.thresholdSet 0 (fun j ↦ m j.succ + 1)).card`. -/
def monomialExponents : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun i : Fin (n + 1) ↦
      Finset.range (Fin.cases (T.width 0) T.maxBranching i)).filter
    fun m ↦ m 0 < (T.thresholdSet 0 (fun j : Fin n ↦ m j.succ + 1)).card

/-- Definitional equation for `LayeredTree.monomialExponents`. -/
theorem monomialExponents_def :
    T.monomialExponents =
      (Fintype.piFinset fun i : Fin (n + 1) ↦
          Finset.range (Fin.cases (T.width 0) T.maxBranching i)).filter
        fun m ↦ m 0 < (T.thresholdSet 0 (fun j : Fin n ↦ m j.succ + 1)).card := rfl

/-- Membership characterization for `LayeredTree.monomialExponents`. -/
@[simp, grind =]
theorem mem_monomialExponents {m : Fin (n + 1) → ℕ} :
    m ∈ T.monomialExponents ↔
      m 0 < (T.thresholdSet 0 (fun j : Fin n ↦ m j.succ + 1)).card := by
  rw [monomialExponents, Finset.mem_filter, and_iff_right_iff_imp]
  intro hm
  rw [Fintype.mem_piFinset]
  refine Fin.cases ?_ (fun j ↦ ?_)
  · rw [Finset.mem_range]
    exact lt_of_lt_of_le hm (le_trans (Finset.card_le_univ _) (by simp))
  · rw [Finset.mem_range]
    by_contra! hle
    have hemp : (T.thresholdSet 0 fun r : Fin n ↦ m r.succ + 1) = ∅ :=
      T.thresholdSet_zero_eq_empty_of_maxBranching_lt (fun _ ↦ Nat.succ_pos _)
        ⟨j, Nat.lt_succ_of_le hle⟩
    rw [hemp, Finset.card_empty] at hm
    exact Nat.not_lt_zero _ hm

/-- The number of monomial exponents of `T` equals the leaf width `T.width (Fin.last n)`. -/
theorem card_monomialExponents : T.monomialExponents.card = T.width (Fin.last n) := by
  rw [← T.sum_card_thresholdSet_eq_width_last]
  let box := Fintype.piFinset fun j : Fin n ↦ Finset.Icc 1 (T.maxBranching j)
  have hsigma : (∑ d ∈ box, (T.thresholdSet 0 d).card) =
      (box.sigma fun d ↦ Finset.range (T.thresholdSet 0 d).card).card := by
    rw [Finset.card_sigma]; simp
  rw [hsigma]
  symm
  refine Finset.card_nbij'
    (fun p : Σ _ : Fin n → ℕ, ℕ ↦ (Fin.cons p.2 (fun j : Fin n ↦ p.1 j - 1) : Fin (n + 1) → ℕ))
    (fun m : Fin (n + 1) → ℕ ↦ (⟨fun j : Fin n ↦ m j.succ + 1, m 0⟩ : Σ _ : Fin n → ℕ, ℕ))
    ?_ ?_ ?_ (fun m _ ↦ funext (Fin.cases rfl (fun j ↦ by simp)))
  · rintro ⟨d, m₀⟩ hp
    simp only [box, Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range,
      mem_monomialExponents] at hp ⊢
    have hfun : (fun j : Fin n ↦
        (Fin.cons m₀ (fun k : Fin n ↦ d k - 1) : Fin (n + 1) → ℕ) j.succ + 1) = d := by
      ext j; have hj1 := (Finset.mem_Icc.mp (hp.1 j)).1; simp only [Fin.cons_succ]; omega
    rw [Fin.cons_zero, hfun]; exact hp.2
  · intro m hm
    simp only [box, Finset.mem_coe, mem_monomialExponents, Finset.mem_sigma, Fintype.mem_piFinset,
      Finset.mem_range] at hm ⊢
    refine ⟨fun j ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, hm⟩
    by_contra! hlt
    have hemp : (T.thresholdSet 0 fun r : Fin n ↦ m r.succ + 1) = ∅ :=
      T.thresholdSet_zero_eq_empty_of_maxBranching_lt (fun _ ↦ Nat.succ_pos _) ⟨j, hlt⟩
    rw [hemp, Finset.card_empty] at hm; exact Nat.not_lt_zero _ hm
  · rintro ⟨d, m₀⟩ hp
    simp only [box, Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset] at hp
    refine Sigma.ext ?_ (heq_of_eq (by simp))
    ext j; have hj1 := (Finset.mem_Icc.mp (hp.1 j)).1; simp only [Fin.cons_succ]; omega

/-- `T.monomialExponents` is a lower set (order ideal) under pointwise `≤`. -/
theorem isLowerSet_monomialExponents :
    IsLowerSet (T.monomialExponents : Set (Fin (n + 1) → ℕ)) := by
  intro m₁ m₂ hle hm₁
  rw [Finset.mem_coe, mem_monomialExponents] at hm₁ ⊢
  exact lt_of_le_of_lt (hle 0) (lt_of_lt_of_le hm₁ (Finset.card_le_card
    (T.thresholdSet_antitone 0 fun j ↦ Nat.succ_le_succ (hle j.succ))))

end Thresholds

/-! ### Part 3: Truncated Two-Root Trees and Sibling Exponents -/

section TruncatedAndSiblings

variable {n : ℕ} (T : LayeredTree n)

/-- Two vertices `p, q` at layer `i` have the same parent (`True` at root layer `0`, and
`T.parent j p = T.parent j q` at layer `j.succ`). -/
def SameParent (i : Fin (n + 1)) (p q : Fin (T.width i)) : Prop :=
  Fin.cases (motive := fun k ↦ Fin (T.width k) → Fin (T.width k) → Prop)
    (fun _ _ ↦ True) (fun j a b ↦ T.parent j a = T.parent j b) i p q

/-- Definitional equation for `LayeredTree.SameParent`. -/
theorem sameParent_def (i : Fin (n + 1)) (p q : Fin (T.width i)) :
    T.SameParent i p q =
      Fin.cases (motive := fun k ↦ Fin (T.width k) → Fin (T.width k) → Prop)
        (fun _ _ ↦ True) (fun j a b ↦ T.parent j a = T.parent j b) i p q := rfl

/-- At layer `0`, any two vertices satisfy `SameParent`. -/
@[simp, grind =]
theorem sameParent_zero (p q : Fin (T.width 0)) : T.SameParent 0 p q ↔ True := by simp [SameParent]

/-- At layer `j.succ`, `SameParent` holds iff `T.parent j p = T.parent j q`. -/
@[simp, grind =]
theorem sameParent_succ (j : Fin n) (p q : Fin (T.width j.succ)) :
    T.SameParent j.succ p q ↔ T.parent j p = T.parent j q := by simp [SameParent]

/-- Symmetry of `LayeredTree.SameParent`. -/
theorem sameParent_symm {i : Fin (n + 1)} {p q : Fin (T.width i)}
    (h : T.SameParent i p q) : T.SameParent i q p :=
  Fin.cases (fun _ _ _ ↦ trivial) (fun _ _ _ h ↦ h.symm) i p q h

instance instDecidableRelSameParent (i : Fin (n + 1)) : DecidableRel (T.SameParent i) :=
  Fin.cases (motive := fun k ↦ DecidableRel (T.SameParent k))
    (fun _ _ ↦ inferInstanceAs (Decidable True))
    (fun j a b ↦ inferInstanceAs (Decidable (T.parent j a = T.parent j b))) i

/-- Layer index in `T` corresponding to layer `k` of a tree truncated at edge layer `j`. -/
def truncLayer (j : Fin n) (k : Fin ((n - j.val) + 1)) : Fin (n + 1) :=
  ⟨j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩

/-- The zero-th truncated layer equals `j.castSucc`. -/
@[simp]
theorem truncLayer_zero (j : Fin n) : truncLayer j 0 = j.castSucc := by
  ext; simp [truncLayer]

lemma truncLayer_castSucc (j : Fin n) (r : Fin (n - j.val)) :
    truncLayer j r.castSucc =
      (⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ : Fin n).castSucc := by
  ext; simp [truncLayer]

lemma truncLayer_succ (j : Fin n) (r : Fin (n - j.val)) :
    truncLayer j r.succ =
      (⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ : Fin n).succ := by
  ext; simp only [truncLayer, Fin.val_succ]; omega

private lemma truncLayer_last (j : Fin n) :
    truncLayer j (Fin.last (n - j.val)) = Fin.last n := by
  ext; simp only [truncLayer, Fin.val_last]; have := j.isLt; omega

/-- Ordering bound `j.castSucc ≤ truncLayer j k`. -/
theorem castSucc_le_truncLayer (j : Fin n) (k : Fin ((n - j.val) + 1)) :
    j.castSucc ≤ truncLayer j k := by change j.val ≤ j.val + k.val; omega

/-- The vertices at layer `j + k` of `T` whose ancestor at layer `j` is either `p` or `q`. -/
def truncVerts (j : Fin n) (p q : Fin (T.width j.castSucc))
    (k : Fin ((n - j.val) + 1)) : Finset (Fin (T.width (truncLayer j k))) :=
  Finset.univ.filter fun v ↦
    let anc := T.ancestorTo (castSucc_le_truncLayer j k) v
    anc = p ∨ anc = q

/-- Membership characterization for `LayeredTree.truncVerts`. -/
@[simp, grind =]
theorem mem_truncVerts (j : Fin n) (p q : Fin (T.width j.castSucc))
    (k : Fin ((n - j.val) + 1)) (v : Fin (T.width (truncLayer j k))) :
    v ∈ T.truncVerts j p q k ↔
      T.ancestorTo (castSucc_le_truncLayer j k) v = p ∨
        T.ancestorTo (castSucc_le_truncLayer j k) v = q := by simp [truncVerts]

/-- At layer `0`, `truncVerts` is the pair `{T.castLayer _ p, T.castLayer _ q}`. -/
theorem truncVerts_zero (j : Fin n) (p q : Fin (T.width j.castSucc)) :
    T.truncVerts j p q 0 =
      {T.castLayer (truncLayer_zero j).symm p, T.castLayer (truncLayer_zero j).symm q} := by
  ext v
  rw [T.mem_truncVerts]
  have hanc : T.ancestorTo (castSucc_le_truncLayer j 0) v = T.castLayer (truncLayer_zero j) v :=
    (T.ancestorTo_castLayer_left (le_rfl : j.castSucc ≤ j.castSucc) (truncLayer_zero j) v).trans
      (congrArg (T.castLayer (truncLayer_zero j)) (T.ancestorTo_self le_rfl v))
  rw [hanc]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h)
  · left; exact (T.castLayer_inj (truncLayer_zero j)).mp (by simpa using h)
  · right; exact (T.castLayer_inj (truncLayer_zero j)).mp (by simpa using h)
  · left; subst h; simp
  · right; subst h; simp

/-- At layer `0`, `(T.truncVerts j p q 0).card = 2` whenever `p ≠ q`. -/
@[simp]
theorem card_truncVerts_zero (j : Fin n) {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) :
    (T.truncVerts j p q 0).card = 2 := by
  rw [T.truncVerts_zero, Finset.card_pair]
  intro h
  exact hpq ((T.castLayer_inj (truncLayer_zero j).symm).mp h)

lemma ancestorTo_truncLayer_succ (j : Fin n) (r : Fin (n - j.val))
    (v : Fin (T.width (truncLayer j r.succ))) :
    let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
    T.ancestorTo (castSucc_le_truncLayer j r.succ) v =
      T.ancestorTo (castSucc_le_truncLayer j r.castSucc)
        (T.castLayer (truncLayer_castSucc j r).symm
          (T.parent jr (T.castLayer (truncLayer_succ j r) v))) := by
  intro jr
  set u₀ := T.parent jr (T.castLayer (truncLayer_succ j r) v)
  have h1 : T.ancestorTo (castSucc_le_truncLayer j r.castSucc)
      (T.castLayer (truncLayer_castSucc j r).symm u₀) =
      T.ancestorTo (le_trans (castSucc_le_truncLayer j r.castSucc)
        (le_of_eq (truncLayer_castSucc j r))) u₀ :=
    (T.ancestorTo_castLayer_right
      (le_trans (castSucc_le_truncLayer j r.castSucc) (le_of_eq (truncLayer_castSucc j r)))
      (truncLayer_castSucc j r).symm u₀).symm
  have h2 : u₀ = T.ancestorTo (Fin.castSucc_le_succ jr) (T.castLayer (truncLayer_succ j r) v) :=
    (T.ancestorTo_succ jr _).symm
  rw [h1, h2, T.ancestorTo_trans]
  exact (T.ancestorTo_castLayer_right _ (truncLayer_succ j r) v).symm

lemma parent_truncLayer_mem {j : Fin n} {p q : Fin (T.width j.castSucc)}
    {r : Fin (n - j.val)} {v : Fin (T.width (truncLayer j r.succ))}
    (hv : v ∈ T.truncVerts j p q r.succ) :
    let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
    T.castLayer (truncLayer_castSucc j r).symm
      (T.parent jr (T.castLayer (truncLayer_succ j r) v)) ∈ T.truncVerts j p q r.castSucc := by
  intro jr
  rw [T.mem_truncVerts] at hv ⊢
  rw [← T.ancestorTo_truncLayer_succ j r v]
  exact hv

/-- The truncated two-root tree rooted at `{p, q}` in layer `j` and keeping all descendants of
`p` or `q` across layers `j + 1 .. n`. -/
def truncatedTree (j : Fin n) (p q : Fin (T.width j.castSucc)) (hpq : p ≠ q) :
    LayeredTree (n - j.val) where
  width k := (T.truncVerts j p q k).card
  width_pos k := by
    refine Fin.cases ?_ (fun r ↦ ?_) k
    · rw [T.card_truncVerts_zero j hpq]; omega
    · obtain ⟨v, hv⟩ := T.ancestorTo_surjective (castSucc_le_truncLayer j r.succ) p
      exact Finset.card_pos.mpr ⟨v, (T.mem_truncVerts j p q r.succ v).mpr (Or.inl hv)⟩
  parent r b :=
    let v := ((T.truncVerts j p q r.succ).orderIsoOfFin rfl b).val
    let hv := ((T.truncVerts j p q r.succ).orderIsoOfFin rfl b).property
    let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
    let u := T.castLayer (truncLayer_castSucc j r).symm
      (T.parent jr (T.castLayer (truncLayer_succ j r) v))
    ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl).symm ⟨u, T.parent_truncLayer_mem hv⟩
  parent_surjective r a := by
    let u := ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl a).val
    have hu : u ∈ T.truncVerts j p q r.castSucc :=
      ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl a).property
    let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
    obtain ⟨v₀, hv₀⟩ := T.parent_surjective jr (T.castLayer (truncLayer_castSucc j r) u)
    let v := T.castLayer (truncLayer_succ j r).symm v₀
    have hv_eq : T.parent jr (T.castLayer (truncLayer_succ j r) v) =
        T.castLayer (truncLayer_castSucc j r) u := by simp [v, hv₀]
    have hv : v ∈ T.truncVerts j p q r.succ := by
      rw [T.mem_truncVerts] at hu ⊢
      rw [T.ancestorTo_truncLayer_succ j r v, hv_eq]
      simpa using hu
    refine ⟨((T.truncVerts j p q r.succ).orderIsoOfFin rfl).symm ⟨v, hv⟩, ?_⟩
    simp only [OrderIso.apply_symm_apply]
    apply ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl).injective
    simp only [OrderIso.apply_symm_apply]
    ext
    change (T.castLayer (truncLayer_castSucc j r).symm
      (T.parent jr (T.castLayer (truncLayer_succ j r) v)) : ℕ) = u
    rw [hv_eq]
    simp [u]

/-- The root width of `T.truncatedTree j p q hpq` is `2`. -/
@[simp]
theorem truncatedTree_width_zero (j : Fin n) {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) :
    (T.truncatedTree j p q hpq).width 0 = 2 :=
  T.card_truncVerts_zero j hpq

/-- The maximum branching at layer `r` of `T.truncatedTree j p q hpq` is at most
`T.maxBranching ⟨j.val + r.val, _⟩`. -/
theorem maxBranching_truncatedTree_le (j : Fin n) {p q : Fin (T.width j.castSucc)}
    (hpq : p ≠ q) (r : Fin (n - j.val)) :
    (T.truncatedTree j p q hpq).maxBranching r ≤
      T.maxBranching ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩ := by
  rw [maxBranching_def, Finset.sup_le_iff]
  intro a' _
  let T' := T.truncatedTree j p q hpq
  let u := ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl a').val
  let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
  have hcard : (T'.children r a').card ≤
      (T.children jr (T.castLayer (truncLayer_castSucc j r) u)).card := by
    refine Finset.card_le_card_of_injOn
      (fun v' ↦ T.castLayer (truncLayer_succ j r)
        ((T.truncVerts j p q r.succ).orderIsoOfFin rfl v').val)
      (fun v' hv' ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_)
    · rw [Finset.mem_coe, T'.mem_children] at hv'
      rw [Finset.mem_coe, T.mem_children]
      have hpar := congrArg
        (fun x ↦ T.castLayer (truncLayer_castSucc j r)
          ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl x).val) hv'
      dsimp only [T', truncatedTree] at hpar
      simpa [u, jr] using hpar
    · exact ((T.truncVerts j p q r.succ).orderIsoOfFin rfl).injective (Subtype.ext
        ((T.castLayer_inj (truncLayer_succ j r)).mp heq))
  exact le_trans hcard (T.card_children_le_maxBranching jr _)

private lemma mem_thresholdSet_truncatedTree_iff (j : Fin n) {p q : Fin (T.width j.castSucc)}
    (hpq : p ≠ q) (d' : Fin (n - j.val) → ℕ) (k : Fin ((n - j.val) + 1))
    (u' : Fin ((T.truncatedTree j p q hpq).width k)) :
    u' ∈ (T.truncatedTree j p q hpq).thresholdSet k d' ↔
      ((T.truncVerts j p q k).orderIsoOfFin rfl u').val ∈
        T.thresholdSet (truncLayer j k)
          (fun r : Fin n ↦
            if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1) := by
  let d : Fin n → ℕ := fun r ↦
    if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1
  induction k using Fin.reverseInduction with
  | last =>
    rw [(T.truncatedTree j p q hpq).thresholdSet_last,
      T.thresholdSet_eq_univ_of_eq_last (truncLayer_last j)]
    simp
  | cast r ih =>
    let T' := T.truncatedTree j p q hpq
    let u := ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl u').val
    let jr : Fin n := ⟨j.val + r.val, Nat.add_lt_of_lt_sub' r.isLt⟩
    have hcast := truncLayer_castSucc j r
    have hsucc := truncLayer_succ j r
    have hd : d jr = d' r := by
      have hjr : j.val ≤ jr.val := by simp [jr]
      have hsub : (⟨jr.val - j.val, by have := jr.isLt; omega⟩ : Fin (n - j.val)) = r := by
        ext; simp [jr]
      simp only [d, hjr, ↓reduceDIte, hsub]
    rw [T'.mem_thresholdSet_castSucc]
    have hmem : u ∈ T.thresholdSet (truncLayer j r.castSucc) d ↔
        d jr ≤ (T.children jr (T.castLayer hcast u) ∩ T.thresholdSet jr.succ d).card := by
      rw [← T.castLayer_mem_thresholdSet_iff hcast d u, T.mem_thresholdSet_castSucc]
    rw [hmem, hd]
    suffices hcard : (T'.children r u' ∩ T'.thresholdSet r.succ d').card =
        (T.children jr (T.castLayer hcast u) ∩ T.thresholdSet jr.succ d).card by rw [hcard]
    let φ := (T.truncVerts j p q r.succ).orderIsoOfFin rfl
    refine Finset.card_bij (fun v' _ ↦ T.castLayer hsucc (φ v').val) ?_
      (fun _ _ _ _ heq ↦ φ.injective (Subtype.ext (by
        simpa using congrArg (T.castLayer hsucc.symm) heq))) ?_
    · intro v' hv'
      simp only [Finset.mem_inter, T'.mem_children] at hv'
      rw [Finset.mem_inter, T.mem_children, T.castLayer_mem_thresholdSet_iff hsucc]
      refine ⟨?_, (ih v').mp hv'.2⟩
      have hpar := congrArg
        (fun x ↦ T.castLayer hcast ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl x).val) hv'.1
      dsimp only [T', truncatedTree] at hpar
      simpa [φ, u, jr] using hpar
    · intro v₀ hv₀
      rw [Finset.mem_inter, T.mem_children] at hv₀
      let v := T.castLayer hsucc.symm v₀
      have hv_eq : T.parent jr (T.castLayer hsucc v) = T.castLayer hcast u := by
        change T.parent jr (T.castLayer hsucc (T.castLayer hsucc.symm v₀)) = T.castLayer hcast u
        rw [castLayer_trans, castLayer_rfl]
        exact hv₀.1
      have hv_trunc : v ∈ T.truncVerts j p q r.succ := by
        have hu_trunc := ((T.truncVerts j p q r.castSucc).orderIsoOfFin rfl u').property
        rw [T.mem_truncVerts] at hu_trunc ⊢
        rw [T.ancestorTo_truncLayer_succ j r v, hv_eq]
        simpa using hu_trunc
      let v' : Fin (T'.width r.succ) := φ.symm ⟨v, hv_trunc⟩
      refine ⟨v', ?_,
        by dsimp only [v', φ, v]; rw [OrderIso.apply_symm_apply, castLayer_trans, castLayer_rfl]⟩
      rw [Finset.mem_inter, T'.mem_children]
      refine ⟨?_, ?_⟩
      · apply (T.truncVerts j p q r.castSucc).orderIsoOfFin rfl |>.injective
        dsimp only [T', truncatedTree, v', φ]
        simp only [OrderIso.apply_symm_apply]
        ext
        change (T.castLayer hcast.symm (T.parent jr (T.castLayer hsucc v)) : ℕ) = u
        rw [hv_eq]
        simp [u]
      · refine (ih v').mpr ?_
        dsimp only [v', φ]
        simp only [OrderIso.apply_symm_apply]
        rw [← T.castLayer_mem_thresholdSet_iff hsucc, castLayer_trans, castLayer_rfl]
        exact hv₀.2

/-- The cardinality of `(T.truncatedTree j p q hpq).thresholdSet 0 d'` equals
`({p, q} ∩ T.thresholdSet j.castSucc d).card`. -/
theorem card_truncatedTree_thresholdSet_zero (j : Fin n) {p q : Fin (T.width j.castSucc)}
    (hpq : p ≠ q) (d' : Fin (n - j.val) → ℕ) :
    ((T.truncatedTree j p q hpq).thresholdSet 0 d').card =
      ({p, q} ∩ T.thresholdSet j.castSucc
        (fun r : Fin n ↦
          if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1)).card := by
  let φ := (T.truncVerts j p q 0).orderIsoOfFin rfl
  have h0 := truncLayer_zero j
  refine Finset.card_bij (fun u' _ ↦ T.castLayer h0 (φ u').val) ?_
    (fun _ _ _ _ heq ↦ φ.injective (Subtype.ext (by
      simpa using congrArg (T.castLayer h0.symm) heq))) ?_
  · intro u' hu'
    have hu_trunc : (φ u').val ∈ ({T.castLayer h0.symm p, T.castLayer h0.symm q} : Finset _) := by
      rw [← T.truncVerts_zero]
      exact (φ u').property
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_trunc ⊢
      rcases hu_trunc with h | h
      · left; exact (T.castLayer_inj h0.symm).mp (by simpa using h)
      · right; exact (T.castLayer_inj h0.symm).mp (by simpa using h)
    · rw [T.castLayer_mem_thresholdSet_iff h0]
      exact (T.mem_thresholdSet_truncatedTree_iff j hpq d' 0 u').mp hu'
  · intro u hu
    rw [Finset.mem_inter] at hu
    let u₀ := T.castLayer h0.symm u
    have hu_trunc : u₀ ∈ T.truncVerts j p q 0 := by
      rw [T.truncVerts_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu.1 with rfl | rfl <;> simp [u₀]
    let u' : Fin ((T.truncatedTree j p q hpq).width 0) := φ.symm ⟨u₀, hu_trunc⟩
    refine ⟨u', ?_, by simp [u', φ, u₀]⟩
    rw [T.mem_thresholdSet_truncatedTree_iff j hpq d' 0 u']
    dsimp only [u', φ]
    simp only [OrderIso.apply_symm_apply]
    rw [← T.castLayer_mem_thresholdSet_iff h0, castLayer_trans, castLayer_rfl]
    exact hu.2

/-- At root layer `0` of `T.truncatedTree j p q hpq`, `thresholdSet 0 d'` has cardinality at most
`2`. -/
theorem card_truncatedTree_thresholdSet_zero_le (j : Fin n) {p q : Fin (T.width j.castSucc)}
    (hpq : p ≠ q) (d' : Fin (n - j.val) → ℕ) :
    ((T.truncatedTree j p q hpq).thresholdSet 0 d').card ≤ 2 := by
  rw [T.card_truncatedTree_thresholdSet_zero j hpq d']
  exact le_trans (Finset.card_le_card Finset.inter_subset_left) (Finset.card_pair hpq).le

/-- `(T.truncatedTree j p q hpq).thresholdSet 0 d'` has cardinality `2` if and only if both `p`
and `q` belong to `T.thresholdSet j.castSucc d`. -/
theorem card_truncatedTree_thresholdSet_zero_eq_two_iff (j : Fin n)
    {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) (d' : Fin (n - j.val) → ℕ) :
    ((T.truncatedTree j p q hpq).thresholdSet 0 d').card = 2 ↔
      p ∈ T.thresholdSet j.castSucc
          (fun r : Fin n ↦
            if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1) ∧
        q ∈ T.thresholdSet j.castSucc
          (fun r : Fin n ↦
            if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1) := by
  let d : Fin n → ℕ := fun r ↦
    if h : j.val ≤ r.val then d' ⟨r.val - j.val, by have := r.isLt; omega⟩ else 1
  rw [T.card_truncatedTree_thresholdSet_zero j hpq d']
  have hpair : ({p, q} : Finset (Fin (T.width j.castSucc))).card = 2 := Finset.card_pair hpq
  constructor
  · intro hcard
    have hsub : ({p, q} : Finset _) ⊆ {p, q} ∩ T.thresholdSet j.castSucc d :=
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (hpair.trans hcard.symm).le).symm.subset
    exact ⟨(Finset.mem_inter.mp (hsub (Finset.mem_insert_self p {q}))).2,
      (Finset.mem_inter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).2⟩
  · rintro ⟨hp, hq⟩
    have heq : {p, q} ∩ T.thresholdSet j.castSucc d = {p, q} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; aesop
    rw [heq, hpair]

/-- The sibling exponent `T.siblingExponent i p q` of two vertices `p, q` at layer `i`: `1` at the
leaf layer `Fin.last n`, and at `j.castSucc` (`p ≠ q`) the number of monomial exponents `m` of
`T.truncatedTree j p q hpq` with `1 ≤ m 0`. -/
def siblingExponent (i : Fin (n + 1)) (p q : Fin (T.width i)) : ℕ :=
  Fin.lastCases (motive := fun k ↦ Fin (T.width k) → Fin (T.width k) → ℕ)
    (fun _ _ ↦ 1)
    (fun j a b ↦
      if hab : a = b then 1
      else ((T.truncatedTree j a b hab).monomialExponents.filter fun m ↦ 1 ≤ m 0).card)
    i p q

/-- Definitional equation for `LayeredTree.siblingExponent`. -/
theorem siblingExponent_def (i : Fin (n + 1)) (p q : Fin (T.width i)) :
    T.siblingExponent i p q =
      Fin.lastCases (motive := fun k ↦ Fin (T.width k) → Fin (T.width k) → ℕ)
        (fun _ _ ↦ 1)
        (fun j a b ↦
          if hab : a = b then 1
          else ((T.truncatedTree j a b hab).monomialExponents.filter fun m ↦ 1 ≤ m 0).card)
        i p q := rfl

/-- At the leaf layer `Fin.last n`, `T.siblingExponent` is `1`. -/
@[simp, grind =]
theorem siblingExponent_last (p q : Fin (T.width (Fin.last n))) :
    T.siblingExponent (Fin.last n) p q = 1 := by rw [siblingExponent, Fin.lastCases_last]

/-- At layer `j.castSucc` for distinct `p ≠ q`, `T.siblingExponent` equals the count of
monomials `m` of `T.truncatedTree j p q hpq` with `1 ≤ m 0`. -/
@[simp, grind =]
theorem siblingExponent_castSucc (j : Fin n) {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) :
    T.siblingExponent j.castSucc p q =
      ((T.truncatedTree j p q hpq).monomialExponents.filter fun m ↦ 1 ≤ m 0).card := by
  rw [siblingExponent, Fin.lastCases_castSucc, dite_eq_right hpq]

/-- For equal vertices `p = q`, `T.siblingExponent i p p = 1`. -/
@[simp]
theorem siblingExponent_self (i : Fin (n + 1)) (p : Fin (T.width i)) :
    T.siblingExponent i p p = 1 := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp [siblingExponent]

/-- `T.siblingExponent j.castSucc p q` equals the number of monomial exponents `m` of
`T.truncatedTree j p q hpq` with `m 0 = 1`. -/
theorem siblingExponent_eq_card_filter_eq_one (j : Fin n) {p q : Fin (T.width j.castSucc)}
    (hpq : p ≠ q) :
    T.siblingExponent j.castSucc p q =
      ((T.truncatedTree j p q hpq).monomialExponents.filter fun m ↦ m 0 = 1).card := by
  rw [T.siblingExponent_castSucc j hpq]
  congr 1; ext m; simp only [Finset.mem_filter, mem_monomialExponents]
  exact ⟨fun ⟨hm, h1⟩ ↦ ⟨hm, by
    have hle := T.card_truncatedTree_thresholdSet_zero_le j hpq (fun r ↦ m r.succ + 1); omega⟩,
    fun ⟨hm, h1⟩ ↦ ⟨hm, by omega⟩⟩

/-- `T.siblingExponent j.castSucc p q` equals the number of threshold tuples `d'` in the
truncated tree box where `(T.truncatedTree j p q hpq).thresholdSet 0 d'` has cardinality `2`. -/
theorem siblingExponent_eq_card_thresholdSet_eq_two_of_le (j : Fin n)
    {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) {B : Fin (n - j.val) → ℕ}
    (hB : ∀ r, (T.truncatedTree j p q hpq).maxBranching r ≤ B r) :
    T.siblingExponent j.castSucc p q =
      ((Fintype.piFinset fun r : Fin (n - j.val) ↦ Finset.Icc 1 (B r)).filter
        fun d' ↦ ((T.truncatedTree j p q hpq).thresholdSet 0 d').card = 2).card := by
  let T' := T.truncatedTree j p q hpq
  rw [T.siblingExponent_eq_card_filter_eq_one j hpq]
  refine Finset.card_nbij'
    (fun m : Fin ((n - j.val) + 1) → ℕ ↦ fun r : Fin (n - j.val) ↦ m r.succ + 1)
    (fun d' : Fin (n - j.val) → ℕ ↦ (Fin.cons 1 (fun r : Fin (n - j.val) ↦ d' r - 1) :
      Fin ((n - j.val) + 1) → ℕ))
    ?_ ?_ ?_ ?_
  · intro m hm
    dsimp only [T']
    simp only [Finset.mem_coe, Finset.mem_filter, mem_monomialExponents] at hm ⊢
    have hle := T.card_truncatedTree_thresholdSet_zero_le j hpq (fun r ↦ m r.succ + 1)
    have hcard : ((T.truncatedTree j p q hpq).thresholdSet 0 (fun r ↦ m r.succ + 1)).card = 2 := by
      omega
    rw [Fintype.mem_piFinset]
    refine ⟨fun r ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, hcard⟩
    by_contra! hlt
    have hemp : ((T.truncatedTree j p q hpq).thresholdSet 0 fun s : Fin (n - j.val) ↦
        m s.succ + 1) = ∅ :=
      (T.truncatedTree j p q hpq).thresholdSet_zero_eq_empty_of_maxBranching_lt
        (fun _ ↦ Nat.succ_pos _) ⟨r, lt_of_le_of_lt (hB r) hlt⟩
    rw [hemp, Finset.card_empty] at hcard; omega
  · intro d' hd'
    dsimp only [T']
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, mem_monomialExponents]
      at hd' ⊢
    have hfun : (fun r : Fin (n - j.val) ↦
        (Fin.cons 1 (fun s : Fin (n - j.val) ↦ d' s - 1) :
          Fin ((n - j.val) + 1) → ℕ) r.succ + 1) = d' := by
      ext r; have hr1 := (Finset.mem_Icc.mp (hd'.1 r)).1; simp only [Fin.cons_succ]; omega
    rw [Fin.cons_zero, hfun, hd'.2]; exact ⟨by omega, rfl⟩
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter] at hm
    ext i; exact Fin.cases (by simp [hm.2]) (fun r ↦ by simp) i
  · intro d' hd'
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hd'
    ext r; have hr1 := (Finset.mem_Icc.mp (hd'.1 r)).1; simp only [Fin.cons_succ]; omega

/-- `T.siblingExponent j.castSucc p q` equals the number of threshold tuples `d'` in
`Fintype.piFinset (fun r ↦ Finset.Icc 1 (T'.maxBranching r))` where
`((T.truncatedTree j p q hpq).thresholdSet 0 d').card = 2`. -/
theorem siblingExponent_eq_card_thresholdSet_eq_two (j : Fin n)
    {p q : Fin (T.width j.castSucc)} (hpq : p ≠ q) :
    T.siblingExponent j.castSucc p q =
      ((Fintype.piFinset fun r : Fin (n - j.val) ↦
          Finset.Icc 1 ((T.truncatedTree j p q hpq).maxBranching r)).filter
        fun d' ↦ ((T.truncatedTree j p q hpq).thresholdSet 0 d').card = 2).card :=
  T.siblingExponent_eq_card_thresholdSet_eq_two_of_le j hpq (fun _ ↦ le_rfl)

/-- Every sibling exponent is at least `1`. -/
theorem one_le_siblingExponent (i : Fin (n + 1)) (p q : Fin (T.width i)) :
    1 ≤ T.siblingExponent i p q := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    by_cases hpq : p = q
    · subst hpq; simp
    · let T' := T.truncatedTree j p q hpq
      rw [T.siblingExponent_castSucc j hpq]
      let m₀ : Fin ((n - j.val) + 1) → ℕ := Fin.cons 1 (fun _ ↦ 0)
      have hm₀ : m₀ ∈ T'.monomialExponents.filter fun m ↦ 1 ≤ m 0 := by
        rw [Finset.mem_filter, T'.mem_monomialExponents,
          T'.thresholdSet_eq_univ_of_le_one 0 (fun _ ↦ by simp [m₀]),
          Finset.card_univ, Fintype.card_fin, T.truncatedTree_width_zero j hpq]
        simp [m₀]
      exact Finset.card_pos.mpr ⟨m₀, hm₀⟩

end TruncatedAndSiblings

end LayeredTree

end Matrix

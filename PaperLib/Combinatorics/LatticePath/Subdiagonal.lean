/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Subdiagonal Lattice Paths, Reflection Principle, and Ballot Triangles

This module develops rectangular lattice paths and subdiagonal rectangular and Delannoy (HVD)
lattice paths in `ℕ × ℕ`:

1. **Grid coordinates and rectangular lattice paths**: `Combinatorics.delannoyPathCoord` tracks
   the `(x, y)` grid vertex reached along a `List DelannoyStep` path; `Combinatorics.rectPaths`
   restricts `PaperLib.Combinatorics.delannoyPaths p q` to diagonal-free paths (steps `.north`
   `(1, 0)` and `.east` `(0, 1)`), proving `(rectPaths p q).card = (p + q).choose q`.
2. **Subdiagonal lattice paths and the reflection principle**: `Combinatorics.IsSubdiagonalPath`
   requires every prefix to satisfy `y ≤ x` (`count .east ≤ count .north`). An explicit prefix
   reflection involution `reflectUntil` establishes the reflection identities on both
   `Combinatorics.subdiagRectPaths` and `Combinatorics.subdiagDelannoyPaths`, yielding the ballot
   formula `(p + 1) * (subdiagRectPaths p q).card = (p - q + 1) * (p + q).choose q`, the Catalan
   specialization `(subdiagRectPaths n n).card = catalan n`, and Pascal/hockey-stick recurrences.
3. **Subdiagonal Delannoy recurrences**: `card_subdiagDelannoyPaths_succ_succ`,
   `card_subdiagDelannoyPaths_diag_succ`, `card_subdiagDelannoyPaths_eq_two_mul_sum_add`, and
   `card_subdiagDelannoyPaths_diag_eq_two_mul_sum`.

## Main declarations

- `Combinatorics.delannoyPathCoord`, `Combinatorics.rectPaths`,
  `Combinatorics.card_rectPaths_eq_choose`
- `Combinatorics.IsSubdiagonalPath`, `Combinatorics.subdiagRectPaths`,
  `Combinatorics.subdiagDelannoyPaths`, `Combinatorics.delannoyNumber_add_one_sub_one_le`,
  `Combinatorics.card_subdiagDelannoyPaths_eq_sub`, `Combinatorics.card_subdiagRectPaths_eq_sub`,
  `Combinatorics.succ_mul_card_subdiagRectPaths`, `Combinatorics.cast_card_subdiagRectPaths_eq`,
  `Combinatorics.card_subdiagRectPaths_diag`, `Combinatorics.card_subdiagRectPaths_succ_succ`,
  `Combinatorics.card_subdiagRectPaths_succ_left`
- `Combinatorics.card_subdiagDelannoyPaths_succ_succ`,
  `Combinatorics.card_subdiagDelannoyPaths_diag_succ`,
  `Combinatorics.card_subdiagDelannoyPaths_eq_two_mul_sum_add`,
  `Combinatorics.card_subdiagDelannoyPaths_diag_eq_two_mul_sum`

## References

* Jishe Feng, *Matrices about the lattice paths*, arXiv:1609.06976 (2016) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

open PaperLib.Combinatorics
  (DelannoyStep delannoyPaths mem_delannoyPaths delannoyPaths_zero_left delannoyPaths_zero_right
    card_delannoyPaths_eq_delannoyNumber)

/-! ### Grid coordinates and rectangular lattice paths -/

/-- The `(x, y)` lattice coordinate reached after the first `i` steps of `w`, where `.north`
steps by `(1, 0)`, `.east` steps by `(0, 1)`, and `.northEast` steps by `(1, 1)`. -/
def delannoyPathCoord (w : List DelannoyStep) (i : ℕ) : ℕ × ℕ :=
  ((w.take i).count .north + (w.take i).count .northEast,
   (w.take i).count .east + (w.take i).count .northEast)

theorem delannoyPathCoord_def (w : List DelannoyStep) (i : ℕ) :
    delannoyPathCoord w i =
      ((w.take i).count .north + (w.take i).count .northEast,
       (w.take i).count .east + (w.take i).count .northEast) := rfl

@[simp, grind =]
theorem delannoyPathCoord_zero (w : List DelannoyStep) : delannoyPathCoord w 0 = (0, 0) := by
  simp [delannoyPathCoord_def]

@[simp, grind =]
theorem delannoyPathCoord_nil (i : ℕ) : delannoyPathCoord [] i = (0, 0) := by
  simp [delannoyPathCoord_def]

theorem delannoyPathCoord_of_length_le {w : List DelannoyStep} {i : ℕ} (hi : w.length ≤ i) :
    delannoyPathCoord w i =
      (w.count .north + w.count .northEast, w.count .east + w.count .northEast) := by
  simp [delannoyPathCoord_def, List.take_of_length_le hi]

theorem delannoyPathCoord_length_of_mem_delannoyPaths {p q : ℕ} {w : List DelannoyStep}
    (hw : w ∈ delannoyPaths p q) : delannoyPathCoord w w.length = (p, q) := by
  rw [delannoyPathCoord_of_length_le le_rfl]
  rcases mem_delannoyPaths.mp hw with ⟨hx, hy⟩
  exact Prod.ext hx hy

/-- The finite set of rectangular lattice paths from `(0, 0)` to `(p, q)` using only `.north`
`(1, 0)` and `.east` `(0, 1)` steps (no diagonal `.northEast` steps). -/
def rectPaths (p q : ℕ) : Finset (List DelannoyStep) :=
  (delannoyPaths p q).filter (DelannoyStep.northEast ∉ ·)

theorem rectPaths_def (p q : ℕ) :
    rectPaths p q = (delannoyPaths p q).filter (DelannoyStep.northEast ∉ ·) := rfl

@[simp, grind =]
theorem mem_rectPaths {p q : ℕ} {w : List DelannoyStep} :
    w ∈ rectPaths p q ↔
      w.count .north = p ∧ w.count .east = q ∧ DelannoyStep.northEast ∉ w := by
  rw [rectPaths_def, Finset.mem_filter, mem_delannoyPaths]
  constructor
  · rintro ⟨⟨hx, hy⟩, hne⟩
    have h0 : w.count .northEast = 0 := List.count_eq_zero.mpr hne
    exact ⟨by omega, by omega, hne⟩
  · rintro ⟨hx, hy, hne⟩
    have h0 : w.count .northEast = 0 := List.count_eq_zero.mpr hne
    exact ⟨⟨by omega, by omega⟩, hne⟩

theorem rectPaths_zero_left (q : ℕ) : rectPaths 0 q = {List.replicate q .east} := by
  ext w
  rw [mem_rectPaths, Finset.mem_singleton]
  constructor
  · rintro ⟨hN, hE, hNE⟩
    have h0 : w.count .northEast = 0 := List.count_eq_zero.mpr hNE
    have hw : w ∈ delannoyPaths 0 q := mem_delannoyPaths.mpr ⟨by omega, by omega⟩
    rw [delannoyPaths_zero_left, Finset.mem_singleton] at hw
    exact hw
  · rintro rfl
    simp [List.count_replicate]

theorem rectPaths_zero_right (p : ℕ) : rectPaths p 0 = {List.replicate p .north} := by
  ext w
  rw [mem_rectPaths, Finset.mem_singleton]
  constructor
  · rintro ⟨hN, hE, hNE⟩
    have h0 : w.count .northEast = 0 := List.count_eq_zero.mpr hNE
    have hw : w ∈ delannoyPaths p 0 := mem_delannoyPaths.mpr ⟨by omega, by omega⟩
    rw [delannoyPaths_zero_right, Finset.mem_singleton] at hw
    exact hw
  · rintro rfl
    simp [List.count_replicate]

@[simp, grind =]
theorem card_rectPaths_zero_left (q : ℕ) : (rectPaths 0 q).card = 1 := by
  rw [rectPaths_zero_left, Finset.card_singleton]

@[simp, grind =]
theorem card_rectPaths_zero_right (p : ℕ) : (rectPaths p 0).card = 1 := by
  rw [rectPaths_zero_right, Finset.card_singleton]

/-- First-step Pascal recurrence for rectangular lattice paths. -/
theorem card_rectPaths_succ_succ (p q : ℕ) :
    (rectPaths (p + 1) (q + 1)).card =
      (rectPaths p (q + 1)).card + (rectPaths (p + 1) q).card := by
  let sN : Finset (List DelannoyStep) := (rectPaths p (q + 1)).image (DelannoyStep.north :: ·)
  let sE : Finset (List DelannoyStep) := (rectPaths (p + 1) q).image (DelannoyStep.east :: ·)
  have hunion : rectPaths (p + 1) (q + 1) = sN ∪ sE := by
    ext w
    simp only [sN, sE, Finset.mem_union, Finset.mem_image, mem_rectPaths]
    cases w with
    | nil => simp
    | cons s t =>
      cases s with
      | north =>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.mem_cons,
          false_or, List.cons.injEq, true_and, false_and, and_false, exists_eq_right,
          exists_false, or_false]
        exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨by omega, h2, hne⟩,
          fun ⟨h1, h2, h4⟩ ↦ ⟨by omega, h2, h4⟩⟩
      | east =>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.mem_cons,
          false_or, List.cons.injEq, true_and, false_and, and_false, exists_eq_right,
          exists_false, false_or]
        exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨h1, by omega, hne⟩,
          fun ⟨h1, h2, h4⟩ ↦ ⟨h1, by omega, h4⟩⟩
      | northEast => simp
  have hdisj : Disjoint sN sE := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hinj : ∀ s : DelannoyStep, Function.Injective (fun t : List DelannoyStep ↦ s :: t) :=
    fun _ _ _ h ↦ (List.cons.inj h).2
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (hinj .north),
    Finset.card_image_of_injective _ (hinj .east)]

/-- The number of rectangular lattice paths from `(0, 0)` to `(p, q)` equals `(p + q).choose q`. -/
theorem card_rectPaths_eq_choose (p q : ℕ) : (rectPaths p q).card = (p + q).choose q := by
  induction p generalizing q with
  | zero => simp
  | succ p ihp =>
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [card_rectPaths_succ_succ, ihp (q + 1), ihq,
        show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, Nat.choose_succ_succ,
        show p + (q + 1) = p + q + 1 by omega, show p + 1 + q = p + q + 1 by omega, add_comm]

/-! ### Subdiagonal lattice paths and the reflection principle -/

/-- A lattice path is **subdiagonal** (`y ≤ x`) if every prefix has at least as many vertical
steps (plus diagonals) as horizontal steps (plus diagonals). -/
def IsSubdiagonalPath (w : List DelannoyStep) : Prop :=
  ∀ u, u <+: w → u.count .east + u.count .northEast ≤ u.count .north + u.count .northEast

theorem isSubdiagonalPath_def (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔
      ∀ u, u <+: w → u.count .east + u.count .northEast ≤ u.count .north + u.count .northEast :=
  Iff.rfl

theorem isSubdiagonalPath_iff_forall_prefix_count (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔ ∀ u, u <+: w → u.count .east ≤ u.count .north := by
  rw [isSubdiagonalPath_def]
  exact forall_congr' fun u ↦ forall_congr' fun _ ↦ by omega

theorem isSubdiagonalPath_iff_forall_take (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔ ∀ i ≤ w.length, (w.take i).count .east ≤ (w.take i).count .north := by
  rw [isSubdiagonalPath_iff_forall_prefix_count]
  constructor
  · intro h i _
    exact h (w.take i) (List.take_prefix i w)
  · intro h u hu
    have htake : u = w.take u.length := List.prefix_iff_eq_take.mp hu
    have hle := h u.length hu.length_le
    rwa [← htake] at hle

theorem isSubdiagonalPath_iff_forall_coord (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔
      ∀ i ≤ w.length, (delannoyPathCoord w i).2 ≤ (delannoyPathCoord w i).1 := by
  rw [isSubdiagonalPath_iff_forall_take]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  simp only [delannoyPathCoord_def]
  omega

instance instDecidablePredIsSubdiagonalPath : DecidablePred IsSubdiagonalPath := fun w ↦
  decidable_of_iff (∀ i : Fin (w.length + 1), (w.take i.val).count .east ≤
    (w.take i.val).count .north)
    (by
      rw [isSubdiagonalPath_iff_forall_take]
      exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩,
        fun h i ↦ h i.val (Nat.lt_succ_iff.mp i.isLt)⟩)

@[simp]
theorem isSubdiagonalPath_nil : IsSubdiagonalPath [] := by
  intro u hu
  rw [List.prefix_nil.mp hu]
  simp

theorem isSubdiagonalPath_northEast_cons_iff {t : List DelannoyStep} :
    IsSubdiagonalPath (.northEast :: t) ↔ IsSubdiagonalPath t := by
  rw [isSubdiagonalPath_iff_forall_prefix_count, isSubdiagonalPath_iff_forall_prefix_count]
  constructor
  · intro h u hu
    have h' := h (.northEast :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
    simpa [List.count_cons] using h'
  · intro h u hu
    cases u with
    | nil => simp
    | cons s u' =>
      rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
      simpa [List.count_cons] using h u' hu'

theorem not_isSubdiagonalPath_east_cons (t : List DelannoyStep) :
    ¬ IsSubdiagonalPath (.east :: t) := by
  rw [isSubdiagonalPath_iff_forall_prefix_count]
  intro h
  have h1 := h [.east] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
  simp at h1

/-- Subdiagonal rectangular lattice paths from `(0, 0)` to `(p, q)` staying on or below `y = x`. -/
def subdiagRectPaths (p q : ℕ) : Finset (List DelannoyStep) :=
  (rectPaths p q).filter IsSubdiagonalPath

theorem subdiagRectPaths_def (p q : ℕ) :
    subdiagRectPaths p q = (rectPaths p q).filter IsSubdiagonalPath := rfl

@[simp, grind =]
theorem mem_subdiagRectPaths {p q : ℕ} {w : List DelannoyStep} :
    w ∈ subdiagRectPaths p q ↔ w ∈ rectPaths p q ∧ IsSubdiagonalPath w := by
  rw [subdiagRectPaths_def, Finset.mem_filter]

/-- Subdiagonal HVD (Delannoy) lattice paths from `(0, 0)` to `(p, q)` staying on or below `y = x`.
-/
def subdiagDelannoyPaths (p q : ℕ) : Finset (List DelannoyStep) :=
  (delannoyPaths p q).filter IsSubdiagonalPath

theorem subdiagDelannoyPaths_def (p q : ℕ) :
    subdiagDelannoyPaths p q = (delannoyPaths p q).filter IsSubdiagonalPath := rfl

@[simp, grind =]
theorem mem_subdiagDelannoyPaths {p q : ℕ} {w : List DelannoyStep} :
    w ∈ subdiagDelannoyPaths p q ↔ w ∈ delannoyPaths p q ∧ IsSubdiagonalPath w := by
  rw [subdiagDelannoyPaths_def, Finset.mem_filter]

theorem subdiagDelannoyPaths_eq_empty_of_lt {p q : ℕ} (h : p < q) :
    subdiagDelannoyPaths p q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases mem_subdiagDelannoyPaths.mp hw with ⟨hwD, hwS⟩
  rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
  have hle := hwS w List.prefix_rfl
  omega

theorem subdiagRectPaths_eq_empty_of_lt {p q : ℕ} (h : p < q) :
    subdiagRectPaths p q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases mem_subdiagRectPaths.mp hw with ⟨hwR, hwS⟩
  rcases mem_rectPaths.mp hwR with ⟨hx, hy, _⟩
  have hle := (isSubdiagonalPath_iff_forall_prefix_count w).mp hwS w List.prefix_rfl
  omega

theorem subdiagDelannoyPaths_zero_right (p : ℕ) :
    subdiagDelannoyPaths p 0 = {List.replicate p .north} := by
  ext w
  rw [mem_subdiagDelannoyPaths, delannoyPaths_zero_right, Finset.mem_singleton,
    and_iff_left_iff_imp]
  rintro rfl
  rw [isSubdiagonalPath_iff_forall_prefix_count]
  intro u hu
  rw [List.prefix_iff_eq_take.mp hu, List.take_replicate, List.count_replicate,
    List.count_replicate]
  simp

theorem subdiagRectPaths_zero_right (p : ℕ) :
    subdiagRectPaths p 0 = {List.replicate p .north} := by
  ext w
  rw [mem_subdiagRectPaths, rectPaths_zero_right, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl
  have hmem : List.replicate p DelannoyStep.north ∈ subdiagDelannoyPaths p 0 := by
    rw [subdiagDelannoyPaths_zero_right, Finset.mem_singleton]
  exact (mem_subdiagDelannoyPaths.mp hmem).2

@[simp, grind =]
theorem card_subdiagDelannoyPaths_zero_right (p : ℕ) : (subdiagDelannoyPaths p 0).card = 1 := by
  rw [subdiagDelannoyPaths_zero_right, Finset.card_singleton]

@[simp, grind =]
theorem card_subdiagRectPaths_zero_right (p : ℕ) : (subdiagRectPaths p 0).card = 1 := by
  rw [subdiagRectPaths_zero_right, Finset.card_singleton]

/-! #### Explicit reflection involution on `delannoyPaths` -/

private def stepBalance : DelannoyStep → ℤ
  | .north => 1
  | .east => -1
  | .northEast => 0

private def swapNorthEast : DelannoyStep → DelannoyStep
  | .north => .east
  | .east => .north
  | .northEast => .northEast

@[simp] private lemma swapNorthEast_swapNorthEast (s : DelannoyStep) :
    swapNorthEast (swapNorthEast s) = s := by cases s <;> rfl

@[simp] private lemma stepBalance_swapNorthEast (s : DelannoyStep) :
    stepBalance (swapNorthEast s) = -stepBalance s := by cases s <;> rfl

private def listBalance (w : List DelannoyStep) : ℤ :=
  (w.count .north : ℤ) - (w.count .east : ℤ)

@[simp] private lemma listBalance_nil : listBalance [] = 0 := rfl

@[simp] private lemma listBalance_cons (s : DelannoyStep) (t : List DelannoyStep) :
    listBalance (s :: t) = stepBalance s + listBalance t := by
  cases s <;> simp [listBalance, stepBalance] <;> omega

private lemma isSubdiagonalPath_iff_forall_balance (w : List DelannoyStep) :
    IsSubdiagonalPath w ↔ ∀ u, u <+: w → 0 ≤ listBalance u := by
  rw [isSubdiagonalPath_iff_forall_prefix_count]
  refine forall_congr' fun u ↦ forall_congr' fun _ ↦ ?_
  simp only [listBalance]; omega

private def reflectUntil (target bal : ℤ) : List DelannoyStep → List DelannoyStep
  | [] => []
  | s :: t =>
    let bal' := bal + stepBalance s
    if bal' = target then swapNorthEast s :: t
    else swapNorthEast s :: reflectUntil target bal' t

private lemma reflectUntil_invol (target bal : ℤ) (w : List DelannoyStep) :
    reflectUntil (-target) (-bal) (reflectUntil target bal w) = w := by
  induction w generalizing bal with
  | nil => rfl
  | cons s t ih =>
    by_cases h1 : bal + stepBalance s = target
    · have h2 : -bal + stepBalance (swapNorthEast s) = -target := by
        rw [stepBalance_swapNorthEast]; linarith
      simp only [reflectUntil, h1, ↓reduceIte, h2, swapNorthEast_swapNorthEast]
    · have h2 : -bal + stepBalance (swapNorthEast s) ≠ -target := by
        rw [stepBalance_swapNorthEast]; intro heq; apply h1; linarith
      simp only [reflectUntil, h1, ↓reduceIte, h2, swapNorthEast_swapNorthEast,
        List.cons.injEq, true_and]
      have hbal : -bal + stepBalance (swapNorthEast s) = -(bal + stepBalance s) := by
        rw [stepBalance_swapNorthEast]; ring
      rw [hbal, ih]

private lemma reflectUntil_mem_northEast_iff (target bal : ℤ) (w : List DelannoyStep) :
    DelannoyStep.northEast ∈ reflectUntil target bal w ↔ DelannoyStep.northEast ∈ w := by
  induction w generalizing bal with
  | nil => simp [reflectUntil]
  | cons s t ih =>
    simp only [reflectUntil]
    split_ifs with h
    · cases s <;> simp [swapNorthEast]
    · cases s <;> simp [swapNorthEast, ih]

private lemma count_northEast_reflectUntil (target bal : ℤ) (w : List DelannoyStep) :
    (reflectUntil target bal w).count .northEast = w.count .northEast := by
  induction w generalizing bal with
  | nil => rfl
  | cons s t ih =>
    simp only [reflectUntil]
    split_ifs with h
    · cases s <;> simp [swapNorthEast]
    · cases s <;> simp [swapNorthEast, ih]

private lemma exists_prefix_balance_neg_one {w : List DelannoyStep} (h : ¬ IsSubdiagonalPath w) :
    ∃ u, u <+: w ∧ listBalance u = -1 := by
  rw [isSubdiagonalPath_iff_forall_balance] at h
  push Not at h
  rcases h with ⟨u, hu, hneg⟩
  induction u using List.reverseRecOn with
  | nil => simp at hneg
  | append_singleton p s ih =>
    by_cases hp : 0 ≤ listBalance p
    · refine ⟨p ++ [s], hu, ?_⟩
      have hstep : -1 ≤ stepBalance s := by cases s <;> decide
      have hs : listBalance (p ++ [s]) = listBalance p + stepBalance s := by
        simp [listBalance, List.count_append, stepBalance]; cases s <;> simp <;> omega
      rw [hs] at hneg ⊢; omega
    · exact ih (List.IsPrefix.trans ⟨[s], rfl⟩ hu) (lt_of_not_ge hp)

private lemma exists_prefix_balance_pos_one {w : List DelannoyStep} (hw : 1 ≤ listBalance w) :
    ∃ u, u <+: w ∧ listBalance u = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton p s ih =>
    by_cases hp : 1 ≤ listBalance p
    · rcases ih hp with ⟨u, hu, hub⟩
      exact ⟨u, List.IsPrefix.trans hu ⟨[s], rfl⟩, hub⟩
    · refine ⟨p ++ [s], List.prefix_rfl, ?_⟩
      have hstep : stepBalance s ≤ 1 := by cases s <;> decide
      have hs : listBalance (p ++ [s]) = listBalance p + stepBalance s := by
        simp [listBalance, List.count_append, stepBalance]; cases s <;> simp <;> omega
      rw [hs] at hw ⊢; omega

private lemma length_reflectUntil (target bal : ℤ) (w : List DelannoyStep) :
    (reflectUntil target bal w).length = w.length := by
  induction w generalizing bal with
  | nil => rfl
  | cons s t ih =>
    simp only [reflectUntil]
    split_ifs <;> simp [ih]

private lemma length_eq_count_delannoyStep' (w : List DelannoyStep) :
    w.length = w.count .north + w.count .east + w.count .northEast := by
  induction w with
  | nil => simp
  | cons s t ih =>
    cases s <;>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, ih] <;>
      omega

private lemma reflectUntil_spec (target bal : ℤ) (hneq : bal ≠ target) (w : List DelannoyStep)
    (hw : ∃ u, u <+: w ∧ bal + listBalance u = target) :
    listBalance (reflectUntil target bal w) = listBalance w + 2 * (bal - target) ∧
      ∃ u', u' <+: reflectUntil target bal w ∧ -bal + listBalance u' = -target := by
  induction w generalizing bal with
  | nil =>
    rcases hw with ⟨u, hu, heq⟩
    rw [List.prefix_nil.mp hu, listBalance_nil, add_zero] at heq
    exact (hneq heq).elim
  | cons s t ih =>
    simp only [reflectUntil]
    split_ifs with hhit
    · refine ⟨?_, [swapNorthEast s], List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, ?_⟩
      · simp only [listBalance_cons, stepBalance_swapNorthEast]
        linarith
      · simp only [listBalance_cons, listBalance_nil, add_zero, stepBalance_swapNorthEast]
        linarith
    · obtain ⟨u, hu, heq⟩ := hw
      cases u with
      | nil =>
        simp only [listBalance_nil, add_zero] at heq
        exact (hneq heq).elim
      | cons s' u₀ =>
        rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu₀⟩
        simp only [listBalance_cons] at heq
        have hrec := ih (bal + stepBalance s') hhit ⟨u₀, hu₀, by linarith⟩
        refine ⟨?_, ?_⟩
        · simp only [listBalance_cons, stepBalance_swapNorthEast, hrec.1]
          linarith
        · rcases hrec.2 with ⟨u', hu', hbal'⟩
          refine ⟨swapNorthEast s' :: u', List.cons_prefix_cons.mpr ⟨rfl, hu'⟩, ?_⟩
          simp only [listBalance_cons, stepBalance_swapNorthEast]
          linarith

private lemma reflectUntil_neg_one_mem {p q : ℕ} (hq : 1 ≤ q)
    {w : List DelannoyStep} (hw : w ∈ (delannoyPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v)) :
    reflectUntil (-1) 0 w ∈ delannoyPaths (p + 1) (q - 1) := by
  rcases Finset.mem_filter.mp hw with ⟨hwD, hnot⟩
  rcases mem_delannoyPaths.mp hwD with ⟨hx, hy⟩
  have hex := exists_prefix_balance_neg_one hnot
  have hex0 : ∃ u, u <+: w ∧ (0 : ℤ) + listBalance u = -1 := by
    rcases hex with ⟨u, hu, hu1⟩; exact ⟨u, hu, by linarith⟩
  have hspec := (reflectUntil_spec (-1) 0 (by decide) w hex0).1
  have hlen := length_reflectUntil (-1) 0 w
  have hNE := count_northEast_reflectUntil (-1) 0 w
  have hl1 := length_eq_count_delannoyStep' w
  have hl2 := length_eq_count_delannoyStep' (reflectUntil (-1) 0 w)
  simp only [listBalance] at hspec
  rw [mem_delannoyPaths]
  omega

private lemma reflectUntil_pos_one_mem {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    {w : List DelannoyStep} (hw : w ∈ delannoyPaths (p + 1) (q - 1)) :
    reflectUntil 1 0 w ∈ (delannoyPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v) := by
  rcases mem_delannoyPaths.mp hw with ⟨hx, hy⟩
  have hbalw : 1 ≤ listBalance w := by simp only [listBalance]; omega
  rcases exists_prefix_balance_pos_one hbalw with ⟨u, hu, hu1⟩
  have hex0 : ∃ u, u <+: w ∧ (0 : ℤ) + listBalance u = 1 := ⟨u, hu, by linarith⟩
  have hspec := reflectUntil_spec 1 0 (by decide) w hex0
  have hlen := length_reflectUntil 1 0 w
  have hNE := count_northEast_reflectUntil 1 0 w
  have hl1 := length_eq_count_delannoyStep' w
  have hl2 := length_eq_count_delannoyStep' (reflectUntil 1 0 w)
  simp only [listBalance] at hspec
  rw [Finset.mem_filter, mem_delannoyPaths]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [isSubdiagonalPath_iff_forall_balance]
  push Not
  rcases hspec.2 with ⟨u', hu', hbu'⟩
  simp only [listBalance] at hbu' ⊢
  exact ⟨u', hu', by omega⟩

private lemma card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x ↦ ¬ P x)).card = s.card := by
  classical
  have hd : Disjoint (s.filter P) (s.filter (fun x ↦ ¬ P x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter P ∪ s.filter (fun x ↦ ¬ P x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Reflection lower bound for Delannoy numbers: `D(p + 1, q - 1) ≤ D(p, q)` when `1 ≤ q ≤ p`. -/
theorem delannoyNumber_add_one_sub_one_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    PaperLib.Nat.delannoyNumber (p + 1) (q - 1) ≤ PaperLib.Nat.delannoyNumber p q := by
  rw [← card_delannoyPaths_eq_delannoyNumber, ← card_delannoyPaths_eq_delannoyNumber]
  have hbad :
      ((delannoyPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v)).card =
        (delannoyPaths (p + 1) (q - 1)).card := by
    refine Finset.card_bij' (fun w _ ↦ reflectUntil (-1) 0 w) (fun w _ ↦ reflectUntil 1 0 w)
      (fun w hw ↦ reflectUntil_neg_one_mem hq hw)
      (fun w hw ↦ reflectUntil_pos_one_mem hq hqp hw)
      (fun w _ ↦ by simpa using reflectUntil_invol (-1) 0 w)
      (fun w _ ↦ by simpa using reflectUntil_invol 1 0 w)
  rw [← hbad]
  exact Finset.card_filter_le _ _

/-- **Reflection principle for subdiagonal HVD (Delannoy) lattice paths**: for `1 ≤ q ≤ p`,
`R(p, q) = g(p, q) - g(p + 1, q - 1)`. -/
theorem card_subdiagDelannoyPaths_eq_sub {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (subdiagDelannoyPaths p q).card =
      PaperLib.Nat.delannoyNumber p q - PaperLib.Nat.delannoyNumber (p + 1) (q - 1) := by
  have hsplit := card_filter_add_card_filter_not' (delannoyPaths p q) IsSubdiagonalPath
  rw [← subdiagDelannoyPaths_def] at hsplit
  have hbad :
      ((delannoyPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v)).card =
        (delannoyPaths (p + 1) (q - 1)).card := by
    refine Finset.card_bij' (fun w _ ↦ reflectUntil (-1) 0 w) (fun w _ ↦ reflectUntil 1 0 w)
      (fun w hw ↦ reflectUntil_neg_one_mem hq hw)
      (fun w hw ↦ reflectUntil_pos_one_mem hq hqp hw)
      (fun w _ ↦ by simpa using reflectUntil_invol (-1) 0 w)
      (fun w _ ↦ by simpa using reflectUntil_invol 1 0 w)
  rw [hbad, card_delannoyPaths_eq_delannoyNumber, card_delannoyPaths_eq_delannoyNumber] at hsplit
  omega

/-- **Reflection principle for subdiagonal rectangular lattice paths**: for `1 ≤ q ≤ p`,
`C(p, q) = b(p, q) - b(p + 1, q - 1) = (p + q).choose q - (p + q).choose (q - 1)`. -/
theorem card_subdiagRectPaths_eq_sub {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (subdiagRectPaths p q).card = (p + q).choose q - (p + q).choose (q - 1) := by
  have hsplit := card_filter_add_card_filter_not' (rectPaths p q) IsSubdiagonalPath
  rw [← subdiagRectPaths_def] at hsplit
  have hbad :
      ((rectPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v)).card =
        (rectPaths (p + 1) (q - 1)).card := by
    refine Finset.card_bij' (fun w _ ↦ reflectUntil (-1) 0 w) (fun w _ ↦ reflectUntil 1 0 w)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      (fun w _ ↦ by simpa using reflectUntil_invol (-1) 0 w)
      (fun w _ ↦ by simpa using reflectUntil_invol 1 0 w)
    · rcases Finset.mem_filter.mp hw with ⟨hwR, hnot⟩
      have hwD : w ∈ (delannoyPaths p q).filter (fun v ↦ ¬ IsSubdiagonalPath v) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwR).1, hnot⟩
      have hm := reflectUntil_neg_one_mem hq hwD
      have hNE : DelannoyStep.northEast ∉ reflectUntil (-1) 0 w := by
        rw [reflectUntil_mem_northEast_iff]
        exact (Finset.mem_filter.mp hwR).2
      exact Finset.mem_filter.mpr ⟨hm, hNE⟩
    · have hwD := (Finset.mem_filter.mp hw).1
      have hm := reflectUntil_pos_one_mem hq hqp hwD
      rcases Finset.mem_filter.mp hm with ⟨hmD, hnot⟩
      have hNE : DelannoyStep.northEast ∉ reflectUntil 1 0 w := by
        rw [reflectUntil_mem_northEast_iff]
        exact (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmD, hNE⟩, hnot⟩
  rw [hbad, card_rectPaths_eq_choose, card_rectPaths_eq_choose,
    show p + 1 + (q - 1) = p + q by omega] at hsplit
  omega

/-- Cleared-denominator ballot formula for subdiagonal rectangular lattice paths:
`(p + 1) * C(p, q) = (p - q + 1) * (p + q).choose q` for all `q ≤ p`. -/
theorem succ_mul_card_subdiagRectPaths {p q : ℕ} (hqp : q ≤ p) :
    (p + 1) * (subdiagRectPaths p q).card = (p - q + 1) * (p + q).choose q := by
  cases q with
  | zero => simp
  | succ q' =>
    have hq1 : 1 ≤ q' + 1 := Nat.succ_pos q'
    rw [card_subdiagRectPaths_eq_sub hq1 hqp, Nat.add_sub_cancel]
    have hle : (p + (q' + 1)).choose q' ≤ (p + (q' + 1)).choose (q' + 1) := by
      have hmul := Nat.choose_succ_right_eq (p + (q' + 1)) q'
      have hle' : q' + 1 ≤ p + (q' + 1) - q' := by omega
      nlinarith
    have hmul : (q' + 1) * (p + (q' + 1)).choose (q' + 1) =
        (p + 1) * (p + (q' + 1)).choose q' := by
      have h := Nat.choose_succ_right_eq (p + (q' + 1)) q'
      rw [show p + (q' + 1) - q' = p + 1 by omega] at h
      linarith
    zify [hle, hqp]
    have hmulZ : ((q' : ℤ) + 1) * ((p + (q' + 1)).choose (q' + 1) : ℤ) =
        ((p : ℤ) + 1) * ((p + (q' + 1)).choose q' : ℤ) := by
      exact_mod_cast hmul
    nlinarith

/-- Exact rational ballot formula for subdiagonal rectangular lattice paths:
`C(p, q) = ((p - q + 1) / (p + 1)) * (p + q).choose q` for all `q ≤ p`. -/
theorem cast_card_subdiagRectPaths_eq {p q : ℕ} (hqp : q ≤ p) :
    ((subdiagRectPaths p q).card : ℚ) =
      ((p : ℚ) - q + 1) / (p + 1) * ((p + q).choose q : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (succ_mul_card_subdiagRectPaths hqp)
  push_cast [Nat.cast_sub hqp] at h
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hp1, mul_comm, h]

/-- Diagonal subdiagonal rectangular lattice paths from `(0, 0)` to `(n, n)` are counted by the
`n`-th Catalan number `catalan n`. -/
theorem card_subdiagRectPaths_diag (n : ℕ) : (subdiagRectPaths n n).card = catalan n := by
  have h1 := succ_mul_card_subdiagRectPaths (le_refl n)
  rw [Nat.sub_self, zero_add, one_mul, ← two_mul] at h1
  have h2 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (h1.trans h2.symm)

private lemma choose_le_choose_pred {a b : ℕ} (hb : 1 ≤ b) (hba : 2 * b ≤ a + 1) :
    a.choose (b - 1) ≤ a.choose b := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [Nat.succ_sub_one]
    have h := Nat.choose_succ_right_eq a b'
    have hle : b' + 1 ≤ a - b' := by omega
    nlinarith

/-- Pascal recurrence for subdiagonal rectangular lattice paths (`1 ≤ q ≤ p`). -/
theorem card_subdiagRectPaths_succ_succ {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (subdiagRectPaths p q).card =
      (subdiagRectPaths (p - 1) q).card + (subdiagRectPaths p (q - 1)).card := by
  by_cases hlt : q < p
  · cases p with
    | zero => omega
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        simp only [Nat.succ_sub_one]
        rw [card_subdiagRectPaths_eq_sub (Nat.succ_pos q') hqp,
          card_subdiagRectPaths_eq_sub (Nat.succ_pos q') (by omega : q' + 1 ≤ p')]
        cases q' with
        | zero =>
          simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right,
            card_subdiagRectPaths_zero_right]
          omega
        | succ q'' =>
          rw [card_subdiagRectPaths_eq_sub (Nat.succ_pos q'') (by omega : q'' + 1 ≤ p' + 1)]
          simp only [Nat.succ_sub_one]
          have hle1 : (p' + 1 + (q'' + 1 + 1)).choose (q'' + 1) ≤
              (p' + 1 + (q'' + 1 + 1)).choose (q'' + 1 + 1) := by
            have h := choose_le_choose_pred (by omega : 1 ≤ q'' + 1 + 1)
              (by omega : 2 * (q'' + 1 + 1) ≤ p' + 1 + (q'' + 1 + 1) + 1)
            simpa using h
          have hle2 : (p' + (q'' + 1 + 1)).choose (q'' + 1) ≤
              (p' + (q'' + 1 + 1)).choose (q'' + 1 + 1) := by
            have h := choose_le_choose_pred (by omega : 1 ≤ q'' + 1 + 1)
              (by omega : 2 * (q'' + 1 + 1) ≤ p' + (q'' + 1 + 1) + 1)
            simpa using h
          have hle3 : (p' + 1 + (q'' + 1)).choose q'' ≤
              (p' + 1 + (q'' + 1)).choose (q'' + 1) := by
            have h := choose_le_choose_pred (by omega : 1 ≤ q'' + 1)
              (by omega : 2 * (q'' + 1) ≤ p' + 1 + (q'' + 1) + 1)
            simpa using h
          have hp1 : (p' + 1 + (q'' + 1 + 1)).choose (q'' + 1 + 1) =
              (p' + (q'' + 1 + 1)).choose (q'' + 1 + 1) +
                (p' + 1 + (q'' + 1)).choose (q'' + 1) := by
            rw [show p' + 1 + (q'' + 1 + 1) = (p' + 1 + (q'' + 1)) + 1 by omega,
              show p' + (q'' + 1 + 1) = p' + 1 + (q'' + 1) by omega, Nat.choose_succ_succ]
            simp only [Nat.succ_eq_add_one]
            omega
          have hp2 : (p' + 1 + (q'' + 1 + 1)).choose (q'' + 1) =
              (p' + (q'' + 1 + 1)).choose (q'' + 1) + (p' + 1 + (q'' + 1)).choose q'' := by
            rw [show p' + 1 + (q'' + 1 + 1) = (p' + 1 + (q'' + 1)) + 1 by omega,
              show p' + (q'' + 1 + 1) = p' + 1 + (q'' + 1) by omega, Nat.choose_succ_succ]
            simp only [Nat.succ_eq_add_one]
            omega
          simp only [Nat.succ_eq_add_one] at hle1 hle2 hle3 ⊢
          omega
  · have heq : q = p := le_antisymm hqp (not_lt.mp hlt)
    subst heq
    rw [subdiagRectPaths_eq_empty_of_lt (by omega : q - 1 < q), Finset.card_empty, zero_add]
    have h1 := succ_mul_card_subdiagRectPaths (le_refl q)
    have h2 := succ_mul_card_subdiagRectPaths (Nat.sub_le q 1)
    have hsub : q - (q - 1) + 1 = 2 := by omega
    rw [Nat.sub_self, zero_add, one_mul] at h1
    rw [hsub] at h2
    have hch : 2 * (q + (q - 1)).choose (q - 1) = (q + q).choose q := by
      cases q with
      | zero => omega
      | succ q' =>
        rw [Nat.succ_sub_one]
        have h := Nat.choose_succ_succ (q' + 1 + q') q'
        simp only [Nat.succ_eq_add_one] at h
        rw [show q' + 1 + q' + 1 = (q' + 1) + (q' + 1) by omega] at h
        have hsym : (q' + 1 + q').choose (q' + 1) = (q' + 1 + q').choose q' := by
          rw [← Nat.choose_symm (by omega : q' ≤ q' + 1 + q')]
          congr 1; omega
        omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (by linarith)

/-- Column-sum (hockey-stick) identity for subdiagonal rectangular lattice paths:
`C(p + 1, q) = ∑ k ≤ q, C(p, k)` for `q ≤ p + 1`. -/
theorem card_subdiagRectPaths_succ_left {p q : ℕ} (hq : q ≤ p + 1) :
    (subdiagRectPaths (p + 1) q).card =
      ∑ k ∈ Finset.range (q + 1), (subdiagRectPaths p k).card := by
  induction q with
  | zero => simp
  | succ q' ih =>
    rw [Finset.sum_range_succ, ← ih (by omega),
      card_subdiagRectPaths_succ_succ (Nat.succ_pos q') hq, Nat.add_sub_cancel,
      Nat.succ_sub_one, add_comm]

/-! ### Subdiagonal Delannoy recurrences -/

private lemma card_subdiagDelannoyPaths_eq_sum_sub_aux {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (subdiagDelannoyPaths (p + 1) q).card +
      (subdiagDelannoyPaths p (q + 1)).card +
      (subdiagDelannoyPaths p q).card =
      (subdiagDelannoyPaths (p + 1) (q + 1)).card := by
  have hq1 : q + 1 ≤ p + 1 := by omega
  have h1 := card_subdiagDelannoyPaths_eq_sub hq hqp
  have h2 := card_subdiagDelannoyPaths_eq_sub (by omega : 1 ≤ q + 1) hq1
  by_cases hlt : q < p
  · have h3 := card_subdiagDelannoyPaths_eq_sub (by omega : 1 ≤ q + 1) (show q + 1 ≤ p by omega)
    have h4 := card_subdiagDelannoyPaths_eq_sub hq (show q ≤ p + 1 by omega)
    have hle1 := delannoyNumber_add_one_sub_one_le hq hqp
    have hle2 := delannoyNumber_add_one_sub_one_le (by omega : 1 ≤ q + 1) hq1
    have hle3 := delannoyNumber_add_one_sub_one_le (by omega : 1 ≤ q + 1)
      (show q + 1 ≤ p by omega)
    have hle4 := delannoyNumber_add_one_sub_one_le hq (show q ≤ p + 1 by omega)
    have hd1 := PaperLib.Nat.delannoyNumber_succ_succ p q
    have hd2 : PaperLib.Nat.delannoyNumber (p + 1 + 1) q =
        PaperLib.Nat.delannoyNumber (p + 1 + 1) (q - 1) + PaperLib.Nat.delannoyNumber (p + 1) q +
          PaperLib.Nat.delannoyNumber (p + 1) (q - 1) := by
      have h := PaperLib.Nat.delannoyNumber_succ_succ (p + 1) (q - 1)
      rwa [Nat.sub_add_cancel hq] at h
    rw [h1, h2, h3, h4]
    simp only [Nat.add_sub_cancel] at h2 h3 hle2 hle3 ⊢
    omega
  · have heq : q = p := le_antisymm hqp (not_lt.mp hlt)
    subst heq
    rw [subdiagDelannoyPaths_eq_empty_of_lt (Nat.lt_succ_self q), Finset.card_empty]
    have h4 := card_subdiagDelannoyPaths_eq_sub hq (show q ≤ q + 1 by omega)
    have hle1 := delannoyNumber_add_one_sub_one_le hq (le_refl q)
    have hle2 := delannoyNumber_add_one_sub_one_le (by omega : 1 ≤ q + 1) (le_refl (q + 1))
    have hle4 := delannoyNumber_add_one_sub_one_le hq (show q ≤ q + 1 by omega)
    have hd1 := PaperLib.Nat.delannoyNumber_succ_succ q q
    have hd2 : PaperLib.Nat.delannoyNumber (q + 1 + 1) q =
        PaperLib.Nat.delannoyNumber (q + 1 + 1) (q - 1) + PaperLib.Nat.delannoyNumber (q + 1) q +
          PaperLib.Nat.delannoyNumber (q + 1) (q - 1) := by
      have h := PaperLib.Nat.delannoyNumber_succ_succ (q + 1) (q - 1)
      rwa [Nat.sub_add_cancel hq] at h
    have hsym : PaperLib.Nat.delannoyNumber q (q + 1) = PaperLib.Nat.delannoyNumber (q + 1) q :=
      PaperLib.Nat.delannoyNumber_comm q (q + 1)
    rw [h1, h2, h4]
    simp only [Nat.add_sub_cancel] at h2 hle2 ⊢
    omega

/-- Three-term Pascal-type recurrence for subdiagonal Delannoy paths (`1 ≤ q ≤ p`):
`R(p, q) = R(p - 1, q - 1) + R(p - 1, q) + R(p, q - 1)`. -/
theorem card_subdiagDelannoyPaths_succ_succ {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (subdiagDelannoyPaths p q).card =
      (subdiagDelannoyPaths (p - 1) (q - 1)).card +
        (subdiagDelannoyPaths (p - 1) q).card +
        (subdiagDelannoyPaths p (q - 1)).card := by
  cases p with
  | zero => omega
  | succ p' =>
    cases q with
    | zero => omega
    | succ q' =>
      simp only [Nat.succ_sub_one]
      cases q' with
      | zero =>
        by_cases hp0 : p' = 0
        · subst hp0
          rw [subdiagDelannoyPaths_eq_empty_of_lt (by omega : 0 < 1), Finset.card_empty]
          have h1 := card_subdiagDelannoyPaths_eq_sub (le_refl 1) (le_refl 1)
          simp only [Nat.sub_self, PaperLib.Nat.delannoyNumber_zero_right,
            PaperLib.Nat.delannoyNumber_one_right, mul_one, Nat.reduceAdd, Nat.reduceSub] at h1
          rw [h1, card_subdiagDelannoyPaths_zero_right, card_subdiagDelannoyPaths_zero_right]
        · have hp1 : 1 ≤ p' := Nat.one_le_iff_ne_zero.mpr hp0
          have h1 := card_subdiagDelannoyPaths_eq_sub (le_refl 1) (show 1 ≤ p' + 1 by omega)
          have h2 := card_subdiagDelannoyPaths_eq_sub (le_refl 1) hp1
          simp only [Nat.sub_self, PaperLib.Nat.delannoyNumber_zero_right,
            PaperLib.Nat.delannoyNumber_one_right] at h1 h2
          rw [h1, h2, card_subdiagDelannoyPaths_zero_right, card_subdiagDelannoyPaths_zero_right]
          omega
      | succ q'' =>
        have h := card_subdiagDelannoyPaths_eq_sum_sub_aux (by omega : 1 ≤ q'' + 1)
          (by omega : q'' + 1 ≤ p')
        omega

/-- Diagonal step-reduction for subdiagonal Delannoy paths (`1 ≤ n`):
`R(n, n) = R(n - 1, n - 1) + R(n, n - 1)`. -/
theorem card_subdiagDelannoyPaths_diag_succ {n : ℕ} (hn : 1 ≤ n) :
    (subdiagDelannoyPaths n n).card =
      (subdiagDelannoyPaths (n - 1) (n - 1)).card +
        (subdiagDelannoyPaths n (n - 1)).card := by
  have h := card_subdiagDelannoyPaths_succ_succ hn (le_refl n)
  rw [subdiagDelannoyPaths_eq_empty_of_lt (by omega : n - 1 < n), Finset.card_empty, add_zero] at h
  exact h

/-- Column-sum recurrence for strictly subdiagonal Delannoy paths (`q < p`):
`R(p, q) = 2 * ∑ i < q, R(p - 1, i) + R(p - 1, q)`. -/
theorem card_subdiagDelannoyPaths_eq_two_mul_sum_add {p q : ℕ} (hqp : q < p) :
    (subdiagDelannoyPaths p q).card =
      2 * (∑ i ∈ Finset.range q, (subdiagDelannoyPaths (p - 1) i).card) +
        (subdiagDelannoyPaths (p - 1) q).card := by
  induction q with
  | zero => simp
  | succ q' ih =>
    have hrec := card_subdiagDelannoyPaths_succ_succ (by omega : 1 ≤ q' + 1) hqp.le
    rw [Nat.add_sub_cancel] at hrec
    rw [hrec, ih (by omega), Finset.sum_range_succ]
    omega

/-- Column-sum identity for diagonal subdiagonal Delannoy paths (`1 ≤ n`):
`R(n, n) = 2 * ∑ i < n, R(n - 1, i)`. -/
theorem card_subdiagDelannoyPaths_diag_eq_two_mul_sum {n : ℕ} (hn : 1 ≤ n) :
    (subdiagDelannoyPaths n n).card =
      2 * ∑ i ∈ Finset.range n, (subdiagDelannoyPaths (n - 1) i).card := by
  cases n with
  | zero => omega
  | succ m =>
    rw [card_subdiagDelannoyPaths_diag_succ (Nat.succ_pos m), Nat.succ_sub_one,
      card_subdiagDelannoyPaths_eq_two_mul_sum_add (Nat.lt_succ_self m),
      Nat.succ_sub_one, Finset.sum_range_succ]
    omega

end Combinatorics

end

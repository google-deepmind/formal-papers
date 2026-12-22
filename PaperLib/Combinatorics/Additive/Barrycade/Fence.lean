module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Brick Fences, Skewed Boundaries, and Safe Concatenation

Fragmentary barrycade and corral configurations (`BrickFence`), breakfree partial sums,
boundary skewness (`IsLeftSkewed`, `IsRightSkewed`, `IsSkewed`), and basic breakfree-preserving
fence operations (`shiftBy`, `rotate`, `monoFence`, `concat`, `safeConcat`, `monoRangeFence`).

## Main declarations

- `PaperLib.Combinatorics.BrickFence`: a height-`h` brick fence storing integer shifts and lists
  of natural brick widths per row, with `rowSum`, `rightBoundary`, `rowPartialSums`, and
  `allPartialSums`.
- `PaperLib.Combinatorics.BrickFence.IsPosBricks`,
  `PaperLib.Combinatorics.BrickFence.IsDistinctBricks`,
  `PaperLib.Combinatorics.BrickFence.IsBricksLe`,
  `PaperLib.Combinatorics.BrickFence.IsProperFence`: brick width invariants.
- `PaperLib.Combinatorics.BrickFence.IsBreakfree`: pairwise distinctness of all partial sums across
  rows.
- `PaperLib.Combinatorics.BrickFence.IsLeftSkewed`,
  `PaperLib.Combinatorics.BrickFence.IsRightSkewed`,
  `PaperLib.Combinatorics.BrickFence.IsSkewed`: consecutive boundary-offset conditions.
- `PaperLib.Combinatorics.BrickFence.shiftBy`, `PaperLib.Combinatorics.BrickFence.rotate`,
  `PaperLib.Combinatorics.BrickFence.monoFence`, `PaperLib.Combinatorics.BrickFence.concat`,
  `PaperLib.Combinatorics.BrickFence.safeConcat`,
  `PaperLib.Combinatorics.BrickFence.monoRangeFence`: fence combinators preserving breakfreeness
  (`isBreakfree_shiftBy`, `isBreakfree_rotate`, `isBreakfree_monoFence`, `isBreakfree_safeConcat`,
  `isBreakfree_monoRangeFence`).

## References

* Jakub Binięda, Michał Dębski, Grzegorz Gutowski, Mateusz Milewski, *How to Construct High
  Barrycades*, arXiv:2609.24373 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Integer Prefix-Scan Helpers -/

section ScanHelpers

/-- Cumulative integer partial sums of a brick list `xs` starting at `a`. -/
@[expose]
def intScanl (a : ℤ) (xs : List ℕ) : List ℤ :=
  List.scanl (fun (acc : ℤ) (x : ℕ) ↦ acc + x) a xs

lemma intScanl_def (a : ℤ) (xs : List ℕ) :
    intScanl a xs = List.scanl (fun (acc : ℤ) (x : ℕ) ↦ acc + x) a xs := rfl

@[simp]
lemma intScanl_nil (a : ℤ) : intScanl a [] = [a] := by
  rw [intScanl, List.scanl_nil]

@[simp]
lemma intScanl_cons (a : ℤ) (x : ℕ) (xs : List ℕ) :
    intScanl a (x :: xs) = a :: intScanl (a + x) xs := by
  rw [intScanl_def, List.scanl_cons, ← intScanl_def]

lemma intScanl_ne_nil (a : ℤ) (xs : List ℕ) : intScanl a xs ≠ [] := by
  cases xs <;> simp

@[simp, grind =]
lemma length_intScanl (a : ℤ) (xs : List ℕ) : (intScanl a xs).length = xs.length + 1 := by
  rw [intScanl, List.length_scanl]

lemma head_intScanl (a : ℤ) (xs : List ℕ) :
    (intScanl a xs).head (intScanl_ne_nil a xs) = a := by
  cases xs <;> simp

lemma getLast_intScanl (a : ℤ) (xs : List ℕ) :
    (intScanl a xs).getLast (intScanl_ne_nil a xs) = a + (xs.sum : ℤ) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have hcons : (intScanl a (x :: xs)).getLast (intScanl_ne_nil a (x :: xs)) =
        (a :: intScanl (a + x) xs).getLast (List.cons_ne_nil _ _) := by
      simp only [intScanl_cons]
    rw [hcons, List.getLast_cons (intScanl_ne_nil (a + x) xs), ih, List.sum_cons]
    push_cast
    ring

lemma intScanl_append (a : ℤ) (xs ys : List ℕ) :
    intScanl a (xs ++ ys) = intScanl a xs ++ (intScanl (a + (xs.sum : ℤ)) ys).tail := by
  induction xs generalizing a with
  | nil =>
    cases ys <;> simp
  | cons x xs ih =>
    rw [List.cons_append, intScanl_cons, intScanl_cons, List.cons_append, ih, List.sum_cons]
    simp only [Nat.cast_add, add_assoc]

lemma intScanl_map_add (a c : ℤ) (xs : List ℕ) :
    intScanl (a + c) xs = (intScanl a xs).map (· + c) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [intScanl_cons, List.map_cons]
    congr 1
    have h := ih (a + (x : ℤ))
    rwa [show a + (x : ℤ) + c = a + c + (x : ℤ) by omega] at h

lemma mem_intScanl_bounds (a : ℤ) (xs : List ℕ) {s : ℤ} (hs : s ∈ intScanl a xs) :
    a ≤ s ∧ s ≤ a + (xs.sum : ℤ) := by
  induction xs generalizing a with
  | nil =>
    simp only [intScanl_nil, List.mem_singleton] at hs
    subst hs
    simp
  | cons x xs ih =>
    rw [intScanl_cons, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · simp only [List.sum_cons, Nat.cast_add]
      omega
    · obtain ⟨h1, h2⟩ := ih (a + (x : ℤ)) hmem
      simp only [List.sum_cons, Nat.cast_add]
      omega

lemma getElem_intScanl (a : ℤ) (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    (intScanl a xs)[k]'(by rw [length_intScanl]; omega) =
      a + (TauCeti.prefixSum k (fun t : Fin xs.length ↦ xs[t.val]) : ℤ) := by
  induction xs generalizing a k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k ≤ xs.length := by simp at hk; omega
      simp only [intScanl_cons, List.getElem_cons_succ]
      rw [ih (a + (x : ℤ)) k hk']
      have hpre : TauCeti.prefixSum (k +
        1) (fun t : Fin (x :: xs).length ↦ ((x :: xs)[t.val] : ℤ)) =
          (x : ℤ) + TauCeti.prefixSum k (fun t : Fin xs.length ↦ (xs[t.val] : ℤ)) := by
        rw [TauCeti.prefixSum_eq_sum_castLE (by simp; omega),
          TauCeti.prefixSum_eq_sum_castLE hk', Fin.sum_univ_succ]
        simp [Fin.castLE]
      rw [hpre]
      ring

end ScanHelpers

/-! ### 2. Brick Fences and Invariants -/

/-- A fragmentary brick configuration of height `h`, storing the left shift `shift i : ℤ` and
the list of brick widths `bricks i : List ℕ` for each row `i : Fin h`. -/
@[ext]
structure BrickFence (h : ℕ) where
  /-- Left boundary shift `τ_i` of row `i`. -/
  shift : Fin h → ℤ
  /-- Ordered list of brick widths `[x_1, ..., x_j]` in row `i`. -/
  bricks : Fin h → List ℕ

namespace BrickFence

section Basic

variable {h : ℕ} (F : BrickFence h)

/-- The total brick width in row `i`. -/
@[expose]
def rowSum (i : Fin h) : ℕ := (F.bricks i).sum

lemma rowSum_def (i : Fin h) : F.rowSum i = (F.bricks i).sum := rfl

/-- The right boundary coordinate `υ_i = τ_i + ∑ x` of row `i`. -/
@[expose]
def rightBoundary (i : Fin h) : ℤ := F.shift i + (F.rowSum i : ℤ)

lemma rightBoundary_def (i : Fin h) : F.rightBoundary i = F.shift i + (F.rowSum i : ℤ) := rfl

/-- The list of `j + 1` partial sums `[τ_i, τ_i + x_1, ..., υ_i]` generated by row `i`. -/
@[expose]
def rowPartialSums (i : Fin h) : List ℤ := intScanl (F.shift i) (F.bricks i)

lemma rowPartialSums_def (i : Fin h) :
    F.rowPartialSums i = intScanl (F.shift i) (F.bricks i) := rfl

@[simp, grind =]
lemma length_rowPartialSums (i : Fin h) :
    (F.rowPartialSums i).length = (F.bricks i).length + 1 :=
  length_intScanl (F.shift i) (F.bricks i)

lemma rowPartialSums_ne_nil (i : Fin h) : F.rowPartialSums i ≠ [] :=
  intScanl_ne_nil (F.shift i) (F.bricks i)

@[simp]
lemma head_rowPartialSums (i : Fin h) :
    (F.rowPartialSums i).head (F.rowPartialSums_ne_nil i) = F.shift i :=
  head_intScanl (F.shift i) (F.bricks i)

@[simp]
lemma getLast_rowPartialSums (i : Fin h) :
    (F.rowPartialSums i).getLast (F.rowPartialSums_ne_nil i) = F.rightBoundary i :=
  getLast_intScanl (F.shift i) (F.bricks i)

lemma shift_mem_rowPartialSums (i : Fin h) : F.shift i ∈ F.rowPartialSums i := by
  rw [← F.head_rowPartialSums i]
  exact List.head_mem (F.rowPartialSums_ne_nil i)

lemma rightBoundary_mem_rowPartialSums (i : Fin h) :
    F.rightBoundary i ∈ F.rowPartialSums i := by
  rw [← F.getLast_rowPartialSums i]
  exact List.getLast_mem (F.rowPartialSums_ne_nil i)

lemma getElem_rowPartialSums (i : Fin h) {k : ℕ} (hk : k ≤ (F.bricks i).length) :
    (F.rowPartialSums i)[k]'(by rw [F.length_rowPartialSums]; omega) =
      F.shift i +
        (TauCeti.prefixSum k (fun t : Fin (F.bricks i).length ↦ (F.bricks i)[t.val]) : ℤ) :=
  getElem_intScanl (F.shift i) (F.bricks i) k hk

/-- The concatenated list of all partial sums generated across all rows `0, ..., h - 1`. -/
@[expose]
def allPartialSums : List ℤ := (List.finRange h).flatMap F.rowPartialSums

lemma allPartialSums_def : F.allPartialSums = (List.finRange h).flatMap F.rowPartialSums := rfl

lemma mem_allPartialSums_iff {s : ℤ} :
    s ∈ F.allPartialSums ↔ ∃ i : Fin h, s ∈ F.rowPartialSums i := by
  simp [allPartialSums]

/-- Every brick in `F` has positive width. -/
@[expose]
def IsPosBricks : Prop := ∀ i b, b ∈ F.bricks i → 0 < b

lemma isPosBricks_def : F.IsPosBricks = ∀ i b, b ∈ F.bricks i → 0 < b := rfl

@[grind =]
lemma isPosBricks_iff : F.IsPosBricks ↔ ∀ i b, b ∈ F.bricks i → 0 < b := Iff.rfl

/-- Every row of `F` contains distinct brick widths. -/
@[expose]
def IsDistinctBricks : Prop := ∀ i, (F.bricks i).Nodup

lemma isDistinctBricks_def : F.IsDistinctBricks = ∀ i, (F.bricks i).Nodup := rfl

@[grind =]
lemma isDistinctBricks_iff : F.IsDistinctBricks ↔ ∀ i, (F.bricks i).Nodup := Iff.rfl

/-- Every brick width in `F` is at most `n`. -/
@[expose]
def IsBricksLe (n : ℕ) : Prop := ∀ i b, b ∈ F.bricks i → b ≤ n

lemma isBricksLe_def (n : ℕ) : F.IsBricksLe n = ∀ i b, b ∈ F.bricks i → b ≤ n := rfl

@[grind =]
lemma isBricksLe_iff (n : ℕ) : F.IsBricksLe n ↔ ∀ i b, b ∈ F.bricks i → b ≤ n := Iff.rfl

/-- A fence `F` is a proper partial solution of order `n` if every row uses distinct integers
from `{1, ..., n}`. -/
@[expose]
def IsProperFence (n : ℕ) : Prop := F.IsPosBricks ∧ F.IsDistinctBricks ∧ F.IsBricksLe n

lemma isProperFence_def (n : ℕ) :
    F.IsProperFence n = (F.IsPosBricks ∧ F.IsDistinctBricks ∧ F.IsBricksLe n) := rfl

@[grind =]
lemma isProperFence_iff (n : ℕ) :
    F.IsProperFence n ↔ F.IsPosBricks ∧ F.IsDistinctBricks ∧ F.IsBricksLe n := Iff.rfl

/-- A fence is breakfree if all partial sums generated across all rows are pairwise distinct. -/
@[expose]
def IsBreakfree : Prop := F.allPartialSums.Nodup

lemma isBreakfree_def : F.IsBreakfree = F.allPartialSums.Nodup := rfl

@[grind =]
lemma isBreakfree_iff : F.IsBreakfree ↔ F.allPartialSums.Nodup := Iff.rfl

/-- Characterization of `IsBreakfree` in terms of row-wise distinctness and cross-row
disjointness. -/
theorem isBreakfree_iff_pairwise :
    F.IsBreakfree ↔
      (∀ i, (F.rowPartialSums i).Nodup) ∧
        (List.finRange h).Pairwise
          (fun i₁ i₂ ↦ List.Disjoint (F.rowPartialSums i₁) (F.rowPartialSums i₂)) := by
  rw [IsBreakfree, allPartialSums, List.nodup_flatMap]
  constructor
  · intro ⟨hrow, hpair⟩
    exact ⟨fun i ↦ hrow i (List.mem_finRange i), hpair⟩
  · intro ⟨hrow, hpair⟩
    exact ⟨fun i _ ↦ hrow i, hpair⟩

private lemma pairwise_finRange_disjoint_iff {L : Fin h → List ℤ} :
    (List.finRange h).Pairwise (fun i₁ i₂ ↦ List.Disjoint (L i₁) (L i₂)) ↔
      ∀ {i₁ i₂}, i₁ ≠ i₂ → List.Disjoint (L i₁) (L i₂) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro hp i₁ i₂ hne
    have hne' : i₁.val ≠ i₂.val := fun hval ↦ hne (Fin.ext hval)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · simpa using hp i₁.val i₂.val (by simp) (by simp) hlt
    · exact List.disjoint_comm.mp (by simpa using hp i₂.val i₁.val (by simp) (by simp) hlt)
  · intro h i j hi hj hij
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange]
    exact h (Fin.ne_of_lt hij)

/-- Row-wise and cross-row characterization of `IsBreakfree`. -/
theorem isBreakfree_iff_forall :
    F.IsBreakfree ↔
      (∀ i, (F.rowPartialSums i).Nodup) ∧
        (∀ {i₁ i₂}, i₁ ≠ i₂ → List.Disjoint (F.rowPartialSums i₁) (F.rowPartialSums i₂)) := by
  rw [F.isBreakfree_iff_pairwise, pairwise_finRange_disjoint_iff]

/-- Equivalence between `IsBreakfree` and injectivity of the indexed partial-sum map
`(i, k) ↦ (F.rowPartialSums i)[k]`. -/
theorem isBreakfree_iff_inj :
    F.IsBreakfree ↔
      Function.Injective (fun p : Σ i : Fin h, Fin (F.bricks i).length.succ ↦
        (F.rowPartialSums p.1)[p.2.val]'(by rw [F.length_rowPartialSums]; exact p.2.isLt)) := by
  rw [F.isBreakfree_iff_forall]
  constructor
  · intro ⟨hrow, hdisj⟩ ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    dsimp only at heq
    have hmem₁ : (F.rowPartialSums i₁)[k₁.val]'(by rw [F.length_rowPartialSums]; exact k₁.isLt) ∈
        F.rowPartialSums i₁ := List.getElem_mem _
    have hmem₂ : (F.rowPartialSums i₂)[k₂.val]'(by rw [F.length_rowPartialSums]; exact k₂.isLt) ∈
        F.rowPartialSums i₂ := List.getElem_mem _
    have hi : i₁ = i₂ := by
      by_contra hne
      rw [heq] at hmem₁
      exact hdisj hne hmem₁ hmem₂
    subst hi
    have hk : k₁ = k₂ := by
      apply Fin.ext
      have hidx := (List.nodup_iff_injective_getElem.mp (hrow i₁))
        (a₁ := ⟨k₁.val, by rw [F.length_rowPartialSums]; exact k₁.isLt⟩)
        (a₂ := ⟨k₂.val, by rw [F.length_rowPartialSums]; exact k₂.isLt⟩) heq
      exact Fin.mk.inj hidx
    subst hk
    rfl
  · intro hinj
    refine ⟨fun i ↦ List.nodup_iff_injective_getElem.mpr fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq ↦ ?_, ?_⟩
    · have hk' : (⟨i, ⟨k₁, by rw [F.length_rowPartialSums] at hk₁; exact hk₁⟩⟩ :
          Σ r : Fin h, Fin (F.bricks r).length.succ) =
          ⟨i, ⟨k₂, by rw [F.length_rowPartialSums] at hk₂; exact hk₂⟩⟩ :=
        hinj (by simpa using heq)
      have hj := eq_of_heq (Sigma.ext_iff.mp hk').2
      exact Fin.ext (Fin.mk.inj hj)
    · intro i₁ i₂ hne x hx₁ hx₂
      rw [List.mem_iff_getElem] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, hk₁, rfl⟩
      rcases hx₂ with ⟨k₂, hk₂, hkx⟩
      have hinjEq := hinj
        (a₁ := ⟨i₁, ⟨k₁, by rw [F.length_rowPartialSums] at hk₁; exact hk₁⟩⟩)
        (a₂ := ⟨i₂, ⟨k₂, by rw [F.length_rowPartialSums] at hk₂; exact hk₂⟩⟩)
        (by simpa using hkx.symm)
      exact hne (congrArg Sigma.fst hinjEq)

lemma IsBreakfree.nodup_rowPartialSums {F : BrickFence h} (hbf : F.IsBreakfree) (i : Fin h) :
    (F.rowPartialSums i).Nodup :=
  (F.isBreakfree_iff_forall.mp hbf).1 i

lemma IsBreakfree.disjoint_rowPartialSums {F : BrickFence h} (hbf : F.IsBreakfree)
    {i₁ i₂ : Fin h} (hne : i₁ ≠ i₂) :
    List.Disjoint (F.rowPartialSums i₁) (F.rowPartialSums i₂) :=
  (F.isBreakfree_iff_forall.mp hbf).2 hne

lemma IsBreakfree.row_eq_of_mem_rowPartialSums {F : BrickFence h} (hbf : F.IsBreakfree)
    {i₁ i₂ : Fin h} {s : ℤ} (h₁ : s ∈ F.rowPartialSums i₁) (h₂ : s ∈ F.rowPartialSums i₂) :
    i₁ = i₂ := by
  by_contra hne
  exact hbf.disjoint_rowPartialSums hne h₁ h₂

lemma IsBreakfree.inj {F : BrickFence h} (hbf : F.IsBreakfree) :
    Function.Injective (fun p : Σ i : Fin h, Fin (F.bricks i).length.succ ↦
      (F.rowPartialSums p.1)[p.2.val]'(by rw [F.length_rowPartialSums]; exact p.2.isLt)) :=
  F.isBreakfree_iff_inj.mp hbf

lemma mem_rowPartialSums_bounds (i : Fin h) {s : ℤ} (hs : s ∈ F.rowPartialSums i) :
    F.shift i ≤ s ∧ s ≤ F.rightBoundary i :=
  mem_intScanl_bounds (F.shift i) (F.bricks i) hs

lemma lt_of_mem_rowPartialSums_tail {F : BrickFence h} {i : Fin h}
    (hnodup : (F.rowPartialSums i).Nodup) {s : ℤ} (hs : s ∈ (F.rowPartialSums i).tail) :
    F.shift i < s := by
  have hmem : s ∈ F.rowPartialSums i := List.mem_of_mem_tail hs
  have hle := (F.mem_rowPartialSums_bounds i hmem).1
  have hne : s ≠ F.shift i := by
    intro heq
    have hcons : F.rowPartialSums i = F.shift i :: (F.rowPartialSums i).tail := by
      rw [← F.head_rowPartialSums i, List.cons_head_tail (F.rowPartialSums_ne_nil i)]
    rw [hcons, List.nodup_cons] at hnodup
    exact hnodup.1 (heq ▸ hs)
  omega

lemma lt_rightBoundary_of_mem_dropLast {F : BrickFence h} {i : Fin h}
    (hnodup : (F.rowPartialSums i).Nodup) {s : ℤ} (hs : s ∈ (F.rowPartialSums i).dropLast) :
    s < F.rightBoundary i := by
  have hsplit := List.dropLast_append_getLast (F.rowPartialSums_ne_nil i)
  rw [F.getLast_rowPartialSums] at hsplit
  have hmem : s ∈ F.rowPartialSums i := by
    rw [← hsplit, List.mem_append]
    exact Or.inl hs
  have hle := (F.mem_rowPartialSums_bounds i hmem).2
  have hne : s ≠ F.rightBoundary i := by
    intro heq
    have hnd : ((F.rowPartialSums i).dropLast ++ [F.rightBoundary i]).Nodup := by
      rwa [hsplit]
    rw [List.nodup_append] at hnd
    exact hnd.2.2 s hs (F.rightBoundary i) (List.mem_singleton.mpr rfl) heq
  omega

/-- Every breakfree fence automatically has strictly positive brick widths. -/
theorem IsBreakfree.isPosBricks {F : BrickFence h} (hbf : F.IsBreakfree) : F.IsPosBricks := by
  intro i b hb
  by_contra hle
  have hb0 : b = 0 := by omega
  subst hb0
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hb
  have hnd : (F.rowPartialSums i).Nodup := hbf.nodup_rowPartialSums i
  rw [rowPartialSums, hpq, intScanl_append] at hnd
  simp only [intScanl_cons, List.tail_cons, Nat.cast_zero, add_zero] at hnd
  have hlast : F.shift i + (p.sum : ℤ) ∈ intScanl (F.shift i) p := by
    rw [← getLast_intScanl (F.shift i) p]
    exact List.getLast_mem (intScanl_ne_nil _ p)
  have hhead0 : (intScanl (F.shift i + (p.sum : ℤ)) q).head (intScanl_ne_nil _ q) ∈
      intScanl (F.shift i + (p.sum : ℤ)) q :=
    List.head_mem (intScanl_ne_nil _ q)
  have hhead : F.shift i + (p.sum : ℤ) ∈ intScanl (F.shift i + (p.sum : ℤ)) q := by
    rwa [head_intScanl] at hhead0
  rw [List.nodup_append] at hnd
  exact hnd.2.2 _ hlast _ hhead rfl

/-- Any fence whose row partial sums are sublists of those of a breakfree fence is breakfree. -/
theorem isBreakfree_of_rowPartialSums_sublist {F G : BrickFence h} (hbf : G.IsBreakfree)
    (hsub : ∀ i, List.Sublist (F.rowPartialSums i) (G.rowPartialSums i)) : F.IsBreakfree := by
  rw [IsBreakfree]
  exact (List.Sublist.flatMap_right (List.finRange h) (fun i _ ↦ hsub i)).nodup hbf

end Basic

/-! ### 3. Skewed Boundaries -/

section Skewed

variable {h : ℕ} (F : BrickFence h)

/-- A fence is left-skewed when consecutive shifts increase by `1`. -/
@[expose]
def IsLeftSkewed : Prop :=
  ∀ i : ℕ, (hi : i + 1 < h) → F.shift ⟨i + 1, hi⟩ = F.shift ⟨i, by omega⟩ + 1

lemma isLeftSkewed_def :
    F.IsLeftSkewed =
      ∀ i : ℕ, (hi : i + 1 < h) → F.shift ⟨i + 1, hi⟩ = F.shift ⟨i, by omega⟩ + 1 := rfl

@[grind =]
lemma isLeftSkewed_iff :
    F.IsLeftSkewed ↔
      ∀ i : ℕ, (hi : i + 1 < h) → F.shift ⟨i + 1, hi⟩ = F.shift ⟨i, by omega⟩ + 1 := Iff.rfl

/-- Closed-form shift formula along a left-skewed fence. -/
theorem IsLeftSkewed.shift_eq {F : BrickFence h} (hL : F.IsLeftSkewed) (h0 : 0 < h) (i : Fin h) :
    F.shift i = F.shift ⟨0, h0⟩ + i.val := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hL k hk
    have ih' := ih (by omega)
    dsimp only at hstep ih' ⊢
    omega

/-- Characterization of `IsLeftSkewed` via the linear shift formula from row `0`. -/
theorem isLeftSkewed_iff_eq :
    F.IsLeftSkewed ↔ ∀ (h0 : 0 < h) (i : Fin h), F.shift i = F.shift ⟨0, h0⟩ + i.val := by
  constructor
  · intro hL h0 i
    exact hL.shift_eq h0 i
  · intro heq i hi
    have h0 : 0 < h := by omega
    rw [heq h0 ⟨i + 1, hi⟩, heq h0 ⟨i, by omega⟩]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- A fence is right-skewed when consecutive right boundaries increase by `1`. -/
@[expose]
def IsRightSkewed : Prop :=
  ∀ i : ℕ, (hi : i + 1 < h) → F.rightBoundary ⟨i + 1, hi⟩ = F.rightBoundary ⟨i, by omega⟩ + 1

lemma isRightSkewed_def :
    F.IsRightSkewed =
      ∀ i : ℕ, (hi : i + 1 < h) →
        F.rightBoundary ⟨i + 1, hi⟩ = F.rightBoundary ⟨i, by omega⟩ + 1 := rfl

@[grind =]
lemma isRightSkewed_iff :
    F.IsRightSkewed ↔
      ∀ i : ℕ, (hi : i + 1 < h) →
        F.rightBoundary ⟨i + 1, hi⟩ = F.rightBoundary ⟨i, by omega⟩ + 1 := Iff.rfl

/-- Closed-form right-boundary formula along a right-skewed fence. -/
theorem IsRightSkewed.rightBoundary_eq {F : BrickFence h} (hR : F.IsRightSkewed)
    (h0 : 0 < h) (i : Fin h) :
    F.rightBoundary i = F.rightBoundary ⟨0, h0⟩ + i.val := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hR k hk
    have ih' := ih (by omega)
    dsimp only at hstep ih' ⊢
    omega

/-- Characterization of `IsRightSkewed` via the linear right-boundary formula from row `0`. -/
theorem isRightSkewed_iff_eq :
    F.IsRightSkewed ↔
      ∀ (h0 : 0 < h) (i : Fin h), F.rightBoundary i = F.rightBoundary ⟨0, h0⟩ + i.val := by
  constructor
  · intro hR h0 i
    exact hR.rightBoundary_eq h0 i
  · intro heq i hi
    have h0 : 0 < h := by omega
    rw [heq h0 ⟨i + 1, hi⟩, heq h0 ⟨i, by omega⟩]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- A fence is skewed when it is both left-skewed and right-skewed. -/
@[expose]
def IsSkewed : Prop := F.IsLeftSkewed ∧ F.IsRightSkewed

lemma isSkewed_def : F.IsSkewed = (F.IsLeftSkewed ∧ F.IsRightSkewed) := rfl

@[grind =]
lemma isSkewed_iff : F.IsSkewed ↔ F.IsLeftSkewed ∧ F.IsRightSkewed := Iff.rfl

/-- A left-skewed fence with constant row sum is skewed. -/
theorem isSkewed_of_isLeftSkewed_rowSum_eq {F : BrickFence h} (hL : F.IsLeftSkewed)
    (hW : ∀ i j : Fin h, F.rowSum i = F.rowSum j) : F.IsSkewed := by
  refine ⟨hL, fun i hi ↦ ?_⟩
  simp only [rightBoundary]
  rw [hL i hi, hW ⟨i + 1, hi⟩ ⟨i, by omega⟩]
  omega

end Skewed

/-! ### 4. Basic Operations on Brick Fences -/

section Operations

variable {h : ℕ}

/-- Shift every row's left coordinate by `s`. -/
@[expose]
def shiftBy (F : BrickFence h) (s : ℤ) : BrickFence h :=
  ⟨fun i ↦ F.shift i + s, F.bricks⟩

@[simp, grind =]
lemma shiftBy_shift (F : BrickFence h) (s : ℤ) (i : Fin h) :
    (F.shiftBy s).shift i = F.shift i + s := rfl

@[simp, grind =]
lemma shiftBy_bricks (F : BrickFence h) (s : ℤ) (i : Fin h) :
    (F.shiftBy s).bricks i = F.bricks i := rfl

@[simp, grind =]
lemma rowSum_shiftBy (F : BrickFence h) (s : ℤ) (i : Fin h) :
    (F.shiftBy s).rowSum i = F.rowSum i := rfl

@[simp, grind =]
lemma rightBoundary_shiftBy (F : BrickFence h) (s : ℤ) (i : Fin h) :
    (F.shiftBy s).rightBoundary i = F.rightBoundary i + s := by
  simp only [rightBoundary, shiftBy_shift, rowSum_shiftBy]
  omega

lemma rowPartialSums_shiftBy (F : BrickFence h) (s : ℤ) (i : Fin h) :
    (F.shiftBy s).rowPartialSums i = (F.rowPartialSums i).map (· + s) :=
  intScanl_map_add (F.shift i) s (F.bricks i)

lemma allPartialSums_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).allPartialSums = F.allPartialSums.map (· + s) := by
  rw [allPartialSums, allPartialSums, List.map_flatMap]
  congr 1
  funext i
  exact F.rowPartialSums_shiftBy s i

@[simp]
lemma isPosBricks_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsPosBricks ↔ F.IsPosBricks := Iff.rfl

@[simp]
lemma isDistinctBricks_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsDistinctBricks ↔ F.IsDistinctBricks := Iff.rfl

@[simp]
lemma isBricksLe_shiftBy (F : BrickFence h) (s : ℤ) (n : ℕ) :
    (F.shiftBy s).IsBricksLe n ↔ F.IsBricksLe n := Iff.rfl

@[simp]
lemma isProperFence_shiftBy (F : BrickFence h) (s : ℤ) (n : ℕ) :
    (F.shiftBy s).IsProperFence n ↔ F.IsProperFence n := Iff.rfl

/-- Shifting a fence by a constant preserves breakfreeness. -/
@[simp]
theorem isBreakfree_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsBreakfree ↔ F.IsBreakfree := by
  rw [IsBreakfree, IsBreakfree, allPartialSums_shiftBy, List.nodup_map_iff (add_left_injective s)]

@[simp]
lemma isLeftSkewed_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsLeftSkewed ↔ F.IsLeftSkewed := by
  refine ⟨fun hL i hi ↦ ?_, fun hL i hi ↦ ?_⟩
  · have := hL i hi; simp only [shiftBy_shift] at this; omega
  · simp only [shiftBy_shift]; rw [hL i hi]; omega

@[simp]
lemma isRightSkewed_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsRightSkewed ↔ F.IsRightSkewed := by
  refine ⟨fun hR i hi ↦ ?_, fun hR i hi ↦ ?_⟩
  · have := hR i hi; simp only [rightBoundary_shiftBy] at this; omega
  · simp only [rightBoundary_shiftBy]; rw [hR i hi]; omega

@[simp]
lemma isSkewed_shiftBy (F : BrickFence h) (s : ℤ) :
    (F.shiftBy s).IsSkewed ↔ F.IsSkewed := by
  rw [IsSkewed, IsSkewed, isLeftSkewed_shiftBy, isRightSkewed_shiftBy]

/-- Cyclically rotate rows so row `0` moves to row `h - 1` and row `i + 1` moves to row `i`. -/
@[expose]
def rotate (F : BrickFence h) : BrickFence h :=
  ⟨fun i ↦ F.shift (finRotate h i), fun i ↦ F.bricks (finRotate h i)⟩

@[simp, grind =]
lemma rotate_shift (F : BrickFence h) (i : Fin h) :
    F.rotate.shift i = F.shift (finRotate h i) := rfl

@[simp, grind =]
lemma rotate_bricks (F : BrickFence h) (i : Fin h) :
    F.rotate.bricks i = F.bricks (finRotate h i) := rfl

@[simp, grind =]
lemma rowSum_rotate (F : BrickFence h) (i : Fin h) :
    F.rotate.rowSum i = F.rowSum (finRotate h i) := rfl

@[simp, grind =]
lemma rightBoundary_rotate (F : BrickFence h) (i : Fin h) :
    F.rotate.rightBoundary i = F.rightBoundary (finRotate h i) := rfl

@[simp, grind =]
lemma rowPartialSums_rotate (F : BrickFence h) (i : Fin h) :
    F.rotate.rowPartialSums i = F.rowPartialSums (finRotate h i) := rfl

lemma allPartialSums_rotate_perm (F : BrickFence h) :
    List.Perm F.rotate.allPartialSums F.allPartialSums := by
  rw [allPartialSums, allPartialSums]
  have h1 : (List.finRange h).flatMap F.rotate.rowPartialSums =
      ((List.finRange h).map (finRotate h)).flatMap F.rowPartialSums := by
    rw [List.flatMap_map]
    rfl
  rw [h1]
  exact (Equiv.Perm.map_finRange_perm (finRotate h)).flatMap_right F.rowPartialSums

/-- Cyclically rotating rows preserves breakfreeness. -/
@[simp]
theorem isBreakfree_rotate (F : BrickFence h) : F.rotate.IsBreakfree ↔ F.IsBreakfree :=
  F.allPartialSums_rotate_perm.nodup_iff

@[simp]
lemma isPosBricks_rotate (F : BrickFence h) : F.rotate.IsPosBricks ↔ F.IsPosBricks := by
  refine ⟨fun hpos i ↦ ?_, fun hpos i ↦ hpos (finRotate h i)⟩
  have hmem := hpos ((finRotate h).symm i)
  rwa [rotate_bricks, Equiv.apply_symm_apply] at hmem

@[simp]
lemma isDistinctBricks_rotate (F : BrickFence h) :
    F.rotate.IsDistinctBricks ↔ F.IsDistinctBricks := by
  refine ⟨fun hd i ↦ ?_, fun hd i ↦ hd (finRotate h i)⟩
  have hnd := hd ((finRotate h).symm i)
  rwa [rotate_bricks, Equiv.apply_symm_apply] at hnd

@[simp]
lemma isBricksLe_rotate (F : BrickFence h) (n : ℕ) :
    F.rotate.IsBricksLe n ↔ F.IsBricksLe n := by
  refine ⟨fun hl i ↦ ?_, fun hl i ↦ hl (finRotate h i)⟩
  have hle := hl ((finRotate h).symm i)
  rwa [rotate_bricks, Equiv.apply_symm_apply] at hle

@[simp]
lemma isProperFence_rotate (F : BrickFence h) (n : ℕ) :
    F.rotate.IsProperFence n ↔ F.IsProperFence n := by
  rw [IsProperFence, IsProperFence, isPosBricks_rotate, isDistinctBricks_rotate, isBricksLe_rotate]

/-- Rotating a fence whose row-`0` right boundary is `K + h` and row-`i` (`i ≠ 0`) right
boundary is `K + i` yields a right-skewed fence with `rightBoundary i = K + i + 1`. -/
theorem rightBoundary_rotate_of (F : BrickFence h) (K : ℤ)
    (hright : ∀ i : Fin h, F.rightBoundary i = K + (if i.val = 0 then (h : ℤ) else (i.val : ℤ)))
    (i : Fin h) :
    F.rotate.rightBoundary i = K + i.val + 1 := by
  rw [rightBoundary_rotate, hright]
  have hn : 0 < h := i.pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hlast : i = Fin.last m
  · subst hlast
    rw [finRotate_last]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_last]
    omega
  · rw [coe_finRotate_of_ne_last hlast]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring

/-- Rotating a fence whose row-`0` right boundary is `K + h` and other right boundaries are
`K + i` yields a right-skewed fence. -/
theorem isRightSkewed_rotate_of (F : BrickFence h) (K : ℤ)
    (hright : ∀ i : Fin h, F.rightBoundary i = K + (if i.val = 0 then (h : ℤ) else (i.val : ℤ))) :
    F.rotate.IsRightSkewed := by
  intro i hi
  rw [rightBoundary_rotate_of F K hright ⟨i + 1, hi⟩,
    rightBoundary_rotate_of F K hright ⟨i, by omega⟩]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The `k`-mono fence of height `h`: row `i` starts at `i + 1` with a single brick `[k]`. -/
@[expose]
def monoFence (h k : ℕ) : BrickFence h :=
  ⟨fun i ↦ (i.val : ℤ) + 1, fun _ ↦ [k]⟩

@[simp, grind =]
lemma monoFence_shift (h k : ℕ) (i : Fin h) :
    (monoFence h k).shift i = (i.val : ℤ) + 1 := rfl

@[simp, grind =]
lemma monoFence_bricks (h k : ℕ) (i : Fin h) :
    (monoFence h k).bricks i = [k] := rfl

@[simp, grind =]
lemma rowSum_monoFence (h k : ℕ) (i : Fin h) :
    (monoFence h k).rowSum i = k := by
  simp [rowSum, monoFence]

@[simp, grind =]
lemma rightBoundary_monoFence (h k : ℕ) (i : Fin h) :
    (monoFence h k).rightBoundary i = (i.val : ℤ) + 1 + k := by
  simp [rightBoundary]

@[simp, grind =]
lemma rowPartialSums_monoFence (h k : ℕ) (i : Fin h) :
    (monoFence h k).rowPartialSums i = [(i.val : ℤ) + 1, (i.val : ℤ) + 1 + k] := by
  rw [rowPartialSums, monoFence_shift, monoFence_bricks, intScanl_cons, intScanl_nil]

/-- Every `k`-mono fence is skewed. -/
theorem isSkewed_monoFence (h k : ℕ) : (monoFence h k).IsSkewed := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [Nat.cast_add]
  · simp [Nat.cast_add]; ring

/-- For `h ≤ k`, the `k`-mono fence of height `h` is breakfree. -/
theorem isBreakfree_monoFence {h k : ℕ} (hk : h ≤ k) : (monoFence h k).IsBreakfree := by
  rw [isBreakfree_iff_forall]
  constructor
  · intro i
    rw [rowPartialSums_monoFence, List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    omega
  · intro i₁ i₂ hne x hx₁ hx₂
    rw [rowPartialSums_monoFence, List.mem_cons, List.mem_singleton] at hx₁ hx₂
    have hi₁ : i₁.val < h := i₁.isLt
    have hi₂ : i₂.val < h := i₂.isLt
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx₂ | hx₂
    · exact hne (Fin.ext (by omega))
    · omega
    · omega
    · exact hne (Fin.ext (by omega))

/-- For `0 < k ≤ n`, the `k`-mono fence of height `h` is a proper fence of order `n`. -/
theorem isProperFence_monoFence {h k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (monoFence h k).IsProperFence n := by
  refine ⟨fun _ _ hb ↦ ?_, fun _ ↦ ?_, fun _ _ hb ↦ ?_⟩ <;> simp_all

/-- Raw concatenation of two height-`h` fences along each row. -/
@[expose]
def concat (F₁ F₂ : BrickFence h) : BrickFence h :=
  ⟨F₁.shift, fun i ↦ F₁.bricks i ++ F₂.bricks i⟩

@[simp, grind =]
lemma concat_shift (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.concat F₂).shift i = F₁.shift i := rfl

@[simp, grind =]
lemma concat_bricks (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.concat F₂).bricks i = F₁.bricks i ++ F₂.bricks i := rfl

@[simp, grind =]
lemma rowSum_concat (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.concat F₂).rowSum i = F₁.rowSum i + F₂.rowSum i := by
  simp [rowSum, concat]

@[simp, grind =]
lemma rightBoundary_concat (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.concat F₂).rightBoundary i = F₁.rightBoundary i + F₂.rowSum i := by
  simp [rightBoundary]
  omega

lemma rowPartialSums_concat (F₁ F₂ : BrickFence h) (i : Fin h)
    (hmatch : F₁.rightBoundary i = F₂.shift i) :
    (F₁.concat F₂).rowPartialSums i = F₁.rowPartialSums i ++ (F₂.rowPartialSums i).tail := by
  rw [rowPartialSums, concat_shift, concat_bricks, intScanl_append]
  have hrb : F₁.shift i + (F₁.bricks i).sum = F₂.shift i := hmatch
  rw [hrb]
  rfl

lemma isPosBricks_concat {F₁ F₂ : BrickFence h} (h₁ : F₁.IsPosBricks) (h₂ : F₂.IsPosBricks) :
    (F₁.concat F₂).IsPosBricks := by
  intro i b hb
  rw [concat_bricks, List.mem_append] at hb
  exact hb.elim (h₁ i b) (h₂ i b)

lemma isDistinctBricks_concat {F₁ F₂ : BrickFence h}
    (h₁ : F₁.IsDistinctBricks) (h₂ : F₂.IsDistinctBricks)
    (hdisj : ∀ i, List.Disjoint (F₁.bricks i) (F₂.bricks i)) :
    (F₁.concat F₂).IsDistinctBricks :=
  fun i ↦ (h₁ i).append (h₂ i) (hdisj i)

lemma isBricksLe_concat {F₁ F₂ : BrickFence h} {n : ℕ}
    (h₁ : F₁.IsBricksLe n) (h₂ : F₂.IsBricksLe n) :
    (F₁.concat F₂).IsBricksLe n := by
  intro i b hb
  rw [concat_bricks, List.mem_append] at hb
  exact hb.elim (h₁ i b) (h₂ i b)

lemma isProperFence_concat {F₁ F₂ : BrickFence h} {n : ℕ}
    (h₁ : F₁.IsProperFence n) (h₂ : F₂.IsProperFence n)
    (hdisj : ∀ i, List.Disjoint (F₁.bricks i) (F₂.bricks i)) :
    (F₁.concat F₂).IsProperFence n :=
  ⟨isPosBricks_concat h₁.1 h₂.1, isDistinctBricks_concat h₁.2.1 h₂.2.1 hdisj,
    isBricksLe_concat h₁.2.2 h₂.2.2⟩

lemma isLeftSkewed_concat {F₁ F₂ : BrickFence h} (hL : F₁.IsLeftSkewed) :
    (F₁.concat F₂).IsLeftSkewed := hL

lemma isRightSkewed_concat {F₁ F₂ : BrickFence h}
    (hmatch : ∀ i, F₁.rightBoundary i = F₂.shift i) (hR : F₂.IsRightSkewed) :
    (F₁.concat F₂).IsRightSkewed := by
  intro i hi
  have eq₁ : (F₁.concat F₂).rightBoundary ⟨i + 1, hi⟩ = F₂.rightBoundary ⟨i + 1, hi⟩ := by
    rw [rightBoundary_concat, hmatch, rightBoundary]
  have eq₀ : (F₁.concat F₂).rightBoundary ⟨i, by omega⟩ = F₂.rightBoundary ⟨i, by omega⟩ := by
    rw [rightBoundary_concat, hmatch, rightBoundary]
  rw [eq₁, eq₀]
  exact hR i hi

/-- Matched concatenation of a breakfree right-skewed fence and a breakfree left-skewed fence is
breakfree. -/
theorem isBreakfree_concat_of_matched {F₁ F₂ : BrickFence h}
    (hbf₁ : F₁.IsBreakfree) (hR : F₁.IsRightSkewed)
    (hbf₂ : F₂.IsBreakfree) (hL : F₂.IsLeftSkewed)
    (hmatch : ∀ i, F₁.rightBoundary i = F₂.shift i) :
    (F₁.concat F₂).IsBreakfree := by
  rw [isBreakfree_iff_forall]
  have hdisjCross : ∀ {r₁ r₂ : Fin h} {x : ℤ},
      x ∈ F₁.rowPartialSums r₁ → x ∈ (F₂.rowPartialSums r₂).tail → False := by
    intro r₁ r₂ x hx₁ hx₂
    have hlt : F₂.shift r₂ < x := lt_of_mem_rowPartialSums_tail (hbf₂.nodup_rowPartialSums r₂) hx₂
    have hle : x ≤ F₁.rightBoundary r₁ := (F₁.mem_rowPartialSums_bounds r₁ hx₁).2
    have h0 : 0 < h := r₁.pos
    have hr₁ := hR.rightBoundary_eq h0 r₁
    have hr₂ := hL.shift_eq h0 r₂
    have hm0 := hmatch ⟨0, h0⟩
    have hk_lt : (x - F₁.rightBoundary ⟨0, h0⟩).toNat < h := by omega
    let k : Fin h := ⟨(x - F₁.rightBoundary ⟨0, h0⟩).toNat, hk_lt⟩
    have hkv : (k.val : ℤ) = x - F₁.rightBoundary ⟨0, h0⟩ := by dsimp [k]; omega
    have hxk : x = F₂.shift k := by
      have hk := hL.shift_eq h0 k
      omega
    have hmemk : x ∈ F₂.rowPartialSums k := hxk ▸ F₂.shift_mem_rowPartialSums k
    have heqrow : r₂ = k := hbf₂.row_eq_of_mem_rowPartialSums (List.mem_of_mem_tail hx₂) hmemk
    subst heqrow
    omega
  constructor
  · intro i
    rw [rowPartialSums_concat F₁ F₂ i (hmatch i), List.nodup_append]
    exact ⟨hbf₁.nodup_rowPartialSums i, (hbf₂.nodup_rowPartialSums i).sublist (List.tail_sublist _),
      fun x hx₁ _ hx₂ heq ↦ hdisjCross hx₁ (heq ▸ hx₂)⟩
  · intro i₁ i₂ hne x hx₁ hx₂
    rw [rowPartialSums_concat F₁ F₂ i₁ (hmatch i₁), List.mem_append] at hx₁
    rw [rowPartialSums_concat F₁ F₂ i₂ (hmatch i₂), List.mem_append] at hx₂
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · exact hbf₁.disjoint_rowPartialSums hne hx₁ hx₂
    · exact hdisjCross hx₁ hx₂
    · exact hdisjCross hx₂ hx₁
    · exact hbf₂.disjoint_rowPartialSums hne
        (List.mem_of_mem_tail hx₁) (List.mem_of_mem_tail hx₂)

/-- Unique shift aligning `F₂`'s left boundary to `F₁`'s right boundary. -/
@[expose]
def safeShift (F₁ F₂ : BrickFence h) : ℤ :=
  if h0 : 0 < h then F₁.rightBoundary ⟨0, h0⟩ - F₂.shift ⟨0, h0⟩ else 0

/-- Shifting `F₂` by `safeShift F₁ F₂` aligns its left boundary with `F₁`'s right boundary. -/
theorem safeShift_match {F₁ F₂ : BrickFence h} (hR : F₁.IsRightSkewed) (hL : F₂.IsLeftSkewed)
    (i : Fin h) :
    F₁.rightBoundary i = (F₂.shiftBy (safeShift F₁ F₂)).shift i := by
  have h0 : 0 < h := i.pos
  rw [shiftBy_shift, safeShift]
  split_ifs
  rw [hR.rightBoundary_eq h0 i, hL.shift_eq h0 i]
  ring

/-- Uniqueness of the aligning shift for a nonempty right-skewed/left-skewed concatenation. -/
theorem safeShift_unique {F₁ F₂ : BrickFence h} (h0 : 0 < h) (s : ℤ)
    (hmatch : ∀ i, F₁.rightBoundary i = (F₂.shiftBy s).shift i) :
    s = safeShift F₁ F₂ := by
  have hi := hmatch ⟨0, h0⟩
  rw [shiftBy_shift] at hi
  rw [safeShift]
  split_ifs
  omega

/-- Safe concatenation of `F₁` with the shifted copy of `F₂`. -/
@[expose]
def safeConcat (F₁ F₂ : BrickFence h) : BrickFence h :=
  F₁.concat (F₂.shiftBy (safeShift F₁ F₂))

@[simp, grind =]
lemma safeConcat_shift (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.safeConcat F₂).shift i = F₁.shift i := rfl

@[simp, grind =]
lemma safeConcat_bricks (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.safeConcat F₂).bricks i = F₁.bricks i ++ F₂.bricks i := rfl

@[simp, grind =]
lemma rowSum_safeConcat (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.safeConcat F₂).rowSum i = F₁.rowSum i + F₂.rowSum i := by
  simp [rowSum, safeConcat]

lemma rightBoundary_safeConcat (F₁ F₂ : BrickFence h) (i : Fin h) :
    (F₁.safeConcat F₂).rightBoundary i = F₁.rightBoundary i + F₂.rowSum i := by
  simp [safeConcat]

/-- Safe concatenation preserves breakfreeness when `F₁` is right-skewed and `F₂` is
left-skewed. -/
theorem isBreakfree_safeConcat {F₁ F₂ : BrickFence h}
    (hbf₁ : F₁.IsBreakfree) (hR : F₁.IsRightSkewed)
    (hbf₂ : F₂.IsBreakfree) (hL : F₂.IsLeftSkewed) :
    (F₁.safeConcat F₂).IsBreakfree :=
  isBreakfree_concat_of_matched hbf₁ hR
    ((isBreakfree_shiftBy F₂ _).mpr hbf₂) ((isLeftSkewed_shiftBy F₂ _).mpr hL)
    (safeShift_match hR hL)

/-- Safe concatenation preserves right-skewness when `F₂` is skewed. -/
theorem isRightSkewed_safeConcat {F₁ F₂ : BrickFence h}
    (hR₁ : F₁.IsRightSkewed) (hS₂ : F₂.IsSkewed) :
    (F₁.safeConcat F₂).IsRightSkewed :=
  isRightSkewed_concat (safeShift_match hR₁ hS₂.1) ((isRightSkewed_shiftBy F₂ _).mpr hS₂.2)

/-- Safe concatenation of two skewed fences is skewed. -/
theorem isSkewed_safeConcat {F₁ F₂ : BrickFence h}
    (hS₁ : F₁.IsSkewed) (hS₂ : F₂.IsSkewed) :
    (F₁.safeConcat F₂).IsSkewed :=
  ⟨hS₁.1, isRightSkewed_safeConcat hS₁.2 hS₂⟩

/-- Safe concatenation preserves the proper-fence invariant when rows have disjoint bricks. -/
theorem isProperFence_safeConcat {F₁ F₂ : BrickFence h} {n : ℕ}
    (h₁ : F₁.IsProperFence n) (h₂ : F₂.IsProperFence n)
    (hdisj : ∀ i, List.Disjoint (F₁.bricks i) (F₂.bricks i)) :
    (F₁.safeConcat F₂).IsProperFence n :=
  isProperFence_concat h₁ ((isProperFence_shiftBy F₂ _ n).mpr h₂) hdisj

/-- The empty skewed fence of height `h` with shift `i + 1` and no bricks. -/
@[expose]
def trivialSkewedFence (h : ℕ) : BrickFence h :=
  ⟨fun i ↦ (i.val : ℤ) + 1, fun _ ↦ []⟩

@[simp, grind =]
lemma trivialSkewedFence_shift (h : ℕ) (i : Fin h) :
    (trivialSkewedFence h).shift i = (i.val : ℤ) + 1 := rfl

@[simp, grind =]
lemma trivialSkewedFence_bricks (h : ℕ) (i : Fin h) :
    (trivialSkewedFence h).bricks i = [] := rfl

@[simp, grind =]
lemma trivialSkewedFence_rowSum (h : ℕ) (i : Fin h) :
    (trivialSkewedFence h).rowSum i = 0 := rfl

/-- The empty skewed fence is skewed. -/
theorem isSkewed_trivialSkewedFence (h : ℕ) : (trivialSkewedFence h).IsSkewed := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
    simp [rightBoundary, Nat.cast_add]

/-- The empty skewed fence is breakfree. -/
theorem isBreakfree_trivialSkewedFence (h : ℕ) : (trivialSkewedFence h).IsBreakfree := by
  rw [isBreakfree_iff_forall]
  constructor
  · intro i
    rw [rowPartialSums, trivialSkewedFence_shift, trivialSkewedFence_bricks, intScanl_nil]
    exact List.nodup_singleton _
  · intro i₁ i₂ hne x hx₁ hx₂
    simp only [rowPartialSums, trivialSkewedFence_shift, trivialSkewedFence_bricks, intScanl_nil,
      List.mem_singleton] at hx₁ hx₂
    exact hne (Fin.ext (by omega))

/-- The empty skewed fence is proper of any order `n`. -/
theorem isProperFence_trivialSkewedFence (h n : ℕ) :
    (trivialSkewedFence h).IsProperFence n := by
  refine ⟨fun _ _ hmem ↦ ?_, fun _ ↦ ?_, fun _ _ hmem ↦ ?_⟩
  · simp at hmem
  · simp
  · simp at hmem

/-- Safe concatenation of `k` consecutive mono fences starting at `a`. -/
@[expose]
def monoRangeFenceAux (h a : ℕ) : ℕ → BrickFence h
  | 0 => trivialSkewedFence h
  | k + 1 => (monoRangeFenceAux h a k).safeConcat (monoFence h (a + k))

@[simp, grind =]
lemma monoRangeFenceAux_shift (h a k : ℕ) (i : Fin h) :
    (monoRangeFenceAux h a k).shift i = (i.val : ℤ) + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [monoRangeFenceAux] using ih

@[simp, grind =]
lemma monoRangeFenceAux_bricks (h a k : ℕ) (i : Fin h) :
    (monoRangeFenceAux h a k).bricks i = List.range' a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [monoRangeFenceAux, safeConcat_bricks, ih, monoFence_bricks]
    rw [show a + k = a + 1 * k by omega, List.range'_concat]

/-- Any auxiliary mono-range fence is skewed. -/
theorem isSkewed_monoRangeFenceAux (h a k : ℕ) : (monoRangeFenceAux h a k).IsSkewed := by
  induction k with
  | zero => exact isSkewed_trivialSkewedFence h
  | succ k ih => exact isSkewed_safeConcat ih (isSkewed_monoFence h (a + k))

/-- For `h ≤ a`, the auxiliary mono-range fence starting at `a` is breakfree. -/
theorem isBreakfree_monoRangeFenceAux {h a : ℕ} (ha : h ≤ a) (k : ℕ) :
    (monoRangeFenceAux h a k).IsBreakfree := by
  induction k with
  | zero => exact isBreakfree_trivialSkewedFence h
  | succ k ih =>
    exact isBreakfree_safeConcat ih (isSkewed_monoRangeFenceAux h a k).2
      (isBreakfree_monoFence (by omega)) (isSkewed_monoFence h (a + k)).1

/-- Padding fence obtained by safely concatenating `k`-mono fences for `a ≤ k < b`. -/
@[expose]
def monoRangeFence (h a b : ℕ) : BrickFence h :=
  monoRangeFenceAux h a (b - a)

@[simp, grind =]
lemma monoRangeFence_shift (h a b : ℕ) (i : Fin h) :
    (monoRangeFence h a b).shift i = (i.val : ℤ) + 1 :=
  monoRangeFenceAux_shift h a (b - a) i

lemma monoRangeFence_bricks (h a b : ℕ) (i : Fin h) :
    (monoRangeFence h a b).bricks i = List.range' a (b - a) :=
  monoRangeFenceAux_bricks h a (b - a) i

@[simp]
lemma mem_monoRangeFence_bricks {h a b : ℕ} (i : Fin h) {x : ℕ} :
    x ∈ (monoRangeFence h a b).bricks i ↔ a ≤ x ∧ x < b := by
  rw [monoRangeFence_bricks, List.mem_range']
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨hax, hxb⟩; exact ⟨x - a, by omega, by omega⟩

/-- Any mono-range padding fence is skewed. -/
theorem isSkewed_monoRangeFence (h a b : ℕ) : (monoRangeFence h a b).IsSkewed :=
  isSkewed_monoRangeFenceAux h a (b - a)

/-- For `h ≤ a`, the mono-range padding fence `monoRangeFence h a b` is breakfree. -/
theorem isBreakfree_monoRangeFence {h a : ℕ} (ha : h ≤ a) (b : ℕ) :
    (monoRangeFence h a b).IsBreakfree :=
  isBreakfree_monoRangeFenceAux ha (b - a)

/-- For `0 < a` and `b ≤ n + 1`, `monoRangeFence h a b` is a proper fence of order `n`. -/
theorem isProperFence_monoRangeFence {h a b n : ℕ} (ha : 0 < a) (hb : b ≤ n + 1) :
    (monoRangeFence h a b).IsProperFence n := by
  refine ⟨fun i x hx ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_⟩
  · rw [mem_monoRangeFence_bricks] at hx; omega
  · rw [monoRangeFence_bricks]; exact List.nodup_range'
  · rw [mem_monoRangeFence_bricks] at hx; omega

end Operations

end BrickFence

end PaperLib.Combinatorics

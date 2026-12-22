module

public import PaperLib.Combinatorics.Additive.Barrycade.Basic
public import PaperLib.Combinatorics.Additive.Barrycade.Fence

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

/-!
# Cyclic Concatenation, Brick Merging, and Corral / Barrycade Completion

Operations on `BrickFence` needed to close partial fences into full `Equiv.Perm (Fin n)`
configurations: iterated cyclic concatenation (`cyclicConcat`), adjacent-brick merging
(`mergeAdjacentList`, `mergeAdjacent`), list-to-permutation conversion (`listToPerm`), and
completion theorems to breakfree corrals (`toBreakfreeCorral`) and breakfree barrycades
(`toBreakfreeBarrycade_of_sublist`).

## Main declarations

- `PaperLib.Combinatorics.BrickFence.cyclicConcatStep`,
  `PaperLib.Combinatorics.BrickFence.cyclicConcat`:
  iterated safe concatenation and cyclic rotation of a fence, preserving breakfreeness and
  skewness (`isBreakfree_cyclicConcat`, `isRightSkewed_cyclicConcat`,
  `isSkewed_cyclicConcat_last`, `isProperFence_cyclicConcat`,
  `infix_bricks_cyclicConcat_last`).
- `PaperLib.Combinatorics.mergeAdjacentList`,
  `PaperLib.Combinatorics.BrickFence.mergeAdjacent`:
  unordered replacement of adjacent `[a, b]` or `[b, a]` pairs by `[a + b]`, preserving
  breakfreeness (`isBreakfree_mergeAdjacent`), skewness (`isSkewed_mergeAdjacent`), and row sums
  (`rowSum_mergeAdjacent`).
- `PaperLib.Combinatorics.listToPerm`, `PaperLib.Combinatorics.BrickFence.toPerm`:
  conversion of a full row of bricks into `Equiv.Perm (Fin n)`.
- `PaperLib.Combinatorics.BrickFence.toBreakfreeCorral`,
  `PaperLib.Combinatorics.BrickFence.toBreakfreeBarrycade_of_sublist`:
  completion of full skewed or sublist-dominated breakfree fences to breakfree corrals and
  barrycades.

## References

* Jakub Binięda, Michał Dębski, Grzegorz Gutowski, Mateusz Milewski, *How to Construct High
  Barrycades*, arXiv:2609.24373 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Cyclic Concatenation of Rotated Fences -/

namespace BrickFence

section CyclicConcat

private lemma finRotate_iterate_apply {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1))^[k] i = i + Fin.ofNat (m + 1) k := by
  induction k with
  | zero =>
    apply Fin.ext
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]

private lemma sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x ↦ (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Index list `[i + (k + 1), ..., i + 1]` of source rows concatenated into row `i` after `k`
cyclic steps. -/
@[expose] def cyclicRowIndices (m k : ℕ) (i : Fin (m + 1)) : List (Fin (m + 1)) :=
  (List.range (k + 1)).reverse.map (fun t ↦ (finRotate (m + 1))^[t + 1] i)

lemma cyclicRowIndices_def (m k : ℕ) (i : Fin (m + 1)) :
    cyclicRowIndices m k i =
      (List.range (k + 1)).reverse.map (fun t ↦ (finRotate (m + 1))^[t + 1] i) := rfl

/-- After `0` cyclic steps, row `i` collects only row `(i + 1) mod (m + 1)`. -/
lemma cyclicRowIndices_zero (m : ℕ) (i : Fin (m + 1)) :
    cyclicRowIndices m 0 i = [finRotate (m + 1) i] := by
  simp [cyclicRowIndices]

/-- Appending one cyclic step prepends the shifted sequence from `finRotate (m + 1) i`. -/
lemma cyclicRowIndices_succ (m k : ℕ) (i : Fin (m + 1)) :
    cyclicRowIndices m (k + 1) i =
      cyclicRowIndices m k (finRotate (m + 1) i) ++ [finRotate (m + 1) i] := by
  rw [cyclicRowIndices, List.range_succ_eq_map, List.reverse_cons, List.map_append]
  simp only [List.map_cons, List.map_nil, Nat.zero_add, Function.iterate_one]
  congr 1
  rw [cyclicRowIndices, List.map_reverse, List.map_map, ← List.map_reverse]
  refine List.map_congr_left fun t _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← Function.iterate_succ_apply (finRotate (m + 1)) (t + 1) i,
    Function.iterate_succ_apply']

/-- The cyclic row-index list after `k` steps has length `k + 1`. -/
@[simp, grind =]
lemma length_cyclicRowIndices (m k : ℕ) (i : Fin (m + 1)) :
    (cyclicRowIndices m k i).length = k + 1 := by
  simp [cyclicRowIndices]

/-- Membership characterization for `cyclicRowIndices m k i`. -/
lemma mem_cyclicRowIndices_iff {m k : ℕ} {i r : Fin (m + 1)} :
    r ∈ cyclicRowIndices m k i ↔
      ∃ t : ℕ, t ≤ k ∧ r = (finRotate (m + 1))^[t + 1] i := by
  rw [cyclicRowIndices, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_reverse, List.mem_range] at ht
    exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [List.mem_reverse, List.mem_range]
    omega

/-- For `k ≤ m`, `cyclicRowIndices m k i` is duplicate-free. -/
lemma nodup_cyclicRowIndices {m k : ℕ} (hk : k ≤ m) (i : Fin (m + 1)) :
    (cyclicRowIndices m k i).Nodup := by
  rw [cyclicRowIndices]
  refine (List.nodup_reverse.mpr List.nodup_range).map_on ?_
  intro a ha b hb heq
  rw [List.mem_reverse, List.mem_range] at ha hb
  rw [finRotate_iterate_apply, finRotate_iterate_apply, add_left_cancel_iff] at heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_ofNat] at hval
  by_cases ha_eq : a = m <;> by_cases hb_eq : b = m
  · omega
  · subst ha_eq
    rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · subst hb_eq
    rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- For `k < m`, row `i` does not yet appear in `cyclicRowIndices m k i`. -/
lemma self_notMem_cyclicRowIndices {m k : ℕ} (hk : k < m) (i : Fin (m + 1)) :
    i ∉ cyclicRowIndices m k i := by
  rw [mem_cyclicRowIndices_iff]
  rintro ⟨t, ht, heq⟩
  rw [finRotate_iterate_apply] at heq
  have heq' : i + Fin.ofNat (m + 1) (t + 1) = i + 0 := by
    rw [add_zero]
    exact heq.symm
  have heq0 := add_left_cancel heq'
  have hval := congrArg Fin.val heq0
  rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- After `m` cyclic steps, `cyclicRowIndices m m i` is a permutation of `List.finRange (m + 1)`. -/
lemma perm_cyclicRowIndices_last (m : ℕ) (i : Fin (m + 1)) :
    List.Perm (cyclicRowIndices m m i) (List.finRange (m + 1)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_cyclicRowIndices le_rfl i)
    (List.nodup_finRange (m + 1))).mpr fun r ↦ ?_
  simp only [List.mem_finRange, iff_true, mem_cyclicRowIndices_iff]
  let d : ℕ := (r - i).val
  by_cases hd0 : d = 0
  · refine ⟨m, le_rfl, ?_⟩
    rw [finRotate_iterate_apply]
    have hri : r - i = 0 := Fin.ext hd0
    rw [sub_eq_zero] at hri
    subst hri
    have h0 : Fin.ofNat (m + 1) (m + 1) = 0 :=
      Fin.ext (by rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_self])
    rw [h0, add_zero]
  · refine ⟨d - 1, by omega, ?_⟩
    rw [finRotate_iterate_apply, show d - 1 + 1 = d by omega]
    have hfin : Fin.ofNat (m + 1) d = r - i :=
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (r - i).isLt])
    rw [hfin, add_sub_cancel]

/-- One step of cyclic concatenation: safely append `F` to `G` and rotate the rows once. -/
@[expose] def cyclicConcatStep {h : ℕ} (F G : BrickFence h) : BrickFence h :=
  (G.safeConcat F).rotate

lemma cyclicConcatStep_def {h : ℕ} (F G : BrickFence h) :
    F.cyclicConcatStep G = (G.safeConcat F).rotate := rfl

@[simp, grind =]
lemma shift_cyclicConcatStep {h : ℕ} (F G : BrickFence h) (i : Fin h) :
    (F.cyclicConcatStep G).shift i = G.shift (finRotate h i) := by
  rw [cyclicConcatStep_def, rotate_shift, safeConcat_shift]

@[simp, grind =]
lemma bricks_cyclicConcatStep {h : ℕ} (F G : BrickFence h) (i : Fin h) :
    (F.cyclicConcatStep G).bricks i = G.bricks (finRotate h i) ++ F.bricks (finRotate h i) := by
  rw [cyclicConcatStep_def, rotate_bricks, safeConcat_bricks]

/-- Iterated cyclic concatenation of `k + 1` rotated copies of `F`. -/
@[expose] def cyclicConcat {h : ℕ} (F : BrickFence h) : ℕ → BrickFence h
  | 0 => F.rotate
  | k + 1 => F.cyclicConcatStep (F.cyclicConcat k)

lemma cyclicConcat_zero {h : ℕ} (F : BrickFence h) :
    F.cyclicConcat 0 = F.rotate := rfl

lemma cyclicConcat_succ {h : ℕ} (F : BrickFence h) (k : ℕ) :
    F.cyclicConcat (k + 1) = F.cyclicConcatStep (F.cyclicConcat k) := rfl

/-- Left shift of row `i` after `k` cyclic concatenation steps is row `(i + k + 1) mod (m + 1)`
of `F`. -/
@[simp]
theorem shift_cyclicConcat {m : ℕ} (F : BrickFence (m + 1)) (k : ℕ) (i : Fin (m + 1)) :
    (F.cyclicConcat k).shift i = F.shift ((finRotate (m + 1))^[k + 1] i) := by
  induction k generalizing i with
  | zero => simp [cyclicConcat_zero]
  | succ k ih =>
    rw [cyclicConcat_succ, shift_cyclicConcatStep, ih, ← Function.iterate_succ_apply]

/-- After `m` cyclic concatenation steps (`m + 1` copies), every row recovers its original left
shift. -/
theorem shift_cyclicConcat_last {m : ℕ} (F : BrickFence (m + 1)) (i : Fin (m + 1)) :
    (F.cyclicConcat m).shift i = F.shift i := by
  rw [shift_cyclicConcat, finRotate_iterate_apply]
  have h0 : Fin.ofNat (m + 1) (m + 1) = 0 :=
    Fin.ext (by rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_self])
  rw [h0, add_zero]

/-- Bricks in row `i` after `k` cyclic concatenation steps flatten the source rows indexed by
`cyclicRowIndices m k i`. -/
theorem bricks_cyclicConcat {m : ℕ} (F : BrickFence (m + 1)) (k : ℕ) (i : Fin (m + 1)) :
    (F.cyclicConcat k).bricks i = (cyclicRowIndices m k i).flatMap F.bricks := by
  induction k generalizing i with
  | zero =>
    rw [cyclicConcat_zero, rotate_bricks, cyclicRowIndices_zero]
    simp
  | succ k ih =>
    rw [cyclicConcat_succ, bricks_cyclicConcatStep, cyclicRowIndices_succ, List.flatMap_append,
      List.flatMap_singleton, ih]

/-- Membership characterization for brick widths in row `i` of `F.cyclicConcat k`. -/
theorem mem_bricks_cyclicConcat_iff {m : ℕ} (F : BrickFence (m + 1)) (k : ℕ) (i : Fin (m + 1))
    {b : ℕ} :
    b ∈ (F.cyclicConcat k).bricks i ↔
      ∃ r ∈ cyclicRowIndices m k i, b ∈ F.bricks r := by
  rw [bricks_cyclicConcat, List.mem_flatMap]

/-- After `m` cyclic concatenation steps, every row has total width equal to the sum of all row
sums of `F`. -/
theorem rowSum_cyclicConcat_last {m : ℕ} (F : BrickFence (m + 1)) (i : Fin (m + 1)) :
    (F.cyclicConcat m).rowSum i = ∑ r : Fin (m + 1), F.rowSum r := by
  rw [rowSum_def, bricks_cyclicConcat, sum_flatMap_nat]
  have hperm := (perm_cyclicRowIndices_last m i).map (fun r ↦ (F.bricks r).sum)
  rw [hperm.sum_eq, Fin.sum_univ_def]
  rfl

/-- Iterated cyclic concatenation preserves right-skewness and keeps the right boundary linear in
the row index. -/
theorem isRightSkewed_cyclicConcat {m : ℕ} (F : BrickFence (m + 1)) (K : ℤ)
    (hright : ∀ i : Fin (m + 1),
      F.rightBoundary i = K + (if i.val = 0 then ((m + 1 : ℕ) : ℤ) else (i.val : ℤ)))
    (hL : F.IsLeftSkewed) (k : ℕ) :
    (F.cyclicConcat k).IsRightSkewed ∧
      ∃ K' : ℤ, ∀ i : Fin (m + 1),
        (F.cyclicConcat k).rightBoundary i = K' + (i.val : ℤ) := by
  induction k with
  | zero =>
    refine ⟨isRightSkewed_rotate_of F K hright, K + 1, fun i ↦ ?_⟩
    rw [cyclicConcat_zero, rightBoundary_rotate_of F K hright i]
    ring
  | succ k ih =>
    rcases ih with ⟨hRk, _, _⟩
    have hstepRight : ∀ r : Fin (m + 1),
        ((F.cyclicConcat k).safeConcat F).rightBoundary r =
          (K + safeShift (F.cyclicConcat k) F) +
            (if r.val = 0 then ((m + 1 : ℕ) : ℤ) else (r.val : ℤ)) := by
      intro r
      have hconcat : ((F.cyclicConcat k).safeConcat F).rightBoundary r =
          (F.shiftBy (safeShift (F.cyclicConcat k) F)).rightBoundary r := by
        rw [rightBoundary_def, rowSum_safeConcat, safeConcat_shift, Nat.cast_add, ← add_assoc]
        have hrb : (F.cyclicConcat k).rightBoundary r =
            (F.shiftBy (safeShift (F.cyclicConcat k) F)).shift r :=
          safeShift_match hRk hL r
        have hrb' : (F.cyclicConcat k).shift r + ((F.cyclicConcat k).rowSum r : ℤ) =
            (F.shiftBy (safeShift (F.cyclicConcat k) F)).shift r := hrb
        rw [hrb', rightBoundary_def, rowSum_shiftBy]
      rw [hconcat, rightBoundary_shiftBy, hright r]
      ring
    refine ⟨?_, K + safeShift (F.cyclicConcat k) F + 1, fun i ↦ ?_⟩
    · rw [cyclicConcat_succ, cyclicConcatStep_def]
      exact isRightSkewed_rotate_of _ _ hstepRight
    · rw [cyclicConcat_succ, cyclicConcatStep_def, rightBoundary_rotate_of _ _ hstepRight i]
      ring

/-- After `m` cyclic concatenation steps, `F.cyclicConcat m` is skewed on both boundaries. -/
theorem isSkewed_cyclicConcat_last {m : ℕ} (F : BrickFence (m + 1)) (K : ℤ)
    (hright : ∀ i : Fin (m + 1),
      F.rightBoundary i = K + (if i.val = 0 then ((m + 1 : ℕ) : ℤ) else (i.val : ℤ)))
    (hL : F.IsLeftSkewed) :
    (F.cyclicConcat m).IsSkewed := by
  refine ⟨fun i hi ↦ ?_, (isRightSkewed_cyclicConcat F K hright hL m).1⟩
  rw [shift_cyclicConcat_last, shift_cyclicConcat_last]
  exact hL i hi

/-- Iterated cyclic concatenation preserves breakfreeness for all step counts `k`. -/
theorem isBreakfree_cyclicConcat {m : ℕ} (F : BrickFence (m + 1)) (K : ℤ)
    (hbf : F.IsBreakfree)
    (hright : ∀ i : Fin (m + 1),
      F.rightBoundary i = K + (if i.val = 0 then ((m + 1 : ℕ) : ℤ) else (i.val : ℤ)))
    (hL : F.IsLeftSkewed) (k : ℕ) :
    (F.cyclicConcat k).IsBreakfree := by
  induction k with
  | zero =>
    rw [cyclicConcat_zero, isBreakfree_rotate]
    exact hbf
  | succ k ih =>
    rw [cyclicConcat_succ, cyclicConcatStep_def, isBreakfree_rotate]
    exact isBreakfree_safeConcat ih (isRightSkewed_cyclicConcat F K hright hL k).1 hbf hL

/-- Cyclic concatenation up to `k ≤ m` preserves distinct brick widths within every row when the
source rows of `F` are pairwise disjoint. -/
theorem isDistinctBricks_cyclicConcat {m : ℕ} (F : BrickFence (m + 1))
    (hdist : F.IsDistinctBricks)
    (hdisj : ∀ r₁ r₂ : Fin (m + 1), r₁ ≠ r₂ → List.Disjoint (F.bricks r₁) (F.bricks r₂))
    {k : ℕ} (hk : k ≤ m) :
    (F.cyclicConcat k).IsDistinctBricks := by
  intro i
  rw [bricks_cyclicConcat, List.nodup_flatMap]
  refine ⟨fun r _ ↦ hdist r, ?_⟩
  exact (nodup_cyclicRowIndices hk i).pairwise_of_forall_ne fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne

/-- Cyclic concatenation up to `k ≤ m` preserves the proper-fence invariant when source rows have
pairwise disjoint brick lists. -/
theorem isProperFence_cyclicConcat {m n : ℕ} (F : BrickFence (m + 1))
    (hprop : F.IsProperFence n)
    (hdisj : ∀ r₁ r₂ : Fin (m + 1), r₁ ≠ r₂ → List.Disjoint (F.bricks r₁) (F.bricks r₂))
    {k : ℕ} (hk : k ≤ m) :
    (F.cyclicConcat k).IsProperFence n := by
  refine ⟨fun i b hb ↦ ?_, isDistinctBricks_cyclicConcat F hprop.2.1 hdisj hk, fun i b hb ↦ ?_⟩
  · rw [mem_bricks_cyclicConcat_iff] at hb
    rcases hb with ⟨r, _, hbr⟩
    exact hprop.1 r b hbr
  · rw [mem_bricks_cyclicConcat_iff] at hb
    rcases hb with ⟨r, _, hbr⟩
    exact hprop.2.2 r b hbr

/-- Every brick appearing in any row of `F` appears in every row of `F.cyclicConcat m`. -/
theorem mem_bricks_cyclicConcat_last_of_mem {m : ℕ} (F : BrickFence (m + 1))
    {r i : Fin (m + 1)} {b : ℕ} (hb : b ∈ F.bricks r) :
    b ∈ (F.cyclicConcat m).bricks i := by
  rw [mem_bricks_cyclicConcat_iff]
  refine ⟨r, ?_, hb⟩
  exact (perm_cyclicRowIndices_last m i).mem_iff.mpr (List.mem_finRange r)

/-- Every row of `F` occurs as a contiguous infix of every row of `F.cyclicConcat m`. -/
theorem infix_bricks_cyclicConcat_last {m : ℕ} (F : BrickFence (m + 1))
    (i r : Fin (m + 1)) :
    List.IsInfix (F.bricks r) ((F.cyclicConcat m).bricks i) := by
  have hr : r ∈ cyclicRowIndices m m i :=
    (perm_cyclicRowIndices_last m i).mem_iff.mpr (List.mem_finRange r)
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hr
  rw [bricks_cyclicConcat, hpq, List.flatMap_append, List.flatMap_cons]
  exact ⟨p.flatMap F.bricks, q.flatMap F.bricks, by simp⟩

end CyclicConcat

end BrickFence

/-! ### 2. Adjacent Brick Merging -/

section MergeAdjacent

/-- Replace an adjacent `[a, b]` or `[b, a]` brick pair in a list by `[a + b]`. -/
@[expose] def mergeAdjacentList (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then (a + b) :: mergeAdjacentList a b xs
    else x :: mergeAdjacentList a b (y :: xs)

lemma mergeAdjacentList_nil (a b : ℕ) : mergeAdjacentList a b [] = [] := rfl

lemma mergeAdjacentList_singleton (a b x : ℕ) : mergeAdjacentList a b [x] = [x] := rfl

/-- Adjacent pair merging is symmetric in the target pair `(a, b)`. -/
lemma mergeAdjacentList_symm (a b : ℕ) (xs : List ℕ) :
    mergeAdjacentList a b xs = mergeAdjacentList b a xs := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    have ih := mergeAdjacentList_symm a b xs
    have ih' := mergeAdjacentList_symm a b (y :: xs)
    unfold mergeAdjacentList
    by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) <;>
      by_cases h2 : (x = b ∧ y = a) ∨ (x = a ∧ y = b)
    · simp only [h1, h2, ↓reduceIte, Nat.add_comm a b, ih]
    · exfalso; exact h2 (h1.elim Or.inr Or.inl)
    · exfalso; exact h1 (h2.elim Or.inr Or.inl)
    · simp only [h1, h2, ↓reduceIte, ih']
termination_by xs.length

/-- If either `a` or `b` does not appear in `xs`, `mergeAdjacentList a b xs` leaves `xs`
unchanged. -/
lemma mergeAdjacentList_eq_self_of_notMem {a b : ℕ} {xs : List ℕ}
    (h : a ∉ xs ∨ b ∉ xs) : mergeAdjacentList a b xs = xs := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    unfold mergeAdjacentList
    have hpair : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h with hm | hm <;> simp at hm
    have htail : a ∉ y :: xs ∨ b ∉ y :: xs :=
      h.elim (fun ha ↦ Or.inl (fun hm ↦ ha (List.mem_cons_of_mem x hm)))
        (fun hb ↦ Or.inr (fun hm ↦ hb (List.mem_cons_of_mem x hm)))
    simp only [hpair, ↓reduceIte, mergeAdjacentList_eq_self_of_notMem htail]
termination_by xs.length

/-- Merging `[a, b]` or `[b, a]` inside `p ++ x :: y :: q` replaces `[x, y]` by `[a + b]` when
`a, b ∉ p` and at least one of `a, b` is absent from `q`. -/
lemma mergeAdjacentList_eq_of_append {a b x y : ℕ} {p q : List ℕ}
    (hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (ha_p : a ∉ p) (hb_p : b ∉ p) (hq : a ∉ q ∨ b ∉ q) :
    mergeAdjacentList a b (p ++ x :: y :: q) = p ++ (a + b) :: q := by
  induction p with
  | nil =>
    simp only [List.nil_append]
    unfold mergeAdjacentList
    simp only [hxy, ↓reduceIte, mergeAdjacentList_eq_self_of_notMem hq]
  | cons z zs ih =>
    rw [List.cons_append]
    cases hzs : zs ++ x :: y :: q with
    | nil =>
      exfalso
      have hlen := congrArg List.length hzs
      simp at hlen
    | cons w ws =>
      unfold mergeAdjacentList
      have hz_ne : ¬((z = a ∧ w = b) ∨ (z = b ∧ w = a)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact ha_p List.mem_cons_self
        · exact hb_p List.mem_cons_self
      simp only [hz_ne, ↓reduceIte, ← hzs]
      rw [ih (fun h ↦ ha_p (List.mem_cons_of_mem z h))
        (fun h ↦ hb_p (List.mem_cons_of_mem z h))]
      rfl

private lemma mergeAdjacentList_of_parts {a b x y : ℕ} {p q : List ℕ}
    (hnd : (p ++ x :: y :: q).Nodup)
    (hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    mergeAdjacentList a b (p ++ x :: y :: q) = p ++ (a + b) :: q := by
  have hdisj := List.nodup_append.mp hnd
  have htail := (List.nodup_cons.mp hdisj.2.1)
  have hx_p : x ∉ p := fun hx ↦ hdisj.2.2 x hx x List.mem_cons_self rfl
  have hy_p : y ∉ p := fun hy ↦ hdisj.2.2 y hy y (List.mem_cons_of_mem x List.mem_cons_self) rfl
  have hx_q : x ∉ q := fun hx ↦ htail.1 (List.mem_cons_of_mem y hx)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mergeAdjacentList_eq_of_append (Or.inl ⟨rfl, rfl⟩) hx_p hy_p (Or.inl hx_q)
  · exact mergeAdjacentList_eq_of_append (Or.inr ⟨rfl, rfl⟩) hy_p hx_p (Or.inr hx_q)

/-- If `xs` is duplicate-free and contains `[a, b]` or `[b, a]` as a contiguous infix,
`mergeAdjacentList a b xs` replaces that occurrence with `[a + b]`. -/
lemma mergeAdjacentList_of_infix {a b : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hinf : List.IsInfix [a, b] xs ∨ List.IsInfix [b, a] xs) :
    ∃ p q : List ℕ, xs = p ++ (if List.IsInfix [a, b] xs then [a, b] else [b, a]) ++ q ∧
      mergeAdjacentList a b xs = p ++ (a + b) :: q := by
  by_cases h1 : List.IsInfix [a, b] xs
  · simp only [h1, ↓reduceIte]
    rcases h1 with ⟨p, q, hpq⟩
    have hpq' : xs = p ++ a :: b :: q := by simpa [List.append_assoc] using hpq.symm
    refine ⟨p, q, by simpa [List.append_assoc] using hpq', ?_⟩
    rw [hpq']
    exact mergeAdjacentList_of_parts (hpq' ▸ hnd) (Or.inl ⟨rfl, rfl⟩)
  · have h2 : List.IsInfix [b, a] xs := hinf.resolve_left h1
    simp only [h1, ↓reduceIte]
    rcases h2 with ⟨p, q, hpq⟩
    have hpq' : xs = p ++ b :: a :: q := by simpa [List.append_assoc] using hpq.symm
    refine ⟨p, q, by simpa [List.append_assoc] using hpq', ?_⟩
    rw [hpq']
    exact mergeAdjacentList_of_parts (hpq' ▸ hnd) (Or.inr ⟨rfl, rfl⟩)

/-- Adjacent brick merging preserves the total list sum. -/
lemma sum_mergeAdjacentList (a b : ℕ) (xs : List ℕ) :
    (mergeAdjacentList a b xs).sum = xs.sum := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    have ih1 := sum_mergeAdjacentList a b xs
    have ih2 := sum_mergeAdjacentList a b (y :: xs)
    unfold mergeAdjacentList
    split_ifs with hxy
    · simp only [List.sum_cons, ih1]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · simp only [List.sum_cons, ih2]
termination_by xs.length

private lemma mem_mergeAdjacent_parts_iff {a b x y : ℕ} {p q : List ℕ}
    (hnd : (p ++ x :: y :: q).Nodup)
    (hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) (z : ℕ) :
    z ∈ p ++ (a + b) :: q ↔ z = a + b ∨ (z ∈ p ++ x :: y :: q ∧ z ≠ a ∧ z ≠ b) := by
  have hdisj := List.nodup_append.mp hnd
  have htail := List.nodup_cons.mp hdisj.2.1
  have htail2 := List.nodup_cons.mp htail.2
  have hx_p : x ∉ p := fun hx ↦ hdisj.2.2 x hx x List.mem_cons_self rfl
  have hy_p : y ∉ p := fun hy ↦ hdisj.2.2 y hy y (List.mem_cons_of_mem x List.mem_cons_self) rfl
  have hx_q : x ∉ q := fun hx ↦ htail.1 (List.mem_cons_of_mem y hx)
  have hy_q : y ∉ q := htail2.1
  have hxa : x = a ∨ x = b := hxy.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hya : y = b ∨ y = a := hxy.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  have ha_p : a ∉ p := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb_p : b ∉ p := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have ha_q : a ∉ q := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb_q : b ∉ q := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (hp | rfl | hq)
    · exact Or.inr ⟨Or.inl hp, fun h ↦ ha_p (h ▸ hp), fun h ↦ hb_p (h ▸ hp)⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr hq)), fun h ↦ ha_q (h ▸ hq),
        fun h ↦ hb_q (h ▸ hq)⟩
  · rintro (rfl | ⟨(hp | rfl | rfl | hq), hza, hzb⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hp
    · exfalso; rcases hxa with rfl | rfl <;> contradiction
    · exfalso; rcases hya with rfl | rfl <;> contradiction
    · exact Or.inr (Or.inr hq)

/-- Membership characterization for `mergeAdjacentList a b xs` when `[a, b]` or `[b, a]` occurs
as a contiguous infix in a duplicate-free list `xs`. -/
lemma mem_mergeAdjacentList_iff_of_infix {a b : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup)
    (hinf : List.IsInfix [a, b] xs ∨ List.IsInfix [b, a] xs) (z : ℕ) :
    z ∈ mergeAdjacentList a b xs ↔ z = a + b ∨ (z ∈ xs ∧ z ≠ a ∧ z ≠ b) := by
  obtain ⟨p, q, hxs, hm⟩ := mergeAdjacentList_of_infix hnd hinf
  rw [hm]
  split_ifs at hxs with h1
  · have hxs' : xs = p ++ a :: b :: q := by simpa [List.append_assoc] using hxs
    simpa [hxs'] using mem_mergeAdjacent_parts_iff (hxs' ▸ hnd) (Or.inl ⟨rfl, rfl⟩) z
  · have hxs' : xs = p ++ b :: a :: q := by simpa [List.append_assoc] using hxs
    simpa [hxs'] using mem_mergeAdjacent_parts_iff (hxs' ▸ hnd) (Or.inr ⟨rfl, rfl⟩) z

/-- Duplicate-freeness is preserved by `mergeAdjacentList a b` when `[a, b]` or `[b, a]` occurs
as a contiguous infix and `a + b` does not already occur in `xs`. -/
lemma nodup_mergeAdjacentList_of_infix {a b : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hnot : a + b ∉ xs)
    (hinf : List.IsInfix [a, b] xs ∨ List.IsInfix [b, a] xs) :
    (mergeAdjacentList a b xs).Nodup := by
  obtain ⟨p, q, hxs, hm⟩ := mergeAdjacentList_of_infix hnd hinf
  rw [hm]
  have hnd' : (p ++ (if List.IsInfix [a, b] xs then [a, b] else [b, a]) ++ q).Nodup := hxs ▸ hnd
  rw [List.append_assoc, List.nodup_append] at hnd'
  have hp_nd : p.Nodup := hnd'.1
  have hq_nd : q.Nodup := by
    split_ifs at hnd' <;> exact hnd'.2.1.of_append_right
  have hpq_disj : ∀ x ∈ p, ∀ y ∈ q, x ≠ y := by
    intro x hx y hy
    apply hnd'.2.2 x hx y
    split_ifs <;> simp [hy]
  have hp_ab : a + b ∉ p := fun h ↦ hnot (by rw [hxs]; simp [h])
  have hq_ab : a + b ∉ q := fun h ↦ hnot (by rw [hxs]; simp [h])
  rw [List.nodup_append, List.nodup_cons]
  refine ⟨hp_nd, ⟨hq_ab, hq_nd⟩, fun x hx y hy heq ↦ ?_⟩
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hp_ab (heq ▸ hx)
  · exact hpq_disj x hx y hy heq

/-- Partial sums of `mergeAdjacentList a b xs` always form a `List.Sublist` of those of `xs`,
requiring no side conditions on `xs`. -/
theorem intScanl_mergeAdjacentList_sublist (s : ℤ) (a b : ℕ) (xs : List ℕ) :
    List.Sublist (intScanl s (mergeAdjacentList a b xs)) (intScanl s xs) := by
  match xs with
  | [] => simp [mergeAdjacentList]
  | [x] => simp [mergeAdjacentList]
  | x :: y :: xs =>
    have ih1 := intScanl_mergeAdjacentList_sublist (s + (x : ℤ) + (y : ℤ)) a b xs
    have ih2 := intScanl_mergeAdjacentList_sublist (s + (x : ℤ)) a b (y :: xs)
    unfold mergeAdjacentList
    split_ifs with hxy
    · rw [intScanl_cons, intScanl_cons, intScanl_cons]
      refine List.Sublist.cons_cons s (List.Sublist.cons (s + (x : ℤ)) ?_)
      have hsum : (a + b : ℤ) = (x : ℤ) + (y : ℤ) := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [Nat.cast_add, add_assoc, hsum, ← add_assoc]
      exact ih1
    · rw [intScanl_cons, intScanl_cons]
      exact List.Sublist.cons_cons s ih2
termination_by xs.length

namespace BrickFence

/-- Merge an optional target pair `{a, b}` in each row of a fence `F`. -/
@[expose] def mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ)) :
    BrickFence h :=
  ⟨F.shift, fun i ↦ match target i with
    | none => F.bricks i
    | some (a, b) => mergeAdjacentList a b (F.bricks i)⟩

@[simp, grind =]
lemma mergeAdjacent_shift {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ))
    (i : Fin h) :
    (F.mergeAdjacent target).shift i = F.shift i := rfl

lemma mergeAdjacent_bricks_none {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ))
    {i : Fin h} (ht : target i = none) :
    (F.mergeAdjacent target).bricks i = F.bricks i := by
  simp [mergeAdjacent, ht]

lemma mergeAdjacent_bricks_some {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ))
    {i : Fin h} {a b : ℕ} (ht : target i = some (a, b)) :
    (F.mergeAdjacent target).bricks i = mergeAdjacentList a b (F.bricks i) := by
  simp [mergeAdjacent, ht]

/-- Merging adjacent bricks preserves row sums. -/
@[simp, grind =]
lemma rowSum_mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ))
    (i : Fin h) :
    (F.mergeAdjacent target).rowSum i = F.rowSum i := by
  rw [rowSum_def, rowSum_def]
  cases ht : target i with
  | none => rw [mergeAdjacent_bricks_none F target ht]
  | some p =>
    rw [mergeAdjacent_bricks_some F target ht]
    exact sum_mergeAdjacentList p.1 p.2 (F.bricks i)

/-- Merging adjacent bricks preserves the right boundary of every row. -/
@[simp, grind =]
lemma rightBoundary_mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ))
    (i : Fin h) :
    (F.mergeAdjacent target).rightBoundary i = F.rightBoundary i := by
  simp [rightBoundary_def]

/-- Merging adjacent bricks preserves left-skewness. -/
@[simp]
lemma isLeftSkewed_mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ)) :
    (F.mergeAdjacent target).IsLeftSkewed ↔ F.IsLeftSkewed := Iff.rfl

/-- Merging adjacent bricks preserves right-skewness. -/
@[simp]
lemma isRightSkewed_mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ)) :
    (F.mergeAdjacent target).IsRightSkewed ↔ F.IsRightSkewed := by
  simp [isRightSkewed_iff]

/-- Merging adjacent bricks preserves skewness on both boundaries. -/
@[simp]
lemma isSkewed_mergeAdjacent {h : ℕ} (F : BrickFence h) (target : Fin h → Option (ℕ × ℕ)) :
    (F.mergeAdjacent target).IsSkewed ↔ F.IsSkewed := by
  simp [isSkewed_iff]

/-- Partial sums of each row after `mergeAdjacent` form a sublist of the original row partial
sums. -/
theorem rowPartialSums_mergeAdjacent_sublist {h : ℕ} (F : BrickFence h)
    (target : Fin h → Option (ℕ × ℕ)) (i : Fin h) :
    List.Sublist ((F.mergeAdjacent target).rowPartialSums i) (F.rowPartialSums i) := by
  rw [rowPartialSums_def, rowPartialSums_def, mergeAdjacent_shift]
  cases ht : target i with
  | none =>
    rw [mergeAdjacent_bricks_none F target ht]
  | some p =>
    rw [mergeAdjacent_bricks_some F target ht]
    exact intScanl_mergeAdjacentList_sublist (F.shift i) p.1 p.2 (F.bricks i)

/-- Merging adjacent bricks in any subset of rows preserves breakfreeness unconditionally. -/
theorem isBreakfree_mergeAdjacent {h : ℕ} {F : BrickFence h} (hbf : F.IsBreakfree)
    (target : Fin h → Option (ℕ × ℕ)) :
    (F.mergeAdjacent target).IsBreakfree :=
  isBreakfree_of_rowPartialSums_sublist hbf (F.rowPartialSums_mergeAdjacent_sublist target)

end BrickFence

end MergeAdjacent

end PaperLib.Combinatorics

end

/-! ### 3. Permutation Conversion and Completion -/

public section

namespace PaperLib.Combinatorics

section Completion

private lemma sum_range'_one (n : ℕ) : (List.range' 1 n).sum = barrycadeWidth n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat (s := 1) (n := n) (step := 1), List.sum_append, List.sum_singleton,
      ih, barrycadeWidth_succ]
    omega

private theorem perm_range'_of_mem_iff {xs : List ℕ} {n : ℕ} (hnd : xs.Nodup)
    (hle : ∀ b ∈ xs, 1 ≤ b ∧ b ≤ n) (hmem : ∀ k, 1 ≤ k → k ≤ n → k ∈ xs) :
    List.Perm xs (List.range' 1 n) := by
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr fun x ↦ ?_
  rw [List.mem_range']
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := hle x hx
    exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact hmem (1 + 1 * k) (by omega) (by omega)

private def listToFinFun {n : ℕ} (l : List ℕ) (hl : List.Perm l (List.range' 1 n)) :
    Fin n → Fin n :=
  fun k ↦
    have hk : k.val < l.length := by rw [hl.length_eq, List.length_range']; exact k.isLt
    have hmem := hl.mem_iff.mp (List.getElem_mem hk)
    ⟨l[k.val] - 1, by
      rw [List.mem_range'] at hmem
      obtain ⟨j, hj, hbj⟩ := hmem
      omega⟩

private lemma listToFinFun_inj {n : ℕ} {l : List ℕ} (hl : List.Perm l (List.range' 1 n)) :
    Function.Injective (listToFinFun l hl) := by
  intro k₁ k₂ heq
  have hk₁ : k₁.val < l.length := by rw [hl.length_eq, List.length_range']; exact k₁.isLt
  have hk₂ : k₂.val < l.length := by rw [hl.length_eq, List.length_range']; exact k₂.isLt
  have hm₁ := hl.mem_iff.mp (List.getElem_mem hk₁)
  have hm₂ := hl.mem_iff.mp (List.getElem_mem hk₂)
  rw [List.mem_range'] at hm₁ hm₂
  rcases hm₁ with ⟨j₁, _, hbj₁⟩
  rcases hm₂ with ⟨j₂, _, hbj₂⟩
  have hv : l[k₁.val] - 1 = l[k₂.val] - 1 := Fin.mk.inj heq
  have hval : l[k₁.val] = l[k₂.val] := by omega
  have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range'
  have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨k₁.val, hk₁⟩) (a₂ :=
      ⟨k₂.val, hk₂⟩) hval
  exact Fin.ext (Fin.mk.inj hinj)

/-- Convert a list permutation of `1..n` into an `Equiv.Perm (Fin n)`. -/
noncomputable def listToPerm {n : ℕ} (l : List ℕ) (hl : List.Perm l (List.range' 1 n)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (listToFinFun l hl) (Finite.injective_iff_bijective.mp (listToFinFun_inj hl))

/-- Applying `listToPerm l hl` at index `k` and adding `1` recovers `l[k]`. -/
@[simp, grind =]
lemma listToPerm_apply_add_one {n : ℕ} (l : List ℕ) (hl : List.Perm l (List.range' 1 n))
    (k : Fin n) :
    (listToPerm l hl k).val + 1 =
      l[k.val]'(by rw [hl.length_eq, List.length_range']; exact k.isLt) := by
  have hk : k.val < l.length := by rw [hl.length_eq, List.length_range']; exact k.isLt
  have hm := hl.mem_iff.mp (List.getElem_mem hk)
  rw [List.mem_range'] at hm
  rcases hm with ⟨j, _, hbj⟩
  change (listToFinFun l hl k).val + 1 = l[k.val]
  dsimp [listToFinFun]
  omega

/-- Shifted prefix sums of `listToPerm l hl` match the entries of `intScanl a l`. -/
lemma prefixSum_listToPerm_eq_getElem {n : ℕ} (l : List ℕ) (hl : List.Perm l (List.range' 1 n))
    (a : ℤ) {j : ℕ} (hj : j ≤ n) :
    a + ((TauCeti.prefixSum j (fun k : Fin n ↦ (listToPerm l hl k).val + 1) : ℕ) : ℤ) =
      (intScanl a l)[j]'(by rw [length_intScanl, hl.length_eq, List.length_range']; omega) := by
  have hj' : j ≤ l.length := by rw [hl.length_eq, List.length_range']; exact hj
  rw [getElem_intScanl a l j hj']
  congr 1
  rw [TauCeti.prefixSum_eq_sum_castLE hj, TauCeti.prefixSum_eq_sum_castLE hj', Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Fin.castLE, listToPerm_apply_add_one]

namespace BrickFence

/-- Convert row `i` of a full proper fence `F` of order `n` to `Equiv.Perm (Fin n)`. -/
noncomputable def toPerm {h n : ℕ} (F : BrickFence h) (hprop : F.IsProperFence n)
    (hfull : ∀ i k, 1 ≤ k → k ≤ n → k ∈ F.bricks i) (i : Fin h) : Equiv.Perm (Fin n) :=
  listToPerm (F.bricks i)
    (perm_range'_of_mem_iff (hprop.2.1 i) (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩)
      (hfull i))

/-- Applying `F.toPerm hprop hfull i` at index `k` and adding `1` recovers `(F.bricks i)[k]`. -/
@[simp, grind =]
lemma toPerm_apply_add_one {h n : ℕ} (F : BrickFence h) (hprop : F.IsProperFence n)
    (hfull : ∀ i k, 1 ≤ k → k ≤ n → k ∈ F.bricks i) (i : Fin h) (k : Fin n) :
    (F.toPerm hprop hfull i k).val + 1 =
      (F.bricks i)[k.val]'(by
        have hlen : (F.bricks i).length = n := by
          simpa [List.length_range'] using (perm_range'_of_mem_iff (hprop.2.1 i)
            (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩) (hfull i)).length_eq
        rw [hlen]
        exact k.isLt) :=
  listToPerm_apply_add_one (F.bricks i) _ k

/-- Entry `j` of `(F.rowPartialSums i)` equals `F.shift i` plus the `j`-th prefix sum of
`F.toPerm`. -/
lemma rowPartialSums_getElem_toPerm {h n : ℕ} (F : BrickFence h) (hprop : F.IsProperFence n)
    (hfull : ∀ i k, 1 ≤ k → k ≤ n → k ∈ F.bricks i) (i : Fin h) {j : ℕ} (hj : j ≤ n) :
    (F.rowPartialSums i)[j]'(by
      have hlen : (F.bricks i).length = n := by
        simpa [List.length_range'] using (perm_range'_of_mem_iff (hprop.2.1 i)
          (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩) (hfull i)).length_eq
      rw [F.length_rowPartialSums, hlen]; omega) =
      F.shift i + ((TauCeti.prefixSum j (fun k ↦ (F.toPerm hprop hfull i k).val + 1) : ℕ) : ℤ) :=
  (prefixSum_listToPerm_eq_getElem (F.bricks i) _ (F.shift i) hj).symm

private lemma rowPartialSums_succ_mem_tail {h : ℕ} (F : BrickFence h) (i : Fin h)
    {j : ℕ} (hj : j < (F.bricks i).length) :
    (F.rowPartialSums i)[j + 1]'(by rw [F.length_rowPartialSums]; omega) ∈
      (F.rowPartialSums i).tail := by
  rw [List.mem_iff_getElem]
  refine ⟨j, by rw [List.length_tail, F.length_rowPartialSums]; omega, ?_⟩
  rw [List.getElem_tail]

/-- Complete a full breakfree fence whose row shifts are `1, ..., h` (with `h ≤ barrycadeWidth n`)
into a breakfree corral of height `h` and order `n`. -/
theorem toBreakfreeCorral {h n : ℕ} (F : BrickFence h) (_hn : 1 ≤ n)
    (hw : h ≤ barrycadeWidth n)
    (hprop : F.IsProperFence n) (hfull : ∀ i k, 1 ≤ k → k ≤ n → k ∈ F.bricks i)
    (hbf : F.IsBreakfree) (hshift : ∀ i : Fin h, F.shift i = (i.val : ℤ) + 1) :
    HasBreakfreeCorral h n := by
  let ρ : Fin h → Equiv.Perm (Fin n) := F.toPerm hprop hfull
  let τ : Fin h → ℤ := F.shift
  refine ⟨ρ, τ, ?_⟩
  have hlen : ∀ i : Fin h, (F.bricks i).length = n := fun i ↦ by
    simpa [List.length_range'] using (perm_range'_of_mem_iff (hprop.2.1 i)
      (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩) (hfull i)).length_eq
  have hsum : ∀ i : Fin h, F.rowSum i = barrycadeWidth n := fun i ↦ by
    rw [rowSum_def]
    have hperm := perm_range'_of_mem_iff (hprop.2.1 i)
      (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩) (hfull i)
    rw [hperm.sum_eq, sum_range'_one]
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  rw [corralPartialSum_def, corralPartialSum_def] at heq
  let s₁ : ℤ := (F.rowPartialSums i₁)[j₁.val + 1]'(by
    rw [F.length_rowPartialSums, hlen]; exact Nat.succ_lt_succ j₁.isLt)
  let s₂ : ℤ := (F.rowPartialSums i₂)[j₂.val + 1]'(by
    rw [F.length_rowPartialSums, hlen]; exact Nat.succ_lt_succ j₂.isLt)
  have hs₁ : s₁ = F.shift i₁ + ((TauCeti.prefixSum (j₁.val + 1)
      (fun k ↦ (ρ i₁ k).val + 1) : ℕ) : ℤ) :=
    F.rowPartialSums_getElem_toPerm hprop hfull i₁ (Nat.succ_le_of_lt j₁.isLt)
  have hs₂ : s₂ = F.shift i₂ + ((TauCeti.prefixSum (j₂.val + 1)
      (fun k ↦ (ρ i₂ k).val + 1) : ℕ) : ℤ) :=
    F.rowPartialSums_getElem_toPerm hprop hfull i₂ (Nat.succ_le_of_lt j₂.isLt)
  have hzmod : (s₁ : ZMod (barrycadeWidth n)) = (s₂ : ZMod (barrycadeWidth n)) := by
    rw [hs₁, hs₂]
    exact heq
  have hs₁_tail : s₁ ∈ (F.rowPartialSums i₁).tail :=
    F.rowPartialSums_succ_mem_tail i₁ (by rw [hlen]; exact j₁.isLt)
  have hs₂_tail : s₂ ∈ (F.rowPartialSums i₂).tail :=
    F.rowPartialSums_succ_mem_tail i₂ (by rw [hlen]; exact j₂.isLt)
  have hs₁_bounds : 2 ≤ s₁ ∧ s₁ ≤ barrycadeWidth n + (h : ℤ) := by
    have hbd := F.mem_rowPartialSums_bounds i₁ (List.mem_of_mem_tail hs₁_tail)
    have hlt := lt_of_mem_rowPartialSums_tail (hbf.nodup_rowPartialSums i₁) hs₁_tail
    have hsh := hshift i₁
    have hrb : F.rightBoundary i₁ = (i₁.val : ℤ) + 1 + (barrycadeWidth n : ℤ) := by
      rw [rightBoundary_def, hsh, hsum i₁]
    omega
  have hs₂_bounds : 2 ≤ s₂ ∧ s₂ ≤ barrycadeWidth n + (h : ℤ) := by
    have hbd := F.mem_rowPartialSums_bounds i₂ (List.mem_of_mem_tail hs₂_tail)
    have hlt := lt_of_mem_rowPartialSums_tail (hbf.nodup_rowPartialSums i₂) hs₂_tail
    have hsh := hshift i₂
    have hrb : F.rightBoundary i₂ = (i₂.val : ℤ) + 1 + (barrycadeWidth n : ℤ) := by
      rw [rightBoundary_def, hsh, hsum i₂]
    omega
  have hdiff : ((barrycadeWidth n : ℕ) : ℤ) ∣ s₁ - s₂ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub s₂ s₁ _).mp hzmod.symm
  have hseq : s₁ = s₂ := by
    by_contra hne
    rcases hdiff with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at hq; omega)
    have hq_abs : q = 1 ∨ q = -1 := by
      by_contra hq1
      have hge2 : 2 ≤ q ∨ q ≤ -2 := by omega
      rcases hge2 with hge | hle
      · have : 2 * (barrycadeWidth n : ℤ) ≤ (barrycadeWidth n : ℤ) * q := by nlinarith
        omega
      · have : (barrycadeWidth n : ℤ) * q ≤ -(2 * (barrycadeWidth n : ℤ)) := by nlinarith
        omega
    rcases hq_abs with rfl | rfl
    · let r : Fin h := ⟨(s₂ - 1).toNat, by omega⟩
      have hr : F.shift r = s₂ := by rw [hshift r]; simp [r]; omega
      have hmem_r : s₂ ∈ F.rowPartialSums r := hr ▸ F.shift_mem_rowPartialSums r
      have heq_row : i₂ = r :=
        hbf.row_eq_of_mem_rowPartialSums (List.mem_of_mem_tail hs₂_tail) hmem_r
      have htail' : s₂ ∈ (F.rowPartialSums r).tail := heq_row ▸ hs₂_tail
      have hlt := lt_of_mem_rowPartialSums_tail (hbf.nodup_rowPartialSums r) htail'
      omega
    · let r : Fin h := ⟨(s₁ - 1).toNat, by omega⟩
      have hr : F.shift r = s₁ := by rw [hshift r]; simp [r]; omega
      have hmem_r : s₁ ∈ F.rowPartialSums r := hr ▸ F.shift_mem_rowPartialSums r
      have heq_row : i₁ = r :=
        hbf.row_eq_of_mem_rowPartialSums (List.mem_of_mem_tail hs₁_tail) hmem_r
      have htail' : s₁ ∈ (F.rowPartialSums r).tail := heq_row ▸ hs₁_tail
      have hlt := lt_of_mem_rowPartialSums_tail (hbf.nodup_rowPartialSums r) htail'
      omega
  have hinj := hbf.inj
    (a₁ := ⟨i₁, ⟨j₁.val + 1, by rw [hlen]; exact Nat.succ_lt_succ j₁.isLt⟩⟩)
    (a₂ := ⟨i₂, ⟨j₂.val + 1, by rw [hlen]; exact Nat.succ_lt_succ j₂.isLt⟩⟩)
    hseq
  have hi_eq : i₁ = i₂ := congrArg Sigma.fst hinj
  subst hi_eq
  have hj_eq := eq_of_heq (Sigma.ext_iff.mp hinj).2
  have hj_val : j₁.val + 1 = j₂.val + 1 := Fin.mk.inj hj_eq
  exact Prod.ext rfl (Fin.ext (Nat.succ.inj hj_val))

private lemma pairwise_finRange_disjoint_iff {h : ℕ} {L : Fin h → List ℤ} :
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

/-- Complete a full proper fence `B` with uniform zero shifts into a breakfree barrycade whenever
its interior partial sums form sublists of the row partial sums of a breakfree fence `G`. -/
theorem toBreakfreeBarrycade_of_sublist {h n : ℕ} (B G : BrickFence h)
    (hprop : B.IsProperFence n) (hfull : ∀ i k, 1 ≤ k → k ≤ n → k ∈ B.bricks i)
    (hbf : G.IsBreakfree)
    (hshift : ∀ i : Fin h, B.shift i = 0)
    (hsub : ∀ i : Fin h, List.Sublist ((B.rowPartialSums i).dropLast.tail) (G.rowPartialSums i)) :
    HasBreakfreeBarrycade h n := by
  let ρ : Fin h → Equiv.Perm (Fin n) := B.toPerm hprop hfull
  refine ⟨ρ, ?_⟩
  have hlen : ∀ i : Fin h, (B.bricks i).length = n := fun i ↦ by
    simpa [List.length_range'] using (perm_range'_of_mem_iff (hprop.2.1 i)
      (fun b hb ↦ ⟨hprop.1 i b hb, hprop.2.2 i b hb⟩) (hfull i)).length_eq
  have hflat_nodup :
      ((List.finRange h).flatMap (fun i ↦ (B.rowPartialSums i).dropLast.tail)).Nodup :=
    (List.Sublist.flatMap_right (List.finRange h) (fun i _ ↦ hsub i)).nodup hbf
  have hpair := List.nodup_flatMap.mp hflat_nodup
  have hdisj : ∀ {i₁ i₂ : Fin h}, i₁ ≠ i₂ →
      List.Disjoint ((B.rowPartialSums i₁).dropLast.tail) ((B.rowPartialSums i₂).dropLast.tail) :=
    fun hne ↦ pairwise_finRange_disjoint_iff.mp hpair.2 hne
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only [ρ] at heq
  rw [barrycadePartialSum_def, barrycadePartialSum_def] at heq
  have hs_eq : ((B.rowPartialSums i₁).dropLast.tail)[j₁.val]'(by
      rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega) =
      ((B.rowPartialSums i₂).dropLast.tail)[j₂.val]'(by
        rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega) := by
    rw [List.getElem_tail, List.getElem_dropLast, List.getElem_tail, List.getElem_dropLast]
    rw [B.rowPartialSums_getElem_toPerm hprop hfull i₁ (by omega),
      B.rowPartialSums_getElem_toPerm hprop hfull i₂ (by omega), hshift i₁, hshift i₂]
    omega
  have hi : i₁ = i₂ := by
    by_contra hne
    have hm₁ : ((B.rowPartialSums i₁).dropLast.tail)[j₁.val]'(by
        rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega) ∈
        (B.rowPartialSums i₁).dropLast.tail := List.getElem_mem _
    have hm₂ : ((B.rowPartialSums i₂).dropLast.tail)[j₂.val]'(by
        rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega) ∈
        (B.rowPartialSums i₂).dropLast.tail := List.getElem_mem _
    exact hdisj hne hm₁ (hs_eq ▸ hm₂)
  subst hi
  have hnd := hpair.1 i₁ (List.mem_finRange i₁)
  have hidx := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨j₁.val, by
      rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega⟩)
    (a₂ := ⟨j₂.val, by
      rw [List.length_tail, List.length_dropLast, B.length_rowPartialSums, hlen]; omega⟩)
    hs_eq
  exact Prod.ext rfl (Fin.ext (Fin.mk.inj hidx))

end BrickFence

end Completion

end PaperLib.Combinatorics

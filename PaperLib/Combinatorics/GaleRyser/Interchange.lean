/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Basic

import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Ryser--Anstee Box Interchanges and Anstee--Brualdi--Ross Joint Realizations

This module develops the interchange-walk and joint-decomposition theory for integer and
`{0, 1}`-valued matrices with prescribed row and column sums:

1. **Elementary `2 × 2` interchanges (`Matrix.interchangeDelta`, `Matrix.IsInterchangeStep`,
   `Matrix.IsBoxInterchangeStep`)**: the balanced rank-one perturbation
   `(e_{i₁} - e_{i₂}) (e_{j₁} - e_{j₂})ᵀ` in `Matrix α β ℤ`, its skew-symmetry under row or column
   swaps, corner evaluations, line-sum vanishing, single-step interchange relation
   `Matrix.IsInterchangeStep` (together with its ordered-index characterization
   `Matrix.isInterchangeStep_iff_lt` on linearly ordered index types), and box-constrained steps
   `Matrix.IsBoxInterchangeStep ℓ u`.
2. **Ryser--Anstee uniform-box interchange connectivity (`Matrix.reflTransGen_isBoxInterchangeStep`,
   `Matrix.exists_interchange_seq_of_icc`)**: any two matrices `A, B : Matrix α β ℤ` on finite
   index types with entries in `[ℓ, u]` and equal row and column sums are connected by a finite
   chain of `[ℓ, u]`-preserving elementary `2 × 2` interchanges, proved by strong induction on the
   `ℓ₁` distance `∑ i, ∑ j, (A i j - B i j).natAbs` via a shortest positive-length closed walk in
   the signed difference bipartite digraph on `α ⊕ β`, with specializations to `{0, 1}`
   (Ryser's theorem), `{0, 1, ..., p}` (Anstee's theorem), and `{-1, 0, 1}`.
3. **Anstee--Brualdi--Ross joint `{0, 1}`-realization theorem
   (`Matrix.exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff`)**: when `0 ≤ S₁ j` for all
   `j` and `k ≤ R₁ i ≤ k + 1` for all `i`, entrywise disjoint `{0, 1}`-matrices `B₁, B₂` realizing
   `(R₁, S₁)` and `(R - R₁, S - S₁)` exist if and only if both `(R, S)` and `(R - R₁, S - S₁)` admit
   `{0, 1}`-matrix realizations, proved by minimizing the overlap defect
   `|{(i, j) | A i j = 0 ∧ C i j = 1}|` and analyzing sinks of the reachable subdigraph via
   `Digraph.IsAcyclic.exists_isSink`.
4. **Non-vacuity and sharpness witnesses**: multi-step `[0, 2]` and `{0, 1}` interchange chains not
   reducible to a single interchange, a joint `{0, 1}`-realization witness on `Fin 3 × Fin 3`
   exercising both `k` and `k + 1`, and sharpness counterexamples when either `k ≤ R₁ i ≤ k + 1` or
   `0 ≤ S₁ j` is dropped.

## Main declarations

* `Matrix.interchangeDelta`, `Matrix.interchangeDelta_def`, `Matrix.interchangeDelta_apply`,
  `Matrix.interchangeDelta_swap_rows`, `Matrix.interchangeDelta_swap_cols`,
  `Matrix.interchangeDelta_swap_rows_cols`, `Matrix.interchangeDelta_transpose`,
  `Matrix.interchangeDelta_self_left`, `Matrix.interchangeDelta_self_right`,
  `Matrix.interchangeDelta_apply_fst_fst`, `Matrix.interchangeDelta_apply_fst_snd`,
  `Matrix.interchangeDelta_apply_snd_fst`, `Matrix.interchangeDelta_apply_snd_snd`,
  `Matrix.interchangeDelta_apply_of_ne_rows`, `Matrix.interchangeDelta_apply_of_ne_cols`,
  `Matrix.rowSum_interchangeDelta`, `Matrix.colSum_interchangeDelta`
* `Matrix.IsInterchangeStep`, `Matrix.isInterchangeStep_def`, `Matrix.isInterchangeStep_iff`,
  `Matrix.IsInterchangeStep.symm`, `Matrix.isInterchangeStep_comm`, `Matrix.IsInterchangeStep.ne`,
  `Matrix.IsInterchangeStep.transpose`, `Matrix.isInterchangeStep_transpose_iff`,
  `Matrix.IsInterchangeStep.rowSum_eq`, `Matrix.IsInterchangeStep.colSum_eq`,
  `Matrix.isInterchangeStep_iff_lt`
* `Matrix.IsBoxInterchangeStep`, `Matrix.isBoxInterchangeStep_def`,
  `Matrix.isBoxInterchangeStep_iff`, `Matrix.IsBoxInterchangeStep.symm`,
  `Matrix.isBoxInterchangeStep_comm`, `Matrix.IsBoxInterchangeStep.rowSum_eq`,
  `Matrix.IsBoxInterchangeStep.colSum_eq`
* `Matrix.reflTransGen_isBoxInterchangeStep`, `Matrix.exists_interchange_seq_of_icc`,
  `Matrix.isZeroOneValued_int_iff_icc`, `Matrix.reflTransGen_isBoxInterchangeStep_zero_one`,
  `Matrix.exists_interchange_seq_of_isZeroOneValued`,
  `Matrix.exists_interchange_seq_of_nonneg_le`,
  `Matrix.exists_interchange_seq_of_neg_one_le_and_le_one`
* `Matrix.exists_areDisjointBinary_isZeroOneValued_fintype_iff`,
  `Matrix.exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff`,
  `Matrix.exists_areDisjointBinary_isZeroOneValued_nat_iff`
* `Matrix.exists_boxInterchangeStep_two_steps_fin2`,
  `Matrix.exists_zeroOne_interchange_two_steps_fin3`,
  `Matrix.exists_joint_realization_witness_fin3`,
  `Matrix.exists_not_joint_realization_without_row_gap_fin2`,
  `Matrix.exists_not_joint_realization_without_col_nonneg_fin2`

## References

* Richard A. Brualdi, Geir Dahl, *Sign-restricted matrices of $0$'s, $1$'s, and $-1$'s*,
  arXiv:2101.04150 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Relation

namespace Matrix

/-! ### 1. Elementary `2 × 2` interchange delta and step relations -/

section InterchangeDelta

variable {α β : Type*}

section DecidableIndex

variable [DecidableEq α] [DecidableEq β]

/-- The elementary `2 × 2` interchange delta matrix `(e_{i₁} - e_{i₂}) (e_{j₁} - e_{j₂})ᵀ` in
`Matrix α β ℤ`, equal to `+1` at `(i₁, j₁)` and `(i₂, j₂)`, `-1` at `(i₁, j₂)` and `(i₂, j₁)`,
and `0` elsewhere whenever `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
def interchangeDelta (i₁ i₂ : α) (j₁ j₂ : β) : Matrix α β ℤ :=
  Matrix.of fun i j ↦
    ((if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)) *
      ((if j = j₁ then 1 else 0) - (if j = j₂ then 1 else 0))

lemma interchangeDelta_def (i₁ i₂ : α) (j₁ j₂ : β) :
    interchangeDelta i₁ i₂ j₁ j₂ =
      Matrix.of fun i j ↦
        ((if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)) *
          ((if j = j₁ then 1 else 0) - (if j = j₂ then 1 else 0)) := rfl

@[simp, grind =]
lemma interchangeDelta_apply (i₁ i₂ i : α) (j₁ j₂ j : β) :
    interchangeDelta i₁ i₂ j₁ j₂ i j =
      ((if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)) *
        ((if j = j₁ then 1 else 0) - (if j = j₂ then 1 else 0)) := rfl

/-- Swapping the two row indices negates `interchangeDelta`. -/
theorem interchangeDelta_swap_rows (i₁ i₂ : α) (j₁ j₂ : β) :
    interchangeDelta i₂ i₁ j₁ j₂ = -interchangeDelta i₁ i₂ j₁ j₂ := by
  ext i j; simp only [interchangeDelta_apply, Matrix.neg_apply]; ring

/-- Swapping the two column indices negates `interchangeDelta`. -/
theorem interchangeDelta_swap_cols (i₁ i₂ : α) (j₁ j₂ : β) :
    interchangeDelta i₁ i₂ j₂ j₁ = -interchangeDelta i₁ i₂ j₁ j₂ := by
  ext i j; simp only [interchangeDelta_apply, Matrix.neg_apply]; ring

/-- Swapping both the row pair and the column pair leaves `interchangeDelta` unchanged. -/
theorem interchangeDelta_swap_rows_cols (i₁ i₂ : α) (j₁ j₂ : β) :
    interchangeDelta i₂ i₁ j₂ j₁ = interchangeDelta i₁ i₂ j₁ j₂ := by
  rw [interchangeDelta_swap_rows, interchangeDelta_swap_cols, neg_neg]

/-- Transposing `interchangeDelta` exchanges its row indices and column indices. -/
@[simp, grind =]
theorem interchangeDelta_transpose (i₁ i₂ : α) (j₁ j₂ : β) :
    (interchangeDelta i₁ i₂ j₁ j₂)ᵀ = interchangeDelta j₁ j₂ i₁ i₂ := by
  ext j i; simp only [transpose_apply, interchangeDelta_apply, mul_comm]

@[simp, grind =]
lemma interchangeDelta_self_left (i : α) (j₁ j₂ : β) :
    interchangeDelta i i j₁ j₂ = 0 := by
  ext a b; simp [interchangeDelta_apply]

@[simp, grind =]
lemma interchangeDelta_self_right (i₁ i₂ : α) (j : β) :
    interchangeDelta i₁ i₂ j j = 0 := by
  ext a b; simp [interchangeDelta_apply]

/-- Evaluation of `interchangeDelta i₁ i₂ j₁ j₂` at `(i₁, j₁)` when `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem interchangeDelta_apply_fst_fst {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i₁ j₁ = 1 := by
  simp [interchangeDelta_apply, hi, hj]

/-- Evaluation of `interchangeDelta i₁ i₂ j₁ j₂` at `(i₁, j₂)` when `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem interchangeDelta_apply_fst_snd {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i₁ j₂ = -1 := by
  simp [interchangeDelta_apply, hi, hj.symm]

/-- Evaluation of `interchangeDelta i₁ i₂ j₁ j₂` at `(i₂, j₁)` when `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem interchangeDelta_apply_snd_fst {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i₂ j₁ = -1 := by
  simp [interchangeDelta_apply, hi.symm, hj]

/-- Evaluation of `interchangeDelta i₁ i₂ j₁ j₂` at `(i₂, j₂)` when `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
theorem interchangeDelta_apply_snd_snd {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i₂ j₂ = 1 := by
  simp [interchangeDelta_apply, hi.symm, hj.symm]

/-- Every row outside `{i₁, i₂}` of `interchangeDelta i₁ i₂ j₁ j₂` vanishes. -/
theorem interchangeDelta_apply_of_ne_rows {i₁ i₂ i : α} (j₁ j₂ j : β)
    (hi₁ : i ≠ i₁) (hi₂ : i ≠ i₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i j = 0 := by
  simp [interchangeDelta_apply, hi₁, hi₂]

/-- Every column outside `{j₁, j₂}` of `interchangeDelta i₁ i₂ j₁ j₂` vanishes. -/
theorem interchangeDelta_apply_of_ne_cols (i₁ i₂ i : α) {j₁ j₂ j : β}
    (hj₁ : j ≠ j₁) (hj₂ : j ≠ j₂) :
    interchangeDelta i₁ i₂ j₁ j₂ i j = 0 := by
  simp [interchangeDelta_apply, hj₁, hj₂]

/-- Every row sum of `interchangeDelta` is zero. -/
@[simp, grind =]
theorem rowSum_interchangeDelta [Fintype β] (i₁ i₂ : α) (j₁ j₂ : β) :
    (interchangeDelta i₁ i₂ j₁ j₂).rowSum = 0 := by
  ext i
  rw [rowSum_apply, Pi.zero_apply]
  simp only [interchangeDelta_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Every column sum of `interchangeDelta` is zero. -/
@[simp, grind =]
theorem colSum_interchangeDelta [Fintype α] (i₁ i₂ : α) (j₁ j₂ : β) :
    (interchangeDelta i₁ i₂ j₁ j₂).colSum = 0 := by
  rw [← rowSum_transpose, interchangeDelta_transpose, rowSum_interchangeDelta]

/-- Two integer matrices `A, B : Matrix α β ℤ` differ by a single elementary `2 × 2` interchange
if `B = A + interchangeDelta i₁ i₂ j₁ j₂` for some `i₁ ≠ i₂` and `j₁ ≠ j₂`. -/
def IsInterchangeStep (A B : Matrix α β ℤ) : Prop :=
  ∃ i₁ i₂ j₁ j₂, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ B = A + interchangeDelta i₁ i₂ j₁ j₂

lemma isInterchangeStep_def (A B : Matrix α β ℤ) :
    IsInterchangeStep A B ↔
      ∃ i₁ i₂ j₁ j₂, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ B = A + interchangeDelta i₁ i₂ j₁ j₂ := Iff.rfl

@[simp, grind =]
lemma isInterchangeStep_iff {A B : Matrix α β ℤ} :
    IsInterchangeStep A B ↔
      ∃ i₁ i₂ j₁ j₂, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ B = A + interchangeDelta i₁ i₂ j₁ j₂ := Iff.rfl

/-- `Matrix.IsInterchangeStep` is symmetric, witnessed by swapping the two row indices. -/
theorem IsInterchangeStep.symm {A B : Matrix α β ℤ} (h : IsInterchangeStep A B) :
    IsInterchangeStep B A := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩
  exact ⟨i₂, i₁, j₁, j₂, hi.symm, hj,
    by rw [interchangeDelta_swap_rows i₁ i₂, add_neg_cancel_right]⟩

/-- Symmetry equivalence for `Matrix.IsInterchangeStep`. -/
theorem isInterchangeStep_comm {A B : Matrix α β ℤ} :
    IsInterchangeStep A B ↔ IsInterchangeStep B A :=
  ⟨IsInterchangeStep.symm, IsInterchangeStep.symm⟩

/-- An elementary interchange always produces a distinct matrix. -/
theorem IsInterchangeStep.ne {A B : Matrix α β ℤ} (h : IsInterchangeStep A B) : A ≠ B := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩
  intro heq
  have h1 := ext_iff.mpr heq i₁ j₁
  simp only [Matrix.add_apply, interchangeDelta_apply_fst_fst hi hj] at h1
  omega

/-- Transposing both matrices preserves `Matrix.IsInterchangeStep`. -/
theorem IsInterchangeStep.transpose {A B : Matrix α β ℤ} (h : IsInterchangeStep A B) :
    IsInterchangeStep Aᵀ Bᵀ := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩
  exact ⟨j₁, j₂, i₁, i₂, hj, hi, by rw [transpose_add, interchangeDelta_transpose]⟩

/-- Transposition equivalence for `Matrix.IsInterchangeStep`. -/
@[grind =]
theorem isInterchangeStep_transpose_iff {A B : Matrix α β ℤ} :
    IsInterchangeStep Aᵀ Bᵀ ↔ IsInterchangeStep A B :=
  ⟨fun h ↦ by simpa using h.transpose, IsInterchangeStep.transpose⟩

/-- Every elementary interchange preserves all row sums. -/
theorem IsInterchangeStep.rowSum_eq [Fintype β] {A B : Matrix α β ℤ}
    (h : IsInterchangeStep A B) : A.rowSum = B.rowSum := by
  rcases h with ⟨i₁, i₂, j₁, j₂, -, -, rfl⟩
  rw [rowSum_add, rowSum_interchangeDelta, add_zero]

/-- Every elementary interchange preserves all column sums. -/
theorem IsInterchangeStep.colSum_eq [Fintype α] {A B : Matrix α β ℤ}
    (h : IsInterchangeStep A B) : A.colSum = B.colSum := by
  rcases h with ⟨i₁, i₂, j₁, j₂, -, -, rfl⟩
  rw [colSum_add, colSum_interchangeDelta, add_zero]

/-- Two integer matrices `A, B : Matrix α β ℤ` differ by a `[ℓ, u]`-box interchange step if all
entries of `A` and `B` lie in `[ℓ, u]` and `IsInterchangeStep A B`. -/
def IsBoxInterchangeStep (ℓ u : ℤ) (A B : Matrix α β ℤ) : Prop :=
  (∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) ∧ (∀ i j, ℓ ≤ B i j ∧ B i j ≤ u) ∧ IsInterchangeStep A B

lemma isBoxInterchangeStep_def (ℓ u : ℤ) (A B : Matrix α β ℤ) :
    IsBoxInterchangeStep ℓ u A B ↔
      (∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) ∧ (∀ i j, ℓ ≤ B i j ∧ B i j ≤ u) ∧
        IsInterchangeStep A B := Iff.rfl

@[simp, grind =]
lemma isBoxInterchangeStep_iff {ℓ u : ℤ} {A B : Matrix α β ℤ} :
    IsBoxInterchangeStep ℓ u A B ↔
      (∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) ∧ (∀ i j, ℓ ≤ B i j ∧ B i j ≤ u) ∧
        IsInterchangeStep A B := Iff.rfl

/-- `Matrix.IsBoxInterchangeStep ℓ u` is symmetric. -/
theorem IsBoxInterchangeStep.symm {ℓ u : ℤ} {A B : Matrix α β ℤ}
    (h : IsBoxInterchangeStep ℓ u A B) : IsBoxInterchangeStep ℓ u B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Symmetry equivalence for `Matrix.IsBoxInterchangeStep`. -/
theorem isBoxInterchangeStep_comm {ℓ u : ℤ} {A B : Matrix α β ℤ} :
    IsBoxInterchangeStep ℓ u A B ↔ IsBoxInterchangeStep ℓ u B A :=
  ⟨IsBoxInterchangeStep.symm, IsBoxInterchangeStep.symm⟩

/-- Every `[ℓ, u]`-box interchange step preserves row sums. -/
theorem IsBoxInterchangeStep.rowSum_eq [Fintype β] {ℓ u : ℤ} {A B : Matrix α β ℤ}
    (h : IsBoxInterchangeStep ℓ u A B) : A.rowSum = B.rowSum :=
  h.2.2.rowSum_eq

/-- Every `[ℓ, u]`-box interchange step preserves column sums. -/
theorem IsBoxInterchangeStep.colSum_eq [Fintype α] {ℓ u : ℤ} {A B : Matrix α β ℤ}
    (h : IsBoxInterchangeStep ℓ u A B) : A.colSum = B.colSum :=
  h.2.2.colSum_eq

end DecidableIndex

section OrderedInterchange

variable [LinearOrder α] [LinearOrder β]

/-- On linearly ordered row and column index types, an elementary interchange is equivalently
obtained by adding or subtracting `interchangeDelta i₁ i₂ j₁ j₂` for ordered pairs `i₁ < i₂` and
`j₁ < j₂`. -/
theorem isInterchangeStep_iff_lt {A B : Matrix α β ℤ} :
    IsInterchangeStep A B ↔
      ∃ i₁ i₂ j₁ j₂, i₁ < i₂ ∧ j₁ < j₂ ∧
        (B = A + interchangeDelta i₁ i₂ j₁ j₂ ∨ B = A - interchangeDelta i₁ i₂ j₁ j₂) := by
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, hi, hj, rfl⟩
    rcases lt_or_gt_of_ne hi with hlt_i | hgt_i <;> rcases lt_or_gt_of_ne hj with hlt_j | hgt_j
    · exact ⟨i₁, i₂, j₁, j₂, hlt_i, hlt_j, .inl rfl⟩
    · exact ⟨i₁, i₂, j₂, j₁, hlt_i, hgt_j,
        .inr (by rw [interchangeDelta_swap_cols i₁ i₂ j₁ j₂, sub_neg_eq_add])⟩
    · exact ⟨i₂, i₁, j₁, j₂, hgt_i, hlt_j,
        .inr (by rw [interchangeDelta_swap_rows i₁ i₂ j₁ j₂, sub_neg_eq_add])⟩
    · exact ⟨i₂, i₁, j₂, j₁, hgt_i, hgt_j, .inl (by rw [interchangeDelta_swap_rows_cols])⟩
  · rintro ⟨i₁, i₂, j₁, j₂, hi, hj, hB | hB⟩
    · exact ⟨i₁, i₂, j₁, j₂, hi.ne, hj.ne, hB⟩
    · exact ⟨i₂, i₁, j₁, j₂, hi.ne', hj.ne,
        by rw [hB, interchangeDelta_swap_rows i₁ i₂ j₁ j₂, sub_eq_add_neg]⟩

end OrderedInterchange

end InterchangeDelta

/-! ### 2. Ryser--Anstee uniform-box interchange connectivity -/

section BoxConnectivity

private def bipartiteDigraph {α β : Type*} (Adj₁ : α → β → Prop) (Adj₂ : β → α → Prop) :
    Digraph (α ⊕ β) where
  Adj u v := match u, v with
    | .inl i, .inr j => Adj₁ i j
    | .inr j, .inl i => Adj₂ j i
    | _, _ => False

private lemma rowSum_sub_int {α β : Type*} [Fintype β] (A B : Matrix α β ℤ) :
    (A - B).rowSum = A.rowSum - B.rowSum := by
  ext i; simp only [rowSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

private lemma colSum_sub_int {α β : Type*} [Fintype α] (A B : Matrix α β ℤ) :
    (A - B).colSum = A.colSum - B.colSum := by
  ext j; simp only [colSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

private def l1Dist {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℤ) : ℕ :=
  ∑ i, ∑ j, (A i j - B i j).natAbs

private lemma l1Dist_comm {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℤ) :
    l1Dist A B = l1Dist B A := by
  simp only [l1Dist]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

private lemma l1Dist_add_interchangeDelta {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (A B : Matrix α β ℤ) :
    let A' := A + interchangeDelta i₁ i₂ j₁ j₂
    l1Dist A' B +
      ((A i₁ j₁ - B i₁ j₁).natAbs + (A i₁ j₂ - B i₁ j₂).natAbs +
       (A i₂ j₁ - B i₂ j₁).natAbs + (A i₂ j₂ - B i₂ j₂).natAbs) =
    l1Dist A B +
      ((A i₁ j₁ + 1 - B i₁ j₁).natAbs + (A i₁ j₂ - 1 - B i₁ j₂).natAbs +
       (A i₂ j₁ - 1 - B i₂ j₁).natAbs + (A i₂ j₂ + 1 - B i₂ j₂).natAbs) := by
  intro A'
  let S : Finset (α × β) := {i₁, i₂} ×ˢ {j₁, j₂}
  have hsplit (M : Matrix α β ℤ) :
      l1Dist M B =
        (∑ p ∈ (univ : Finset (α × β)) \ S, (M p.1 p.2 - B p.1 p.2).natAbs) +
          ((M i₁ j₁ - B i₁ j₁).natAbs + (M i₁ j₂ - B i₁ j₂).natAbs +
           (M i₂ j₁ - B i₂ j₁).natAbs + (M i₂ j₂ - B i₂ j₂).natAbs) := by
    simp only [l1Dist, ← Fintype.sum_prod_type fun p : α × β ↦ (M p.1 p.2 - B p.1 p.2).natAbs,
      ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS : ∑ p ∈ S, (M p.1 p.2 - B p.1 p.2).natAbs =
        (M i₁ j₁ - B i₁ j₁).natAbs + (M i₁ j₂ - B i₁ j₂).natAbs +
          (M i₂ j₁ - B i₂ j₁).natAbs + (M i₂ j₂ - B i₂ j₂).natAbs := by
      simp only [S, Finset.sum_product, Finset.sum_pair hi, Finset.sum_pair hj, add_assoc]
    rw [hS, add_comm]
  have hrest :
      (∑ p ∈ (univ : Finset (α × β)) \ S, (A' p.1 p.2 - B p.1 p.2).natAbs) =
        ∑ p ∈ (univ : Finset (α × β)) \ S, (A p.1 p.2 - B p.1 p.2).natAbs := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [S, mem_sdiff, mem_univ, true_and, mem_product, mem_insert, mem_singleton] at hp
    have h0 : interchangeDelta i₁ i₂ j₁ j₂ p.1 p.2 = 0 := by
      by_cases hp1 : p.1 = i₁ ∨ p.1 = i₂
      · rcases not_or.mp (fun h ↦ hp ⟨hp1, h⟩) with ⟨hn1, hn2⟩
        exact interchangeDelta_apply_of_ne_cols i₁ i₂ p.1 hn1 hn2
      · rcases not_or.mp hp1 with ⟨hn1, hn2⟩
        exact interchangeDelta_apply_of_ne_rows j₁ j₂ p.2 hn1 hn2
    simp only [A', Matrix.add_apply, h0, add_zero]
  have hc11 : A' i₁ j₁ = A i₁ j₁ + 1 := by
    simp only [A', Matrix.add_apply, interchangeDelta_apply_fst_fst hi hj]
  have hc12 : A' i₁ j₂ = A i₁ j₂ - 1 := by
    simp only [A', Matrix.add_apply, interchangeDelta_apply_fst_snd hi hj]; ring
  have hc21 : A' i₂ j₁ = A i₂ j₁ - 1 := by
    simp only [A', Matrix.add_apply, interchangeDelta_apply_snd_fst hi hj]; ring
  have hc22 : A' i₂ j₂ = A i₂ j₂ + 1 := by
    simp only [A', Matrix.add_apply, interchangeDelta_apply_snd_snd hi hj]
  rw [hsplit A', hsplit A, hrest, hc11, hc12, hc21, hc22]; omega

private lemma exists_pos_of_sum_eq_zero_of_neg {ι : Type*} [Fintype ι] {x : ι → ℤ}
    (hsum : ∑ k, x k = 0) {k₀ : ι} (hneg : x k₀ < 0) : ∃ k, 0 < x k := by
  classical
  by_contra! hle
  have hlt : ∑ k, x k < 0 := by
    rw [← Finset.add_sum_erase univ x (mem_univ k₀)]
    have hrest : ∑ k ∈ univ.erase k₀, x k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hle k
    omega
  omega

private lemma diffDigraph_out_of_in {α β : Type*} [Fintype α] [Fintype β]
    {D : Matrix α β ℤ} (hrow : ∀ i, ∑ j, D i j = 0) (hcol : ∀ j, ∑ i, D i j = 0)
    {u v : α ⊕ β}
    (huv : (bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)).Adj u v) :
    ∃ w : α ⊕ β, (bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)).Adj v w := by
  match u, v with
  | .inl i, .inr j =>
    obtain ⟨i', hi'⟩ := exists_pos_of_sum_eq_zero_of_neg
      (x := fun i' ↦ -D i' j) (by simp [Finset.sum_neg_distrib, hcol j])
      (k₀ := i) (neg_lt_zero.mpr huv)
    exact ⟨.inl i', by dsimp [bipartiteDigraph]; omega⟩
  | .inr _, .inl i =>
    obtain ⟨j', hj'⟩ := exists_pos_of_sum_eq_zero_of_neg (hrow i) huv
    exact ⟨.inr j', hj'⟩
  | .inl _, .inl _ => exact huv.elim
  | .inr _, .inr _ => exact huv.elim

private lemma exists_pos_closed_walk_of_zero_lineSums {α β : Type*} [Fintype α] [Fintype β]
    {D : Matrix α β ℤ} (hrow : ∀ i, ∑ j, D i j = 0) (hcol : ∀ j, ∑ i, D i j = 0)
    {i₀ : α} {j₀ : β} (hne : D i₀ j₀ ≠ 0) :
    let G := bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)
    ∃ L : ℕ, 0 < L ∧ ∃ (m : α) (p : TauCeti.ArrowWalk G.AdjHom (.inl m) (.inl m)),
      p.length = L := by
  intro G
  obtain ⟨u₀, v₀, huv₀⟩ : ∃ u₀ v₀ : α ⊕ β, G.Adj u₀ v₀ :=
    (lt_or_gt_of_ne hne).elim (⟨.inr j₀, .inl i₀, ·⟩) (⟨.inl i₀, .inr j₀, ·⟩)
  let S : Set (α ⊕ β) := {x | ReflTransGen G.Adj v₀ x}
  have : Nonempty S := ⟨⟨v₀, .refl⟩⟩
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨⟨x, hx⟩, hsink⟩ := (hacyc.induce S).exists_isSink
    obtain ⟨y, hyx⟩ : ∃ y : α ⊕ β, G.Adj y x := by
      cases hx with | refl => exact ⟨u₀, huv₀⟩ | tail _ hyx => exact ⟨_, hyx⟩
    obtain ⟨w, hxw⟩ := diffDigraph_out_of_in hrow hcol hyx
    exact hsink ⟨w, hx.tail hxw⟩ (Digraph.induce_adj.mpr hxw)
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v, p, hp_ne⟩ := hnot_acyc
  cases v with
  | inl m => exact ⟨p.length, Nat.pos_of_ne_zero hp_ne, m, p, rfl⟩
  | inr j =>
    cases p with
    | nil => exact absurd rfl hp_ne
    | @cons u _ q e =>
      cases u with
      | inr _ => exact e.down.elim
      | inl m =>
        let q' : TauCeti.ArrowWalk G.AdjHom (.inr j) (.inl m) := q
        let p' : TauCeti.ArrowWalk G.AdjHom (.inl m) (.inl m) :=
          ((TauCeti.ArrowWalk.nil (.inl m)).cons e).comp q'
        have hpos : 0 < p'.length := by rw [← p'.length_arrows]; simp [p']
        exact ⟨p'.length, hpos, m, p', rfl⟩

private lemma peel_four_diffDigraph_steps {α β : Type*} {D : Matrix α β ℤ} {L : ℕ}
    (hL_pos : 0 < L)
    (hmin : ∀ L' < L, ¬ (0 < L' ∧
      ∃ (m : α) (p : TauCeti.ArrowWalk
        (bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)).AdjHom (.inl m) (.inl m)),
        p.length = L'))
    {m₀ : α}
    (p : TauCeti.ArrowWalk
      (bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)).AdjHom (.inl m₀) (.inl m₀))
    (hpL : p.length = L) :
    ∃ (i₀ i₁ : α) (j₀ j₁ : β),
      i₀ ≠ i₁ ∧ j₀ ≠ j₁ ∧
      0 < D i₀ j₀ ∧ D i₁ j₀ < 0 ∧ 0 < D i₁ j₁ ∧ ¬ 0 < D i₀ j₁ := by
  let G := bipartiteDigraph (fun i j ↦ 0 < D i j) (fun j i ↦ D i j < 0)
  cases p with
  | nil => subst hpL; exact absurd rfl hL_pos.ne'
  | @cons u₁ _ p₁ e₁ =>
    cases u₁ with
    | inl _ => exact e₁.down.elim
    | inr j₁ =>
      cases p₁ with
      | @cons u₂ _ p₂ e₂ =>
        cases u₂ with
        | inr _ => exact e₂.down.elim
        | inl i₁ =>
          have he₁ : D m₀ j₁ < 0 := e₁.down
          have he₂ : 0 < D i₁ j₁ := e₂.down
          cases p₂ with
          | nil => omega
          | @cons u₃ _ p₃ e₃ =>
            cases u₃ with
            | inl _ => exact e₃.down.elim
            | inr j₀ =>
              cases p₃ with
              | @cons u₄ _ p₄ e₄ =>
                cases u₄ with
                | inr _ => exact e₄.down.elim
                | inl i₀ =>
                  let w₄ : TauCeti.ArrowWalk G.AdjHom (.inl m₀) (.inl i₀) := p₄
                  have hL_eq : w₄.length + 4 = L := hpL
                  refine ⟨i₀, i₁, j₀, j₁, ?_, ?_, e₄.down, e₃.down, he₂, ?_⟩
                  · rintro rfl
                    exact hmin (w₄.length + 2) (by omega) ⟨by omega, m₀, (w₄.cons e₂).cons e₁, rfl⟩
                  · rintro rfl
                    exact hmin (w₄.length + 2) (by omega) ⟨by omega, m₀, (w₄.cons e₄).cons e₁, rfl⟩
                  · intro hchord
                    let ec : G.AdjHom (.inl i₀) (.inr j₁) := ⟨hchord⟩
                    exact hmin (w₄.length + 2) (by omega)
                      ⟨by omega, m₀, (w₄.cons ec).cons e₁, rfl⟩

private lemma box_add_interchangeDelta {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℓ u : ℤ} {A : Matrix α β ℤ} {i₁ i₂ : α} {j₁ j₂ : β} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hA : ∀ i j, ℓ ≤ A i j ∧ A i j ≤ u)
    (h11 : A i₁ j₁ < u) (h12 : ℓ < A i₁ j₂) (h21 : ℓ < A i₂ j₁) (h22 : A i₂ j₂ < u)
    (i : α) (j : β) :
    ℓ ≤ (A + interchangeDelta i₁ i₂ j₁ j₂) i j ∧
      (A + interchangeDelta i₁ i₂ j₁ j₂) i j ≤ u := by
  have hij := hA i j
  by_cases hi1 : i = i₁
  · subst hi1; by_cases hj1 : j = j₁
    · subst hj1; rw [Matrix.add_apply, interchangeDelta_apply_fst_fst hi hj]; omega
    · by_cases hj2 : j = j₂
      · subst hj2; rw [Matrix.add_apply, interchangeDelta_apply_fst_snd hi hj]; omega
      · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2]; omega
  · by_cases hi2 : i = i₂
    · subst hi2; by_cases hj1 : j = j₁
      · subst hj1; rw [Matrix.add_apply, interchangeDelta_apply_snd_fst hi hj]; omega
      · by_cases hj2 : j = j₂
        · subst hj2; rw [Matrix.add_apply, interchangeDelta_apply_snd_snd hi hj]; omega
        · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2]; omega
    · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_rows _ _ _ hi1 hi2]; omega

/-- **Ryser--Anstee Box Interchange Connectivity (reflexive-transitive closure form)**: any two
integer matrices `A, B : Matrix α β ℤ` on finite index types with entries in `[ℓ, u]` and identical
row and column sums are connected by `Relation.ReflTransGen (IsBoxInterchangeStep ℓ u)`. -/
theorem reflTransGen_isBoxInterchangeStep
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ℓ u : ℤ} {A B : Matrix α β ℤ}
    (hA : ∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) (hB : ∀ i j, ℓ ≤ B i j ∧ B i j ≤ u)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ReflTransGen (IsBoxInterchangeStep ℓ u) A B := by
  suffices h : ∀ (d : ℕ) (A B : Matrix α β ℤ),
      l1Dist A B = d →
      (∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) → (∀ i j, ℓ ≤ B i j ∧ B i j ≤ u) →
      A.rowSum = B.rowSum → A.colSum = B.colSum →
      ReflTransGen (IsBoxInterchangeStep ℓ u) A B from
    h (l1Dist A B) A B rfl hA hB hrow hcol
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A B hd hA hB hrow hcol
    by_cases hAB : A = B
    · subst hAB; exact .refl
    · classical
      have hne_entry : ∃ i j, (A - B) i j ≠ 0 := by
        by_contra! hall
        exact hAB (ext fun i j ↦ sub_eq_zero.mp (hall i j))
      obtain ⟨i_init, j_init, hinit⟩ := hne_entry
      have hDrow : ∀ i, ∑ j, (A - B) i j = 0 := fun i ↦ by
        have hi := congr_fun (rowSum_sub_int A B) i
        rwa [hrow, sub_self, Pi.zero_apply, rowSum_apply] at hi
      have hDcol : ∀ j, ∑ i, (A - B) i j = 0 := fun j ↦ by
        have hj := congr_fun (colSum_sub_int A B) j
        rwa [hcol, sub_self, Pi.zero_apply, colSum_apply] at hj
      have hex := exists_pos_closed_walk_of_zero_lineSums hDrow hDcol hinit
      obtain ⟨hL_pos, m₀, p, hpL⟩ := Nat.find_spec hex
      obtain ⟨i₀, i₁, j₀, j₁, hi, hj, h00, h10, h11, h01_le⟩ :=
        peel_four_diffDigraph_steps hL_pos (fun _ hlt ↦ Nat.find_min hex hlt) p hpL
      simp only [Matrix.sub_apply] at h00 h10 h11 h01_le
      rcases lt_or_eq_of_le (hA i₀ j₁).2 with hA01_lt | hA01_eq
      · let A' : Matrix α β ℤ := A + interchangeDelta i₁ i₀ j₀ j₁
        have hA'_box : ∀ i j, ℓ ≤ A' i j ∧ A' i j ≤ u :=
          box_add_interchangeDelta hi.symm hj hA (by have := (hB i₁ j₀).2; omega)
            (by have := (hB i₁ j₁).1; omega) (by have := (hB i₀ j₀).1; omega) hA01_lt
        have hstep : IsBoxInterchangeStep ℓ u A A' :=
          ⟨hA, hA'_box, i₁, i₀, j₀, j₁, hi.symm, hj, rfl⟩
        have hdist_lt : l1Dist A' B < d := by
          have hrel := l1Dist_add_interchangeDelta hi.symm hj A B
          change l1Dist A' B + _ = _ at hrel; omega
        exact .head hstep (ih (l1Dist A' B) hdist_lt A' B rfl hA'_box hB
          (hstep.rowSum_eq.symm.trans hrow) (hstep.colSum_eq.symm.trans hcol))
      · have hB01_eq : B i₀ j₁ = u := by have := (hB i₀ j₁).2; omega
        have hℓ_lt_u : ℓ < u := by have := (hB i₀ j₀).1; have := (hA i₀ j₀).2; omega
        let B' : Matrix α β ℤ := B + interchangeDelta i₀ i₁ j₀ j₁
        have hB'_box : ∀ i j, ℓ ≤ B' i j ∧ B' i j ≤ u :=
          box_add_interchangeDelta hi hj hB (by have := (hA i₀ j₀).2; omega)
            (by omega) (by have := (hA i₁ j₀).1; omega) (by have := (hA i₁ j₁).2; omega)
        have hstep_BB' : IsBoxInterchangeStep ℓ u B B' :=
          ⟨hB, hB'_box, i₀, i₁, j₀, j₁, hi, hj, rfl⟩
        have hdist_lt : l1Dist A B' < d := by
          have hrel := l1Dist_add_interchangeDelta hi hj B A
          change l1Dist B' A + _ = _ at hrel
          rw [l1Dist_comm B' A, l1Dist_comm B A, hA01_eq, hB01_eq] at hrel; omega
        exact (ih (l1Dist A B') hdist_lt A B' rfl hA hB'_box
          (hrow.trans hstep_BB'.rowSum_eq) (hcol.trans hstep_BB'.colSum_eq)).tail hstep_BB'.symm

/-- **Ryser--Anstee Box Interchange Connectivity (explicit finite sequence form)**: any two
integer matrices `A, B : Matrix α β ℤ` on finite index types with entries in `[ℓ, u]` and equal
row and column sums are connected by an explicit finite sequence `M : Fin (k + 1) → Matrix α β ℤ`
of `[ℓ, u]`-bounded matrices in which consecutive matrices differ by a single elementary `2 × 2`
interchange. -/
theorem exists_interchange_seq_of_icc
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ℓ u : ℤ} {A B : Matrix α β ℤ}
    (hA : ∀ i j, ℓ ≤ A i j ∧ A i j ≤ u) (hB : ∀ i j, ℓ ≤ B i j ∧ B i j ≤ u)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ∃ (k : ℕ) (M : Fin (k + 1) → Matrix α β ℤ),
      M 0 = A ∧ M (Fin.last k) = B ∧
        (∀ t i j, ℓ ≤ M t i j ∧ M t i j ≤ u) ∧
        ∀ t : Fin k, IsInterchangeStep (M t.castSucc) (M t.succ) := by
  have hchain := reflTransGen_isBoxInterchangeStep hA hB hrow hcol
  clear hB hrow hcol
  induction hchain with
  | refl => exact ⟨0, fun _ ↦ A, rfl, rfl, fun _ ↦ hA, fun t ↦ Fin.elim0 t⟩
  | @tail B' C _ hstep ih =>
    obtain ⟨k, M, hM0, hMlast, hMbox, hMstep⟩ := ih
    refine ⟨k + 1, Fin.snoc M C, by simp [hM0], by simp, ?_, ?_⟩
    · exact Fin.lastCases (by rw [Fin.snoc_last]; exact hstep.2.1)
        (fun s ↦ by rw [Fin.snoc_castSucc]; exact hMbox s)
    · exact Fin.lastCases
        (by rw [Fin.snoc_castSucc, hMlast, Fin.succ_last, Fin.snoc_last]; exact hstep.2.2)
        (fun s ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hMstep s)

/-- Over `ℤ`, a matrix is `{0, 1}`-valued if and only if every entry lies in `[0, 1]`. -/
@[grind =]
theorem isZeroOneValued_int_iff_icc {α β : Type*} (A : Matrix α β ℤ) :
    A.IsZeroOneValued ↔ ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := by
  rw [isZeroOneValued_iff]
  exact ⟨fun h i j ↦ by rcases h i j with h0 | h1 <;> omega, fun h i j ↦ by have := h i j; omega⟩

/-- **Ryser's `{0, 1}`-Interchange Theorem (reflexive-transitive closure form)**: any two
`{0, 1}`-valued integer matrices on finite index types with equal row and column sums are connected
by `Relation.ReflTransGen (IsBoxInterchangeStep 0 1)`. -/
theorem reflTransGen_isBoxInterchangeStep_zero_one
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A B : Matrix α β ℤ} (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ReflTransGen (IsBoxInterchangeStep 0 1) A B :=
  reflTransGen_isBoxInterchangeStep ((isZeroOneValued_int_iff_icc A).mp hA)
    ((isZeroOneValued_int_iff_icc B).mp hB) hrow hcol

/-- **Ryser's `{0, 1}`-Interchange Theorem (explicit sequence form)**: any two `{0, 1}`-valued
integer matrices on finite index types with equal row and column sums are connected by a finite
sequence of `{0, 1}`-valued matrices differing at each step by an elementary `2 × 2` interchange. -/
theorem exists_interchange_seq_of_isZeroOneValued
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A B : Matrix α β ℤ} (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ∃ (k : ℕ) (M : Fin (k + 1) → Matrix α β ℤ),
      M 0 = A ∧ M (Fin.last k) = B ∧
        (∀ t, (M t).IsZeroOneValued) ∧
        ∀ t : Fin k, IsInterchangeStep (M t.castSucc) (M t.succ) := by
  obtain ⟨k, M, hM0, hMk, hMbox, hMstep⟩ :=
    exists_interchange_seq_of_icc ((isZeroOneValued_int_iff_icc A).mp hA)
      ((isZeroOneValued_int_iff_icc B).mp hB) hrow hcol
  exact ⟨k, M, hM0, hMk, fun t ↦ (isZeroOneValued_int_iff_icc (M t)).mpr (hMbox t), hMstep⟩

/-- **Anstee's `{0, 1, ..., p}`-Interchange Theorem**: any two integer matrices on finite index
types with entries in `{0, 1, ..., p}` and equal row and column sums are connected by a finite
sequence of `{0, 1, ..., p}`-valued elementary `2 × 2` interchanges. -/
theorem exists_interchange_seq_of_nonneg_le
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {p : ℕ} {A B : Matrix α β ℤ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ p) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ p)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ∃ (k : ℕ) (M : Fin (k + 1) → Matrix α β ℤ),
      M 0 = A ∧ M (Fin.last k) = B ∧
        (∀ t i j, 0 ≤ M t i j ∧ M t i j ≤ p) ∧
        ∀ t : Fin k, IsInterchangeStep (M t.castSucc) (M t.succ) :=
  exists_interchange_seq_of_icc hA hB hrow hcol

/-- **`{-1, 0, 1}`-Interchange Connectivity**: any two `{-1, 0, 1}`-valued integer matrices on
finite index types with equal row and column sums are connected by a finite sequence of
`{-1, 0, 1}`-valued elementary `2 × 2` interchanges. -/
theorem exists_interchange_seq_of_neg_one_le_and_le_one
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A B : Matrix α β ℤ}
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    ∃ (k : ℕ) (M : Fin (k + 1) → Matrix α β ℤ),
      M 0 = A ∧ M (Fin.last k) = B ∧
        (∀ t i j, -1 ≤ M t i j ∧ M t i j ≤ 1) ∧
        ∀ t : Fin k, IsInterchangeStep (M t.castSucc) (M t.succ) :=
  exists_interchange_seq_of_icc hA hB hrow hcol

end BoxConnectivity

/-! ### 3. Anstee--Brualdi--Ross joint `{0, 1}`-realization theorem -/

section JointRealization

private def shiftPerm (t : ℕ) : Equiv.Perm (Fin (t + 1)) where
  toFun i := if h : i.val + 1 < t + 1 then ⟨i.val + 1, h⟩ else 0
  invFun i := if h : i.val = 0 then Fin.last t else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext; by_cases h : i.val + 1 < t + 1 <;> simp [h]; omega
  right_inv i := by
    ext
    by_cases h : i.val = 0
    · simp [h]
    · have h' : i.val - 1 + 1 < t + 1 := by omega
      simp [h, h']; omega

private lemma shiftPerm_castSucc {t : ℕ} (r : Fin t) :
    shiftPerm t r.castSucc = r.succ := by
  ext; simp [shiftPerm]

private lemma shiftPerm_last (t : ℕ) : shiftPerm t (Fin.last t) = 0 := by
  ext; simp [shiftPerm]

private def cycleFlipDelta {α β : Type*} [DecidableEq α] [DecidableEq β] {q : ℕ}
    (f : Fin q → α) (g : Fin q → β) (π : Equiv.Perm (Fin q)) : Matrix α β ℤ :=
  ∑ s : Fin q,
    Matrix.of fun i j ↦
      (if i = f s ∧ j = g s then (1 : ℤ) else 0) -
        (if i = f (π s) ∧ j = g s then (1 : ℤ) else 0)

private lemma cycleFlipDelta_apply_col {α β : Type*} [DecidableEq α] [DecidableEq β] {q : ℕ}
    {f : Fin q → α} {g : Fin q → β} (hg : Function.Injective g) (π : Equiv.Perm (Fin q))
    (i : α) (s : Fin q) :
    cycleFlipDelta f g π i (g s) =
      (if i = f s then 1 else 0) - (if i = f (π s) then 1 else 0) := by
  simp only [cycleFlipDelta, Matrix.sum_apply, of_apply, hg.eq_iff]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [hs'.symm]
  · intro hs; exact absurd (mem_univ s) hs

private lemma cycleFlipDelta_apply_not_range {α β : Type*} [DecidableEq α] [DecidableEq β] {q : ℕ}
    (f : Fin q → α) (g : Fin q → β) (π : Equiv.Perm (Fin q)) (i : α) {j : β}
    (hj : ∀ s, j ≠ g s) :
    cycleFlipDelta f g π i j = 0 := by
  simp only [cycleFlipDelta, Matrix.sum_apply, of_apply]
  exact Finset.sum_eq_zero fun s _ ↦ by simp [hj s]

private lemma rowSum_cycleFlipDelta {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    {q : ℕ} (f : Fin q → α) (g : Fin q → β) (π : Equiv.Perm (Fin q)) :
    (cycleFlipDelta f g π).rowSum = 0 := by
  ext i; rw [rowSum_apply, Pi.zero_apply]
  simp only [cycleFlipDelta, Matrix.sum_apply, of_apply]; rw [Finset.sum_comm]
  have hterm : ∀ s : Fin q,
      (∑ j : β, ((if i = f s ∧ j = g s then (1 : ℤ) else 0) -
        (if i = f (π s) ∧ j = g s then (1 : ℤ) else 0))) =
        (if i = f s then 1 else 0) - (if i = f (π s) then 1 else 0) := fun s ↦ by
    rw [Finset.sum_sub_distrib]; congr 1 <;> simp [ite_and]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp π (fun s ↦ if i = f s then (1 : ℤ) else 0), sub_self]

private lemma colSum_cycleFlipDelta {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {q : ℕ} (f : Fin q → α) (g : Fin q → β) (π : Equiv.Perm (Fin q)) :
    (cycleFlipDelta f g π).colSum = 0 := by
  ext j; rw [colSum_apply, Pi.zero_apply]
  simp only [cycleFlipDelta, Matrix.sum_apply, of_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Finset.sum_sub_distrib]; simp [ite_and]

private def overlapDefect {α β : Type*} [Fintype α] [Fintype β] (A C : Matrix α β ℤ) : ℕ :=
  (univ.filter fun p : α × β ↦ A p.1 p.2 = 0 ∧ C p.1 p.2 = 1).card

private lemma cycleFlip_left_lt {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {q : ℕ}
    {A C : Matrix α β ℤ} (hA : A.IsZeroOneValued)
    {f : Fin q → α} {g : Fin q → β} {π : Equiv.Perm (Fin q)} (hg : Function.Injective g)
    (hA0 : ∀ s, A (f s) (g s) = 0) (hA1 : ∀ s, A (f (π s)) (g s) = 1)
    (hC0 : ∀ s, C (f (π s)) (g s) = 0) {s₀ : Fin q} (hCs₀ : C (f s₀) (g s₀) = 1) :
    let A' := A + cycleFlipDelta f g π
    A'.IsZeroOneValued ∧ A'.rowSum = A.rowSum ∧ A'.colSum = A.colSum ∧
      overlapDefect A' C < overlapDefect A C := by
  intro A'
  have hne : ∀ s, f s ≠ f (π s) := fun s heq ↦ by
    have h0 := hA0 s; rw [heq, hA1 s] at h0; exact one_ne_zero h0
  have hA'_01 : A'.IsZeroOneValued := isZeroOneValued_iff.mpr fun i j ↦ by
    by_cases hj : ∃ s, j = g s
    · obtain ⟨s, rfl⟩ := hj
      simp only [A', Matrix.add_apply, cycleFlipDelta_apply_col hg π i s]
      by_cases h1 : i = f s
      · subst h1; simp [hne s, hA0 s]
      · by_cases h2 : i = f (π s)
        · subst h2; simp [h1, hA1 s]
        · simpa [h1, h2] using (isZeroOneValued_iff.mp hA) i (g s)
    · push Not at hj
      simpa [A', Matrix.add_apply, cycleFlipDelta_apply_not_range f g π i hj] using
        (isZeroOneValued_iff.mp hA) i j
  refine ⟨hA'_01, by rw [rowSum_add, rowSum_cycleFlipDelta, add_zero],
    by rw [colSum_add, colSum_cycleFlipDelta, add_zero], Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun p hp ↦ ?_, fun hEq ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_cases hj : ∃ s, p.2 = g s
    · obtain ⟨s, hps⟩ := hj
      have hp1 := hp.1
      simp only [hps, A', Matrix.add_apply, cycleFlipDelta_apply_col hg π p.1 s] at hp1
      by_cases h1 : p.1 = f s
      · simp [h1, hA0 s, hne s] at hp1
      · by_cases h2 : p.1 = f (π s)
        · have hc := hp.2; rw [h2, hps, hC0 s] at hc; exact absurd hc zero_ne_one
        · simp only [h1, h2, ↓reduceIte, sub_self, add_zero] at hp1; rwa [hps]
    · push Not at hj
      simpa only [A', Matrix.add_apply, cycleFlipDelta_apply_not_range f g π p.1 hj, add_zero]
        using hp.1
  · have hmem : (f s₀, g s₀) ∈ univ.filter fun p : α × β ↦ A p.1 p.2 = 0 ∧ C p.1 p.2 = 1 := by
      simp [hA0 s₀, hCs₀]
    rw [← hEq, mem_filter] at hmem
    have h1 := hmem.2.1
    simp only [A', Matrix.add_apply, cycleFlipDelta_apply_col hg π (f s₀) s₀] at h1
    simp [hne s₀, hA0 s₀] at h1

private lemma cycleFlip_right_lt {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    {A C : Matrix α β ℤ} (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued)
    {f : Fin q → α} {g : Fin q → β} {π : Equiv.Perm (Fin q)} (hg : Function.Injective g)
    (hC1 : ∀ s, C (f s) (g s) = 1) (hC0 : ∀ s, C (f (π s)) (g s) = 0)
    (hA1 : ∀ s, A (f (π s)) (g s) = 1) {s₀ : Fin q} (hAs₀ : A (f s₀) (g s₀) = 0) :
    ∃ C' : Matrix α β ℤ,
      C'.IsZeroOneValued ∧ C'.rowSum = C.rowSum ∧ C'.colSum = C.colSum ∧
        overlapDefect A C' < overlapDefect A C := by
  classical
  let bar (M : Matrix α β ℤ) : Matrix α β ℤ := Matrix.of fun i j ↦ 1 - M i j
  have hbar_defect : ∀ X Y : Matrix α β ℤ, X.IsZeroOneValued → Y.IsZeroOneValued →
      overlapDefect (bar Y) (bar X) = overlapDefect X Y := fun X Y hX hY ↦ by
    simp only [overlapDefect]; congr 1; ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, bar, of_apply]
    rcases (isZeroOneValued_iff.mp hX) i j with hx | hx <;>
      rcases (isZeroOneValued_iff.mp hY) i j with hy | hy <;> simp [hx, hy]
  have hbarC : (bar C).IsZeroOneValued := isZeroOneValued_iff.mpr fun i j ↦ by
    rcases (isZeroOneValued_iff.mp hC) i j with hc | hc <;> simp [bar, hc]
  obtain ⟨hB01, -, -, hlt⟩ := cycleFlip_left_lt (C := bar A) hbarC hg (f := f) (π := π)
    (fun s ↦ by simp [bar, hC1 s]) (fun s ↦ by simp [bar, hC0 s])
    (fun s ↦ by simp [bar, hA1 s]) (s₀ := s₀) (by simp [bar, hAs₀])
  let C' : Matrix α β ℤ := C - cycleFlipDelta f g π
  have hbarC' : bar C' = bar C + cycleFlipDelta f g π := by
    ext i j; simp only [bar, C', of_apply, Matrix.sub_apply, Matrix.add_apply]; ring
  have hC'01 : C'.IsZeroOneValued := isZeroOneValued_iff.mpr fun i j ↦ by
    have hij := (isZeroOneValued_iff.mp hB01) i j
    rw [← hbarC'] at hij; simp only [bar, of_apply] at hij; omega
  refine ⟨C', hC'01, by simp only [C', rowSum_sub_int, rowSum_cycleFlipDelta, sub_zero],
    by simp only [C', colSum_sub_int, colSum_cycleFlipDelta, sub_zero], ?_⟩
  rwa [← hbar_defect A C' hA hC'01, ← hbar_defect A C hA hC, hbarC']

private lemma snoc_injective {n : ℕ} {β : Type*} {cols : Fin n → β} {x : β}
    (hcinj : Function.Injective cols) (hne : ∀ s, cols s ≠ x) :
    Function.Injective (Fin.snoc cols x) := by
  intro a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> intro hab
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hne _)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (hne _)
  · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hcinj hab)

private lemma zeroOne_sub_info {α β : Type*} {A C : Matrix α β ℤ}
    (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued) (i : α) (j : β) :
    ((A - C) i j = -1 ∨ (A - C) i j = 0 ∨ (A - C) i j = 1) ∧
      ((A - C) i j = -1 ↔ A i j = 0 ∧ C i j = 1) ∧
      ((A - C) i j = 1 ↔ A i j = 1 ∧ C i j = 0) := by
  rcases (isZeroOneValued_iff.mp hA) i j with ha | ha <;>
    rcases (isZeroOneValued_iff.mp hC) i j with hc | hc <;> simp [Matrix.sub_apply, ha, hc]

private lemma bipartiteWalk_extract {α β : Type*} {Adj₁ : α → β → Prop} {Adj₂ : β → α → Prop} :
    ∀ (n : ℕ) {a b : α}
      (p : TauCeti.ArrowWalk (bipartiteDigraph Adj₁ Adj₂).AdjHom (.inl a) (.inl b)),
      p.length = n → p.vertices.tail.Nodup →
      ∃ (t : ℕ) (rows : Fin (t + 1) → α) (cols : Fin t → β),
        2 * t = n ∧ rows 0 = a ∧ rows (Fin.last t) = b ∧ Function.Injective cols ∧
        (∀ s : Fin t, (.inr (cols s) : α ⊕ β) ∈ p.vertices.tail) ∧
        (∀ s : Fin t,
          ReflTransGen (bipartiteDigraph Adj₁ Adj₂).Adj (.inl a) (.inr (cols s))) ∧
        (∀ s : Fin t, Adj₁ (rows s.castSucc) (cols s) ∧ Adj₂ (cols s) (rows s.succ)) := by
  let G := bipartiteDigraph Adj₁ Adj₂
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b p hn hnodup
    cases p with
    | nil =>
      subst hn
      exact ⟨0, fun _ ↦ a, Fin.elim0, rfl, rfl, rfl, fun s ↦ Fin.elim0 s,
        fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | @cons u₁ _ p₁ e₁ =>
      cases u₁ with
      | inl _ => exact e₁.down.elim
      | inr j' =>
        cases p₁ with
        | @cons u₂ _ p₂ e₂ =>
          cases u₂ with
          | inr _ => exact e₂.down.elim
          | inl i' =>
            let w₂ : TauCeti.ArrowWalk G.AdjHom (.inl a) (.inl i') := p₂
            have hn₂ : w₂.length + 2 = n := hn
            have hne₂ : w₂.vertices ≠ [] :=
              @Quiver.Path.vertices_ne_nil (α ⊕ β) ⟨G.AdjHom⟩ _ _ w₂
            have hne₁ : (w₂.cons e₂).vertices ≠ [] :=
              @Quiver.Path.vertices_ne_nil (α ⊕ β) ⟨G.AdjHom⟩ _ _ (w₂.cons e₂)
            have htail : ((w₂.cons e₂).cons e₁).vertices.tail =
                w₂.vertices.tail ++ [.inr j', .inl b] := by
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                List.tail_append_of_ne_nil hne₁, TauCeti.ArrowWalk.vertices_cons,
                List.concat_eq_append, List.tail_append_of_ne_nil hne₂, List.append_assoc]; rfl
            change _ = _ at htail; rw [htail] at hnodup
            have hp₂_nodup : w₂.vertices.tail.Nodup := (List.nodup_append.mp hnodup).1
            have hj'_notMem : (.inr j' : α ⊕ β) ∉ w₂.vertices.tail := fun hmem ↦
              (List.nodup_append.mp hnodup).2.2 _ hmem _ List.mem_cons_self rfl
            obtain ⟨t₀, rows₀, cols₀, ht₀, hr0, hrlast, hcinj, hcmem, hcreach, hcadj⟩ :=
              ih w₂.length (by omega) w₂ rfl hp₂_nodup
            refine ⟨t₀ + 1, Fin.snoc rows₀ b, Fin.snoc cols₀ j', by omega,
              by simp [hr0], by simp,
              snoc_injective hcinj (fun s heq ↦ hj'_notMem (heq ▸ hcmem s)), ?_, ?_, ?_⟩
            · intro s; rw [htail, List.mem_append]
              exact Fin.lastCases (by rw [Fin.snoc_last]; exact .inr List.mem_cons_self)
                (fun r ↦ by rw [Fin.snoc_castSucc]; exact .inl (hcmem r)) s
            · exact Fin.lastCases
                (by rw [Fin.snoc_last]
                    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w₂.cons e₂⟩)
                (fun r ↦ by rw [Fin.snoc_castSucc]; exact hcreach r)
            · exact Fin.lastCases
                (by rw [Fin.snoc_castSucc, hrlast, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
                    exact ⟨e₂.down, e₁.down⟩)
                (fun r ↦ by
                  rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
                  exact hcadj r)

private lemma abrDigraph_isAcyclic {α β : Type*} [Fintype α] [Fintype β] {A C : Matrix α β ℤ}
    (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued)
    (hmin : ∀ A' : Matrix α β ℤ,
      A'.IsZeroOneValued → A'.rowSum = A.rowSum → A'.colSum = A.colSum →
      overlapDefect A C ≤ overlapDefect A' C) :
    (bipartiteDigraph (fun i j ↦ (A - C) i j = -1) (fun j i ↦ (A - C) i j = 1)).IsAcyclic := by
  classical
  let D := A - C
  let G := bipartiteDigraph (fun i j ↦ D i j = -1) (fun j i ↦ D i j = 1)
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, cyc, hcyc⟩
  have hex_inl : ∃ (a : α) (c' : TauCeti.ArrowWalk G.AdjHom (.inl a) (.inl a)), c'.IsCycle := by
    cases v with
    | inl a => exact ⟨a, cyc, hcyc⟩
    | inr j =>
      have hcpos := (TauCeti.ArrowWalk.isCycle_def cyc).mp hcyc |>.1
      cases cyc with
      | nil => exact absurd rfl hcpos.ne'
      | @cons u _ q e =>
        cases u with
        | inr _ => exact e.down.elim
        | inl a =>
          let q' : TauCeti.ArrowWalk G.AdjHom (.inr j) (.inl a) := q
          let w : TauCeti.ArrowWalk G.AdjHom (.inl a) (.inl a) :=
            ((TauCeti.ArrowWalk.nil (.inl a)).cons e).comp q'
          have hpos : 0 < w.length := by rw [← w.length_arrows]; simp [w]
          obtain ⟨c', hc', -⟩ := w.exists_isCycle_arrows_subset hpos
          exact ⟨a, c', hc'⟩
  obtain ⟨a, c', hc'⟩ := hex_inl
  obtain ⟨hc'_pos, hc'_nodup⟩ := (TauCeti.ArrowWalk.isCycle_def c').mp hc'
  obtain ⟨t, rows, cols, ht_eq, hr0, hrlast, hcinj, -, -, hcadj⟩ :=
    bipartiteWalk_extract c'.length c' rfl hc'_nodup
  cases t with
  | zero => omega
  | succ t' =>
    let f : Fin (t' + 1) → α := fun s ↦ rows s.castSucc
    let π : Equiv.Perm (Fin (t' + 1)) := shiftPerm t'
    have hfπ : ∀ s : Fin (t' + 1), f (π s) = rows s.succ := fun s ↦
      Fin.lastCases
        (by simp only [f, π, shiftPerm_last, Fin.castSucc_zero, hr0, Fin.succ_last, hrlast])
        (fun r ↦ by simp only [f, π, shiftPerm_castSucc, Fin.succ_castSucc]) s
    obtain ⟨hA'01, hA'r, hA'c, hlt⟩ := cycleFlip_left_lt hA hcinj (f := f) (π := π)
      (fun s ↦ (((zeroOne_sub_info hA hC _ _).2.1.mp (hcadj s).1)).1)
      (fun s ↦ by rw [hfπ]; exact (((zeroOne_sub_info hA hC _ _).2.2.mp (hcadj s).2)).1)
      (fun s ↦ by rw [hfπ]; exact (((zeroOne_sub_info hA hC _ _).2.2.mp (hcadj s).2)).2)
      (s₀ := 0) ((((zeroOne_sub_info hA hC _ _).2.1.mp (hcadj 0).1)).2)
    exact not_lt_of_ge (hmin _ hA'01 hA'r hA'c) hlt

private lemma abr_step5_contradiction {α β : Type*} [Fintype α] [Fintype β]
    {A C : Matrix α β ℤ} (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued)
    {R₁ : α → ℤ} {k : ℕ}
    (hDr : (A - C).rowSum = R₁) (hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1)
    (hminA : ∀ A' : Matrix α β ℤ,
      A'.IsZeroOneValued → A'.rowSum = A.rowSum → A'.colSum = A.colSum →
      overlapDefect A C ≤ overlapDefect A' C)
    (hminC : ∀ C' : Matrix α β ℤ,
      C'.IsZeroOneValued → C'.rowSum = C.rowSum → C'.colSum = C.colSum →
      overlapDefect A C ≤ overlapDefect A C')
    (hG_acyc :
      (bipartiteDigraph (fun i j ↦ (A - C) i j = -1) (fun j i ↦ (A - C) i j = 1)).IsAcyclic)
    {i₀ i_t : α} {j₀ : β} (hij₀ : A i₀ j₀ = 0 ∧ C i₀ j₀ = 1)
    (hDi_t_nonneg : ∀ j : β, 0 ≤ (A - C) i_t j)
    {t' : ℕ} {rows : Fin (t' + 2) → α} {cols : Fin (t' + 1) → β}
    (hr0 : rows 0 = i₀) (hrlast : rows (Fin.last (t' + 1)) = i_t) (hcinj : Function.Injective cols)
    (hcreach : ∀ s : Fin (t' + 1),
      ReflTransGen
        (bipartiteDigraph (fun i j ↦ (A - C) i j = -1) (fun j i ↦ (A - C) i j = 1)).Adj
        (.inl i₀) (.inr (cols s)))
    (hcadj : ∀ s : Fin (t' + 1),
      (A - C) (rows s.castSucc) (cols s) = -1 ∧ (A - C) (rows s.succ) (cols s) = 1) :
    False := by
  classical
  let D := A - C
  let G := bipartiteDigraph (fun i j ↦ D i j = -1) (fun j i ↦ D i j = 1)
  have hDi₀j₀ : D i₀ j₀ = -1 := (zeroOne_sub_info hA hC i₀ j₀).2.1.mpr hij₀
  let P₀ : Finset β := univ.filter fun j ↦ D i₀ j = 1
  have hP₀_not_reach : ∀ j ∈ P₀, ¬ ReflTransGen G.Adj (.inl i₀) (.inr j) := fun j hj hreach ↦
    hG_acyc (.inl i₀) (TransGen.tail' hreach (mem_filter.mp hj).2)
  have hP₀_card : k + 1 ≤ P₀.card := by
    have hrow_i₀ : ∑ j, D i₀ j = R₁ i₀ := congr_fun hDr i₀
    have hsplit := (Finset.add_sum_erase univ (fun j ↦ D i₀ j) (mem_univ j₀)).symm
    have hfilt : (univ.erase j₀).filter (fun j ↦ D i₀ j = 1) = P₀ := by
      ext j
      simp only [P₀, mem_filter, mem_erase, mem_univ, true_and, and_true, and_iff_right_iff_imp]
      rintro h1 rfl; omega
    have hbound : ∑ j ∈ univ.erase j₀, D i₀ j ≤ (P₀.card : ℤ) :=
      calc ∑ j ∈ univ.erase j₀, D i₀ j
          ≤ ∑ j ∈ univ.erase j₀, if D i₀ j = 1 then (1 : ℤ) else 0 :=
            Finset.sum_le_sum fun j _ ↦ by
              rcases (zeroOne_sub_info hA hC i₀ j).1 with h | h | h <;> simp [D, h]
        _ = (P₀.card : ℤ) := by simp [hfilt]
    have := (hR₁ i₀).1; omega
  have hcadj0 := fun r ↦ (zeroOne_sub_info hA hC _ _).2.1.mp (hcadj r).1
  have hcadj1 := fun r ↦ (zeroOne_sub_info hA hC _ _).2.2.mp (hcadj r).2
  have hDi_t_P₀ : ∀ j ∈ P₀, D i_t j = 1 := by
    intro j hjP₀
    obtain ⟨hAi₀j, hCi₀j⟩ := (zeroOne_sub_info hA hC i₀ j).2.2.mp (mem_filter.mp hjP₀).2
    let g : Fin (t' + 2) → β := Fin.snoc cols j
    have hg_inj : Function.Injective g :=
      snoc_injective hcinj (fun s heq ↦ hP₀_not_reach j hjP₀ (heq ▸ hcreach s))
    let π : Equiv.Perm (Fin (t' + 2)) := shiftPerm (t' + 1)
    have hnn := hDi_t_nonneg j
    rcases (zeroOne_sub_info hA hC i_t j).1 with hneg | hzero_j | hone_j
    · omega
    · exfalso
      have hAC_eq : (A i_t j = 0 ∧ C i_t j = 0) ∨ (A i_t j = 1 ∧ C i_t j = 1) := by
        rcases (isZeroOneValued_iff.mp hA) i_t j with ha | ha <;>
          rcases (isZeroOneValued_iff.mp hC) i_t j with hc | hc <;> simp_all [D, Matrix.sub_apply]
      rcases hAC_eq with ⟨hA0_it, _⟩ | ⟨_, hC1_it⟩
      · obtain ⟨hA'01, hA'r, hA'c, hlt⟩ := cycleFlip_left_lt hA hg_inj (f := rows) (π := π)
          (Fin.lastCases (by simpa [g, hrlast] using hA0_it)
            (fun r ↦ by simpa [g] using (hcadj0 r).1))
          (Fin.lastCases (by simp [g, π, shiftPerm_last, hr0, hAi₀j])
            (fun r ↦ by simpa [g, π, shiftPerm_castSucc] using (hcadj1 r).1))
          (Fin.lastCases (by simp [g, π, shiftPerm_last, hr0, hCi₀j])
            (fun r ↦ by simpa [g, π, shiftPerm_castSucc] using (hcadj1 r).2))
          (s₀ := (0 : Fin (t' + 1)).castSucc) (by simpa [g] using (hcadj0 0).2)
        exact not_lt_of_ge (hminA _ hA'01 hA'r hA'c) hlt
      · obtain ⟨C', hC'01, hC'r, hC'c, hlt⟩ := cycleFlip_right_lt hA hC hg_inj (f := rows) (π := π)
          (Fin.lastCases (by simpa [g, hrlast] using hC1_it)
            (fun r ↦ by simpa [g] using (hcadj0 r).2))
          (Fin.lastCases (by simp [g, π, shiftPerm_last, hr0, hCi₀j])
            (fun r ↦ by simpa [g, π, shiftPerm_castSucc] using (hcadj1 r).2))
          (Fin.lastCases (by simp [g, π, shiftPerm_last, hr0, hAi₀j])
            (fun r ↦ by simpa [g, π, shiftPerm_castSucc] using (hcadj1 r).1))
          (s₀ := (0 : Fin (t' + 1)).castSucc) (by simpa [g] using (hcadj0 0).1)
        exact not_lt_of_ge (hminC C' hC'01 hC'r hC'c) hlt
    · exact hone_j
  let j_end : β := cols (Fin.last t')
  have hj_end_one : D i_t j_end = 1 := by
    have hlast_adj := (hcadj (Fin.last t')).2; rwa [Fin.succ_last, hrlast] at hlast_adj
  have hj_end_notMem : j_end ∉ P₀ := fun hmem ↦ hP₀_not_reach j_end hmem (hcreach (Fin.last t'))
  have hsum_ge : ((insert j_end P₀).card : ℤ) ≤ R₁ i_t := by
    have hrow_it := congr_fun hDr i_t; rw [rowSum_apply] at hrow_it; rw [← hrow_it]
    calc ((insert j_end P₀).card : ℤ)
        = ∑ _j ∈ insert j_end P₀, (1 : ℤ) := by simp
      _ = ∑ j ∈ insert j_end P₀, D i_t j := Finset.sum_congr rfl fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hjP
          exacts [hj_end_one.symm, (hDi_t_P₀ j hjP).symm]
      _ ≤ ∑ j : β, D i_t j := Finset.sum_le_univ_sum_of_nonneg hDi_t_nonneg
  have hcard_ins : (insert j_end P₀).card = P₀.card + 1 :=
    Finset.card_insert_of_notMem hj_end_notMem
  have := (hR₁ i_t).2; omega

/-- **Anstee--Brualdi--Ross Joint `{0, 1}`-Realization Theorem (general finite index types)**:
let `α, β` be finite index types, let `R, R₁ : α → ℤ` and `S, S₁ : β → ℤ`, and suppose `0 ≤ S₁ j`
for all `j : β` and there exists `k : ℕ` with `k ≤ R₁ i ≤ k + 1` for all `i : α`. Then entrywise
disjoint `{0, 1}`-valued matrices `B₁, B₂ : Matrix α β ℤ` realizing `(R₁, S₁)` and
`(R - R₁, S - S₁)` exist if and only if both `(R, S)` and `(R - R₁, S - S₁)` admit `{0, 1}`-valued
matrix realizations. (Nonnegativity of `R` and `S` holds automatically on both sides of the
equivalence from `{0, 1}`-valuedness.) -/
theorem exists_areDisjointBinary_isZeroOneValued_fintype_iff
    {α β : Type*} [Fintype α] [Fintype β]
    {R R₁ : α → ℤ} {S S₁ : β → ℤ} {k : ℕ}
    (hS₁ : ∀ j, 0 ≤ S₁ j) (hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1) :
    (∃ B₁ B₂ : Matrix α β ℤ,
      B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
        B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
        B₂.rowSum = R - R₁ ∧ B₂.colSum = S - S₁) ↔
      (∃ A : Matrix α β ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
        (∃ C : Matrix α β ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) := by
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, hdisj, hB₁r, hB₁c, hB₂r, hB₂c⟩
    refine ⟨⟨B₁ + B₂, ?_, ?_, ?_⟩, ⟨B₂, hB₂, hB₂r, hB₂c⟩⟩
    · rw [isZeroOneValued_iff] at hB₁ hB₂ ⊢
      rw [areDisjointBinary_iff] at hdisj
      intro i j
      have hd := hdisj i j
      rcases hB₁ i j with h1 | h1 <;> rcases hB₂ i j with h2 | h2 <;> simp_all [Matrix.add_apply]
    · rw [rowSum_add, hB₁r, hB₂r, add_sub_cancel]
    · rw [colSum_add, hB₁c, hB₂c, add_sub_cancel]
  · rintro ⟨⟨A₀, hA₀, hA₀r, hA₀c⟩, ⟨C₀, hC₀, hC₀r, hC₀c⟩⟩
    classical
    let Realizes (A C : Matrix α β ℤ) : Prop :=
      A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S ∧
        C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁
    have hex : ∃ d : ℕ, ∃ A C : Matrix α β ℤ, Realizes A C ∧ overlapDefect A C = d :=
      ⟨overlapDefect A₀ C₀, A₀, C₀, ⟨hA₀, hA₀r, hA₀c, hC₀, hC₀r, hC₀c⟩, rfl⟩
    obtain ⟨A, C, ⟨hA, hAr, hAc, hC, hCr, hCc⟩, hAd⟩ := Nat.find_spec hex
    have hmin : ∀ A' C' : Matrix α β ℤ, Realizes A' C' → overlapDefect A C ≤ overlapDefect A' C' :=
      fun A' C' hR' ↦ hAd ▸ Nat.find_le ⟨A', C', hR', rfl⟩
    by_cases hzero : overlapDefect A C = 0
    · have hno_def : ∀ i j, ¬ (A i j = 0 ∧ C i j = 1) := fun i j hij ↦ by
        have hmem : (i, j) ∈ univ.filter fun p : α × β ↦ A p.1 p.2 = 0 ∧ C p.1 p.2 = 1 := by
          simp [hij]
        exact Finset.card_ne_zero_of_mem hmem hzero
      refine ⟨A - C, C, ?_, hC, ?_, ?_, ?_, hCr, hCc⟩
      · rw [isZeroOneValued_iff] at hA hC ⊢
        intro i j
        have hn := hno_def i j
        rcases hA i j with ha | ha <;> rcases hC i j with hc | hc <;> simp_all [Matrix.sub_apply]
      · rw [areDisjointBinary_iff]
        intro i j ⟨h1, h2⟩
        have ha := (isZeroOneValued_iff.mp hA) i j
        simp only [Matrix.sub_apply, h2] at h1
        rcases ha with ha | ha <;> omega
      · rw [rowSum_sub_int, hAr, hCr, sub_sub_self]
      · rw [colSum_sub_int, hAc, hCc, sub_sub_self]
    · exfalso
      obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      simp only [mem_filter, mem_univ, true_and] at hij₀
      let D : Matrix α β ℤ := A - C
      have hDr : D.rowSum = R₁ := by dsimp only [D]; rw [rowSum_sub_int, hAr, hCr, sub_sub_self]
      have hDc : D.colSum = S₁ := by dsimp only [D]; rw [colSum_sub_int, hAc, hCc, sub_sub_self]
      have hD_vals : ∀ i j, D i j = -1 ∨ D i j = 0 ∨ D i j = 1 :=
        fun i j ↦ (zeroOne_sub_info hA hC i j).1
      let G := bipartiteDigraph (fun i j ↦ D i j = -1) (fun j i ↦ D i j = 1)
      have hG_acyc : G.IsAcyclic := abrDigraph_isAcyclic hA hC
        (fun A' hA'01 hA'r hA'c ↦ hmin A' C ⟨hA'01, hA'r.trans hAr, hA'c.trans hAc, hC, hCr, hCc⟩)
      let Reach : Set (α ⊕ β) := {x | ReflTransGen G.Adj (.inl i₀) x}
      have : Nonempty Reach := ⟨⟨.inl i₀, .refl⟩⟩
      obtain ⟨⟨v_sink, hv_reach⟩, hsink⟩ := (hG_acyc.induce Reach).exists_isSink
      have hv_row : ∃ i_t : α, v_sink = .inl i_t := by
        cases v_sink with
        | inl i_t => exact ⟨i_t, rfl⟩
        | inr j =>
          exfalso
          cases hv_reach with
          | @tail u _ hu hadj =>
            cases u with
            | inr _ => exact hadj.elim
            | inl i_in =>
              have hneg : D i_in j = -1 := hadj
              have hex_pos : ∃ i' : α, D i' j = 1 := by
                by_contra! hall
                have hle : ∀ i' : α, D i' j ≤ 0 := fun i' ↦
                  (hD_vals i' j).elim (by omega) fun h ↦ h.elim (by omega) (absurd · (hall i'))
                have hsum_neg : ∑ i' : α, D i' j < 0 := by
                  rw [← Finset.add_sum_erase univ (fun i' ↦ D i' j) (mem_univ i_in)]
                  have := Finset.sum_nonpos fun i' (_ : i' ∈ univ.erase i_in) ↦ hle i'
                  omega
                have hcol_j : ∑ i' : α, D i' j = S₁ j := congr_fun hDc j
                have := hS₁ j; omega
              obtain ⟨i', hi'⟩ := hex_pos
              exact hsink ⟨.inl i', (hu.tail hadj).tail hi'⟩ (Digraph.induce_adj.mpr hi')
      obtain ⟨i_t, rfl⟩ := hv_row
      have hDi_t_nonneg : ∀ j : β, 0 ≤ D i_t j := fun j ↦
        (hD_vals i_t j).elim
          (fun hneg ↦ (hsink ⟨.inr j, hv_reach.tail hneg⟩ (Digraph.induce_adj.mpr hneg)).elim)
          (fun h ↦ by omega)
      have hi_t_ne : i₀ ≠ i_t := fun heq ↦ by
        have := heq ▸ hDi_t_nonneg j₀
        simp only [D, Matrix.sub_apply, hij₀.1, hij₀.2] at this; omega
      obtain ⟨w₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hv_reach
      obtain ⟨p_path, hp_isPath, -⟩ := w₀.exists_isPath_arrows_subset
      obtain ⟨t, rows, cols, -, hr0, hrlast, hcinj, -, hcreach, hcadj⟩ :=
        bipartiteWalk_extract p_path.length p_path rfl
          ((TauCeti.ArrowWalk.isPath_def p_path).mp hp_isPath).tail
      cases t with
      | zero => exact hi_t_ne (hr0.symm.trans hrlast)
      | succ t' =>
        exact abr_step5_contradiction hA hC hDr hR₁
          (fun A' hA'01 hA'r hA'c ↦
            hmin A' C ⟨hA'01, hA'r.trans hAr, hA'c.trans hAc, hC, hCr, hCc⟩)
          (fun C' hC'01 hC'r hC'c ↦
            hmin A C' ⟨hA, hAr, hAc, hC'01, hC'r.trans hCr, hC'c.trans hCc⟩)
          hG_acyc hij₀ hDi_t_nonneg hr0 hrlast hcinj hcreach hcadj

/-- **Anstee--Brualdi--Ross Joint `{0, 1}`-Realization Theorem**: let `R, R₁ : Fin m → ℤ` and
`S, S₁ : Fin n → ℤ` with `0 ≤ S₁ j` for all `j : Fin n`, and assume there exists `k : ℕ` such that
`k ≤ R₁ i ≤ k + 1` for all `i : Fin m`. Then entrywise disjoint `{0, 1}`-valued matrices
`B₁, B₂ : Matrix (Fin m) (Fin n) ℤ` realizing `(R₁, S₁)` and `(R - R₁, S - S₁)` exist if and only
if both `(R, S)` and `(R - R₁, S - S₁)` admit `{0, 1}`-valued matrix realizations. (Nonnegativity
of `R` and `S` holds automatically on both sides of the equivalence from `{0, 1}`-valuedness.) -/
theorem exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff
    {m n : ℕ} {R R₁ : Fin m → ℤ} {S S₁ : Fin n → ℤ} {k : ℕ}
    (hS₁ : ∀ j, 0 ≤ S₁ j) (hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1) :
    (∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℤ,
      B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
        B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
        B₂.rowSum = R - R₁ ∧ B₂.colSum = S - S₁) ↔
      (∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
        (∃ C : Matrix (Fin m) (Fin n) ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) :=
  exists_areDisjointBinary_isZeroOneValued_fintype_iff hS₁ hR₁

private lemma int_to_nat_zeroOne_matrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsZeroOneValued) :
    let A' : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦ (A i j).toNat
    A'.IsZeroOneValued ∧
      (∀ i j, (A' i j : ℤ) = A i j) ∧
      (∀ i, (A'.rowSum i : ℤ) = A.rowSum i) ∧
      (∀ j, (A'.colSum j : ℤ) = A.colSum j) := by
  intro A'
  have hcast : ∀ i j, (A' i j : ℤ) = A i j := fun i j ↦ by
    rcases (isZeroOneValued_iff.mp hA) i j with h | h <;> simp [A', h]
  refine ⟨?_, hcast, fun i ↦ by simp [rowSum_apply, hcast], fun j ↦ by simp [colSum_apply, hcast]⟩
  rw [isZeroOneValued_iff]; intro i j
  rcases (isZeroOneValued_iff.mp hA) i j with h | h <;> simp [A', h]

private lemma nat_to_int_zeroOne_matrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) :
    let A' : Matrix (Fin m) (Fin n) ℤ := A.map Nat.cast
    A'.IsZeroOneValued ∧
      (∀ i, A'.rowSum i = (A.rowSum i : ℤ)) ∧
      (∀ j, A'.colSum j = (A.colSum j : ℤ)) := by
  intro A'
  refine ⟨?_, fun i ↦ by simp [A', rowSum_apply], fun j ↦ by simp [A', colSum_apply]⟩
  rw [isZeroOneValued_iff]; intro i j
  rcases (isZeroOneValued_iff.mp hA) i j with h | h <;> simp [A', h]

/-- **`ℕ`-valued Anstee--Brualdi--Ross Joint Realization Theorem**: for `r, r₁ : Fin m → ℕ` and
`c, c₁ : Fin n → ℕ` with `r₁ ≤ r`, `c₁ ≤ c`, and `k ≤ r₁ i ≤ k + 1` for all `i : Fin m`, entrywise
disjoint `{0, 1}`-valued `ℕ`-matrices `B₁, B₂` realizing `(r₁, c₁)` and `(r - r₁, c - c₁)` exist
if and only if both `(r, c)` and `(r - r₁, c - c₁)` admit `{0, 1}`-valued `ℕ`-matrix
realizations. -/
theorem exists_areDisjointBinary_isZeroOneValued_nat_iff
    {m n : ℕ} {r r₁ : Fin m → ℕ} {c c₁ : Fin n → ℕ} {k : ℕ}
    (hr : ∀ i, r₁ i ≤ r i) (hc : ∀ j, c₁ j ≤ c j)
    (hr₁ : ∀ i, k ≤ r₁ i ∧ r₁ i ≤ k + 1) :
    (∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℕ,
      B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
        B₁.rowSum = r₁ ∧ B₁.colSum = c₁ ∧
        B₂.rowSum = r - r₁ ∧ B₂.colSum = c - c₁) ↔
      (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ∧
        (∃ C : Matrix (Fin m) (Fin n) ℕ,
          C.IsZeroOneValued ∧ C.rowSum = r - r₁ ∧ C.colSum = c - c₁) := by
  let R : Fin m → ℤ := fun i ↦ r i
  let R₁ : Fin m → ℤ := fun i ↦ r₁ i
  let S : Fin n → ℤ := fun j ↦ c j
  let S₁ : Fin n → ℤ := fun j ↦ c₁ j
  have hS₁ : ∀ j, 0 ≤ S₁ j := fun j ↦ Nat.cast_nonneg (c₁ j)
  have hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1 := fun i ↦ by
    have := hr₁ i; dsimp only [R₁]; omega
  have hRsub : ∀ i, ((r - r₁) i : ℤ) = (R - R₁) i := fun i ↦ by
    simp only [Pi.sub_apply, R, R₁, Nat.cast_sub (hr i)]
  have hSsub : ∀ j, ((c - c₁) j : ℤ) = (S - S₁) j := fun j ↦ by
    simp only [Pi.sub_apply, S, S₁, Nat.cast_sub (hc j)]
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, hdisj, hB₁r, hB₁c, hB₂r, hB₂c⟩
    refine ⟨⟨B₁ + B₂, ?_, ?_, ?_⟩, ⟨B₂, hB₂, hB₂r, hB₂c⟩⟩
    · rw [isZeroOneValued_iff] at hB₁ hB₂ ⊢; rw [areDisjointBinary_iff] at hdisj
      intro i j; have hd := hdisj i j
      rcases hB₁ i j with h1 | h1 <;> rcases hB₂ i j with h2 | h2 <;> simp_all [Matrix.add_apply]
    · ext i; simp [rowSum_add, hB₁r, hB₂r, Nat.add_sub_of_le (hr i)]
    · ext j; simp [colSum_add, hB₁c, hB₂c, Nat.add_sub_of_le (hc j)]
  · rintro ⟨⟨A, hA, hAr, hAc⟩, ⟨C, hC, hCr, hCc⟩⟩
    obtain ⟨hA', hAr', hAc'⟩ := nat_to_int_zeroOne_matrix hA
    obtain ⟨hC', hCr', hCc'⟩ := nat_to_int_zeroOne_matrix hC
    obtain ⟨B₁, B₂, hB₁, hB₂, hdisj, hB₁r, hB₁c, hB₂r, hB₂c⟩ :=
      (exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff
        (R := R) (R₁ := R₁) (S := S) (S₁ := S₁) hS₁ hR₁).mpr
        ⟨⟨A.map Nat.cast, hA', funext fun i ↦ (hAr' i).trans (by simp [R, hAr]),
          funext fun j ↦ (hAc' j).trans (by simp [S, hAc])⟩,
         ⟨C.map Nat.cast, hC', funext fun i ↦ (hCr' i).trans (by rw [hCr, hRsub]),
          funext fun j ↦ (hCc' j).trans (by rw [hCc, hSsub])⟩⟩
    obtain ⟨hB₁n, hB₁cast, hB₁rn, hB₁cn⟩ := int_to_nat_zeroOne_matrix hB₁
    obtain ⟨hB₂n, hB₂cast, hB₂rn, hB₂cn⟩ := int_to_nat_zeroOne_matrix hB₂
    refine ⟨Matrix.of fun i j ↦ (B₁ i j).toNat, Matrix.of fun i j ↦ (B₂ i j).toNat,
      hB₁n, hB₂n, areDisjointBinary_iff.mpr fun i j ⟨h1, h2⟩ ↦ (areDisjointBinary_iff.mp hdisj) i j
        ⟨by rw [← hB₁cast i j, h1]; rfl, by rw [← hB₂cast i j, h2]; rfl⟩,
      funext fun i ↦ Nat.cast_injective (R := ℤ) ((hB₁rn i).trans (congr_fun hB₁r i)),
      funext fun j ↦ Nat.cast_injective (R := ℤ) ((hB₁cn j).trans (congr_fun hB₁c j)),
      funext fun i ↦ Nat.cast_injective (R := ℤ)
        ((hB₂rn i).trans ((congr_fun hB₂r i).trans (hRsub i).symm)),
      funext fun j ↦ Nat.cast_injective (R := ℤ)
        ((hB₂cn j).trans ((congr_fun hB₂c j).trans (hSsub j).symm))⟩

end JointRealization

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Multi-step `[0, 2]`-box interchange witness on `Fin 2 × Fin 2`: `2 • 1` and its off-diagonal
counterpart have equal line sums `![2, 2]`, do not differ by a single interchange, and are
connected in two `[0, 2]`-box interchange steps through the all-ones matrix. -/
theorem exists_boxInterchangeStep_two_steps_fin2 :
    ∃ A C B : Matrix (Fin 2) (Fin 2) ℤ,
      A ≠ B ∧ ¬ IsInterchangeStep A B ∧
        IsBoxInterchangeStep 0 2 A C ∧ IsBoxInterchangeStep 0 2 C B := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else 0
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 2
  refine ⟨A, C, B, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [A, B] at h00
  · rintro ⟨i₁, i₂, j₁, j₂, -, -, hB⟩
    have h00 := congr_fun (congr_fun hB 0) 0
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [A, B, interchangeDelta_apply] at h00
  · refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
      fun _ _ ↦ by simp [C], 1, 0, 0, 1, by decide, by decide, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, interchangeDelta_apply]
  · refine ⟨fun _ _ ↦ by simp [C],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B],
      1, 0, 0, 1, by decide, by decide, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, interchangeDelta_apply]

/-- Multi-step `{0, 1}`-interchange witness on `Fin 3 × Fin 3`: the identity matrix and the
`3`-cycle permutation matrix have equal row and column sums `![1, 1, 1]`, do not differ by a single
interchange, and are connected by `ReflTransGen (IsBoxInterchangeStep 0 1)`. -/
theorem exists_zeroOne_interchange_two_steps_fin3 :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsZeroOneValued ∧ B.IsZeroOneValued ∧ A ≠ B ∧
        A.rowSum = B.rowSum ∧ A.colSum = B.colSum ∧
        ¬ IsInterchangeStep A B ∧ ReflTransGen (IsBoxInterchangeStep 0 1) A B := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if j.val = (i.val + 1) % 3 then 1 else 0
  have hA : A.IsZeroOneValued := by
    rw [isZeroOneValued_iff]; intro i j; simp only [A, of_apply]; split_ifs <;> simp
  have hB : B.IsZeroOneValued := by
    rw [isZeroOneValued_iff]; intro i j; simp only [B, of_apply]; split_ifs <;> simp
  have hrow : A.rowSum = B.rowSum := by
    ext i; rw [rowSum_apply, rowSum_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [A, B]
  have hcol : A.colSum = B.colSum := by
    ext j; rw [colSum_apply, colSum_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases j <;> simp [A, B]
  refine ⟨A, B, hA, hB, ?_, hrow, hcol, ?_,
    reflTransGen_isBoxInterchangeStep_zero_one hA hB hrow hcol⟩
  · intro h; have h00 := ext_iff.mpr h 0 0; simp [A, B] at h00
  · rintro ⟨i₁, i₂, j₁, j₂, -, -, hEq⟩
    have h0 := ext_iff.mpr hEq 0 0
    have h1 := ext_iff.mpr hEq 1 1
    have h2 := ext_iff.mpr hEq 2 2
    clear hEq
    fin_cases i₁ <;> fin_cases i₂ <;> simp [A, B, interchangeDelta_apply] at h0 h1 h2

/-- Joint `{0, 1}`-realization witness on `Fin 3 × Fin 3` for `k = 1`, `R = ![2, 2, 2]`,
`S = ![2, 2, 2]`, `R₁ = ![1, 1, 2]` (exercising both `k` and `k + 1`), and `S₁ = ![2, 1, 1]`. -/
theorem exists_joint_realization_witness_fin3 :
    let R : Fin 3 → ℤ := ![2, 2, 2]
    let R₁ : Fin 3 → ℤ := ![1, 1, 2]
    let S : Fin 3 → ℤ := ![2, 2, 2]
    let S₁ : Fin 3 → ℤ := ![2, 1, 1]
    (∀ j, 0 ≤ S₁ j) ∧ (∀ i, (1 : ℤ) ≤ R₁ i ∧ R₁ i ≤ (1 : ℤ) + 1) ∧
      ∃ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℤ,
        B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
          B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
          B₂.rowSum = R - R₁ ∧ B₂.colSum = S - S₁ := by
  dsimp only
  have hS₁ : ∀ j : Fin 3, 0 ≤ (![2, 1, 1] : Fin 3 → ℤ) j := fun j ↦ by fin_cases j <;> simp
  have hR₁ : ∀ i : Fin 3,
      (1 : ℤ) ≤ (![1, 1, 2] : Fin 3 → ℤ) i ∧ (![1, 1, 2] : Fin 3 → ℤ) i ≤ (1 : ℤ) + 1 :=
    fun i ↦ by fin_cases i <;> simp
  refine ⟨hS₁, hR₁, (exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff hS₁ hR₁).mpr
    ⟨?_, ?_⟩⟩
  · refine ⟨Matrix.of fun i j ↦ if i = j then 0 else 1, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [colSum_apply, Fin.sum_univ_three]
  · refine ⟨Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]

/-- Sharpness of the unit-gap hypothesis `k ≤ R₁ i ≤ k + 1`: on `Fin 2 × Fin 2` with
`R = ![2, 1]`, `S = ![2, 1]`, `R₁ = ![2, 0]`, and `S₁ = ![2, 0]`, all entries of `R, R₁, S, S₁`
are nonnegative and both `(R, S)` and `(R - R₁, S - S₁)` admit `{0, 1}`-realizations, yet no
`{0, 1}`-valued matrix realizes `(R₁, S₁)`. -/
theorem exists_not_joint_realization_without_row_gap_fin2 :
    ∃ (R R₁ S S₁ : Fin 2 → ℤ),
      (∀ i, 0 ≤ R i) ∧ (∀ i, 0 ≤ R₁ i) ∧ (∀ j, 0 ≤ S j) ∧ (∀ j, 0 ≤ S₁ j) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
      (∃ C : Matrix (Fin 2) (Fin 2) ℤ,
        C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) ∧
      ¬ ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℤ,
        B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
          B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
          B₂.rowSum = R - R₁ ∧ B₂.colSum = S - S₁ := by
  refine ⟨![2, 1], ![2, 0], ![2, 1], ![2, 0],
    fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
    fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp, ?_, ?_, ?_⟩
  · refine ⟨Matrix.of fun i j ↦ if i.val + j.val ≤ 1 then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; rw [rowSum_apply, Fin.sum_univ_two]; fin_cases i <;> simp
    · ext j; rw [colSum_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  · refine ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  · rintro ⟨B₁, -, hB₁, -, -, hB₁r, hB₁c, -, -⟩
    have hr1 := congr_fun hB₁r 1
    have hc0 := congr_fun hB₁c 0
    simp only [rowSum_apply, colSum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hr1 hc0
    rcases (isZeroOneValued_iff.mp hB₁) 0 0 with h00 | h00 <;>
      rcases (isZeroOneValued_iff.mp hB₁) 1 0 with h10 | h10 <;>
      rcases (isZeroOneValued_iff.mp hB₁) 1 1 with h11 | h11 <;> omega

/-- Sharpness of the column-nonnegativity hypothesis `0 ≤ S₁ j`: on `Fin 1 × Fin 2` with
`R = ![1]`, `R₁ = ![0]` (`k = 0`), `S = ![1, 0]`, and `S₁ = ![1, -1]`, the row-gap condition
`0 ≤ R₁ i ≤ 1` holds and both `(R, S)` and `(R - R₁, S - S₁)` admit `{0, 1}`-realizations, yet no
`{0, 1}`-valued matrix realizes `(R₁, S₁)`. -/
theorem exists_not_joint_realization_without_col_nonneg_fin2 :
    ∃ (R R₁ : Fin 1 → ℤ) (S S₁ : Fin 2 → ℤ),
      (∀ i, (0 : ℤ) ≤ R₁ i ∧ R₁ i ≤ (0 : ℤ) + 1) ∧
      (∃ A : Matrix (Fin 1) (Fin 2) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
      (∃ C : Matrix (Fin 1) (Fin 2) ℤ,
        C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) ∧
      ¬ ∃ B₁ B₂ : Matrix (Fin 1) (Fin 2) ℤ,
        B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
          B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
          B₂.rowSum = R - R₁ ∧ B₂.colSum = S - S₁ := by
  refine ⟨![1], ![0], ![1, 0], ![1, -1], fun i ↦ by fin_cases i; simp, ?_, ?_, ?_⟩
  · refine ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i; simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  · refine ⟨Matrix.of fun _ j ↦ if j = 1 then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i; simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  · rintro ⟨B₁, -, hB₁, -, -, -, hB₁c, -, -⟩
    have hc1 := congr_fun hB₁c 1
    simp only [colSum_apply, Fin.sum_univ_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hc1
    rcases (isZeroOneValued_iff.mp hB₁) 0 1 with h01 | h01 <;> omega

end Witnesses

end Matrix

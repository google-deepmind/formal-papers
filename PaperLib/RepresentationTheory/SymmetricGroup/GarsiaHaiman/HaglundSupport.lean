/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import PaperLib.Combinatorics.Young.HookSum

/-!
# Strict triangularity in the sum of contents

Dominance strictly increases the sum of cell contents. We apply this to
the two constraints on a filling in §5 of Haglund, Haiman and Loehr.
Represent a filling by a bijection of cells, with each entry read off
from the column index of its image.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), §5, (A1) and (A2).
-/

public section

open YoungDiagram

namespace PaperLib.YoungDiagram

open Finset

variable {μ ν : YoungDiagram}

/-- Strict version of `YoungDiagram.contentSum_le_of_sum_rowLen_le`. In the
summation by parts formula, all coefficients of proper prefix sums are positive. -/
theorem contentSum_lt_of_sum_rowLen_le (hcard : μ.card = ν.card)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i)
    (hne : μ ≠ ν) : μ.contentSum < ν.contentSum := by
  obtain ⟨k, hk⟩ : ∃ k, (∑ i ∈ range (k + 1), μ.rowLen i) <
      ∑ i ∈ range (k + 1), ν.rowLen i := by
    by_contra! h
    exact hne ((dominates_iff.mpr hdom).antisymm (dominates_iff.mpr fun k ↦ by
      cases k
      · simp
      · exact h _)).symm
  let N := μ.card + k + 2
  have hm : μ.colLen 0 ≤ N := (μ.colLen_le_card 0).trans (by unfold N; omega)
  have hn : ν.colLen 0 ≤ N := (ν.colLen_le_card 0).trans (by unfold N; omega)
  let f (i : ℕ) : ℤ := 1 + 2 * i - μ.rowLen i - ν.rowLen i
  let g (i : ℕ) : ℤ := ν.rowLen i - (μ.rowLen i : ℤ)
  have hf (i : ℕ) : 0 < f (i + 1) - f i := by
    have := μ.rowLen_anti i (i + 1) (by omega)
    have := ν.rowLen_anti i (i + 1) (by omega)
    unfold f
    omega
  have he : 2 * μ.contentSum - 2 * ν.contentSum = ∑ i ∈ range N, f i • g i := by
    rw [two_mul_contentSum_eq_sum_range hm, two_mul_contentSum_eq_sum_range hn,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul]
    unfold f g
    ring
  have hg (j : ℕ) : ∑ i ∈ range j, g i =
      ((∑ i ∈ range j, ν.rowLen i : ℕ) : ℤ) - ∑ i ∈ range j, μ.rowLen i := by
    simp [g, sum_sub_distrib]
  suffices hh : 2 * μ.contentSum - 2 * ν.contentSum < 0 by omega
  rw [he, sum_range_by_parts, hg N, ← ν.card_eq_sum_range_rowLen hn,
    ← μ.card_eq_sum_range_rowLen hm, hcard, sub_self, smul_zero, zero_sub, neg_lt_zero]
  simp only [smul_eq_mul]
  refine sum_pos' (fun i _ ↦ mul_nonneg (hf i).le ?_) ⟨k, mem_range.mpr ?_, mul_pos (hf k) ?_⟩
  · rw [hg]
    exact sub_nonneg.mpr (Nat.cast_le.mpr (hdom _))
  · unfold N
    omega
  · rw [hg]
    exact sub_pos.mpr (Nat.cast_lt.mpr hk)

private lemma row_prefix_card {ι : Type*} [Fintype ι] (e : ι ≃ ↥μ.cells) (k : ℕ) :
    ∑ i ∈ range k, μ.rowLen i = (univ.filter fun i ↦ (e i).val.1 < k).card := by
  rw [sum_range_rowLen_eq_card_filter_fst, card_filter, ← sum_coe_sort,
    ← e.sum_comp (fun u ↦ if u.val.1 < k then (1 : ℕ) else 0), sum_boole, Nat.cast_id]

/-- If every row of `μ` meets each column of `ν` at most once under a
bijection of the cells, the sum of contents increases strictly unless the
shapes coincide. -/
theorem contentSum_lt_of_injective {ι : Type*}
    (e : ι ≃ ↥μ.cells) (d : ι ≃ ↥ν.cells)
    (hi : Function.Injective fun i ↦ ((e i).val.1, (d i).val.2)) (hne : μ ≠ ν) :
    μ.contentSum < ν.contentSum := by
  let := Fintype.ofEquiv _ e.symm
  have hc : μ.card = ν.card := by simpa using Fintype.card_congr (e.symm.trans d)
  refine contentSum_lt_of_sum_rowLen_le hc (fun k ↦ ?_) hne
  rw [row_prefix_card e, sum_range_rowLen_eq_card_filter_fst,
    ← sum_take_rowLens_eq_card_filter_fst]
  exact ν.card_filter_le_sum_take_rowLens (fun i ↦ (e i).val.1)
    (fun i ↦ (d i).val) (fun i ↦ (d i).property) (Subtype.val_injective.comp d.injective)
    (fun _ _ h₁ h₂ ↦ hi (Prod.ext h₁ h₂)) k

/-- If every cell has row index at most the column index of the corresponding
cell of `ν`, then `ν` has larger content than `μ.transpose` unless they coincide. -/
theorem contentSum_lt_of_row_le_col (e : ↥μ.cells ≃ ↥ν.cells)
    (h : ∀ u, u.val.1 ≤ (e u).val.2) (hne : ν ≠ μ.transpose) :
    μ.transpose.contentSum < ν.contentSum := by
  have hc : ν.transpose.card = μ.card := by simpa using Fintype.card_congr e.symm
  rw [contentSum_transpose, ← neg_lt_neg_iff, neg_neg, ← contentSum_transpose]
  refine contentSum_lt_of_sum_rowLen_le hc (fun k ↦ ?_)
    (fun he ↦ hne (transpose_eq_iff_eq_transpose.mp he))
  rw [row_prefix_card (e.trans ν.transposeCellsEquiv.symm), row_prefix_card (Equiv.refl _)]
  simp only [Equiv.trans_apply, transposeCellsEquiv_symm_apply, Prod.fst_swap, Equiv.refl_apply]
  exact card_le_card (monotone_filter_right _ fun i _ hi ↦ (h i).trans_lt hi)

end PaperLib.YoungDiagram

/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import Mathlib.Algebra.Order.Star.Real
import PaperLib.Combinatorics.Young.CoarmColeg
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.RegularLines

/-!
# Content bounds for fixed and alternating vectors

In row order, the Jucys–Murphy operator for the box in row `r`, column `c`
has `c` terms acting by the identity on a row-fixed vector. Each of the `r`
earlier rows contributes at least minus the identity in quadratic form,
because adjoining the box to the row gives a coset sum. Equality in the
total bound forces equality on every row, hence a simultaneous eigenvector
with the contents as eigenvalues. The column bound follows by twisting by
sign and transposing the diagram.

## References

* T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, *Representation Theory of the
  Symmetric Groups* (2010), doi:10.1017/CBO9781139192361.
-/

public section

namespace PaperLib.GarsiaHaiman

open Matrix Equiv YoungDiagram Finset

noncomputable section

variable {ι d : Type*} [DecidableEq ι] [Fintype d] [DecidableEq d]

private lemma coset_nonneg (ρ : Perm ι →* Matrix d d ℝ) (hρ : ∀ σ, (ρ σ)ᵀ = ρ σ⁻¹)
    (B : Finset ι) {j : ι} (hj : j ∉ B) {v : d → ℝ}
    (hv : ∀ a ∈ B, ∀ b ∈ B, ρ (swap a b) *ᵥ v = v) :
    let w := v + ∑ i ∈ B, ρ (swap i j) *ᵥ v
    0 ≤ v ⬝ᵥ w ∧ (v ⬝ᵥ w = 0 → w = 0) := by
  intro w
  have he (i) (hi : i ∈ B) : ρ (swap i j) *ᵥ v ⬝ᵥ w = v ⬝ᵥ w := by
    have h : ρ (swap i j) *ᵥ w = w :=
      cosetSum_swap_fixed ρ B hj hv i (mem_insert_of_mem hi) j (mem_insert_self ..)
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hρ, swap_inv, h, dotProduct_comm]
  have hw : w ⬝ᵥ w = (1 + B.card : ℝ) * (v ⬝ᵥ w) := by
    conv_lhs => lhs; unfold w
    rw [add_dotProduct, sum_dotProduct, sum_congr rfl he, sum_const, nsmul_eq_mul, add_mul, one_mul]
  constructor
  · apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg zero_lt_one
      (Nat.cast_nonneg B.card))
    rw [← hw]
    simpa using dotProduct_self_star_nonneg w
  · intro h
    rw [← dotProduct_self_eq_zero, hw, h, mul_zero]

omit [DecidableEq d] in
private lemma dot_sum {κ : Type*} (s : Finset κ) (v : d → ℝ) (w : κ → d → ℝ)
    (h : ∀ k ∈ s, 0 ≤ v ⬝ᵥ w k ∧ (v ⬝ᵥ w k = 0 → w k = 0)) :
    0 ≤ v ⬝ᵥ (∑ k ∈ s, w k) ∧ (v ⬝ᵥ (∑ k ∈ s, w k) = 0 → ∀ k ∈ s, w k = 0) := by
  rw [dotProduct_sum]
  have hn := fun k hk ↦ (h k hk).1
  exact ⟨sum_nonneg hn, fun he k hk ↦
    (h k hk).2 ((sum_eq_zero_iff_of_nonneg hn).mp he k hk)⟩

variable [Fintype ι] {μ : YoungDiagram}

/-- Each unordered pair of distinct indices contributes once in each direction. -/
theorem sum_swap_eq_twice_sum_lt {ι α M : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [AddCommMonoid M] (ρ : Perm ι → M)
    (r : ι → α) (hr : Function.Injective r) :
    (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) =
      (∑ i, ∑ j with r j < r i, ρ (swap i j)) + ∑ i, ∑ j with r j < r i, ρ (swap i j) := by
  simp_rw [sum_filter]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (r j) (r i) with h | h | h
  · simp [h, h.not_gt, show i ≠ j from fun he ↦ h.ne (congrArg r he.symm)]
  · simp [hr h]
  · simp [h, h.not_gt, show i ≠ j from fun he ↦ h.ne (congrArg r he), swap_comm i j]

omit [DecidableEq ι] [Fintype ι] in
private lemma row_order (e : ι ≃ ↥μ.cells) :
    ∃ r : ι ≃ Fin μ.card, ∀ i j, r j < r i ↔ (e j).val.1 < (e i).val.1 ∨
      (e j).val.1 = (e i).val.1 ∧ (e j).val.2 < (e i).val.2 := by
  open TauCeti.StandardYoungTableau in
    refine ⟨e.trans (rowSuperstandard μ).toTableau, fun i j ↦ ?_⟩
    simp only [Fin.lt_def, Equiv.trans_apply, toTableau_apply, rowSuperstandard_apply_val]
  rcases lt_trichotomy (e j).val.1 (e i).val.1 with h | h | h
  · exact iff_of_true (readingIndex_lt_readingIndex_of_fst_lt (e j).property h) (.inl h)
  · simp [readingIndex_def, h]
  · have hn := (readingIndex_lt_readingIndex_of_fst_lt (e i).property h).not_gt
    simp [hn, h.not_gt, h.ne']

private lemma row_decomposition (ρ : Perm ι →* Matrix d d ℝ) (e : ι ≃ ↥μ.cells) (v : d → ℝ)
    (hv : ∀ i j, (e i).val.1 = (e j).val.1 → ρ (swap i j) *ᵥ v = v)
    (r : ι ≃ Fin μ.card) (hr : ∀ i j, r j < r i ↔ (e j).val.1 < (e i).val.1 ∨
      (e j).val.1 = (e i).val.1 ∧ (e j).val.2 < (e i).val.2) (i : ι) :
    (∑ j with r j < r i, ρ (swap i j)) *ᵥ v - (cellContent (e i) : ℝ) • v =
      ∑ k ∈ range (e i).val.1, (v + ∑ j with (e j).val.1 = k, ρ (swap j i) *ᵥ v) := by
  let L := univ.filter fun j ↦ (e j).val.1 = (e i).val.1 ∧ (e j).val.2 < (e i).val.2
  have hl : ∑ j ∈ L, ρ (swap j i) *ᵥ v = (e i).val.2 • v := by
    rw [sum_congr rfl (fun j hj ↦ hv j i (mem_filter.mp hj).2.1), sum_const,
      card_filter_row_eq_col_lt e (e i)]
  have hs : ∑ j with r j < r i, ρ (swap j i) *ᵥ v =
      (∑ j with (e j).val.1 ∈ range (e i).val.1, ρ (swap j i) *ᵥ v) +
      ∑ j ∈ L, ρ (swap j i) *ᵥ v := by
    simp only [L, sum_filter, ← sum_add_distrib, hr, mem_range]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : (e j).val.1 < (e i).val.1
    · simp [h, h.ne]
    · simp [h]
  rw [sum_mulVec]
  simp_rw [swap_comm i]
  rw [hs, hl, sum_add_distrib, sum_const, card_range, sum_fiberwise_eq_sum_filter]
  simp only [cellContent_def, Int.cast_sub, Int.cast_natCast, sub_smul, Nat.cast_smul_eq_nsmul]
  abel

/-- The transposition sum is bounded below on row-fixed vectors. Equality
forces the content eigenvalues for the Jucys–Murphy operators in row order. -/
theorem row_content_bound (ρ : Perm ι →* Matrix d d ℝ) (hρ : ∀ σ, (ρ σ)ᵀ = ρ σ⁻¹)
    (e : ι ≃ ↥μ.cells) (v : d → ℝ)
    (hv : ∀ i j, (e i).val.1 = (e j).val.1 → ρ (swap i j) *ᵥ v = v) :
    2 * (μ.contentSum : ℝ) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) *ᵥ v ∧
    (v ⬝ᵥ (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) *ᵥ v =
        2 * (μ.contentSum : ℝ) * (v ⬝ᵥ v) →
      ∃ r : ι ≃ Fin μ.card, ∀ i,
        (∑ j ∈ Finset.univ.filter (fun j ↦ r j < r i), ρ (swap i j)) *ᵥ v =
          (YoungDiagram.cellContent (e i) : ℝ) • v) := by
  obtain ⟨r, hr⟩ := row_order e
  let w (i : ι) := (∑ j with r j < r i, ρ (swap i j)) *ᵥ v - (cellContent (e i) : ℝ) • v
  have hp (i : ι) (_ : i ∈ univ) : 0 ≤ v ⬝ᵥ w i ∧ (v ⬝ᵥ w i = 0 → w i = 0) := by
    unfold w
    rw [row_decomposition ρ e v hv r hr]
    have hrow (k : ℕ) (hk : k ∈ range (e i).val.1) :=
      coset_nonneg ρ hρ (univ.filter fun a ↦ (e a).val.1 = k) (j := i)
        (by simp [(mem_range.mp hk).ne']) (v := v)
        (fun a ha b hb ↦ hv a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    obtain ⟨hpos, hz⟩ := dot_sum _ v _ hrow
    exact ⟨hpos, fun h ↦ sum_eq_zero (hz h)⟩
  have hc : ∑ i, (cellContent (e i) : ℝ) = μ.contentSum := by
    rw [← Int.cast_sum, contentSum_def, ← sum_coe_sort μ.cells,
      e.sum_comp (fun a ↦ cellContent a)]
  have he : v ⬝ᵥ (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) *ᵥ v -
      2 * (μ.contentSum : ℝ) * (v ⬝ᵥ v) = 2 * (v ⬝ᵥ ∑ i, w i) := by
    simp only [w, sum_sub_distrib, ← sum_smul, hc, sum_swap_eq_twice_sum_lt ρ r r.injective,
      add_mulVec, sum_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  obtain ⟨hpos, hz⟩ := dot_sum univ v w hp
  constructor
  · rw [← sub_nonneg, he]
    exact mul_nonneg (by norm_num) hpos
  · intro h
    rw [h, sub_self] at he
    have hzero := (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    exact ⟨r, fun i ↦ sub_eq_zero.mp (hz hzero i (mem_univ _))⟩

/-- The dual content bound on vectors alternating in each column. -/
theorem column_content_bound (ρ : Perm ι →* Matrix d d ℝ) (hρ : ∀ σ, (ρ σ)ᵀ = ρ σ⁻¹)
    (e : ι ≃ ↥μ.cells) (v : d → ℝ)
    (hv : ∀ i j, i ≠ j → (e i).val.2 = (e j).val.2 → ρ (swap i j) *ᵥ v = -v) :
    v ⬝ᵥ (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) *ᵥ v ≤
      2 * (μ.contentSum : ℝ) * (v ⬝ᵥ v) ∧
    (v ⬝ᵥ (∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) *ᵥ v =
        2 * (μ.contentSum : ℝ) * (v ⬝ᵥ v) →
      ∃ r : ι ≃ Fin μ.card, ∀ i,
        (∑ j ∈ Finset.univ.filter (fun j ↦ r j < r i), ρ (swap i j)) *ᵥ v =
          (YoungDiagram.cellContent (e i) : ℝ) • v) := by
  let τ := twist ρ (TauCeti.signLinearCharacter ℝ ι)
  have ht (σ : Perm ι) : (τ σ)ᵀ = τ σ⁻¹ := by
    unfold τ
    rw [twist_apply, transpose_smul, hρ,
      twist_apply, TauCeti.coe_signLinearCharacter_apply,
      TauCeti.coe_signLinearCharacter_apply, Perm.sign_inv]
  have hs (i j) (hij : i ≠ j) : τ (swap i j) = -ρ (swap i j) := by
    simp [τ, twist_apply, hij]
  have hsum : (∑ i, ∑ j, if i = j then 0 else τ (swap i j)) =
      -(∑ i, ∑ j, if i = j then 0 else ρ (swap i j)) := by
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij, hs]
  have hv' (i j) (hij : (e i).val.2 = (e j).val.2) : τ (swap i j) *ᵥ v = v := by
    by_cases h : i = j
    · rw [swap_eq_one_iff.mpr h, map_one, one_mulVec]
    · rw [hs i j h, neg_mulVec, hv i j h hij, neg_neg]
  obtain ⟨hl, htop⟩ := row_content_bound τ ht (e.trans μ.transposeCellsEquiv.symm) v
    (by simpa only [Equiv.trans_apply, transposeCellsEquiv_symm_apply, Prod.fst_swap] using hv')
  simp only [hsum, neg_mulVec, dotProduct_neg, contentSum_transpose, Int.cast_neg, mul_neg,
    neg_mul, neg_le_neg_iff, neg_inj] at hl htop
  refine ⟨hl, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := htop h
  refine ⟨r.trans (finCongr μ.card_transpose), fun i ↦ ?_⟩
  have hneg : (∑ j with r j < r i, τ (swap i j)) =
      -∑ j with r j < r i, ρ (swap i j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj ↦ hs i j fun hij ↦
      (mem_filter.mp hj).2.ne (congrArg r hij.symm)
  simpa only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast, hneg, neg_mulVec,
    transposeCellsEquiv_symm_apply, cellContent_swap, Int.cast_neg, neg_smul, neg_inj] using hr i

end

end PaperLib.GarsiaHaiman

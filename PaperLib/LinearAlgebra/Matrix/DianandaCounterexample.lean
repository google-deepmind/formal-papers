module

public import PaperLib.LinearAlgebra.Matrix.Diananda

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diananda's Counterexample and Exact Dimensional Characterization (`n ≥ 5`)

This module constructs Diananda's `5 × 5` doubly nonnegative matrix that is not completely
positive, embeds it into any finite index set `ι` with `5 ≤ Fintype.card ι`, and establishes the
complete characterization: `C*_ι = S⁺_ι ∩ (S_ι)⁺` if and only if `Fintype.card ι ≤ 4`.

## Main declarations

- `Matrix.dianandaMatrix`, `Matrix.isDoublyNonnegative_dianandaMatrix`,
  `Matrix.not_isCompletelyPositiveMatrix_dianandaMatrix`.
- `Matrix.exists_isDoublyNonnegative_not_isCompletelyPositiveMatrix_of_five_le`,
  `Matrix.forall_isCompletelyPositiveMatrix_iff_isDoublyNonnegative_iff_card_le_four`.

## Source correspondence

- P. H. Diananda, *On non-negative forms in real variables some or all of which are
  non-negative*, Proc. Cambridge Philos. Soc. **58** (1962), 17–25, Section 6.
- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  Example 2.1 and Theorem 2.4.

## References

* Yan-Qin Bai, Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple
  objective quadratic programming problems*, arXiv:1211.4670 (2012) (source licensed under CC BY
  3.0).
-/

@[expose] public section

namespace Matrix

section DianandaCounterexample

private lemma isSymm_entry {ι : Type*} {A : Matrix ι ι ℝ} (h : A.IsSymm) (i j : ι) :
    A i j = A j i := by
  have := congrFun (congrFun h j) i
  simpa using this

/-- Diananda's `5 × 5` matrix, which is doubly nonnegative yet not completely positive. -/
def dianandaMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 1, 0, 0, 1;
     1, 2, 1, 0, 0;
     0, 1, 2, 1, 0;
     0, 0, 1, 2, 1;
     1, 0, 0, 1, 6]

/-- `Matrix.dianandaMatrix` is doubly nonnegative. -/
theorem isDoublyNonnegative_dianandaMatrix : dianandaMatrix.IsDoublyNonnegative := by
  have hsym : dianandaMatrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [dianandaMatrix]
  refine ⟨hsym, PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_, fun i j ↦ ?_⟩
  · simp only [star_trivial]
    have hexp : x ⬝ᵥ (dianandaMatrix *ᵥ x) =
        (x 0 + x 1 + x 4) ^ 2 + (x 1 - x 4 + x 2) ^ 2 + (x 2 + x 3 + x 4) ^ 2 +
        x 3 ^ 2 + 3 * x 4 ^ 2 := by
      simp [dianandaMatrix, dotProduct, mulVec, Fin.sum_univ_five]
      ring
    rw [hexp]
    positivity
  · fin_cases i <;> fin_cases j <;> norm_num [dianandaMatrix]

/-- `Matrix.dianandaMatrix` is not completely positive. -/
theorem not_isCompletelyPositiveMatrix_dianandaMatrix :
    ¬ dianandaMatrix.IsCompletelyPositiveMatrix := by
  rintro ⟨m, V, hV, hM⟩
  have hentry : ∀ i j : Fin 5, dianandaMatrix i j = ∑ k : Fin m, V i k * V j k := fun i j ↦ by
    have h := congrFun (congrFun hM i) j
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.transpose_apply] using h
  have hz02 : ∀ k, V 0 k * V 2 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hV 0 k) (hV 2 k)).mp
      (by have := hentry 0 2; norm_num [dianandaMatrix] at this; exact this.symm)
      k (Finset.mem_univ k)
  have hz03 : ∀ k, V 0 k * V 3 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hV 0 k) (hV 3 k)).mp
      (by have := hentry 0 3; norm_num [dianandaMatrix] at this; exact this.symm)
      k (Finset.mem_univ k)
  have hz13 : ∀ k, V 1 k * V 3 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hV 1 k) (hV 3 k)).mp
      (by have := hentry 1 3; norm_num [dianandaMatrix] at this; exact this.symm)
      k (Finset.mem_univ k)
  have hz14 : ∀ k, V 1 k * V 4 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hV 1 k) (hV 4 k)).mp
      (by have := hentry 1 4; norm_num [dianandaMatrix] at this; exact this.symm)
      k (Finset.mem_univ k)
  have hz24 : ∀ k, V 2 k * V 4 k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hV 2 k) (hV 4 k)).mp
      (by have := hentry 2 4; norm_num [dianandaMatrix] at this; exact this.symm)
      k (Finset.mem_univ k)
  classical
  let E01 : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < V 0 k ∧ 0 < V 1 k
  let E12 : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < V 1 k ∧ 0 < V 2 k
  let E23 : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < V 2 k ∧ 0 < V 3 k
  let E34 : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < V 3 k ∧ 0 < V 4 k
  let E40 : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < V 4 k ∧ 0 < V 0 k
  have hcs : ∀ (S : Finset (Fin m)) (a b : Fin m → ℝ),
      (∑ k ∈ S, a k * b k) ^ 2 ≤ (∑ k ∈ S, a k ^ 2) * (∑ k ∈ S, b k ^ 2) :=
    fun S a b ↦ Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hsum_edge : ∀ (i j : Fin 5) (E : Finset (Fin m)),
      (∀ k, k ∈ E ↔ 0 < V i k ∧ 0 < V j k) →
      ∑ k ∈ E, V i k * V j k = dianandaMatrix i j := by
    intro i j E hE
    rw [hentry i j, ← Finset.sum_subset (Finset.subset_univ E)]
    intro k _ hkE
    have hnot : ¬ (0 < V i k ∧ 0 < V j k) := fun h ↦ hkE ((hE k).mpr h)
    rcases (hV i k).eq_or_lt with hi0 | hipos
    · simp [← hi0]
    · have hj0 : V j k = 0 := le_antisymm (not_lt.mp fun hjpos ↦ hnot ⟨hipos, hjpos⟩) (hV j k)
      simp [hj0]
  have he01 : ∑ k ∈ E01, V 0 k * V 1 k = 1 := by
    have := hsum_edge 0 1 E01 (fun k ↦ by simp [E01]); norm_num [dianandaMatrix] at this; exact this
  have he12 : ∑ k ∈ E12, V 1 k * V 2 k = 1 := by
    have := hsum_edge 1 2 E12 (fun k ↦ by simp [E12]); norm_num [dianandaMatrix] at this; exact this
  have he23 : ∑ k ∈ E23, V 2 k * V 3 k = 1 := by
    have := hsum_edge 2 3 E23 (fun k ↦ by simp [E23]); norm_num [dianandaMatrix] at this; exact this
  have he34 : ∑ k ∈ E34, V 3 k * V 4 k = 1 := by
    have := hsum_edge 3 4 E34 (fun k ↦ by simp [E34]); norm_num [dianandaMatrix] at this; exact this
  have he40 : ∑ k ∈ E40, V 4 k * V 0 k = 1 := by
    have := hsum_edge 4 0 E40 (fun k ↦ by simp [E40]); norm_num [dianandaMatrix] at this; exact this
  let x₀ : ℝ := ∑ k ∈ E01, V 0 k ^ 2
  let y₀ : ℝ := ∑ k ∈ E40, V 0 k ^ 2
  let y₁ : ℝ := ∑ k ∈ E01, V 1 k ^ 2
  let x₁ : ℝ := ∑ k ∈ E12, V 1 k ^ 2
  let y₂ : ℝ := ∑ k ∈ E12, V 2 k ^ 2
  let x₂ : ℝ := ∑ k ∈ E23, V 2 k ^ 2
  let y₃ : ℝ := ∑ k ∈ E23, V 3 k ^ 2
  let x₃ : ℝ := ∑ k ∈ E34, V 3 k ^ 2
  let y₄ : ℝ := ∑ k ∈ E34, V 4 k ^ 2
  let x₄ : ℝ := ∑ k ∈ E40, V 4 k ^ 2
  have hdisj_sum : ∀ (i : Fin 5) (A B : Finset (Fin m)), Disjoint A B →
      (∑ k ∈ A, V i k ^ 2) + (∑ k ∈ B, V i k ^ 2) ≤ dianandaMatrix i i := by
    intro i A B hAB
    rw [← Finset.sum_union hAB, hentry i i]
    simp_rw [sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ mul_self_nonneg _
  have hd01 : Disjoint E01 E40 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [E01, E40, Finset.mem_filter] at h1 h2
    have := hz14 k; nlinarith [h1.2.2, h2.2.1]
  have hd12 : Disjoint E01 E12 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [E01, E12, Finset.mem_filter] at h1 h2
    have := hz02 k; nlinarith [h1.2.1, h2.2.2]
  have hd23 : Disjoint E12 E23 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [E12, E23, Finset.mem_filter] at h1 h2
    have := hz13 k; nlinarith [h1.2.1, h2.2.2]
  have hd34 : Disjoint E23 E34 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [E23, E34, Finset.mem_filter] at h1 h2
    have := hz24 k; nlinarith [h1.2.1, h2.2.2]
  have hd40 : Disjoint E34 E40 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [E34, E40, Finset.mem_filter] at h1 h2
    have := hz03 k; nlinarith [h1.2.1, h2.2.2]
  have hb0 : x₀ + y₀ ≤ 1 := by
    have := hdisj_sum 0 E01 E40 hd01; norm_num [dianandaMatrix] at this; exact this
  have hb1 : y₁ + x₁ ≤ 2 := by
    have := hdisj_sum 1 E01 E12 hd12; norm_num [dianandaMatrix] at this; exact this
  have hb2 : y₂ + x₂ ≤ 2 := by
    have := hdisj_sum 2 E12 E23 hd23; norm_num [dianandaMatrix] at this; exact this
  have hb3 : y₃ + x₃ ≤ 2 := by
    have := hdisj_sum 3 E23 E34 hd34; norm_num [dianandaMatrix] at this; exact this
  have hb4 : y₄ + x₄ ≤ 6 := by
    have := hdisj_sum 4 E34 E40 hd40; norm_num [dianandaMatrix] at this; exact this
  have hp01 : 1 ≤ x₀ * y₁ := by have := hcs E01 (V 0) (V 1); rw [he01] at this; linarith
  have hp12 : 1 ≤ x₁ * y₂ := by have := hcs E12 (V 1) (V 2); rw [he12] at this; linarith
  have hp23 : 1 ≤ x₂ * y₃ := by have := hcs E23 (V 2) (V 3); rw [he23] at this; linarith
  have hp34 : 1 ≤ x₃ * y₄ := by have := hcs E34 (V 3) (V 4); rw [he34] at this; linarith
  have hp40 : 1 ≤ x₄ * y₀ := by have := hcs E40 (V 4) (V 0); rw [he40] at this; linarith
  have hx₀_nn : 0 ≤ x₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy₀_nn : 0 ≤ y₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₁_nn : 0 ≤ x₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy₁_nn : 0 ≤ y₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₂_nn : 0 ≤ x₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy₂_nn : 0 ≤ y₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₃_nn : 0 ≤ x₃ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy₃_nn : 0 ≤ y₃ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₄_nn : 0 ≤ x₄ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy₄_nn : 0 ≤ y₄ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx₀_pos : 0 < x₀ := by nlinarith only [hp01, hx₀_nn, hy₁_nn]
  have hy₀_pos : 0 < y₀ := by nlinarith only [hp40, hx₄_nn, hy₀_nn]
  have hx₀_lt1 : x₀ < 1 := by linarith only [hb0, hy₀_pos]
  have hx₀_gt_half : 1 / 2 < x₀ := by
    have h1 : 1 ≤ x₀ * (2 - x₁) := by nlinarith only [hp01, hb1, hx₀_nn]
    have hx₁_pos : 0 < x₁ := by nlinarith only [hp12, hx₁_nn, hy₂_nn]
    by_contra hle
    push Not at hle
    have hmul : x₀ * (2 - x₁) ≤ (1 / 2) * (2 - x₁) :=
      mul_le_mul_of_nonneg_right hle (by linarith only [hb1, hy₁_nn])
    linarith only [h1, hmul, hx₁_pos]
  let t : ℝ := x₀ / (1 - x₀)
  have ht_gt1 : 1 < t := by
    rw [lt_div_iff₀ (by linarith only [hx₀_lt1])]
    linarith only [hx₀_gt_half]
  have hx₀_eq : x₀ = t / (t + 1) := by
    dsimp only [t]
    have h1 : 1 - x₀ ≠ 0 := by linarith only [hx₀_lt1]
    field_simp
    ring
  have hstep : ∀ {a b u v : ℝ}, 1 < u → 0 ≤ b → 1 ≤ a * b → a ≤ (u - 1) / u →
      u / (u - 1) ≤ b := by
    intro a b u v hu1_gt hb hab ha
    have hu : 0 < u := by linarith only [hu1_gt]
    have hu1 : 0 < u - 1 := by linarith only [hu1_gt]
    have h1 : 1 ≤ ((u - 1) / u) * b := le_trans hab (mul_le_mul_of_nonneg_right ha hb)
    have h2 : u ≤ (u - 1) * b := by
      have hmul := mul_le_mul_of_nonneg_right h1 hu.le
      rw [one_mul, show ((u - 1) / u) * b * u = (u - 1) * b by field_simp] at hmul
      exact hmul
    exact (div_le_iff₀ hu1).mpr (by linarith only [h2])
  have hx₁_le : x₁ ≤ (t - 1) / t := by
    have hy₁_ge : (t + 1) / t ≤ y₁ := by
      have h1 : 1 ≤ (t / (t + 1)) * y₁ := hx₀_eq ▸ hp01
      have hpos : 0 < t + 1 := by linarith only [ht_gt1]
      have h2 : t + 1 ≤ t * y₁ := by
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [one_mul, show (t / (t + 1)) * y₁ * (t + 1) = t * y₁ by field_simp] at hmul
        exact hmul
      exact (div_le_iff₀ (by linarith only [ht_gt1])).mpr (by linarith only [h2])
    refine (le_div_iff₀ (by linarith only [ht_gt1])).mpr ?_
    have h1 : t + 1 ≤ y₁ * t := by
      have := (div_le_iff₀ (by linarith only [ht_gt1])).mp hy₁_ge
      linarith only [this]
    have h2 : y₁ * t + x₁ * t ≤ 2 * t := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hb1 (by linarith only [ht_gt1])
    linarith only [h1, h2]
  have hx₂_le : x₂ ≤ (t - 2) / (t - 1) := by
    have hy₂_ge : t / (t - 1) ≤ y₂ := hstep (u := t) (v := t) ht_gt1 hy₂_nn hp12 hx₁_le
    refine (le_div_iff₀ (by linarith only [ht_gt1])).mpr ?_
    have h1 : t ≤ y₂ * (t - 1) := (div_le_iff₀ (by linarith only [ht_gt1])).mp hy₂_ge
    have h2 : y₂ * (t - 1) + x₂ * (t - 1) ≤ 2 * (t - 1) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hb2 (by linarith only [ht_gt1])
    linarith only [h1, h2]
  have hx₂_pos : 0 < x₂ := by
    have hpos : 0 < y₃ := by
      rcases hy₃_nn.eq_or_lt with h0 | hpos
      · exact False.elim (by simp [← h0] at hp23; norm_num at hp23)
      · exact hpos
    exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hp23) hy₃_nn
  have ht_gt2 : 2 < t := by
    by_contra hle2
    have hnonpos : (t - 2) / (t - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hle2]) (by linarith only [ht_gt1])
    linarith only [hx₂_pos, hx₂_le, hnonpos]
  have hx₃_le : x₃ ≤ (t - 3) / (t - 2) := by
    have hy₃_ge : (t - 1) / (t - 2) ≤ y₃ := by
      have := hstep (u := t - 1) (v := t) (by linarith only [ht_gt2]) hy₃_nn hp23
        (by simpa [show t - 1 - 1 = t - 2 by ring] using hx₂_le)
      simpa [show t - 1 - 1 = t - 2 by ring] using this
    refine (le_div_iff₀ (by linarith only [ht_gt2])).mpr ?_
    have h1 : t - 1 ≤ y₃ * (t - 2) := (div_le_iff₀ (by linarith only [ht_gt2])).mp hy₃_ge
    have h2 : y₃ * (t - 2) + x₃ * (t - 2) ≤ 2 * (t - 2) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hb3 (by linarith only [ht_gt2])
    linarith only [h1, h2]
  have hx₃_pos : 0 < x₃ := by
    have hpos : 0 < y₄ := by
      rcases hy₄_nn.eq_or_lt with h0 | hpos
      · exact False.elim (by simp [← h0] at hp34; norm_num at hp34)
      · exact hpos
    exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hp34) hy₄_nn
  have ht_gt3 : 3 < t := by
    by_contra hle3
    have hnonpos : (t - 3) / (t - 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hle3]) (by linarith only [ht_gt2])
    linarith only [hx₃_pos, hx₃_le, hnonpos]
  have hy₄_ge : (t - 2) / (t - 3) ≤ y₄ := by
    have := hstep (u := t - 2) (v := t) (by linarith only [ht_gt3]) hy₄_nn hp34
      (by simpa [show t - 2 - 1 = t - 3 by ring] using hx₃_le)
    simpa [show t - 2 - 1 = t - 3 by ring] using this
  have hx₄_ge : t + 1 ≤ x₄ := by
    have hy₀_le : y₀ ≤ 1 / (t + 1) := by
      have h1 : 1 - x₀ ≠ 0 := by linarith only [hx₀_lt1]
      have hprod : (1 - x₀) * (t + 1) = 1 := by dsimp only [t]; field_simp; ring
      have h2 : y₀ * (t + 1) ≤ 1 := by
        calc y₀ * (t + 1) ≤ (1 - x₀) * (t + 1) :=
              mul_le_mul_of_nonneg_right (by linarith only [hb0]) (by linarith only [ht_gt3])
          _ = 1 := hprod
      exact (le_div_iff₀ (by linarith only [ht_gt3])).mpr (by linarith only [h2])
    have h1 : 1 ≤ x₄ * (1 / (t + 1)) := le_trans hp40 (mul_le_mul_of_nonneg_left hy₀_le hx₄_nn)
    have hpos : 0 < t + 1 := by linarith only [ht_gt3]
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [one_mul, mul_assoc, one_div_mul_cancel hpos.ne', mul_one] at h2
    exact h2
  have hfinal : 7 ≤ x₄ + y₄ := by
    have hsq : 1 ≤ (t - 3) * (y₄ - 1) := by
      have hdiv : t - 2 ≤ y₄ * (t - 3) := (div_le_iff₀ (by linarith only [ht_gt3])).mp hy₄_ge
      linarith only [hdiv]
    by_contra hlt
    push Not at hlt
    have hmul_lt : (t - 3) * (y₄ - 1) < (t - 3) * (5 - t) :=
      mul_lt_mul_of_pos_left (by linarith only [hx₄_ge, hlt]) (by linarith only [ht_gt3])
    nlinarith only [hsq, hmul_lt, sq_nonneg (t - 4)]
  linarith only [hb4, hfinal]

/-- On any finite index type `ι` with `5 ≤ Fintype.card ι`, there exists a doubly nonnegative
matrix that is not completely positive. -/
theorem exists_isDoublyNonnegative_not_isCompletelyPositiveMatrix_of_five_le {ι : Type*} [Fintype ι]
    (hcard : 5 ≤ Fintype.card ι) :
    ∃ A : Matrix ι ι ℝ, A.IsDoublyNonnegative ∧ ¬ A.IsCompletelyPositiveMatrix := by
  let emb : Fin 5 ↪ ι :=
    (⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩ : Fin 5 ↪ Fin (Fintype.card ι)).trans
      (Fintype.equivFin ι).symm.toEmbedding
  classical
  let A : Matrix ι ι ℝ := Matrix.of fun i j ↦
    if hi : i ∈ Set.range emb then
      if hj : j ∈ Set.range emb then dianandaMatrix (Classical.choose hi) (Classical.choose hj)
      else 0
    else 0
  have hsub : A.submatrix emb emb = dianandaMatrix := by
    ext a b
    have ha : emb a ∈ Set.range emb := ⟨a, rfl⟩
    have hb : emb b ∈ Set.range emb := ⟨b, rfl⟩
    simp only [submatrix_apply, A, of_apply, ha, ↓reduceDIte, hb]
    rw [emb.injective (Classical.choose_spec ha), emb.injective (Classical.choose_spec hb)]
  have hA_zero_left : ∀ i j, i ∉ Set.range emb → A i j = 0 := fun i j hi ↦ by
    dsimp only [A, of_apply]
    by_cases hi' : i ∈ Set.range emb
    · exact (hi hi').elim
    · exact dite_eq_right_of_eq_false (eq_false hi')
  have hA_zero_right : ∀ i j, j ∉ Set.range emb → A i j = 0 := fun i j hj ↦ by
    dsimp only [A, of_apply]
    by_cases hi' : i ∈ Set.range emb
    · rw [dite_eq_left_of_eq_true (eq_true hi')]
      by_cases hj' : j ∈ Set.range emb
      · exact (hj hj').elim
      · exact dite_eq_right_of_eq_false (eq_false hj')
    · exact dite_eq_right_of_eq_false (eq_false hi')
  have hA_dnn : A.IsDoublyNonnegative := by
    have hsym : A.IsSymm := by
      ext i j
      simp only [transpose_apply, A, of_apply]
      by_cases hi : i ∈ Set.range emb <;> by_cases hj : j ∈ Set.range emb <;>
        simp only [hi, hj, ↓reduceDIte]
      exact isSymm_entry isDoublyNonnegative_dianandaMatrix.isSymm
        (Classical.choose hj) (Classical.choose hi)
    refine ⟨hsym, PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_, fun i j ↦ ?_⟩
    · simp only [star_trivial]
      have hexp : x ⬝ᵥ (A *ᵥ x) = (x ∘ emb) ⬝ᵥ (dianandaMatrix *ᵥ (x ∘ emb)) := by
        simp only [dotProduct, mulVec, Function.comp_apply, ← hsub, submatrix_apply]
        calc ∑ i : ι, x i * ∑ j : ι, A i j * x j
            = ∑ i ∈ Finset.univ.image emb, x i * ∑ j : ι, A i j * x j := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro i _ hi
              have hnot : i ∉ Set.range emb := by
                simpa [Finset.mem_image] using hi
              simp [hA_zero_left i _ hnot]
          _ = ∑ a : Fin 5, x (emb a) * ∑ j : ι, A (emb a) j * x j :=
              Finset.sum_image fun a _ b _ h ↦ emb.injective h
          _ = ∑ a : Fin 5, x (emb a) * ∑ j ∈ Finset.univ.image emb, A (emb a) j * x j := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              congr 1
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hj
              have hnot : j ∉ Set.range emb := by
                simpa [Finset.mem_image] using hj
              simp [hA_zero_right _ j hnot]
          _ = ∑ a : Fin 5, x (emb a) * ∑ b : Fin 5, A (emb a) (emb b) * x (emb b) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              congr 1
              exact Finset.sum_image fun b₁ _ b₂ _ h ↦ emb.injective h
      rw [hexp]
      exact isDoublyNonnegative_dianandaMatrix.posSemidef.dotProduct_mulVec_nonneg (x ∘ emb)
    · simp only [A, of_apply]
      by_cases hi : i ∈ Set.range emb <;> by_cases hj : j ∈ Set.range emb <;>
        simp only [hi, hj, ↓reduceDIte] <;>
        first
        | exact le_rfl
        | exact isDoublyNonnegative_dianandaMatrix.nonneg _ _
  refine ⟨A, hA_dnn, fun hcp ↦ not_isCompletelyPositiveMatrix_dianandaMatrix ?_⟩
  rw [← hsub]
  exact hcp.submatrix emb

/-- **Diananda's decomposition theorem**: over a finite index type `ι`, every doubly nonnegative
real matrix is completely positive if and only if `Fintype.card ι ≤ 4`. -/
theorem forall_isCompletelyPositiveMatrix_iff_isDoublyNonnegative_iff_card_le_four
    (ι : Type*) [Fintype ι] :
    (∀ A : Matrix ι ι ℝ, A.IsCompletelyPositiveMatrix ↔ A.IsDoublyNonnegative) ↔
      Fintype.card ι ≤ 4 := by
  refine ⟨fun h ↦ ?_,
    fun hcard A ↦ isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four hcard A⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hAdnn, hAncp⟩ :=
    exists_isDoublyNonnegative_not_isCompletelyPositiveMatrix_of_five_le hgt
  exact hAncp ((h A).mpr hAdnn)

end DianandaCounterexample

end Matrix

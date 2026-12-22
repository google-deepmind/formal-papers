/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.HMatrix

import Mathlib.Topology.Order.IntermediateValue

/-!
# H₊-Matrices, H-Compatible Splittings, and Spectral Domination

Theory of real `H₊`-matrices, `M`-, `H`-, and `H`-compatible matrix splittings, Frommer–Szyld
Z-matrix domination, the inclusion `H₊ ⊆ P`, diagonal positivity for `H`-compatible splittings, and
positive-vector Perron-root domination, extending `PaperLib.LinearAlgebra.Matrix.HMatrix`:

1. **Comparison shifts and splitting inequalities**: `Matrix.entrywiseAbs_nonneg`,
   `Matrix.entrywiseAbs_sub_le`, `Matrix.entrywiseAbs_eq_self_iff_isEntrywiseNonneg`,
   `Matrix.abs_mulVec_le_entrywiseAbs`, `Matrix.comparisonMatrix_le_entrywiseAbs`,
   `Matrix.comparisonMatrix_add_diagonal_of_diag_nonneg`,
   `Matrix.comparisonMatrix_sub_entrywiseAbs_isZMatrix`, and
   `Matrix.comparisonMatrix_sub_entrywiseAbs_le_comparisonMatrix_sub`.
2. **H₊-matrices and matrix splitting classes**: `Matrix.IsHPlusMatrix`, `Matrix.IsMSplitting`,
   `Matrix.IsHSplitting`, and `Matrix.IsHCompatibleSplitting`, with `_def`, `@[simp, grind =] _iff`,
   and field-projection APIs.
3. **Frommer–Szyld Z-matrix domination and `H₊ ⊆ P`**:
   `Matrix.IsNonsingularMMatrix.inv_isEntrywiseNonneg`,
   `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg`,
   `Matrix.IsNonsingularMMatrix.of_isZMatrix_of_le`,
   `Matrix.inv_le_inv_of_isNonsingularMMatrix_of_isZMatrix_of_le`,
   `Matrix.IsNonsingularMMatrix.isHPlusMatrix`, and `Matrix.IsHPlusMatrix.isPMatrix`.
4. **Splitting convergence, diagonal positivity, and spectral bounds**:
   `Matrix.IsNonsingularMMatrix.inv_mulVec_one_pos`,
   `Matrix.IsNonsingularMMatrix.exists_pos_mulVec_pos`,
   `Matrix.IsNonsingularMMatrix.perronRoot_inv_mul_lt_one_of_isMSplitting`,
   `Matrix.IsHMatrix.isHSplitting_of_isHCompatibleSplitting`,
   `Matrix.IsHPlusMatrix.diag_pos_left_of_isHCompatibleSplitting`,
   `Matrix.IsHPlusMatrix.diag_nonneg_right_of_isHCompatibleSplitting`,
   `Matrix.IsHPlusMatrix.add_diagonal`,
   `Matrix.IsHPlusMatrix.add_smul_one_add_diagonal_of_isHCompatibleSplitting`,
   `Matrix.IsHSplitting.isHMatrix_left`, `Matrix.IsHSplitting.isHMatrix_right`,
   `Matrix.IsHSplitting.isUnit_left`, `Matrix.IsHSplitting.isUnit_right`,
   `Matrix.IsHSplitting.perronRoot_entrywiseAbs_inv_mul_lt_one`,
   `Matrix.IsHSplitting.perronRoot_inv_mul_lt_one`,
   `Matrix.IsHSplitting.toReal_spectralRadius_inv_mul_lt_one`,
   `Matrix.perronRoot_le_of_exists_pos_mulVec_le`, and
   `Matrix.perronRoot_lt_one_of_exists_pos_mulVec_lt`.
5. **Concrete `Fin 2` witnesses**: strict separation between Z-matrices, H-matrices,
   H₊-matrices / P-matrices, H-splittings, and H-compatible splittings.

## Main declarations

* `Matrix.entrywiseAbs_nonneg`, `Matrix.entrywiseAbs_sub_le`,
  `Matrix.entrywiseAbs_eq_self_iff_isEntrywiseNonneg`, `Matrix.abs_mulVec_le_entrywiseAbs`,
  `Matrix.comparisonMatrix_le_entrywiseAbs`,
  `Matrix.comparisonMatrix_add_diagonal_of_diag_nonneg`,
  `Matrix.comparisonMatrix_sub_entrywiseAbs_isZMatrix`,
  `Matrix.comparisonMatrix_sub_entrywiseAbs_le_comparisonMatrix_sub`.
* `Matrix.IsHPlusMatrix`, `Matrix.isHPlusMatrix_def`, `Matrix.isHPlusMatrix_iff`,
  `Matrix.IsHPlusMatrix.isHMatrix`, `Matrix.IsHPlusMatrix.diag_pos`.
* `Matrix.IsMSplitting`, `Matrix.isMSplitting_def`, `Matrix.isMSplitting_iff`,
  `Matrix.IsMSplitting.eq_sub`, `Matrix.IsMSplitting.isNonsingularMMatrix`,
  `Matrix.IsMSplitting.isEntrywiseNonneg`.
* `Matrix.IsHSplitting`, `Matrix.isHSplitting_def`, `Matrix.isHSplitting_iff`,
  `Matrix.IsHSplitting.eq_sub`, `Matrix.IsHSplitting.comparisonMatrix_sub_entrywiseAbs`.
* `Matrix.IsHCompatibleSplitting`, `Matrix.isHCompatibleSplitting_def`,
  `Matrix.isHCompatibleSplitting_iff`, `Matrix.IsHCompatibleSplitting.eq_sub`,
  `Matrix.IsHCompatibleSplitting.comparisonMatrix_eq`.
* `Matrix.IsNonsingularMMatrix.inv_isEntrywiseNonneg`,
  `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg`,
  `Matrix.IsNonsingularMMatrix.of_isZMatrix_of_le`,
  `Matrix.inv_le_inv_of_isNonsingularMMatrix_of_isZMatrix_of_le`,
  `Matrix.IsNonsingularMMatrix.isHPlusMatrix`, `Matrix.IsHPlusMatrix.isPMatrix`.
* `Matrix.IsNonsingularMMatrix.inv_mulVec_one_pos`,
  `Matrix.IsNonsingularMMatrix.exists_pos_mulVec_pos`,
  `Matrix.IsNonsingularMMatrix.perronRoot_inv_mul_lt_one_of_isMSplitting`,
  `Matrix.IsHMatrix.isHSplitting_of_isHCompatibleSplitting`,
  `Matrix.IsHPlusMatrix.diag_pos_left_of_isHCompatibleSplitting`,
  `Matrix.IsHPlusMatrix.diag_nonneg_right_of_isHCompatibleSplitting`,
  `Matrix.IsHPlusMatrix.add_diagonal`,
  `Matrix.IsHPlusMatrix.add_smul_one_add_diagonal_of_isHCompatibleSplitting`,
  `Matrix.perronRoot_le_of_exists_pos_mulVec_le`,
  `Matrix.perronRoot_lt_one_of_exists_pos_mulVec_lt`.
* `Matrix.IsHSplitting.isHMatrix_left`, `Matrix.IsHSplitting.isHMatrix_right`,
  `Matrix.IsHSplitting.isUnit_left`, `Matrix.IsHSplitting.isUnit_right`,
  `Matrix.IsHSplitting.perronRoot_entrywiseAbs_inv_mul_lt_one`,
  `Matrix.IsHSplitting.perronRoot_inv_mul_lt_one`,
  `Matrix.IsHSplitting.toReal_spectralRadius_inv_mul_lt_one`.
* `Matrix.exists_isHPlusMatrix_not_isZMatrix_finTwo`,
  `Matrix.exists_isHMatrix_not_isHPlusMatrix_not_isPMatrix_finTwo`,
  `Matrix.exists_isHSplitting_not_isHCompatibleSplitting_finTwo`.

## References

* Bharat Kumar, Deepmala, A. K. Das, *More on Projected Type Iteration Method and Linear
  Complementarity Problem*, arXiv:2305.05341 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Comparison shifts and splitting inequalities -/

section ComparisonShift

variable {m n ι R S : Type*}

/-- Every entry of `A.entrywiseAbs` is nonnegative over a seminormed abelian group. -/
theorem entrywiseAbs_nonneg [SeminormedAddCommGroup R] (A : Matrix m n R) (i : m) (j : n) :
    0 ≤ A.entrywiseAbs i j :=
  norm_nonneg (A i j)

/-- Entrywise subtraction triangle inequality `|A - B| ≤ |A| + |B|`. -/
theorem entrywiseAbs_sub_le [SeminormedAddCommGroup R] (A B : Matrix m n R) (i : m) (j : n) :
    (A - B).entrywiseAbs i j ≤ (A.entrywiseAbs + B.entrywiseAbs) i j :=
  norm_sub_le (A i j) (B i j)

/-- Over `ℝ`, `A.entrywiseAbs = A` if and only if `A` is entrywise nonnegative. -/
theorem entrywiseAbs_eq_self_iff_isEntrywiseNonneg {A : Matrix m n ℝ} :
    A.entrywiseAbs = A ↔ A.IsEntrywiseNonneg := by
  refine ⟨fun h i j ↦ ?_, fun hA ↦ ?_⟩
  · rw [← h]
    exact entrywiseAbs_nonneg A i j
  · ext i j
    simp [Real.norm_of_nonneg (hA.apply i j)]

/-- Coordinatewise real matrix-vector modulus bound `|(A *ᵥ x) i| ≤ (|A| *ᵥ |x|) i`. -/
theorem abs_mulVec_le_entrywiseAbs [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) (i : m) :
    |(A *ᵥ x) i| ≤ (A.entrywiseAbs *ᵥ |x|) i := by
  simpa only [Real.norm_eq_abs, Pi.abs_def] using entrywiseAbs_mulVec_le A x i

/-- Entrywise inequality `⟨A⟩ ≤ |A|`. -/
theorem comparisonMatrix_le_entrywiseAbs [DecidableEq ι] [SeminormedAddCommGroup R]
    (A : Matrix ι ι R) (i j : ι) :
    A.comparisonMatrix i j ≤ A.entrywiseAbs i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [comparisonMatrix_apply_ne A hij, entrywiseAbs_apply]
    exact neg_le_self (norm_nonneg (A i j))

/-- For any real matrix with `∀ i, 0 ≤ A i i` and vector `d ≥ 0`, adding `diagonal d` adds
`diagonal d` to the comparison matrix: `⟨A + diagonal d⟩ = ⟨A⟩ + diagonal d`. -/
theorem comparisonMatrix_add_diagonal_of_diag_nonneg [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ A i i) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (A + diagonal d).comparisonMatrix = A.comparisonMatrix + diagonal d := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum : 0 ≤ A i i + d i := add_nonneg (hdiag i) (hd i)
    simp only [Matrix.add_apply, diagonal_apply_eq, comparisonMatrix_apply_self, Real.norm_eq_abs]
    rw [abs_of_nonneg hsum, abs_of_nonneg (hdiag i)]
  · simp [hij]

/-- `⟨M⟩ - |N|` is always a Z-matrix over any pair of seminormed abelian groups. -/
theorem comparisonMatrix_sub_entrywiseAbs_isZMatrix [DecidableEq ι] [SeminormedAddCommGroup R]
    [SeminormedAddCommGroup S] (M : Matrix ι ι R) (N : Matrix ι ι S) :
    (M.comparisonMatrix - N.entrywiseAbs).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  rw [Matrix.sub_apply, comparisonMatrix_apply_ne M hij, entrywiseAbs_apply, sub_nonpos]
  exact (neg_nonpos.mpr (norm_nonneg (M i j))).trans (norm_nonneg (N i j))

/-- Splitting comparison inequality: `⟨M⟩ - |N| ≤ ⟨M - N⟩` entrywise over any seminormed
abelian group. -/
theorem comparisonMatrix_sub_entrywiseAbs_le_comparisonMatrix_sub [DecidableEq ι]
    [SeminormedAddCommGroup R] (M N : Matrix ι ι R) (i j : ι) :
    (M.comparisonMatrix - N.entrywiseAbs) i j ≤ (M - N).comparisonMatrix i j := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.sub_apply, comparisonMatrix_apply_self, entrywiseAbs_apply,
      comparisonMatrix_apply_self, sub_le_iff_le_add]
    have htri : M i i = (M i i - N i i) + N i i := (sub_add_cancel (M i i) (N i i)).symm
    conv_lhs => rw [htri]
    exact norm_add_le (M i i - N i i) (N i i)
  · rw [Matrix.sub_apply, comparisonMatrix_apply_ne M hij, entrywiseAbs_apply,
      comparisonMatrix_apply_ne (M - N) hij, sub_eq_add_neg, ← neg_add, neg_le_neg_iff,
      Matrix.sub_apply]
    exact norm_sub_le (M i j) (N i j)

end ComparisonShift

/-! ### 2. H₊-matrices and M-, H-, and H-compatible splittings -/

section ClassDefs

section RealClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is an **H₊-matrix** if it is an H-matrix with strictly
positive diagonal entries `∀ i, 0 < A i i`. -/
def IsHPlusMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsHMatrix ∧ ∀ i, 0 < A i i

/-- Definitional expansion of `Matrix.IsHPlusMatrix`. -/
theorem isHPlusMatrix_def (A : Matrix ι ι ℝ) :
    A.IsHPlusMatrix ↔ A.IsHMatrix ∧ ∀ i, 0 < A i i :=
  Iff.rfl

/-- `A.IsHPlusMatrix` holds if and only if `A` is an H-matrix with positive diagonal entries. -/
@[simp, grind =]
theorem isHPlusMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsHPlusMatrix ↔ A.IsHMatrix ∧ ∀ i, 0 < A i i :=
  Iff.rfl

/-- Every H₊-matrix is an H-matrix. -/
theorem IsHPlusMatrix.isHMatrix {A : Matrix ι ι ℝ} (hA : A.IsHPlusMatrix) : A.IsHMatrix :=
  hA.1

/-- Every diagonal entry of an H₊-matrix is strictly positive. -/
theorem IsHPlusMatrix.diag_pos {A : Matrix ι ι ℝ} (hA : A.IsHPlusMatrix) (i : ι) :
    0 < A i i :=
  hA.2 i

/-- A decomposition `A = M - N` is an **M-splitting** if `M` is a nonsingular M-matrix and `N` is
entrywise nonnegative. -/
def IsMSplitting (A M N : Matrix ι ι ℝ) : Prop :=
  A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg

/-- Definitional expansion of `Matrix.IsMSplitting`. -/
theorem isMSplitting_def (A M N : Matrix ι ι ℝ) :
    A.IsMSplitting M N ↔ A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg :=
  Iff.rfl

/-- `A.IsMSplitting M N` holds iff `A = M - N`, `M.IsNonsingularMMatrix`, and
`N.IsEntrywiseNonneg`. -/
@[simp, grind =]
theorem isMSplitting_iff {A M N : Matrix ι ι ℝ} :
    A.IsMSplitting M N ↔ A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg :=
  Iff.rfl

/-- An M-splitting satisfies `A = M - N`. -/
theorem IsMSplitting.eq_sub {A M N : Matrix ι ι ℝ} (h : A.IsMSplitting M N) : A = M - N :=
  h.1

/-- In an M-splitting `A = M - N`, `M` is a nonsingular M-matrix. -/
theorem IsMSplitting.isNonsingularMMatrix {A M N : Matrix ι ι ℝ} (h : A.IsMSplitting M N) :
    M.IsNonsingularMMatrix :=
  h.2.1

/-- In an M-splitting `A = M - N`, `N` is entrywise nonnegative. -/
theorem IsMSplitting.isEntrywiseNonneg {A M N : Matrix ι ι ℝ} (h : A.IsMSplitting M N) :
    N.IsEntrywiseNonneg :=
  h.2.2

end RealClasses

section GeneralSplittingClasses

variable {ι R : Type*} [DecidableEq ι] [Norm R] [Sub R]

/-- A decomposition `A = M - N` is an **H-splitting** if `⟨M⟩ - |N|` is a nonsingular M-matrix. -/
def IsHSplitting [Fintype ι] (A M N : Matrix ι ι R) : Prop :=
  A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix

/-- Definitional expansion of `Matrix.IsHSplitting`. -/
theorem isHSplitting_def [Fintype ι] (A M N : Matrix ι ι R) :
    A.IsHSplitting M N ↔
      A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
  Iff.rfl

/-- `A.IsHSplitting M N` holds iff `A = M - N` and `⟨M⟩ - |N|` is a nonsingular M-matrix. -/
@[simp, grind =]
theorem isHSplitting_iff [Fintype ι] {A M N : Matrix ι ι R} :
    A.IsHSplitting M N ↔
      A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
  Iff.rfl

/-- An H-splitting satisfies `A = M - N`. -/
theorem IsHSplitting.eq_sub [Fintype ι] {A M N : Matrix ι ι R} (h : A.IsHSplitting M N) :
    A = M - N :=
  h.1

/-- In an H-splitting `A = M - N`, `⟨M⟩ - |N|` is a nonsingular M-matrix. -/
theorem IsHSplitting.comparisonMatrix_sub_entrywiseAbs [Fintype ι] {A M N : Matrix ι ι R}
    (h : A.IsHSplitting M N) :
    (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
  h.2

/-- A decomposition `A = M - N` is an **H-compatible splitting** if `⟨A⟩ = ⟨M⟩ - |N|`. -/
def IsHCompatibleSplitting (A M N : Matrix ι ι R) : Prop :=
  A = M - N ∧ A.comparisonMatrix = M.comparisonMatrix - N.entrywiseAbs

/-- Definitional expansion of `Matrix.IsHCompatibleSplitting`. -/
theorem isHCompatibleSplitting_def (A M N : Matrix ι ι R) :
    A.IsHCompatibleSplitting M N ↔
      A = M - N ∧ A.comparisonMatrix = M.comparisonMatrix - N.entrywiseAbs :=
  Iff.rfl

/-- `A.IsHCompatibleSplitting M N` holds iff `A = M - N` and `⟨A⟩ = ⟨M⟩ - |N|`. -/
@[simp, grind =]
theorem isHCompatibleSplitting_iff {A M N : Matrix ι ι R} :
    A.IsHCompatibleSplitting M N ↔
      A = M - N ∧ A.comparisonMatrix = M.comparisonMatrix - N.entrywiseAbs :=
  Iff.rfl

/-- An H-compatible splitting satisfies `A = M - N`. -/
theorem IsHCompatibleSplitting.eq_sub {A M N : Matrix ι ι R}
    (h : A.IsHCompatibleSplitting M N) : A = M - N :=
  h.1

/-- An H-compatible splitting satisfies `⟨A⟩ = ⟨M⟩ - |N|`. -/
theorem IsHCompatibleSplitting.comparisonMatrix_eq {A M N : Matrix ι ι R}
    (h : A.IsHCompatibleSplitting M N) :
    A.comparisonMatrix = M.comparisonMatrix - N.entrywiseAbs :=
  h.2

end GeneralSplittingClasses

end ClassDefs

/-! ### 3. Frommer–Szyld Z-matrix domination and `H₊ ⊆ P` -/

section FrommerSzyld

private lemma exists_shift_nonneg_of_isZMatrix_aux {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite ι
  let α : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, ?_⟩
  rw [isEntrywiseNonneg_iff]
  intro i j
  change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonsingular M-matrix has an entrywise nonnegative inverse. -/
theorem IsNonsingularMMatrix.inv_isEntrywiseNonneg {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A⁻¹.IsEntrywiseNonneg := by
  have hcmp : A.comparisonMatrix = A :=
    comparisonMatrix_eq_self_of_isZMatrix hA.isZMatrix fun i ↦ (hA.isPMatrix.diag_pos i).le
  have hpair := ((isHMatrix_tfae A).out 1 4).mp hA.isHMatrix
  simpa [hcmp] using hpair.2

/-- **Inverse characterization of nonsingular M-matrices**: a real square matrix `A` is a
nonsingular M-matrix if and only if it is a Z-matrix, a unit, and `A⁻¹` is entrywise nonnegative. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  refine ⟨fun hA ↦ ⟨hA.isZMatrix, hA.isUnit, hA.inv_isEntrywiseNonneg⟩, ?_⟩
  rintro ⟨hZ, hunit, hinv⟩
  obtain ⟨α, hα, _, hN⟩ := exists_shift_nonneg_of_isZMatrix_aux hZ
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  have hAN : α • (1 : Matrix ι ι ℝ) - N = A := by simp [N]
  have hpair : IsUnit (α • (1 : Matrix ι ι ℝ) - N) ∧
      (α • (1 : Matrix ι ι ℝ) - N)⁻¹.IsEntrywiseNonneg :=
    hAN.symm ▸ ⟨hunit, hinv⟩
  have hM : (α • (1 : Matrix ι ι ℝ) - N).IsNonsingularMMatrix :=
    ((tfae_perronRoot_lt hN hα).out 2 3).mpr hpair
  rwa [hAN] at hM

/-- **Frommer–Szyld Z-matrix domination**: if `A` is a nonsingular M-matrix, `B` is a Z-matrix, and
`A ≤ B` entrywise, then `B` is a nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.of_isZMatrix_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hB : B.IsZMatrix) (hAB : ∀ i j, A i j ≤ B i j) :
    B.IsNonsingularMMatrix := by
  obtain ⟨α, hα, _, hNB⟩ := exists_shift_nonneg_of_isZMatrix_aux hB
  let NA : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  let NB : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - B
  have hNA_nn : NA.IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    have hnb := hNB.apply i j
    change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - B i j at hnb
    change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
    linarith [hAB i j]
  have hNB_le_NA : ∀ i j, NB i j ≤ NA i j := fun i j ↦ by
    change α * (1 : Matrix ι ι ℝ) i j - B i j ≤ α * (1 : Matrix ι ι ℝ) i j - A i j
    linarith [hAB i j]
  have hAN : α • (1 : Matrix ι ι ℝ) - NA = A := by simp [NA]
  have hρA : perronRoot NA < α :=
    ((tfae_perronRoot_lt hNA_nn hα).out 1 2).mpr (hAN.symm ▸ hA)
  have hρB : perronRoot NB < α := (perronRoot_le_of_entrywise_le hNB hNB_le_NA).trans_lt hρA
  have hBN : α • (1 : Matrix ι ι ℝ) - NB = B := by simp [NB]
  exact hBN ▸ (((tfae_perronRoot_lt hNB hα).out 1 2).mp hρB)

/-- **Frommer–Szyld inverse comparison**: if `A` is a nonsingular M-matrix, `B` is a Z-matrix, and
`A ≤ B` entrywise, then `0 ≤ B⁻¹ ≤ A⁻¹` entrywise. -/
theorem inv_le_inv_of_isNonsingularMMatrix_of_isZMatrix_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hB : B.IsZMatrix) (hAB : ∀ i j, A i j ≤ B i j) :
    B⁻¹.IsEntrywiseNonneg ∧ ∀ i j, B⁻¹ i j ≤ A⁻¹ i j := by
  have hBM : B.IsNonsingularMMatrix := hA.of_isZMatrix_of_le hB hAB
  have hAinv : A⁻¹.IsEntrywiseNonneg := hA.inv_isEntrywiseNonneg
  have hBinv : B⁻¹.IsEntrywiseNonneg := hBM.inv_isEntrywiseNonneg
  refine ⟨hBinv, fun i j ↦ ?_⟩
  have hBA_nn : (B - A).IsEntrywiseNonneg := fun r c ↦ sub_nonneg.mpr (hAB r c)
  have hdiff_id : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    have hA_inv : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
    have hB_inv : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hBM.isUnit)
    calc
      A⁻¹ - B⁻¹ = A⁻¹ * 1 - 1 * B⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by rw [hB_inv, hA_inv]
      _ = A⁻¹ * B * B⁻¹ - A⁻¹ * A * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B - A) * B⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hdiff_nn : (A⁻¹ - B⁻¹).IsEntrywiseNonneg := by
    rw [hdiff_id]
    exact (hAinv.mul hBA_nn).mul hBinv
  exact sub_nonneg.mp (hdiff_nn.apply i j)

/-- Every nonsingular M-matrix is an H₊-matrix. -/
theorem IsNonsingularMMatrix.isHPlusMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A.IsHPlusMatrix :=
  ⟨hA.isHMatrix, hA.isPMatrix.diag_pos⟩

/-- **P-matrix inclusion**: every real H₊-matrix is a P-matrix. -/
theorem IsHPlusMatrix.isPMatrix {A : Matrix ι ι ℝ} (hA : A.IsHPlusMatrix) : A.IsPMatrix := by
  rw [isPMatrix_iff]
  intro s _
  let As : Matrix s s ℝ := A.submatrix (Subtype.val : s → ι) Subtype.val
  let Cs : Matrix s s ℝ := A.comparisonMatrix.submatrix (Subtype.val : s → ι) Subtype.val
  have hCsZ : Cs.IsZMatrix := by
    rw [isZMatrix_iff]
    intro r c hrc
    exact hA.isHMatrix.isNonsingularMMatrix.isZMatrix.offDiag_nonpos
      (Subtype.coe_ne_coe.mpr hrc)
  have hCsP : Cs.IsPMatrix :=
    hA.isHMatrix.isNonsingularMMatrix.isPMatrix.submatrix_injective Subtype.val_injective
  have hCsM : Cs.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hCsZ, hCsP⟩
  let Ds : Matrix s s ℝ := diagonal fun i : s ↦ A i.val i.val
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • Ds + t • As
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det
  have hdet0 : 0 < (M 0).det := by
    have hM0 : M 0 = Ds := by simp [M]
    rw [hM0, det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hA.diag_pos i.val
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := by
    intro t ht
    have hle : ∀ r c : s, Cs r c ≤ (M t).comparisonMatrix r c := by
      intro r c
      by_cases hrc : r = c
      · subst hrc
        have hdiag_eq : M t r r = A r.val r.val := by
          simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ds, diagonal_apply_eq,
            As, submatrix_apply]
          ring
        rw [comparisonMatrix_apply_self, hdiag_eq, Real.norm_eq_abs,
          abs_of_pos (hA.diag_pos r.val)]
        simp [Cs, Real.norm_of_nonneg (hA.diag_pos r.val).le]
      · have hoff_eq : M t r c = t * A r.val c.val := by
          simp [M, Ds, As, hrc]
        rw [comparisonMatrix_apply_ne (M t) hrc, hoff_eq, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ht.1]
        have hsub_ne : (r : ι) ≠ c := Subtype.coe_ne_coe.mpr hrc
        have hle_mul : t * |A r.val c.val| ≤ 1 * |A r.val c.val| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        rw [one_mul] at hle_mul
        simpa [Cs, hsub_ne, Real.norm_eq_abs] using neg_le_neg hle_mul
    have hMtH : (M t).IsHMatrix :=
      hCsM.of_isZMatrix_of_le (comparisonMatrix_isZMatrix (M t)) hle
    exact hMtH.det_ne_zero
  have hdet1 : 0 < (M 1).det := by
    by_contra hle_det
    push Not at hle_det
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨hle_det, hdet0.le⟩
    exact hne t ht ht0
  have hM1 : M 1 = As := by simp [M]
  rw [principalMinor_def]
  change 0 < As.det
  rwa [← hM1]

end FrommerSzyld

/-! ### 4. Splittings, convergence, diagonal positivity, and positive-vector bounds -/

section SplittingsAndSpectral

section SplittingTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonsingular M-matrix `A` admits a strictly positive vector `v := A⁻¹ *ᵥ 1` satisfying
`A *ᵥ v = 1 > 0`. -/
theorem IsNonsingularMMatrix.inv_mulVec_one_pos {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (i : ι) : 0 < (A⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) i := by
  have hcmp : A.comparisonMatrix = A :=
    comparisonMatrix_eq_self_of_isZMatrix hA.isZMatrix fun j ↦ (hA.isPMatrix.diag_pos j).le
  simpa [hcmp] using hA.isHMatrix.comparisonMatrix_inv_mulVec_one_pos.1 i

/-- Every nonsingular M-matrix `A` admits a strictly positive vector `v > 0` with `A *ᵥ v > 0`. -/
theorem IsNonsingularMMatrix.exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i := by
  refine ⟨A⁻¹ *ᵥ (fun _ ↦ 1), hA.inv_mulVec_one_pos, fun i ↦ ?_⟩
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  exact zero_lt_one

/-- **M-splitting spectral convergence**: if `A` is a nonsingular M-matrix and `A = M - N` is an
M-splitting, then `perronRoot (M⁻¹ * N) < 1`. -/
theorem IsNonsingularMMatrix.perronRoot_inv_mul_lt_one_of_isMSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hsplit : A.IsMSplitting M N) :
    perronRoot (M⁻¹ * N) < 1 := by
  have hM : M.IsNonsingularMMatrix := hsplit.isNonsingularMMatrix
  have hN : N.IsEntrywiseNonneg := hsplit.isEntrywiseNonneg
  have hL : (M⁻¹ * N).IsEntrywiseNonneg := hM.inv_isEntrywiseNonneg.mul hN
  have hAinv : A⁻¹.IsEntrywiseNonneg := hA.inv_isEntrywiseNonneg
  have hMinv_M : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  have hA_Ainv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hAinv_A : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hfactor : (1 : Matrix ι ι ℝ) - M⁻¹ * N = M⁻¹ * A := by
    rw [hsplit.eq_sub, Matrix.mul_sub, hMinv_M]
  have hmul_right : ((1 : Matrix ι ι ℝ) - M⁻¹ * N) * (A⁻¹ * M) = 1 := by
    rw [hfactor]
    calc
      M⁻¹ * A * (A⁻¹ * M) = M⁻¹ * (A * A⁻¹) * M := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * M := by rw [hA_Ainv, Matrix.mul_one]
      _ = 1 := hMinv_M
  have hunit : IsUnit ((1 : ℝ) • (1 : Matrix ι ι ℝ) - M⁻¹ * N) := by
    rw [one_smul]
    exact isUnit_iff_exists_inv.mpr ⟨A⁻¹ * M, hmul_right⟩
  have hinv_eq : ((1 : ℝ) • (1 : Matrix ι ι ℝ) - M⁻¹ * N)⁻¹ = A⁻¹ * M := by
    rw [one_smul]
    exact Matrix.inv_eq_right_inv hmul_right
  have hinv_expand : A⁻¹ * M = 1 + A⁻¹ * N := by
    have hM_eq : M = A + N := eq_add_of_sub_eq hsplit.eq_sub.symm
    rw [hM_eq, Matrix.mul_add, hAinv_A]
  have hinv_nn : ((1 : ℝ) • (1 : Matrix ι ι ℝ) - M⁻¹ * N)⁻¹.IsEntrywiseNonneg := by
    rw [hinv_eq, hinv_expand]
    exact isEntrywiseNonneg_one.add (hAinv.mul hN)
  have hiff := (tfae_perronRoot_lt hL zero_lt_one).out 1 3
  exact hiff.mpr ⟨hunit, hinv_nn⟩

/-- Every H-compatible splitting of an H-matrix over `[Norm R] [Sub R]` is an H-splitting. -/
theorem IsHMatrix.isHSplitting_of_isHCompatibleSplitting {R : Type*} [Norm R] [Sub R]
    {A M N : Matrix ι ι R} (hA : A.IsHMatrix) (hcompat : A.IsHCompatibleSplitting M N) :
    A.IsHSplitting M N :=
  ⟨hcompat.eq_sub, hcompat.comparisonMatrix_eq ▸ hA.isNonsingularMMatrix⟩

/-- In an H-compatible splitting `A = M - N` of an H₊-matrix `A`, every diagonal entry of `M` is
strictly positive. -/
theorem IsHPlusMatrix.diag_pos_left_of_isHCompatibleSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsHPlusMatrix) (hcompat : A.IsHCompatibleSplitting M N) (i : ι) : 0 < M i i := by
  have hAi : 0 < A i i := hA.diag_pos i
  have hsub : A i i = M i i - N i i := by
    simpa [Matrix.sub_apply] using congr_fun₂ hcompat.eq_sub i i
  have hcmp : A.comparisonMatrix i i = (M.comparisonMatrix - N.entrywiseAbs) i i :=
    congr_fun₂ hcompat.comparisonMatrix_eq i i
  rw [comparisonMatrix_apply_self, Matrix.sub_apply, comparisonMatrix_apply_self,
    entrywiseAbs_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hAi] at hcmp
  by_contra hMle
  push Not at hMle
  rw [abs_of_nonpos hMle] at hcmp
  rcases le_or_gt 0 (N i i) with hNnn | hNneg
  · rw [abs_of_nonneg hNnn] at hcmp
    have hM0 : M i i = 0 := by linarith
    have hle0 : A i i ≤ 0 := by linarith [abs_nonneg (N i i)]
    linarith
  · rw [abs_of_neg hNneg] at hcmp
    have hMN : M i i = N i i := by linarith
    linarith

/-- In an H-compatible splitting `A = M - N` of an H₊-matrix `A`, every diagonal entry of `N` is
nonnegative. -/
theorem IsHPlusMatrix.diag_nonneg_right_of_isHCompatibleSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsHPlusMatrix) (hcompat : A.IsHCompatibleSplitting M N) (i : ι) : 0 ≤ N i i := by
  have hMi : 0 < M i i := hA.diag_pos_left_of_isHCompatibleSplitting hcompat i
  have hAi : 0 < A i i := hA.diag_pos i
  have hsub : A i i = M i i - N i i := by
    simpa [Matrix.sub_apply] using congr_fun₂ hcompat.eq_sub i i
  have hcmp : A.comparisonMatrix i i = (M.comparisonMatrix - N.entrywiseAbs) i i :=
    congr_fun₂ hcompat.comparisonMatrix_eq i i
  rw [comparisonMatrix_apply_self, Matrix.sub_apply, comparisonMatrix_apply_self,
    entrywiseAbs_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hAi, abs_of_pos hMi] at hcmp
  by_contra hNneg
  push Not at hNneg
  rw [abs_of_neg hNneg] at hcmp
  linarith

/-- Adding any nonnegative diagonal matrix to an H₊-matrix preserves `Matrix.IsHPlusMatrix`. -/
theorem IsHPlusMatrix.add_diagonal {A : Matrix ι ι ℝ} (hA : A.IsHPlusMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (A + diagonal d).IsHPlusMatrix := by
  have hdiag : ∀ i, 0 < (A + diagonal d) i i := fun i ↦ by
    simpa using add_pos_of_pos_of_nonneg (hA.diag_pos i) (hd i)
  have hcmp : (A + diagonal d).comparisonMatrix = A.comparisonMatrix + diagonal d :=
    comparisonMatrix_add_diagonal_of_diag_nonneg (fun i ↦ (hA.diag_pos i).le) hd
  refine ⟨?_, hdiag⟩
  rw [isHMatrix_iff, hcmp]
  exact hA.isHMatrix.isNonsingularMMatrix.add_diagonal hd

/-- In an H-compatible splitting `A = M - N` of an H₊-matrix `A`, every shifted matrix
`M + c • 1 + diagonal d` with `c ≥ 0` and `d ≥ 0` is an H₊-matrix. -/
theorem IsHPlusMatrix.add_smul_one_add_diagonal_of_isHCompatibleSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsHPlusMatrix) (hcompat : A.IsHCompatibleSplitting M N) {c : ℝ} (hc : 0 ≤ c)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (M + c • (1 : Matrix ι ι ℝ) + diagonal d).IsHPlusMatrix := by
  let d' : ι → ℝ := fun i ↦ c + d i
  have hd' : ∀ i, 0 ≤ d' i := fun i ↦ add_nonneg hc (hd i)
  have hshift : M + c • (1 : Matrix ι ι ℝ) + diagonal d = M + diagonal d' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d', add_assoc]
    · simp [d', hij]
  have hMpos : ∀ i, 0 < M i i := hA.diag_pos_left_of_isHCompatibleSplitting hcompat
  have hM_cmp : M.comparisonMatrix.IsNonsingularMMatrix := by
    refine hA.isHMatrix.isNonsingularMMatrix.of_isZMatrix_of_le
      (comparisonMatrix_isZMatrix M) fun i j ↦ ?_
    rw [hcompat.comparisonMatrix_eq, Matrix.sub_apply]
    exact sub_le_self _ (entrywiseAbs_nonneg N i j)
  have hM_hp : M.IsHPlusMatrix := ⟨hM_cmp, hMpos⟩
  rw [hshift]
  exact hM_hp.add_diagonal hd'

/-- In an H-splitting `A = M - N` over any seminormed abelian group, `M` is an H-matrix. -/
theorem IsHSplitting.isHMatrix_left {R : Type*} [SeminormedAddCommGroup R]
    {A M N : Matrix ι ι R} (h : A.IsHSplitting M N) : M.IsHMatrix := by
  refine h.comparisonMatrix_sub_entrywiseAbs.of_isZMatrix_of_le
    (comparisonMatrix_isZMatrix M) fun i j ↦ ?_
  rw [Matrix.sub_apply]
  exact sub_le_self _ (entrywiseAbs_nonneg N i j)

/-- In an H-splitting `A = M - N` over any seminormed abelian group, `A` is an H-matrix. -/
theorem IsHSplitting.isHMatrix_right {R : Type*} [SeminormedAddCommGroup R]
    {A M N : Matrix ι ι R} (h : A.IsHSplitting M N) : A.IsHMatrix := by
  refine h.comparisonMatrix_sub_entrywiseAbs.of_isZMatrix_of_le
    (comparisonMatrix_isZMatrix A) fun i j ↦ ?_
  rw [h.eq_sub]
  exact comparisonMatrix_sub_entrywiseAbs_le_comparisonMatrix_sub M N i j

/-- In an H-splitting `A = M - N` over a normed field, `M` is invertible (`IsUnit M`). -/
theorem IsHSplitting.isUnit_left {K : Type*} [NormedField K]
    {A M N : Matrix ι ι K} (h : A.IsHSplitting M N) : IsUnit M :=
  h.isHMatrix_left.isUnit

/-- In an H-splitting `A = M - N` over a normed field, `A` is invertible (`IsUnit A`). -/
theorem IsHSplitting.isUnit_right {K : Type*} [NormedField K]
    {A M N : Matrix ι ι K} (h : A.IsHSplitting M N) : IsUnit A :=
  h.isHMatrix_right.isUnit

/-- In an H-splitting `A = M - N` over a normed field, `perronRoot (|M⁻¹ * N|) < 1`. -/
theorem IsHSplitting.perronRoot_entrywiseAbs_inv_mul_lt_one {K : Type*} [NormedField K]
    {A M N : Matrix ι ι K} (h : A.IsHSplitting M N) :
    perronRoot (M⁻¹ * N).entrywiseAbs < 1 := by
  have hB : (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
    h.comparisonMatrix_sub_entrywiseAbs
  have hM : M.IsHMatrix := h.isHMatrix_left
  have hC : M.comparisonMatrix.IsNonsingularMMatrix := hM.isNonsingularMMatrix
  have hsplit : (M.comparisonMatrix - N.entrywiseAbs).IsMSplitting
      M.comparisonMatrix N.entrywiseAbs :=
    ⟨rfl, hC, N.entrywiseAbs_isEntrywiseNonneg⟩
  have hρ_cmp : perronRoot (M.comparisonMatrix⁻¹ * N.entrywiseAbs) < 1 :=
    hB.perronRoot_inv_mul_lt_one_of_isMSplitting hsplit
  have hle : ∀ i j, (M⁻¹ * N).entrywiseAbs i j ≤
      (M.comparisonMatrix⁻¹ * N.entrywiseAbs) i j := fun i j ↦ by
    refine (entrywiseAbs_mul_le M⁻¹ N i j).trans ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hM.entrywiseAbs_inv_le i k)
        (entrywiseAbs_nonneg N k j)
  exact (perronRoot_le_of_entrywise_le (M⁻¹ * N).entrywiseAbs_isEntrywiseNonneg hle).trans_lt
    hρ_cmp

/-- In an H-splitting `A = M - N` over `ℝ`, `perronRoot (M⁻¹ * N) < 1`. -/
theorem IsHSplitting.perronRoot_inv_mul_lt_one {A M N : Matrix ι ι ℝ}
    (h : A.IsHSplitting M N) : perronRoot (M⁻¹ * N) < 1 :=
  (perronRoot_le_perronRoot_entrywiseAbs (M⁻¹ * N)).trans_lt
    h.perronRoot_entrywiseAbs_inv_mul_lt_one

/-- In an H-splitting `A = M - N` over `ℂ`, `(spectralRadius ℂ (M⁻¹ * N)).toReal < 1`. -/
theorem IsHSplitting.toReal_spectralRadius_inv_mul_lt_one {A M N : Matrix ι ι ℂ}
    (h : A.IsHSplitting M N) : (spectralRadius ℂ (M⁻¹ * N)).toReal < 1 :=
  (toReal_spectralRadius_le_perronRoot_entrywiseAbs (M⁻¹ * N)).trans_lt
    h.perronRoot_entrywiseAbs_inv_mul_lt_one

end SplittingTheorems

section PerronDomination

variable {ι : Type*} [Fintype ι]

/-- **Positive-vector Perron-root upper bound**: if `L ≥ 0`, `v > 0`, `α > 0`, and `L *ᵥ v ≤ α • v`
coordinatewise, then `perronRoot L ≤ α`. -/
theorem perronRoot_le_of_exists_pos_mulVec_le {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {α : ℝ} (hα : 0 < α)
    (hLv : ∀ i, (L *ᵥ v) i ≤ α * v i) : perronRoot L ≤ α := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty]; exact hα.le
  · have hcol : collatzQuotient L v ≤ α := by
      rw [collatzQuotient_def, Finset.sup'_le_iff]
      intro i _
      exact (div_le_iff₀ (hv i)).mpr (hLv i)
    exact (perronRoot_le_collatzQuotient hL hv).trans hcol

/-- **Strict positive-vector Perron-root bound**: if `L ≥ 0`, `v > 0`, and `L *ᵥ v < v`
coordinatewise, then `perronRoot L < 1`. -/
theorem perronRoot_lt_one_of_exists_pos_mulVec_lt {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hLv : ∀ i, (L *ᵥ v) i < v i) :
    perronRoot L < 1 :=
  perronRoot_lt_of_exists_pos_mulVec_lt hL zero_lt_one hv fun i ↦ by simpa using hLv i

end PerronDomination

end SplittingsAndSpectral

/-! ### 5. Concrete `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

/-- Positive separation witness on `Fin 2`: `![![2, 1], ![1, 2]]` is an H₊-matrix (and hence a
P-matrix) that is not a Z-matrix. -/
theorem exists_isHPlusMatrix_not_isZMatrix_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHPlusMatrix ∧ A.IsPMatrix ∧ ¬ A.IsZMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hdom : A.comparisonMatrix.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hcmpP : A.comparisonMatrix.IsPMatrix :=
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom fun i ↦ by
      fin_cases i <;> simp [A]
  have hcmpM : A.comparisonMatrix.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨comparisonMatrix_isZMatrix A, hcmpP⟩
  have hHp : A.IsHPlusMatrix := ⟨hcmpM, fun i ↦ by fin_cases i <;> norm_num [A]⟩
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [A] at h01
  exact ⟨A, hHp, hHp.isPMatrix, hnotZ⟩

/-- Separation witness on `Fin 2`: `![![-2, 1], ![1, -2]]` is an H-matrix that is neither an
H₊-matrix nor a P-matrix. -/
theorem exists_isHMatrix_not_isHPlusMatrix_not_isPMatrix_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHMatrix ∧ ¬ A.IsHPlusMatrix ∧ ¬ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
  have hdom : A.comparisonMatrix.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hcmpP : A.comparisonMatrix.IsPMatrix :=
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom fun i ↦ by
      fin_cases i <;> simp [A]
  have hH : A.IsHMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨comparisonMatrix_isZMatrix A, hcmpP⟩
  have hnotHp : ¬ A.IsHPlusMatrix := fun hHp ↦ by
    have h0 := hHp.diag_pos 0
    norm_num [A] at h0
  have hnotP : ¬ A.IsPMatrix := fun hP ↦ by
    have h0 := hP.diag_pos 0
    norm_num [A] at h0
  exact ⟨A, hH, hnotHp, hnotP⟩

/-- Splitting separation witness on `Fin 2`: `3 • 1 = 2 • 1 - (-1)` is an H-splitting of an
H₊-matrix that is not an H-compatible splitting. -/
theorem exists_isHSplitting_not_isHCompatibleSplitting_finTwo :
    ∃ A M N : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHPlusMatrix ∧ A.IsHSplitting M N ∧ ¬ A.IsHCompatibleSplitting M N := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_eq : A = M - N := by
    ext i j
    by_cases hij : i = j <;> simp [A, M, N, hij]; ring
  have hAp : A.IsHPlusMatrix := by
    have hdom : A.comparisonMatrix.IsStrictlyRowDiagDominant := fun i ↦ by
      fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two]
    have hcmpM : A.comparisonMatrix.IsNonsingularMMatrix :=
      isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
        ⟨comparisonMatrix_isZMatrix A,
          isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom fun i ↦ by
            fin_cases i <;> simp [A]⟩
    exact ⟨hcmpM, fun i ↦ by simp [A]⟩
  have hsub_eq : M.comparisonMatrix - N.entrywiseAbs = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      dsimp only [M, N]
      simp only [Matrix.sub_apply, comparisonMatrix_apply_self, entrywiseAbs_apply,
        Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, norm_neg,
        norm_one]
      norm_num
    · dsimp only [M, N]
      simp only [Matrix.sub_apply, comparisonMatrix_apply_ne _ hij, entrywiseAbs_apply,
        Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        norm_zero, neg_zero, sub_self]
  have honeM : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨isZMatrix_diagonal _, isPMatrix_one⟩
  have hHs : A.IsHSplitting M N := ⟨hA_eq, hsub_eq ▸ honeM⟩
  have hnotCompat : ¬ A.IsHCompatibleSplitting M N := fun hc ↦ by
    have h00 := congr_fun₂ hc.comparisonMatrix_eq 0 0
    rw [hsub_eq] at h00
    simp [A] at h00
  exact ⟨A, M, N, hAp, hHs, hnotCompat⟩

end Witnesses

end Matrix

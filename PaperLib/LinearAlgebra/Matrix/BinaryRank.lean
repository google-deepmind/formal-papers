/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.AffineRank
import Mathlib.Algebra.Field.ZMod

/-!
# Zero-One Matrices, Combinatorial Rectangle Partitions, and Binary Rank

Combinatorial and linear-algebraic theory of `{0, 1}`-matrices (`Matrix.IsZeroOne`), all-ones
complementation (`Matrix.zoComplement`), monochromatic rectangle partitions (`Matrix.rectMatrix`,
`Matrix.IsOnesRectPartition`), binary rank (`Matrix.binaryRank`), fooling sets
(`Matrix.IsIsolationSet`), `k`-regular `{0, 1}`-matrices (`Matrix.IsZeroOneRegular`), Ryser's
complement rank criterion, the Brualdi--Manber--Ross theorem, and sharpness witnesses.

## Main declarations

- `Matrix.zoComplement`, `Matrix.rectMatrix`, `Matrix.IsOnesRectPartition`, `Matrix.binaryRank`.
- `Matrix.IsZeroOne.binaryRank_le_iff_exists_mul`, `Matrix.IsZeroOne.isLeast_binaryRank_mul`,
  `Matrix.IsOnesRectPartition.binaryRank_sub_sum_rectMatrix_add_le`,
  `Matrix.binaryRank_blockDiagonal'`, `Matrix.IsZeroOne.rank_le_binaryRank`.
- `Matrix.IsIsolationSet`, `Matrix.IsIsolationSet.card_le_binaryRank`, `Matrix.IsZeroOneRegular`,
  `Matrix.rank_eq_rank_zoComplement_iff`, `Matrix.IsZeroOneRegular.rank_eq_rank_zoComplement`.
- `Matrix.cyclicAdjFour`, `Matrix.cyclicAdjFour_rank_and_binaryRank`,
  `Matrix.zoComplement_one_fin3_zmod2_rank_ne`.

## References

* Ishay Haviv, Michal Parnas, *The Binary Rank of Circulant Block Matrices*, arXiv:2204.08942
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Matrix

/-! ### Zero-one matrix extensions and all-ones complementation -/

section ZeroOneBasic
variable {m n m' n' R : Type*} [Zero R] [One R]

/-- The rectangular all-ones matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_allOnes : IsZeroOne (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)) :=
  fun _ _ ↦ Or.inr rfl

theorem isZeroOne_submatrix_equiv (M : Matrix m n R) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).IsZeroOne ↔ M.IsZeroOne :=
  ⟨fun h i j ↦ by simpa using h (e₁.symm i) (e₂.symm j), fun h ↦ h.submatrix e₁ e₂⟩

theorem isZeroOne_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n R) :
    (reindex e₁ e₂ M).IsZeroOne ↔ M.IsZeroOne := isZeroOne_submatrix_equiv M e₁.symm e₂.symm

/-- A block-diagonal direct sum of `{0, 1}`-matrices is a `{0, 1}`-matrix. -/
theorem IsZeroOne.blockDiagonal' {ι : Type*} {μ ν : ι → Type*} [DecidableEq ι]
    {B : ∀ i, Matrix (μ i) (ν i) R} (hB : ∀ i, (B i).IsZeroOne) :
    (Matrix.blockDiagonal' B).IsZeroOne := by
  rintro ⟨i, r⟩ ⟨j, c⟩; by_cases hij : i = j
  · subst hij; simpa [blockDiagonal'_apply_eq] using hB i r c
  · exact Or.inl (blockDiagonal'_apply_ne B r c hij)

/-- When `1 ≠ 0` in `R`, an entry of a `{0, 1}`-matrix equals `0` iff it is not `1`. -/
theorem IsZeroOne.eq_zero_iff_ne_one [NeZero (1 : R)] {M : Matrix m n R} (hM : M.IsZeroOne)
    (i : m) (j : n) : M i j = 0 ↔ M i j ≠ 1 :=
  ⟨fun h0 h1 ↦ zero_ne_one (h0.symm.trans h1), (hM i j).resolve_right⟩

/-- When `1 ≠ 0` in `R`, an entry of a `{0, 1}`-matrix equals `1` iff it is not `0`. -/
theorem IsZeroOne.eq_one_iff_ne_zero [NeZero (1 : R)] {M : Matrix m n R} (hM : M.IsZeroOne)
    (i : m) (j : n) : M i j = 1 ↔ M i j ≠ 0 :=
  ⟨fun h1 h0 ↦ one_ne_zero (h1.symm.trans h0), (hM i j).resolve_left⟩

/-- Every entry of a `{0, 1}`-matrix over a preordered type with `0 ≤ 1` is nonnegative. -/
theorem IsZeroOne.nonneg [Preorder R] [ZeroLEOneClass R] {M : Matrix m n R} (hM : M.IsZeroOne)
    (i : m) (j : n) : 0 ≤ M i j := by
  rcases hM i j with h0 | h1 <;> [rw [h0]; (rw [h1]; exact zero_le_one)]

/-- Every entry of a `{0, 1}`-matrix over a preordered type with `0 ≤ 1` is at most `1`. -/
theorem IsZeroOne.le_one [Preorder R] [ZeroLEOneClass R] {M : Matrix m n R} (hM : M.IsZeroOne)
    (i : m) (j : n) : M i j ≤ 1 := by
  rcases hM i j with h0 | h1 <;> [(rw [h0]; exact zero_le_one); rw [h1]]
end ZeroOneBasic

section Complement
variable {m n m' n' R : Type*}

/-- The all-ones complement of a matrix `M : Matrix m n R`, with `(i, j)`-entry `1 - M i j`. -/
def zoComplement [One R] [Sub R] (M : Matrix m n R) : Matrix m n R := Matrix.of fun i j ↦ 1 - M i j

theorem zoComplement_def [One R] [Sub R] (M : Matrix m n R) :
    M.zoComplement = Matrix.of fun i j ↦ 1 - M i j := by rfl

@[simp, grind =] theorem zoComplement_apply [One R] [Sub R] (M : Matrix m n R) (i : m) (j : n) :
    M.zoComplement i j = 1 - M i j := by rfl

/-- `M.zoComplement` coincides with subtracting `M` from the all-ones matrix. -/
theorem zoComplement_eq_allOnes_sub [AddGroup R] [One R] (M : Matrix m n R) :
    M.zoComplement = Matrix.of (fun (_ : m) (_ : n) ↦ (1 : R)) - M := by rfl

/-- All-ones complementation is an involution over any additive commutative group with `1`. -/
@[simp] theorem zoComplement_zoComplement [AddCommGroup R] [One R] (M : Matrix m n R) :
    M.zoComplement.zoComplement = M := by ext i j; simp [sub_sub_cancel]

@[simp] theorem zoComplement_transpose [One R] [Sub R] (M : Matrix m n R) :
    Mᵀ.zoComplement = M.zoComplementᵀ := by rfl

@[simp] theorem zoComplement_submatrix [One R] [Sub R] (M : Matrix m n R) (f : m' → m)
    (g : n' → n) : (M.submatrix f g).zoComplement = M.zoComplement.submatrix f g := by rfl

theorem zoComplement_reindex [One R] [Sub R] (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n R) :
    (reindex e₁ e₂ M).zoComplement = reindex e₁ e₂ M.zoComplement := by rfl

/-- The all-ones complement of a `{0, 1}`-matrix over an additive commutative group with one is a
`{0, 1}`-matrix. -/
theorem IsZeroOne.zoComplement [AddCommGroupWithOne R] {M : Matrix m n R} (hM : M.IsZeroOne) :
    M.zoComplement.IsZeroOne := fun i j ↦ by
  rcases hM i j with h0 | h1 <;> [exact Or.inr (by simp [h0]); exact Or.inl (by simp [h1])]

/-- When `1 ≠ 0`, `(M.zoComplement) i j = 1 ↔ M i j = 0` for any `{0, 1}`-matrix `M`. -/
theorem IsZeroOne.zoComplement_eq_one_iff [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : M.IsZeroOne) (i : m) (j : n) : M.zoComplement i j = 1 ↔ M i j = 0 := by
  rcases hM i j with h0 | h1; · simp [h0]
  rw [zoComplement_apply, h1, sub_self]
  exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h one_ne_zero⟩

/-- When `1 ≠ 0`, `(M.zoComplement) i j = 0 ↔ M i j = 1` for any `{0, 1}`-matrix `M`. -/
theorem IsZeroOne.zoComplement_eq_zero_iff [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : M.IsZeroOne) (i : m) (j : n) : M.zoComplement i j = 0 ↔ M i j = 1 := by
  rcases hM i j with h0 | h1
  · rw [zoComplement_apply, h0, sub_zero]
    exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h zero_ne_one⟩
  · simp [h1]
end Complement

/-! ### Rectangle indicator matrices and combinatorial rectangle partitions -/

section RectPartition
variable {m n m' n' R : Type*}

/-- The `{0, 1}` rectangle indicator matrix of `A ×ˢ B ⊆ m × n`. -/
noncomputable def rectMatrix [Zero R] [One R] (A : Set m) (B : Set n) : Matrix m n R :=
  Matrix.of fun i j ↦ if (Classical.propDecidable (i ∈ A ∧ j ∈ B)).decide then 1 else 0

theorem rectMatrix_def [Zero R] [One R] (A : Set m) (B : Set n) : rectMatrix (R := R) A B =
    Matrix.of fun i j ↦ if (Classical.propDecidable (i ∈ A ∧ j ∈ B)).decide then 1 else 0 := by rfl

@[simp] theorem rectMatrix_apply_of_mem [Zero R] [One R] {A : Set m} {B : Set n} {i : m} {j : n}
    (hi : i ∈ A) (hj : j ∈ B) : rectMatrix (R := R) A B i j = 1 := by
  simp [rectMatrix_def, decide_eq_true_eq, hi, hj]

theorem rectMatrix_apply_of_not_mem [Zero R] [One R] {A : Set m} {B : Set n} {i : m} {j : n}
    (h : ¬ (i ∈ A ∧ j ∈ B)) : rectMatrix (R := R) A B i j = 0 := by
  simp [rectMatrix_def, decide_eq_true_eq, h]

/-- Every rectangle indicator matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_rectMatrix [Zero R] [One R] (A : Set m) (B : Set n) :
    (rectMatrix (R := R) A B).IsZeroOne := fun i j ↦ by
  classical
  exact if h : i ∈ A ∧ j ∈ B then Or.inr (rectMatrix_apply_of_mem h.1 h.2)
    else Or.inl (rectMatrix_apply_of_not_mem h)

/-- For `i ∈ A`, multiplying `rectMatrix A B` by `x` sums `x` over `B`. -/
theorem rectMatrix_mulVec_apply_of_mem [Fintype n] [NonAssocSemiring R]
    {A : Set m} {B : Set n} {x : n → R} {i : m} (hi : i ∈ A) :
    (rectMatrix (R := R) A B *ᵥ x) i = ∑ j ∈ (Set.toFinite B).toFinset, x j := by
  classical
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Set.toFinite B).toFinset)]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [rectMatrix_apply_of_mem hi ((Set.Finite.mem_toFinset _).mp hj), one_mul]
  · intro j _ hj; rw [rectMatrix_apply_of_not_mem
      (fun h ↦ hj ((Set.Finite.mem_toFinset _).mpr h.2)), zero_mul]

/-- For `i ∉ A`, multiplying `rectMatrix A B` by `x` vanishes at row `i`. -/
theorem rectMatrix_mulVec_apply_of_not_mem [Fintype n] [NonAssocSemiring R]
    {A : Set m} {B : Set n} {x : n → R} {i : m} (hi : i ∉ A) :
    (rectMatrix (R := R) A B *ᵥ x) i = 0 := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1), zero_mul]

/-- A `d`-rectangle partition of the `1`-entries of `M : Matrix m n R`: monochromatic, pairwise
disjoint rectangles `A l ×ˢ B l` covering every `(i, j)` with `M i j = 1`. -/
def IsOnesRectPartition [One R]
    (M : Matrix m n R) (d : ℕ) (A : Fin d → Set m) (B : Fin d → Set n) : Prop :=
  (∀ l i j, i ∈ A l → j ∈ B l → M i j = 1) ∧
    (∀ l₁ l₂ i j, i ∈ A l₁ → j ∈ B l₁ → i ∈ A l₂ → j ∈ B l₂ → l₁ = l₂) ∧
    (∀ i j, M i j = 1 → ∃ l, i ∈ A l ∧ j ∈ B l)

theorem isOnesRectPartition_def [One R]
    (M : Matrix m n R) (d : ℕ) (A : Fin d → Set m) (B : Fin d → Set n) :
    M.IsOnesRectPartition d A B ↔ (∀ l i j, i ∈ A l → j ∈ B l → M i j = 1) ∧
      (∀ l₁ l₂ i j, i ∈ A l₁ → j ∈ B l₁ → i ∈ A l₂ → j ∈ B l₂ → l₁ = l₂) ∧
      (∀ i j, M i j = 1 → ∃ l, i ∈ A l ∧ j ∈ B l) := Iff.rfl

section Projections
variable [One R] {M : Matrix m n R} {d : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}

theorem IsOnesRectPartition.apply_eq_one (hP : M.IsOnesRectPartition d A B)
    {l : Fin d} {i : m} {j : n} (hi : i ∈ A l) (hj : j ∈ B l) : M i j = 1 := hP.1 l i j hi hj

theorem IsOnesRectPartition.eq_of_mem (hP : M.IsOnesRectPartition d A B)
    {l₁ l₂ : Fin d} {i : m} {j : n}
    (hi₁ : i ∈ A l₁) (hj₁ : j ∈ B l₁) (hi₂ : i ∈ A l₂) (hj₂ : j ∈ B l₂) : l₁ = l₂ :=
  hP.2.1 l₁ l₂ i j hi₁ hj₁ hi₂ hj₂

theorem IsOnesRectPartition.exists_mem (hP : M.IsOnesRectPartition d A B)
    {i : m} {j : n} (hij : M i j = 1) : ∃ l, i ∈ A l ∧ j ∈ B l := hP.2.2 i j hij

/-- Every `1`-entry of `M` belongs to a unique rectangle of a `d`-rectangle partition. -/
theorem IsOnesRectPartition.existsUnique_mem (hP : M.IsOnesRectPartition d A B)
    {i : m} {j : n} (hij : M i j = 1) : ∃! l, i ∈ A l ∧ j ∈ B l :=
  let ⟨l, hi, hj⟩ := hP.exists_mem hij
  ⟨l, ⟨hi, hj⟩, fun _ ⟨hi', hj'⟩ ↦ hP.eq_of_mem hi' hj' hi hj⟩

/-- Entries not equal to `1` lie outside every rectangle of a `d`-rectangle partition. -/
theorem IsOnesRectPartition.not_mem_of_ne_one (hP : M.IsOnesRectPartition d A B)
    {i : m} {j : n} (hij : M i j ≠ 1) (l : Fin d) : ¬ (i ∈ A l ∧ j ∈ B l) :=
  fun ⟨hi, hj⟩ ↦ hij (hP.apply_eq_one hi hj)

theorem IsOnesRectPartition.transpose (hP : M.IsOnesRectPartition d A B) :
    Mᵀ.IsOnesRectPartition d B A :=
  ⟨fun _ _ _ hj hi ↦ hP.apply_eq_one hi hj,
    fun _ _ _ _ hj₁ hi₁ hj₂ hi₂ ↦ hP.eq_of_mem hi₁ hj₁ hi₂ hj₂,
    fun _ _ hij ↦ (hP.exists_mem hij).imp fun _ ⟨hi, hj⟩ ↦ ⟨hj, hi⟩⟩

theorem IsOnesRectPartition.submatrix_equiv (hP : M.IsOnesRectPartition d A B)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).IsOnesRectPartition d (fun l ↦ e₁ ⁻¹' A l) (fun l ↦ e₂ ⁻¹' B l) :=
  ⟨fun _ _ _ hi hj ↦ hP.apply_eq_one hi hj,
    fun _ _ _ _ hi₁ hj₁ hi₂ hj₂ ↦ hP.eq_of_mem hi₁ hj₁ hi₂ hj₂, fun _ _ hij ↦ hP.exists_mem hij⟩

theorem IsOnesRectPartition.reindex (hP : M.IsOnesRectPartition d A B)
    (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (reindex e₁ e₂ M).IsOnesRectPartition d (fun l ↦ e₁.symm ⁻¹' A l) (fun l ↦ e₂.symm ⁻¹' B l) :=
  hP.submatrix_equiv e₁.symm e₂.symm
end Projections

/-- **Rectangle partition counting identity**: `∑ l, |A l| * |B l|` equals the number of `1`s. -/
theorem IsOnesRectPartition.sum_ncard_mul_ncard [Finite m] [Finite n] [One R]
    {M : Matrix m n R} {d : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hP : M.IsOnesRectPartition d A B) :
    ∑ l : Fin d, (A l).ncard * (B l).ncard = {p : m × n | M p.1 p.2 = 1}.ncard := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  let Rfin : Fin d → Finset (m × n) :=
    fun l ↦ (Set.toFinite (A l)).toFinset ×ˢ (Set.toFinite (B l)).toFinset
  have hcard : ∀ l : Fin d, (A l).ncard * (B l).ncard = (Rfin l).card := fun l ↦ by
    rw [Set.ncard_eq_toFinset_card (A l), Set.ncard_eq_toFinset_card (B l), ← Finset.card_product]
  simp_rw [hcard]
  have hdisj : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint Rfin := by
    intro l₁ _ l₂ _ hne; change Disjoint (Rfin l₁) (Rfin l₂); rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp₁ hp₂
    exact hne (hP.eq_of_mem hp₁.1 hp₁.2 hp₂.1 hp₂.2)
  rw [← Finset.card_biUnion hdisj, Set.ncard_eq_toFinset_card {p : m × n | M p.1 p.2 = 1}]
  congr 1; ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Rfin, Finset.mem_product,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hi, hj⟩ ↦ hP.apply_eq_one hi hj, hP.exists_mem⟩

private lemma eq_sum_rectMatrix_of_isOnesRectPartition [AddCommMonoidWithOne R]
    {M : Matrix m n R} {d : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hM : M.IsZeroOne) (hP : M.IsOnesRectPartition d A B) :
    M = ∑ l : Fin d, rectMatrix (A l) (B l) := by
  ext i j; rw [Matrix.sum_apply]
  by_cases h1 : M i j = 1
  · obtain ⟨l₀, hl₀⟩ := hP.exists_mem h1; rw [h1, Finset.sum_eq_single l₀]
    · exact (rectMatrix_apply_of_mem hl₀.1 hl₀.2).symm
    · exact fun _ _ hne ↦ rectMatrix_apply_of_not_mem fun h ↦
        hne (hP.eq_of_mem h.1 h.2 hl₀.1 hl₀.2)
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [(hM i j).resolve_right h1, eq_comm]
    exact Finset.sum_eq_zero fun l _ ↦ rectMatrix_apply_of_not_mem (hP.not_mem_of_ne_one h1 l)

/-- Peeling `ℓ` distinct rectangles from a `d`-rectangle partition of a `{0, 1}`-matrix yields a
`{0, 1}`-matrix. -/
theorem IsOnesRectPartition.sub_sum_rectMatrix_isZeroOne [AddCommGroupWithOne R]
    {M : Matrix m n R} {d ℓ : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hP : M.IsOnesRectPartition d A B) (hM : M.IsZeroOne) (f : Fin ℓ ↪ Fin d) :
    (M - ∑ s : Fin ℓ, rectMatrix (A (f s)) (B (f s))).IsZeroOne := fun i j ↦ by
  rw [Matrix.sub_apply, Matrix.sum_apply]
  by_cases hex : ∃ s : Fin ℓ, i ∈ A (f s) ∧ j ∈ B (f s)
  · obtain ⟨s₀, hi₀, hj₀⟩ := hex; rw [hP.apply_eq_one hi₀ hj₀, Finset.sum_eq_single s₀]
    · rw [rectMatrix_apply_of_mem hi₀ hj₀, sub_self]; exact Or.inl rfl
    · exact fun s _ hs ↦ rectMatrix_apply_of_not_mem fun h ↦
        hs (f.injective (hP.eq_of_mem h.1 h.2 hi₀ hj₀))
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · have hsum : ∑ s : Fin ℓ, rectMatrix (R := R) (A (f s)) (B (f s)) i j = 0 :=
      Finset.sum_eq_zero fun s _ ↦ rectMatrix_apply_of_not_mem fun h ↦ hex ⟨s, h⟩
    rw [hsum, sub_zero]; exact hM i j

end RectPartition

/-! ### Binary rank, isolation sets, factorizations, and block-diagonal additivity -/

section BinaryRank
variable {m n m' n' R : Type*}

private lemma exists_isOnesRectPartition_aux [Finite m] [Finite n] [One R]
    (M : Matrix m n R) :
    ∃ d : ℕ, ∃ (A : Fin d → Set m) (B : Fin d → Set n), M.IsOnesRectPartition d A B := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  let S : Finset (m × n) := Finset.univ.filter fun p ↦ M p.1 p.2 = 1
  let e : Fin S.card ≃ S := S.equivFin.symm
  exact ⟨S.card, fun l ↦ {(e l).val.1}, fun l ↦ {(e l).val.2},
    fun l _ _ h₁ h₂ ↦ h₁ ▸ h₂ ▸ (Finset.mem_filter.mp (e l).property).2,
    fun _ _ _ _ h₁ h₂ hi₂ hj₂ ↦ e.injective (Subtype.ext (Prod.ext (h₁ ▸ hi₂) (h₂ ▸ hj₂))),
    fun i j hij ↦ ⟨e.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩,
      by simp, by simp⟩⟩

/-- The binary rank (unambiguous monochromatic rectangle partition number) of a finite matrix `M`,
defined as the least `d : ℕ` admitting a `d`-rectangle partition of the `1`-entries of `M`. -/
noncomputable def binaryRank [Fintype m] [Fintype n] [One R] (M : Matrix m n R) : ℕ :=
  @Nat.find (fun d ↦ ∃ (A : Fin d → Set m) (B : Fin d → Set n), M.IsOnesRectPartition d A B)
    (Classical.decPred _) (exists_isOnesRectPartition_aux M)

/-- Every finite matrix `M` admits an `M.binaryRank`-rectangle partition of its `1`-entries. -/
theorem exists_isOnesRectPartition_binaryRank [Fintype m] [Fintype n] [One R]
    (M : Matrix m n R) : ∃ (A : Fin M.binaryRank → Set m) (B : Fin M.binaryRank → Set n),
      M.IsOnesRectPartition M.binaryRank A B :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isOnesRectPartition_aux M)

/-- Any `d`-rectangle partition of the `1`-entries of `M` witnesses `M.binaryRank ≤ d`. -/
theorem IsOnesRectPartition.binaryRank_le [Fintype m] [Fintype n] [One R]
    {M : Matrix m n R} {d : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hP : M.IsOnesRectPartition d A B) : M.binaryRank ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isOnesRectPartition_aux M) d ⟨A, B, hP⟩

private lemma IsOnesRectPartition.of_le [One R] {M : Matrix m n R}
    {d₀ d : ℕ} {A : Fin d₀ → Set m} {B : Fin d₀ → Set n}
    (hP : M.IsOnesRectPartition d₀ A B) (hd : d₀ ≤ d) :
    ∃ (A' : Fin d → Set m) (B' : Fin d → Set n), M.IsOnesRectPartition d A' B' := by
  refine ⟨fun l ↦ if h : (l : ℕ) < d₀ then A ⟨l, h⟩ else ∅,
    fun l ↦ if h : (l : ℕ) < d₀ then B ⟨l, h⟩ else ∅, ?_, ?_, ?_⟩
  · intro l i j hi hj; dsimp only at hi hj; split_ifs at hi hj with h
    · exact hP.apply_eq_one hi hj
    · exact False.elim hi
  · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂; dsimp only at hi₁ hj₁ hi₂ hj₂
    split_ifs at hi₁ hj₁ with h₁
    · split_ifs at hi₂ hj₂ with h₂
      · exact Fin.ext (congrArg (·.val) (hP.eq_of_mem hi₁ hj₁ hi₂ hj₂))
      · exact False.elim hi₂
    · exact False.elim hi₁
  · intro i j hij; obtain ⟨l, hi, hj⟩ := hP.exists_mem hij
    refine ⟨⟨l, lt_of_lt_of_le l.isLt hd⟩, ?_, ?_⟩ <;> simp [l.isLt, hi, hj]

/-- `M.binaryRank ≤ d` iff `M` admits a `d`-rectangle partition of its `1`-entries. -/
theorem binaryRank_le_iff_exists_isOnesRectPartition [Fintype m] [Fintype n] [One R]
    (M : Matrix m n R) (d : ℕ) : M.binaryRank ≤ d ↔
      ∃ (A : Fin d → Set m) (B : Fin d → Set n), M.IsOnesRectPartition d A B :=
  ⟨fun hd ↦ let ⟨_, _, hP⟩ := exists_isOnesRectPartition_binaryRank M; hP.of_le hd,
    fun ⟨_, _, hP⟩ ↦ hP.binaryRank_le⟩

/-- `M.binaryRank` is the least `d : ℕ` admitting a `d`-rectangle partition of `M`. -/
theorem isLeast_binaryRank_isOnesRectPartition [Fintype m] [Fintype n] [One R]
    (M : Matrix m n R) : IsLeast {d : ℕ | ∃ (A : Fin d → Set m) (B : Fin d → Set n),
      M.IsOnesRectPartition d A B} M.binaryRank :=
  ⟨exists_isOnesRectPartition_binaryRank M, fun _ ⟨_, _, hP⟩ ↦ hP.binaryRank_le⟩

/-- A finite set `S : Finset (m × n)` is an isolation set (fooling set) of `M` if `M` equals `1`
on `S` and for distinct `p₁ ≠ p₂` in `S`, either `M p₁.1 p₂.2 = 0` or `M p₂.1 p₁.2 = 0`. -/
def IsIsolationSet [Zero R] [One R] (M : Matrix m n R) (S : Finset (m × n)) : Prop :=
  (∀ p ∈ S, M p.1 p.2 = 1) ∧ ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → M p₁.1 p₂.2 = 0 ∨ M p₂.1 p₁.2 = 0

theorem isIsolationSet_def [Zero R] [One R] (M : Matrix m n R) (S : Finset (m × n)) :
    M.IsIsolationSet S ↔ (∀ p ∈ S, M p.1 p.2 = 1) ∧
      ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → M p₁.1 p₂.2 = 0 ∨ M p₂.1 p₁.2 = 0 := Iff.rfl

/-- **Fooling-set lower bound**: when `1 ≠ 0`, every isolation set `S` satisfies
`S.card ≤ M.binaryRank`. -/
theorem IsIsolationSet.card_le_binaryRank [Fintype m] [Fintype n] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix m n R} {S : Finset (m × n)} (hS : M.IsIsolationSet S) : S.card ≤ M.binaryRank := by
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  choose φ hφ using fun p : S ↦ hP.exists_mem (hS.1 p.val p.property)
  have hφ_inj : Function.Injective φ := fun p₁ p₂ heq ↦ by
    by_contra hne; have hp₁ := hφ p₁; have hp₂ := hφ p₂; rw [heq] at hp₁
    rcases hS.2 p₁.val p₁.property p₂.val p₂.property (Subtype.coe_ne_coe.mpr hne) with h0 | h0 <;>
      [exact one_ne_zero ((hP.apply_eq_one hp₁.1 hp₂.2).symm.trans h0);
       exact one_ne_zero ((hP.apply_eq_one hp₂.1 hp₁.2).symm.trans h0)]
  simpa using Fintype.card_le_of_injective φ hφ_inj

/-- **Residual rectangle peeling**: removing `ℓ` distinct rectangles of a `d`-rectangle partition
of `M` when `1 ≠ 0` in `R` yields a matrix `M'` satisfying `M'.binaryRank + ℓ ≤ d`. -/
theorem IsOnesRectPartition.binaryRank_sub_sum_rectMatrix_add_le
    [Fintype m] [Fintype n] [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix m n R} {d ℓ : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hP : M.IsOnesRectPartition d A B) (f : Fin ℓ ↪ Fin d) :
    (M - ∑ s : Fin ℓ, rectMatrix (A (f s)) (B (f s))).binaryRank + ℓ ≤ d := by
  classical
  have hℓd : ℓ ≤ d := by simpa using Fintype.card_le_of_injective f f.injective
  let U : Finset (Fin d) := Finset.univ \ Finset.univ.image f
  have hU_card : U.card = d - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ f.injective, Finset.card_fin, Finset.card_fin]
  let g : Fin (d - ℓ) ≃ U := (U.equivFin.trans (finCongr hU_card)).symm
  suffices hle : (M - ∑ s : Fin ℓ, rectMatrix (A (f s)) (B (f s))).binaryRank ≤ d - ℓ by omega
  rw [binaryRank_le_iff_exists_isOnesRectPartition]
  refine ⟨fun r ↦ A (g r).val, fun r ↦ B (g r).val, ?_,
    fun _ _ _ _ hi₁ hj₁ hi₂ hj₂ ↦ g.injective (Subtype.ext (hP.eq_of_mem hi₁ hj₁ hi₂ hj₂)), ?_⟩
  · intro r i j hi hj; rw [Matrix.sub_apply, Matrix.sum_apply, hP.apply_eq_one hi hj]
    rw [Finset.sum_eq_zero fun s _ ↦ rectMatrix_apply_of_not_mem fun h ↦
      (Finset.mem_sdiff.mp (g r).property).2 (hP.eq_of_mem h.1 h.2 hi hj ▸
        Finset.mem_image_of_mem f (Finset.mem_univ s)), sub_zero]
  · intro i j hij; rw [Matrix.sub_apply, Matrix.sum_apply] at hij
    have hno_s : ∀ s : Fin ℓ, ¬ (i ∈ A (f s) ∧ j ∈ B (f s)) := fun s₀ ⟨hi₀, hj₀⟩ ↦ by
      rw [hP.apply_eq_one hi₀ hj₀, Finset.sum_eq_single s₀] at hij
      · rw [rectMatrix_apply_of_mem hi₀ hj₀, sub_self] at hij; exact zero_ne_one hij
      · exact fun s _ hs ↦ rectMatrix_apply_of_not_mem fun h ↦
          hs (f.injective (hP.eq_of_mem h.1 h.2 hi₀ hj₀))
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_eq_zero fun s _ ↦ rectMatrix_apply_of_not_mem (hno_s s), sub_zero] at hij
    obtain ⟨l, hi, hj⟩ := hP.exists_mem hij
    refine ⟨g.symm ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, fun hmem ↦ ?_⟩⟩,
      by simp [hi], by simp [hj]⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hmem; exact hno_s s ⟨hi, hj⟩

private lemma exists_mul_of_isOnesRectPartition [Semiring R]
    {M : Matrix m n R} {d : ℕ} {A : Fin d → Set m} {B : Fin d → Set n}
    (hM : M.IsZeroOne) (hP : M.IsOnesRectPartition d A B) :
    ∃ (M₁ : Matrix m (Fin d) R) (M₂ : Matrix (Fin d) n R),
      M₁.IsZeroOne ∧ M₂.IsZeroOne ∧ M = M₁ * M₂ := by
  classical
  refine ⟨Matrix.of fun i l ↦ if i ∈ A l then 1 else 0,
    Matrix.of fun l j ↦ if j ∈ B l then 1 else 0,
    fun i l ↦ by simp only [of_apply]; split_ifs <;> simp,
    fun l j ↦ by simp only [of_apply]; split_ifs <;> simp, ?_⟩
  ext i j; rw [eq_sum_rectMatrix_of_isOnesRectPartition hM hP, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hi : i ∈ A l <;> by_cases hj : j ∈ B l
  · simp [hi, hj]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hj h.2)]; simp [hi, hj]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1)]; simp [hi]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1)]; simp [hi]

/-- **Zero-one factorization characterization of binary rank**: over any strict ordered semiring
`R`, a `{0, 1}`-matrix `M` satisfies `M.binaryRank ≤ d` iff `M = M₁ * M₂` for `{0, 1}`-matrices
`M₁ : Matrix m (Fin d) R` and `M₂ : Matrix (Fin d) n R`. -/
theorem IsZeroOne.binaryRank_le_iff_exists_mul [Fintype m] [Fintype n]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {M : Matrix m n R} (hM : M.IsZeroOne) (d : ℕ) :
    M.binaryRank ≤ d ↔ ∃ (M₁ : Matrix m (Fin d) R) (M₂ : Matrix (Fin d) n R),
      M₁.IsZeroOne ∧ M₂.IsZeroOne ∧ M = M₁ * M₂ := by
  classical
  rw [binaryRank_le_iff_exists_isOnesRectPartition]; constructor
  · rintro ⟨A, B, hP⟩; exact exists_mul_of_isOnesRectPartition hM hP
  · rintro ⟨M₁, M₂, hM₁, hM₂, rfl⟩
    have ht : ∀ l i j, 0 ≤ M₁ i l * M₂ l j := fun l i j ↦
      mul_nonneg (hM₁.nonneg i l) (hM₂.nonneg l j)
    refine ⟨fun l ↦ {i | M₁ i l = 1}, fun l ↦ {j | M₂ l j = 1}, ?_, ?_, ?_⟩
    · intro l i j hi hj
      have h1 : (1 : R) ≤ (M₁ * M₂) i j := by
        rw [Matrix.mul_apply, show (1 : R) = M₁ i l * M₂ l j by rw [hi, hj, mul_one]]
        exact Finset.single_le_sum (fun r _ ↦ ht r i j) (Finset.mem_univ l)
      exact (hM i j).resolve_left (zero_lt_one.trans_le h1).ne'
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂; by_contra hne
      have htwo : (1 : R) + 1 ≤ (M₁ * M₂) i j := by
        rw [Matrix.mul_apply, show (1 : R) + 1 =
          ∑ r ∈ ({l₁, l₂} : Finset (Fin d)), M₁ i r * M₂ r j by
            rw [Finset.sum_pair hne, hi₁, hj₁, hi₂, hj₂, mul_one]]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ ht r i j
      exact not_lt_of_ge (htwo.trans (hM.le_one i j)) (lt_add_of_pos_right 1 zero_lt_one)
    · intro i j hij; by_contra! hnot; rw [Matrix.mul_apply] at hij
      have h0 : ∑ l : Fin d, M₁ i l * M₂ l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rcases hM₁ i l with h10 | h11; · simp [h10]
        rcases hM₂ l j with h20 | h21; · simp [h20]
        exact absurd h21 (hnot l h11)
      exact one_ne_zero (hij.symm.trans h0)

/-- Over a strict ordered semiring `R`, `M.binaryRank` is the least inner dimension `d : ℕ`
admitting a `{0, 1}`-matrix factorization `M = M₁ * M₂`. -/
theorem IsZeroOne.isLeast_binaryRank_mul [Fintype m] [Fintype n]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {M : Matrix m n R} (hM : M.IsZeroOne) :
    IsLeast {d : ℕ | ∃ (M₁ : Matrix m (Fin d) R) (M₂ : Matrix (Fin d) n R),
      M₁.IsZeroOne ∧ M₂.IsZeroOne ∧ M = M₁ * M₂} M.binaryRank :=
  ⟨(hM.binaryRank_le_iff_exists_mul M.binaryRank).mp le_rfl,
    fun d hd ↦ (hM.binaryRank_le_iff_exists_mul d).mpr hd⟩

section ElementaryProperties
variable [Fintype m] [Fintype n] [One R]

/-- The binary rank of the zero matrix is `0` whenever `1 ≠ 0` in `R`. -/
@[simp] theorem binaryRank_zero [Zero R] [NeZero (1 : R)] : (0 : Matrix m n R).binaryRank = 0 :=
  Nat.le_zero.mp ((binaryRank_le_iff_exists_isOnesRectPartition _ 0).mpr
    ⟨Fin.elim0, Fin.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0, fun _ _ h ↦ absurd h zero_ne_one⟩)

/-- For a `{0, 1}`-matrix when `1 ≠ 0` in `R`, `M.binaryRank = 0` iff `M = 0`. -/
theorem IsZeroOne.binaryRank_eq_zero_iff [Zero R] [NeZero (1 : R)] {M : Matrix m n R}
    (hM : M.IsZeroOne) : M.binaryRank = 0 ↔ M = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ binaryRank_zero⟩
  obtain ⟨_, _, hP⟩ := (binaryRank_le_iff_exists_isOnesRectPartition M 0).mp (Nat.le_zero.mpr h0)
  ext i j; exact (hM.eq_zero_iff_ne_one i j).mpr fun h1 ↦ (hP.exists_mem h1).elim fun l _ ↦ l.elim0

/-- The binary rank of a nonempty rectangular all-ones matrix is `1`. -/
theorem binaryRank_allOnes [Nonempty m] [Nonempty n] :
    (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)).binaryRank = 1 := by
  refine le_antisymm ((binaryRank_le_iff_exists_isOnesRectPartition _ 1).mpr
    ⟨fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ _ _ _ _ ↦ rfl,
      fun l₁ l₂ _ _ _ _ _ _ ↦ Subsingleton.elim l₁ l₂, fun _ _ _ ↦ ⟨0, trivial, trivial⟩⟩)
    (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  obtain ⟨_, _, hP⟩ := (binaryRank_le_iff_exists_isOnesRectPartition _ 0).mp (Nat.le_zero.mpr h0)
  obtain ⟨i⟩ := ‹Nonempty m›; obtain ⟨j⟩ := ‹Nonempty n›
  exact (hP.exists_mem (rfl : (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)) i j = 1)).elim
    fun l _ ↦ l.elim0

@[simp] theorem binaryRank_transpose (M : Matrix m n R) : Mᵀ.binaryRank = M.binaryRank :=
  le_antisymm
    (let ⟨_, _, hP⟩ := exists_isOnesRectPartition_binaryRank M; hP.transpose.binaryRank_le)
    (let ⟨_, _, hP⟩ := exists_isOnesRectPartition_binaryRank Mᵀ; hP.transpose.binaryRank_le)

@[simp] theorem binaryRank_submatrix_equiv [Fintype m'] [Fintype n']
    (M : Matrix m n R) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).binaryRank = M.binaryRank := by
  refine le_antisymm
    (let ⟨_, _, hP⟩ := exists_isOnesRectPartition_binaryRank M;
      (hP.submatrix_equiv e₁ e₂).binaryRank_le) ?_
  obtain ⟨_, _, hP⟩ := exists_isOnesRectPartition_binaryRank (M.submatrix e₁ e₂)
  conv_lhs => rw [show M = (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm by ext; simp]
  exact (hP.submatrix_equiv e₁.symm e₂.symm).binaryRank_le

theorem binaryRank_reindex [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n R) :
    (reindex e₁ e₂ M).binaryRank = M.binaryRank := binaryRank_submatrix_equiv M e₁.symm e₂.symm

/-- Binary rank is monotone under embedded submatrices. -/
theorem binaryRank_submatrix_embedding_le [Fintype m'] [Fintype n']
    (M : Matrix m n R) (f : m' ↪ m) (g : n' ↪ n) :
    (M.submatrix f g).binaryRank ≤ M.binaryRank := by
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  have hsub : (M.submatrix f g).IsOnesRectPartition M.binaryRank
      (fun l ↦ f ⁻¹' A l) (fun l ↦ g ⁻¹' B l) :=
    ⟨fun _ _ _ hi hj ↦ hP.apply_eq_one hi hj,
      fun _ _ _ _ hi₁ hj₁ hi₂ hj₂ ↦ hP.eq_of_mem hi₁ hj₁ hi₂ hj₂, fun _ _ hij ↦ hP.exists_mem hij⟩
  exact hsub.binaryRank_le

/-- The binary rank of any `m × n` matrix is at most `|m|`. -/
theorem binaryRank_le_card_left (M : Matrix m n R) : M.binaryRank ≤ Fintype.card m := by
  rw [binaryRank_le_iff_exists_isOnesRectPartition]
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  exact ⟨fun l ↦ {e l}, fun l ↦ {j : n | M (e l) j = 1}, fun _ _ _ h hj ↦ h ▸ hj,
    fun _ _ _ _ h₁ _ hi₂ _ ↦ e.injective (h₁ ▸ hi₂),
    fun i _ hij ↦ ⟨e.symm i, by simp, by simpa using hij⟩⟩

/-- The binary rank of any `m × n` matrix is at most `|n|`. -/
theorem binaryRank_le_card_right (M : Matrix m n R) : M.binaryRank ≤ Fintype.card n := by
  rw [← binaryRank_transpose]; exact binaryRank_le_card_left Mᵀ
end ElementaryProperties

/-- The binary rank of the `n × n` identity matrix equals `|n|` whenever `1 ≠ 0` in `R`. -/
theorem binaryRank_one [Fintype n] [DecidableEq n] [Zero R] [One R] [NeZero (1 : R)] :
    (1 : Matrix n n R).binaryRank = Fintype.card n := by
  apply le_antisymm (binaryRank_le_card_left _)
  let S : Finset (n × n) := Finset.univ.image fun i : n ↦ (i, i)
  have hS : (1 : Matrix n n R).IsIsolationSet S :=
    ⟨fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact one_apply_eq i,
      fun p₁ hp₁ p₂ hp₂ hne ↦ by
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
        exact Or.inl (one_apply_ne fun h ↦ hne (Prod.ext h h))⟩
  simpa [S, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1] using
    hS.card_le_binaryRank

/-- Over any field `K`, the linear rank of a `{0, 1}`-matrix is at most its binary rank. -/
theorem IsZeroOne.rank_le_binaryRank {K : Type*} [Fintype m] [Fintype n] [Field K]
    {M : Matrix m n K} (hM : M.IsZeroOne) : M.rank ≤ M.binaryRank := by
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M
  obtain ⟨M₁, M₂, _, _, hfac⟩ := exists_mul_of_isOnesRectPartition hM hP
  exact (congrArg Matrix.rank hfac).trans_le
    ((M₁.rank_mul_le_left M₂).trans (M₁.rank_le_card_width.trans_eq (Fintype.card_fin _)))

/-- **Block-diagonal additivity of binary rank**: when `1 ≠ 0` in `R`, the binary rank of
`blockDiagonal' B` equals the sum of the binary ranks of its blocks `B i`. -/
theorem binaryRank_blockDiagonal' {ι : Type*} {μ ν : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [Zero R] [One R] [NeZero (1 : R)] (B : ∀ i, Matrix (μ i) (ν i) R) :
    (blockDiagonal' B).binaryRank = ∑ i : ι, (B i).binaryRank := by
  classical
  apply le_antisymm
  · rw [binaryRank_le_iff_exists_isOnesRectPartition]
    let d : ι → ℕ := fun i ↦ (B i).binaryRank
    choose Aᵢ Cᵢ hPᵢ using fun i ↦ exists_isOnesRectPartition_binaryRank (B i)
    have hcard : Fintype.card (Σ i : ι, Fin (d i)) = ∑ i : ι, d i := by simp
    let e : Fin (∑ i : ι, d i) ≃ Σ i : ι, Fin (d i) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun l ↦ Sigma.mk (e l).1 '' Aᵢ (e l).1 (e l).2,
      fun l ↦ Sigma.mk (e l).1 '' Cᵢ (e l).1 (e l).2, ?_, ?_, ?_⟩
    · rintro l _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [blockDiagonal'_apply_eq]; exact (hPᵢ (e l).1).apply_eq_one hu hv
    · intro l₁ l₂ x y hx₁ hy₁ hx₂ hy₂; dsimp only at hx₁ hy₁ hx₂ hy₂; refine e.injective ?_
      generalize e l₁ = p₁ at hx₁ hy₁; generalize e l₂ = p₂ at hx₂ hy₂
      rcases p₁ with ⟨k₁, r₁⟩; rcases p₂ with ⟨k₂, r₂⟩
      rcases hx₁ with ⟨u₁, hu₁, rfl⟩; rcases hy₁ with ⟨v₁, hv₁, rfl⟩
      rcases hx₂ with ⟨u₂, hu₂, hxeq⟩; rcases hy₂ with ⟨v₂, hv₂, hyeq⟩
      have hk : k₂ = k₁ := congrArg Sigma.fst hxeq; subst hk
      obtain rfl : u₂ = u₁ := sigma_mk_injective hxeq
      obtain rfl : v₂ = v₁ := sigma_mk_injective hyeq
      exact Sigma.ext rfl (heq_of_eq ((hPᵢ k₂).eq_of_mem hu₁ hv₁ hu₂ hv₂))
    · rintro ⟨i, u⟩ ⟨j, v⟩ hij
      have heq : i = j := by
        by_contra hne; exact one_ne_zero (hij.symm.trans (blockDiagonal'_apply_ne B u v hne))
      subst heq; rw [blockDiagonal'_apply_eq] at hij
      obtain ⟨r, hu, hv⟩ := (hPᵢ i).exists_mem hij
      have he_symm : e (e.symm ⟨i, r⟩) = ⟨i, r⟩ := e.apply_symm_apply ⟨i, r⟩
      refine ⟨e.symm ⟨i, r⟩, ?_, ?_⟩ <;> dsimp only <;> rw [he_symm]
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
  · obtain ⟨A, C, hP⟩ := exists_isOnesRectPartition_binaryRank (blockDiagonal' B)
    let L : ι → Finset (Fin (blockDiagonal' B).binaryRank) := fun i ↦ Finset.univ.filter fun l ↦
      (∃ u : μ i, (⟨i, u⟩ : Σ k, μ k) ∈ A l) ∧ (∃ v : ν i, (⟨i, v⟩ : Σ k, ν k) ∈ C l)
    have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint L := by
      intro i _ j _ hij; change Disjoint (L i) (L j); rw [Finset.disjoint_left]; intro l hli hlj
      obtain ⟨⟨u, hu⟩, _⟩ := (Finset.mem_filter.mp hli).2
      obtain ⟨_, ⟨v, hv⟩⟩ := (Finset.mem_filter.mp hlj).2
      exact one_ne_zero ((hP.apply_eq_one hu hv).symm.trans (blockDiagonal'_apply_ne B u v hij))
    have hBi_le : ∀ i : ι, (B i).binaryRank ≤ (L i).card := fun i ↦ by
      rw [binaryRank_le_iff_exists_isOnesRectPartition]
      let φ : Fin (L i).card ≃ L i := (L i).equivFin.symm
      refine ⟨fun s ↦ {u : μ i | (⟨i, u⟩ : Σ k, μ k) ∈ A (φ s).val},
        fun s ↦ {v : ν i | (⟨i, v⟩ : Σ k, ν k) ∈ C (φ s).val},
        fun _ _ _ hu hv ↦ by simpa [blockDiagonal'_apply_eq] using hP.apply_eq_one hu hv,
        fun _ _ _ _ hu₁ hv₁ hu₂ hv₂ ↦ φ.injective (Subtype.ext (hP.eq_of_mem hu₁ hv₁ hu₂ hv₂)), ?_⟩
      intro u v huv
      obtain ⟨l, hu, hv⟩ := hP.exists_mem
        (show blockDiagonal' B ⟨i, u⟩ ⟨i, v⟩ = 1 by simpa [blockDiagonal'_apply_eq] using huv)
      exact ⟨φ.symm ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩,
        by simp [hu], by simp [hv]⟩
    exact (Finset.sum_le_sum fun i _ ↦ hBi_le i).trans
      ((Finset.card_biUnion hdisj).symm.trans_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
end BinaryRank

/-! ### Regular `{0, 1}`-matrices, Ryser's complement rank criterion, and Brualdi--Manber--Ross -/

section RegularAndComplementRank
variable {m n m' n' R : Type*}

/-- A matrix `M : Matrix m n R` is a `k`-regular `{0, 1}`-matrix if `M` is `{0, 1}`-valued and
every row and column contains exactly `k` ones (measured by `Set.ncard`). -/
def IsZeroOneRegular [Zero R] [One R] (M : Matrix m n R) (k : ℕ) : Prop :=
  M.IsZeroOne ∧
    (∀ i : m, {j : n | M i j = 1}.ncard = k) ∧ (∀ j : n, {i : m | M i j = 1}.ncard = k)

theorem isZeroOneRegular_def [Zero R] [One R] (M : Matrix m n R) (k : ℕ) :
    M.IsZeroOneRegular k ↔ M.IsZeroOne ∧
      (∀ i : m, {j : n | M i j = 1}.ncard = k) ∧ (∀ j : n, {i : m | M i j = 1}.ncard = k) := Iff.rfl

section RegularBasic
variable [Zero R] [One R] {M : Matrix m n R} {k : ℕ}
theorem IsZeroOneRegular.isZeroOne (hM : M.IsZeroOneRegular k) : M.IsZeroOne := hM.1

theorem IsZeroOneRegular.ncard_row (hM : M.IsZeroOneRegular k) (i : m) :
    {j : n | M i j = 1}.ncard = k := hM.2.1 i

theorem IsZeroOneRegular.ncard_col (hM : M.IsZeroOneRegular k) (j : n) :
    {i : m | M i j = 1}.ncard = k := hM.2.2 j

/-- Transposition preserves `k`-regularity of `{0, 1}`-matrices. -/
theorem IsZeroOneRegular.transpose (hM : M.IsZeroOneRegular k) : Mᵀ.IsZeroOneRegular k :=
  ⟨hM.isZeroOne.transpose, hM.ncard_col, hM.ncard_row⟩
end RegularBasic

@[simp] theorem isZeroOneRegular_transpose [Zero R] [One R] (M : Matrix m n R) (k : ℕ) :
    Mᵀ.IsZeroOneRegular k ↔ M.IsZeroOneRegular k := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

private lemma ncard_preimage_equiv {α β : Type*} (e : α ≃ β) (S : Set β) :
    (e ⁻¹' S).ncard = S.ncard := by
  rw [show e ⁻¹' S = e.symm '' S by ext x; simp, Set.ncard_image_of_injective S e.symm.injective]

@[simp] theorem isZeroOneRegular_submatrix_equiv [Zero R] [One R]
    (M : Matrix m n R) (e₁ : m' ≃ m) (e₂ : n' ≃ n) (k : ℕ) :
    (M.submatrix e₁ e₂).IsZeroOneRegular k ↔ M.IsZeroOneRegular k := by
  constructor
  · rintro ⟨hzo, hrow, hcol⟩
    refine ⟨(isZeroOne_submatrix_equiv M e₁ e₂).mp hzo, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← ncard_preimage_equiv e₂ {j : n | M i j = 1}]; simpa using hrow (e₁.symm i)
    · rw [← ncard_preimage_equiv e₁ {i : m | M i j = 1}]; simpa using hcol (e₂.symm j)
  · rintro ⟨hzo, hrow, hcol⟩; refine ⟨hzo.submatrix e₁ e₂, fun i ↦ ?_, fun j ↦ ?_⟩
    · change (e₂ ⁻¹' {j : n | M (e₁ i) j = 1}).ncard = k; rw [ncard_preimage_equiv, hrow (e₁ i)]
    · change (e₁ ⁻¹' {i : m | M i (e₂ j) = 1}).ncard = k; rw [ncard_preimage_equiv, hcol (e₂ j)]

theorem isZeroOneRegular_reindex [Zero R] [One R]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n R) (k : ℕ) :
    (reindex e₁ e₂ M).IsZeroOneRegular k ↔ M.IsZeroOneRegular k :=
  isZeroOneRegular_submatrix_equiv M e₁.symm e₂.symm k

private lemma ncard_row_blockDiagonal' {ι : Type*} {μ ν : ι → Type*} [DecidableEq ι]
    [Zero R] [One R] [NeZero (1 : R)] (B : ∀ i, Matrix (μ i) (ν i) R) (i : ι) (r : μ i) :
    {y : Σ j, ν j | Matrix.blockDiagonal' B ⟨i, r⟩ y = 1}.ncard =
      {c : ν i | B i r c = 1}.ncard := by
  rw [show {y : Σ j, ν j | Matrix.blockDiagonal' B ⟨i, r⟩ y = 1} =
      Sigma.mk i '' {c : ν i | B i r c = 1} by
    ext ⟨j, c⟩; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · intro h1
      have hij : i = j := by
        by_contra hne; exact one_ne_zero (h1.symm.trans (blockDiagonal'_apply_ne B r c hne))
      subst hij; rw [blockDiagonal'_apply_eq] at h1; exact ⟨c, h1, rfl⟩
    · rintro ⟨c', hc', hsigma⟩; obtain rfl : i = j := congrArg Sigma.fst hsigma
      obtain rfl : c' = c := sigma_mk_injective hsigma
      simpa [blockDiagonal'_apply_eq] using hc',
    Set.ncard_image_of_injective _ sigma_mk_injective]

/-- A block-diagonal direct sum of `k`-regular `{0, 1}`-matrices is `k`-regular when `1 ≠ 0`. -/
theorem IsZeroOneRegular.blockDiagonal' {ι : Type*} {μ ν : ι → Type*}
    [DecidableEq ι] [Zero R] [One R] [NeZero (1 : R)]
    {B : ∀ i, Matrix (μ i) (ν i) R} {k : ℕ} (hB : ∀ i, (B i).IsZeroOneRegular k) :
    (Matrix.blockDiagonal' B).IsZeroOneRegular k := by
  refine ⟨IsZeroOne.blockDiagonal' (fun i ↦ (hB i).isZeroOne),
    fun ⟨i, r⟩ ↦ (ncard_row_blockDiagonal' B i r).trans ((hB i).ncard_row r), fun ⟨j, c⟩ ↦ ?_⟩
  rw [show {x : Σ i, μ i | Matrix.blockDiagonal' B x ⟨j, c⟩ = 1} =
    {x : Σ i, μ i | Matrix.blockDiagonal' (fun i ↦ (B i)ᵀ) ⟨j, c⟩ x = 1} by
      ext x; simp [← blockDiagonal'_transpose], ncard_row_blockDiagonal']
  exact (hB j).ncard_col c

private lemma sum_eq_ncard_ones_row [Fintype n] [AddCommMonoidWithOne R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : M.IsZeroOne) (i : m) :
    ∑ j : n, M i j = ({j : n | M i j = 1}.ncard : R) := by
  classical
  let S : Finset n := Finset.univ.filter fun j ↦ M i j = 1
  rw [show {j : n | M i j = 1}.ncard = S.card by
      rw [← show (S : Set n) = {j : n | M i j = 1} by ext j; simp [S], Set.ncard_coe_finset],
    ← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_one]
  · exact fun j _ hj ↦ (hM.eq_zero_iff_ne_one i j).mpr fun h ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

/-- Over a characteristic-zero additive commutative monoid with one, a finite matrix `M` is a
`k`-regular `{0, 1}`-matrix iff `M` is `{0, 1}`-valued and every row and column sums to `k`. -/
theorem isZeroOneRegular_iff_sum [Fintype m] [Fintype n] [AddCommMonoidWithOne R] [CharZero R]
    (M : Matrix m n R) (k : ℕ) : M.IsZeroOneRegular k ↔
      M.IsZeroOne ∧ (∀ i : m, ∑ j : n, M i j = k) ∧ (∀ j : n, ∑ i : m, M i j = k) := by
  have : NeZero (1 : R) := ⟨by rw [← Nat.cast_one]; exact Nat.cast_ne_zero.mpr one_ne_zero⟩
  constructor
  · rintro ⟨hzo, hrow, hcol⟩; refine ⟨hzo, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [sum_eq_ncard_ones_row hzo i, hrow i]
    · change ∑ i : m, Mᵀ j i = k
      rw [sum_eq_ncard_ones_row hzo.transpose j]; exact congrArg Nat.cast (hcol j)
  · rintro ⟨hzo, hrow, hcol⟩; refine ⟨hzo, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact Nat.cast_injective (R := R) ((sum_eq_ncard_ones_row hzo i).symm.trans (hrow i))
    · exact Nat.cast_injective (R := R)
        ((sum_eq_ncard_ones_row hzo.transpose j).symm.trans (hcol j))

/-- In a `k`-regular `{0, 1}`-matrix with nonempty `m` and finite `n`, `k ≤ |n|`. -/
theorem IsZeroOneRegular.le_card_right [Fintype n] [Nonempty m] [Zero R] [One R]
    {M : Matrix m n R} {k : ℕ} (hM : M.IsZeroOneRegular k) : k ≤ Fintype.card n := by
  obtain ⟨i⟩ := ‹Nonempty m›
  rw [← hM.ncard_row i, ← Nat.card_eq_fintype_card, ← Set.ncard_univ n]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Double-counting formula: the total number of `1`-entries in a finite `k`-regular
`{0, 1}`-matrix `M : Matrix m n R` equals `|m| * k`. -/
theorem IsZeroOneRegular.ncard_ones [Fintype m] [Finite n] [Zero R] [One R]
    {M : Matrix m n R} {k : ℕ} (hM : M.IsZeroOneRegular k) :
    {p : m × n | M p.1 p.2 = 1}.ncard = Fintype.card m * k := by
  classical
  cases nonempty_fintype n
  let S : Finset (m × n) := Finset.univ.filter fun p ↦ M p.1 p.2 = 1
  have hrow_card : ∀ i : m, (Finset.univ.filter fun j : n ↦ M i j = 1).card = k := fun i ↦ by
    rw [← Set.ncard_coe_finset, show ((Finset.univ.filter fun j : n ↦ M i j = 1 : Finset n) : Set n)
      = {j : n | M i j = 1} by ext j; simp, hM.ncard_row i]
  rw [show {p : m × n | M p.1 p.2 = 1}.ncard = S.card by
      rw [← show (S : Set (m × n)) = {p : m × n | M p.1 p.2 = 1} by ext p; simp [S],
        Set.ncard_coe_finset],
    Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter, hrow_card]; simp

/-- Every finite `k`-regular `{0, 1}`-matrix with `0 < k` satisfies `|m| = |n|`. -/
theorem IsZeroOneRegular.card_eq_of_pos [Fintype m] [Fintype n] [Zero R] [One R]
    {M : Matrix m n R} {k : ℕ} (hM : M.IsZeroOneRegular k) (hk : 0 < k) :
    Fintype.card m = Fintype.card n := by
  have hswap : {q : n × m | Mᵀ q.1 q.2 = 1}.ncard = {p : m × n | M p.1 p.2 = 1}.ncard := by
    rw [← show Prod.swap '' {p : m × n | M p.1 p.2 = 1} = {q : n × m | Mᵀ q.1 q.2 = 1} by
      ext ⟨j, i⟩; simp [Prod.swap], Set.ncard_image_of_injective _ Prod.swap_injective]
  exact Nat.eq_of_mul_eq_mul_right hk
    (hM.ncard_ones.symm.trans (hswap.symm.trans hM.transpose.ncard_ones))

/-- The all-ones complement of a square `k`-regular `{0, 1}`-matrix when `1 ≠ 0` in an additive
commutative group with one is `(|n| - k)`-regular. -/
theorem IsZeroOneRegular.zoComplement [Fintype n] [AddCommGroupWithOne R] [NeZero (1 : R)]
    {M : Matrix n n R} {k : ℕ} (hM : M.IsZeroOneRegular k) :
    M.zoComplement.IsZeroOneRegular (Fintype.card n - k) := by
  have hcompl : ∀ A : Matrix n n R, A.IsZeroOne → ∀ i : n,
      {j : n | A.zoComplement i j = 1} = {j : n | A i j = 1}ᶜ := fun A hA i ↦ by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [hA.zoComplement_eq_one_iff i j, hA.eq_zero_iff_ne_one i j]
  refine ⟨hM.isZeroOne.zoComplement, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hcompl M hM.isZeroOne i, Set.ncard_compl, Nat.card_eq_fintype_card, hM.ncard_row i]
  · change {i : n | Mᵀ.zoComplement j i = 1}.ncard = Fintype.card n - k
    rw [hcompl Mᵀ hM.isZeroOne.transpose j, Set.ncard_compl, Nat.card_eq_fintype_card]
    exact congrArg (Fintype.card n - ·) (hM.ncard_col j)

/-- **Ryser's Complement Rank Criterion**: over any field `K`, `M.rank = M.zoComplement.rank` iff
the all-ones vector lies in the row space of `M` iff it lies in that of `M.zoComplement`. -/
theorem rank_eq_rank_zoComplement_iff {K : Type*} [Field K] [Finite m] [Finite n]
    (M : Matrix m n K) : M.rank = M.zoComplement.rank ↔
      ((fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.row) ↔
        (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.zoComplement.row)) := by
  have hspan_le : ∀ A : Matrix m n K,
      Submodule.span K (Set.range A.zoComplement.borderOnesRow.row) ≤
        Submodule.span K (Set.range A.borderOnesRow.row) := fun A ↦ by
    refine Submodule.span_le.mpr ?_; rintro v ⟨o, rfl⟩; cases o with
    | none =>
      rw [show A.zoComplement.borderOnesRow.row none = A.borderOnesRow.row none by ext j; simp]
      exact Submodule.subset_span ⟨none, rfl⟩
    | some i =>
      rw [show A.zoComplement.borderOnesRow.row (some i) =
        A.borderOnesRow.row none - A.borderOnesRow.row (some i) by ext j; simp]
      exact sub_mem (Submodule.subset_span ⟨none, rfl⟩) (Submodule.subset_span ⟨some i, rfl⟩)
  have hspan_eq : Submodule.span K (Set.range M.borderOnesRow.row) =
      Submodule.span K (Set.range M.zoComplement.borderOnesRow.row) :=
    le_antisymm (by simpa [zoComplement_zoComplement] using hspan_le M.zoComplement) (hspan_le M)
  have hborder : M.borderOnesRow.rank = M.zoComplement.borderOnesRow.rank := by
    rw [← M.borderOnesRow.finrank_span_range_row,
      ← M.zoComplement.borderOnesRow.finrank_span_range_row, hspan_eq]
  have hM_le := M.rank_le_rank_borderOnesRow; have hM_ub := M.rank_borderOnesRow_le_rank_succ
  have hM_iff : M.borderOnesRow.rank = M.rank ↔
      (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.row) := M.rank_borderOnesRow_eq_rank_iff
  have hC_le := M.zoComplement.rank_le_rank_borderOnesRow
  have hC_ub := M.zoComplement.rank_borderOnesRow_le_rank_succ
  have hC_iff : M.zoComplement.borderOnesRow.rank = M.zoComplement.rank ↔
      (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.zoComplement.row) :=
    M.zoComplement.rank_borderOnesRow_eq_rank_iff
  refine ⟨fun hrank ↦ by rw [← hM_iff, ← hC_iff, hborder, hrank], fun hiff ↦ ?_⟩
  by_cases h1 : (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.row)
  · have e1 := hM_iff.mpr h1; have e2 := hC_iff.mpr (hiff.mp h1); omega
  · have ne1 : M.borderOnesRow.rank ≠ M.rank := fun he ↦ h1 (hM_iff.mp he)
    have ne2 : M.zoComplement.borderOnesRow.rank ≠ M.zoComplement.rank :=
      fun he ↦ h1 (hiff.mpr (hC_iff.mp he))
    omega

private lemma ones_mem_span_row_of_isZeroOneRegular {K : Type*} [Field K] [CharZero K]
    [Finite m] [Finite n] {A : Matrix m n K} {r : ℕ} (hA : A.IsZeroOneRegular r) (hr : 0 < r) :
    (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range A.row) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have hcol := ((isZeroOneRegular_iff_sum A r).mp hA).2.2
  have hsum : ∑ i : m, A.row i = (r : K) • (fun _ : n ↦ (1 : K)) := by
    ext j; simp [Finset.sum_apply, hcol j]
  rw [show (fun _ : n ↦ (1 : K)) = (r : K)⁻¹ • ∑ i : m, A.row i by
    rw [hsum, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne')]]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)

/-- **Brualdi--Manber--Ross Theorem**: over any field `K` of characteristic zero, every `k`-regular
`{0, 1}`-matrix `M : Matrix n n K` with `0 < k < |n|` satisfies `M.rank = M.zoComplement.rank`. -/
theorem IsZeroOneRegular.rank_eq_rank_zoComplement {K : Type*} [Field K] [CharZero K]
    [Fintype n] {M : Matrix n n K} {k : ℕ} (hM : M.IsZeroOneRegular k)
    (hk : 0 < k) (hkn : k < Fintype.card n) : M.rank = M.zoComplement.rank :=
  (rank_eq_rank_zoComplement_iff M).mpr
    ⟨fun _ ↦ ones_mem_span_row_of_isZeroOneRegular hM.zoComplement (Nat.sub_pos_of_lt hkn),
      fun _ ↦ ones_mem_span_row_of_isZeroOneRegular hM hk⟩
end RegularAndComplementRank

/-! ### Concrete separation and sharpness witnesses -/

section Witnesses

/-- The `4 × 4` cyclic adjacent-ones `{0, 1}`-matrix over `ℚ` (`j = i` or `j = i + 1`). -/
def cyclicAdjFour : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then 1 else 0

theorem cyclicAdjFour_def :
    cyclicAdjFour = Matrix.of fun (i j : Fin 4) ↦ if j = i ∨ j = i + 1 then (1 : ℚ) else 0 := by
  rfl

@[simp, grind =] theorem cyclicAdjFour_apply (i j : Fin 4) :
    cyclicAdjFour i j = if j = i ∨ j = i + 1 then 1 else 0 := by rfl

/-- Concrete separation witness on `Fin 4` over `ℚ`: `cyclicAdjFour` is `2`-regular, has linear
rank `3` and complement rank `3`, admits the `4`-element diagonal isolation set, and satisfies
`cyclicAdjFour.binaryRank = 4 > 3 = cyclicAdjFour.rank`. -/
theorem cyclicAdjFour_rank_and_binaryRank :
    let S : Finset (Fin 4 × Fin 4) := Finset.univ.image fun i : Fin 4 ↦ (i, i)
    cyclicAdjFour.IsZeroOneRegular 2 ∧ cyclicAdjFour.IsIsolationSet S ∧
      cyclicAdjFour.rank = 3 ∧ cyclicAdjFour.zoComplement.rank = 3 ∧
      cyclicAdjFour.binaryRank = 4 ∧ cyclicAdjFour.rank < cyclicAdjFour.binaryRank := by
  intro S
  have hzo : cyclicAdjFour.IsZeroOne := fun i j ↦ by rw [cyclicAdjFour_apply]; split_ifs <;> simp
  have hreg : cyclicAdjFour.IsZeroOneRegular 2 := by
    rw [isZeroOneRegular_iff_sum]; refine ⟨hzo, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [cyclicAdjFour_apply] <;> norm_cast
    · fin_cases j <;> simp [cyclicAdjFour_apply] <;> norm_cast
  have hiso : cyclicAdjFour.IsIsolationSet S :=
    ⟨fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; simp [cyclicAdjFour_apply],
      fun p₁ hp₁ p₂ hp₂ hne ↦ by
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext h h)
        fin_cases i₁ <;> fin_cases i₂ <;> simp_all [cyclicAdjFour_apply]⟩
  have hbin : cyclicAdjFour.binaryRank = 4 := by
    have hS_card : S.card = 4 := by decide
    have hlow := hiso.card_le_binaryRank; have hhigh := binaryRank_le_card_left cyclicAdjFour
    rw [hS_card] at hlow; rw [Fintype.card_fin] at hhigh; omega
  have hrank : cyclicAdjFour.rank = 3 := by
    rw [← cyclicAdjFour.finrank_span_range_row]
    let f : Fin 3 → Fin 4 → ℚ := fun k ↦ cyclicAdjFour.row ⟨k.val, by omega⟩
    have hspan : Submodule.span ℚ (Set.range cyclicAdjFour.row) =
        Submodule.span ℚ (Set.range f) := by
      apply le_antisymm <;> refine Submodule.span_le.mpr ?_
      · rintro v ⟨i, rfl⟩; fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
        · change cyclicAdjFour.row 3 ∈ Submodule.span ℚ (Set.range f)
          rw [show cyclicAdjFour.row 3 = f 0 - f 1 + f 2 by
            ext j; fin_cases j <;> simp [f, cyclicAdjFour_apply]]
          exact add_mem
            (sub_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
            (Submodule.subset_span ⟨2, rfl⟩)
      · rintro v ⟨k, rfl⟩; exact Submodule.subset_span ⟨⟨k.val, by omega⟩, rfl⟩
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, f,
        Matrix.row_apply, cyclicAdjFour_apply] at h0 h1 h2
      norm_num at h0 h1 h2; intro k; fin_cases k <;>
        [exact h0; (change c 1 = 0; linarith); (change c 2 = 0; linarith)]
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hreg, hiso, hrank,
    (hreg.rank_eq_rank_zoComplement (by decide) (by decide)).symm.trans hrank, hbin, by omega⟩

/-- Sharpness of `[CharZero K]` in `IsZeroOneRegular.rank_eq_rank_zoComplement`: over `ZMod 2`,
`(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).zoComplement` is `2`-regular (`0 < 2 < 3`), yet its rank
differs from the rank of its complement. -/
theorem zoComplement_one_fin3_zmod2_rank_ne :
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).zoComplement
    M.IsZeroOneRegular 2 ∧ M.rank ≠ M.zoComplement.rank := by
  intro M
  have hrow1 : ∀ i : Fin 3,
      {j : Fin 3 | (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j = 1}.ncard = 1 := fun i ↦ by
    rw [show {j : Fin 3 | (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j = 1} = {i} by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases h : j = i
      · subst h; simp
      · simp [one_apply_ne (Ne.symm h), h], Set.ncard_singleton]
  have h1_reg : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).IsZeroOneRegular 1 := by
    refine ⟨IsZeroOne.one, hrow1, fun j ↦ ?_⟩
    rw [show {i : Fin 3 | (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j = 1} =
        {i : Fin 3 | (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) j i = 1} by
      ext i; simp only [Set.mem_ofPred_eq]
      rw [← transpose_apply (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j, transpose_one]]
    exact hrow1 j
  refine ⟨by simpa [M] using h1_reg.zoComplement, fun hrank ↦ ?_⟩
  have hryser : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range M.row) ↔
      (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range M.zoComplement.row) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (rank_eq_rank_zoComplement_iff M).mp hrank
  have hmem_compl : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈
      Submodule.span (ZMod 2) (Set.range M.zoComplement.row) := by
    rw [show M.zoComplement = 1 from zoComplement_zoComplement _,
      show (fun _ : Fin 3 ↦ (1 : ZMod 2)) = ∑ i : Fin 3, (1 : Matrix _ _ _).row i by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  have hzero_sum : ∀ v ∈ Submodule.span (ZMod 2) (Set.range M.row), ∑ j : Fin 3, v j = 0 := by
    intro v hv; induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx; fin_cases i <;>
        (simp only [M, row_apply, zoComplement_apply, Fin.sum_univ_three]; decide)
    | zero => simp
    | add _ _ _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
    | smul _ _ _ hx => simp [← Finset.mul_sum, hx]
  have hbad := hzero_sum (fun _ : Fin 3 ↦ (1 : ZMod 2)) (hryser.mpr hmem_compl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at hbad
  exact absurd hbad (by decide)
end Witnesses
end Matrix

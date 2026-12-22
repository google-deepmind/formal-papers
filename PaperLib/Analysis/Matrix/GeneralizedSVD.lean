module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# Paige–Saunders Generalized Singular Value Decomposition

This module formalizes the Paige–Saunders Generalized Singular Value Decomposition (GSVD) for
pairs of real matrices `(B, C)` sharing a column dimension (`B : Matrix (Fin m) (Fin n) ℝ`,
`C : Matrix (Fin n) (Fin p) ℝ`) inside `namespace Matrix`.

## Main declarations

* `Matrix.stackRows`, `Matrix.padColsZero`, `Matrix.padRightZero`, `Matrix.fromBlocksPad`:
  row-stacking, zero-column padding, and block-diagonal identity extension helpers with complete
  evaluation, multiplication, transpose, and unit APIs.
* `Matrix.gsvdSigmaB`, `Matrix.gsvdSigmaC`, `Matrix.gsvdSigmaB_transpose_mul_self`,
  `Matrix.gsvdSigmaC_transpose_mul_self`, `Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC`:
  canonical block-diagonal GSVD factor matrices `diag(I_r, diag(β), 0)` and
  `[[O_C, 0, 0], [0, diag(γ), 0], [0, 0, I_{k-r-s}]]` together with their Gram identities.
* `Matrix.exists_paigeSaundersGSVD`, `Matrix.paigeSaundersGSVD_equivM_of`,
  `Matrix.exists_paigeSaundersGSVD_equivM`: unconditional existence of the Paige–Saunders GSVD
  and its invertible-equivalence formulation `Uᵀ * B * M = [Σ_B, 0]`, `Vᵀ * Cᵀ * M = [Σ_C, 0]`.
* `Matrix.exists_gsvdSigmaB_sigmaC_gram_fin_two`,
  `Matrix.exists_not_gsvdSigmaB_sigmaC_gram_fin_two`,
  `Matrix.exists_paigeSaundersGSVD_fin_two`: concrete `Fin 2` non-vacuity and sharpness witnesses,
  including an active `s = 1` case with `0 < β 0 < 1` and `0 < γ 0 < 1`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Matrix Stacking, Column Padding, and Block-Identity Extension -/

section BlockHelpers

/-- Vertically stack two matrices `B : Matrix (Fin m) (Fin n) ℝ` and
`C : Matrix (Fin p) (Fin n) ℝ` into a `(m + p) × n` matrix. -/
def stackRows {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin (m + p)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.val < m then B ⟨i.val, h⟩ j else C ⟨i.val - m, by omega⟩ j

/-- Definitional expansion of `Matrix.stackRows`. -/
theorem stackRows_def {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    stackRows B C =
      Matrix.of fun i j ↦ if h : i.val < m then B ⟨i.val, h⟩ j else C ⟨i.val - m, by omega⟩ j :=
  rfl

@[simp, grind =]
theorem stackRows_apply {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (i : Fin (m + p)) (j : Fin n) :
    stackRows B C i j = if h : i.val < m then B ⟨i.val, h⟩ j else C ⟨i.val - m, by omega⟩ j :=
  rfl

/-- Two vertically stacked matrices agree if and only if their top and bottom blocks agree. -/
theorem stackRows_eq_iff {m p n : ℕ} {B₁ B₂ : Matrix (Fin m) (Fin n) ℝ}
    {C₁ C₂ : Matrix (Fin p) (Fin n) ℝ} :
    stackRows B₁ C₁ = stackRows B₂ C₂ ↔ B₁ = B₂ ∧ C₁ = C₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hB, hC⟩ ↦ by rw [hB, hC]⟩
  · ext i j
    have hij := congrFun (congrFun h (Fin.castAdd p i)) j
    simpa [stackRows_apply] using hij
  · ext i j
    have hij := congrFun (congrFun h (Fin.natAdd m i)) j
    simpa [stackRows_apply] using hij

/-- Right-multiplying a vertically stacked matrix distributes over the stacked blocks. -/
theorem stackRows_mul {m p n q : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin q) ℝ) :
    stackRows B C * Q = stackRows (B * Q) (C * Q) := by
  ext i j
  rw [Matrix.mul_apply, stackRows_apply]
  split_ifs with hi
  · simp [Matrix.mul_apply, hi]
  · simp [Matrix.mul_apply, hi]

/-- Gram matrix identity for vertically stacked matrices:
`(stackRows B C)ᵀ * stackRows B C = Bᵀ * B + Cᵀ * C`. -/
theorem transpose_stackRows_mul_stackRows {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (stackRows B C)ᵀ * stackRows B C = Bᵀ * B + Cᵀ * C := by
  ext a b
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Matrix.transpose_apply, stackRows_apply, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta,
    Fin.val_natAdd, show ∀ x : Fin p, ¬ m + x.val < m from fun x ↦ by omega,
    add_tsub_cancel_left]

/-- Rank of `stackRows B C` is bounded above by the column count `n`. -/
theorem rank_stackRows_le_right {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : (stackRows B C).rank ≤ n := by
  simpa only [Fintype.card_fin] using (stackRows B C).rank_le_card_width

/-- Rank of `stackRows B C` is bounded above by the total row count `m + p`. -/
theorem rank_stackRows_le_left {m p n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : (stackRows B C).rank ≤ m + p := by
  simpa only [Fintype.card_fin] using (stackRows B C).rank_le_card_height

private lemma padEquiv_symm_inl {b a : ℕ} (hba : b ≤ a) {i : Fin a} (hi : i.val < b) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm i = Sum.inl ⟨i.val, hi⟩ := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
  exact Fin.ext rfl

private lemma padEquiv_symm_inr {b a : ℕ} (hba : b ≤ a) {i : Fin a} (hi : ¬ i.val < b) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm i =
      Sum.inr ⟨i.val - b, by omega⟩ := by
  apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
  exact Fin.ext (by simp; omega)

/-- Pad an `m × k` matrix on the right with `n - k` zero columns to obtain an `m × n` matrix. -/
def padColsZero {m k n : ℕ} (hkn : k ≤ n) (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (M i) 0 ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm j)

/-- Definitional expansion of `Matrix.padColsZero`. -/
theorem padColsZero_def {m k n : ℕ} (hkn : k ≤ n) (M : Matrix (Fin m) (Fin k) ℝ) :
    padColsZero hkn M =
      Matrix.of fun i j ↦
        Sum.elim (M i) 0 ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm j) :=
  rfl

@[simp, grind =]
theorem padColsZero_apply {m k n : ℕ} (hkn : k ≤ n) (M : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin n) :
    padColsZero hkn M i j = if h : j.val < k then M i ⟨j.val, h⟩ else 0 := by
  rw [padColsZero_def, Matrix.of_apply]
  split_ifs with hj
  · rw [padEquiv_symm_inl hkn hj, Sum.elim_inl]
  · rw [padEquiv_symm_inr hkn hj, Sum.elim_inr, Pi.zero_apply]

/-- Left multiplication commutes with right zero-column padding. -/
theorem mul_padColsZero {r m k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin r) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin k) ℝ) :
    A * padColsZero hkn M = padColsZero hkn (A * M) := by
  ext i j
  rw [Matrix.mul_apply, padColsZero_apply]
  split_ifs with hj
  · simp [Matrix.mul_apply, hj]
  · simp [hj]

/-- Pad a square `b × b` matrix on the right with `a - b` zero columns to form a `b × a`
matrix. -/
def padRightZero {a b : ℕ} (hab : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin a) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (M i) 0 ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hab))).symm j)

/-- Definitional expansion of `Matrix.padRightZero`. -/
theorem padRightZero_def {a b : ℕ} (hab : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ) :
    padRightZero hab M =
      Matrix.of fun i j ↦
        Sum.elim (M i) 0 ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hab))).symm j) :=
  rfl

@[simp, grind =]
theorem padRightZero_apply {a b : ℕ} (hab : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ)
    (i : Fin b) (j : Fin a) :
    padRightZero hab M i j = if h : j.val < b then M i ⟨j.val, h⟩ else 0 := by
  rw [padRightZero_def, Matrix.of_apply]
  split_ifs with hj
  · rw [padEquiv_symm_inl hab hj, Sum.elim_inl]
  · rw [padEquiv_symm_inr hab hj, Sum.elim_inr, Pi.zero_apply]

/-- Left multiplication by a `b × b` matrix commutes with `padRightZero`. -/
theorem mul_padRightZero {a b : ℕ} (hab : b ≤ a) (A M : Matrix (Fin b) (Fin b) ℝ) :
    A * padRightZero hab M = padRightZero hab (A * M) := by
  ext i j
  rw [Matrix.mul_apply, padRightZero_apply]
  split_ifs with hj
  · simp [Matrix.mul_apply, hj]
  · simp [hj]

/-- Left multiplication of `padRightZero hab M` by a rectangular `m × b` matrix `A` yields
`padColsZero hab (A * M)`. -/
theorem mul_padRightZero_eq_padColsZero {m a b : ℕ} (hab : b ≤ a)
    (A : Matrix (Fin m) (Fin b) ℝ) (M : Matrix (Fin b) (Fin b) ℝ) :
    A * padRightZero hab M = padColsZero hab (A * M) := by
  ext i j
  rw [Matrix.mul_apply, padColsZero_apply]
  split_ifs with hj
  · simp [Matrix.mul_apply, hj]
  · simp [hj]

/-- Block-diagonal extension `diag(M, I_{a - b})` of a `b × b` matrix `M` to an `a × a` matrix
when `b ≤ a`. -/
def fromBlocksPad {b a : ℕ} (hba : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin a) (Fin a) ℝ :=
  (Matrix.fromBlocks M (0 : Matrix (Fin b) (Fin (a - b)) ℝ) 0
    (1 : Matrix (Fin (a - b)) (Fin (a - b)) ℝ)).submatrix
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm

/-- Definitional expansion of `Matrix.fromBlocksPad`. -/
theorem fromBlocksPad_def {b a : ℕ} (hba : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ) :
    fromBlocksPad hba M =
      (Matrix.fromBlocks M (0 : Matrix (Fin b) (Fin (a - b)) ℝ) 0
        (1 : Matrix (Fin (a - b)) (Fin (a - b)) ℝ)).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm :=
  rfl

@[simp, grind =]
theorem fromBlocksPad_apply {b a : ℕ} (hba : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin a) :
    fromBlocksPad hba M i j =
      if hi : i.val < b then
        if hj : j.val < b then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if i = j then 1 else 0 := by
  rw [fromBlocksPad_def, Matrix.submatrix_apply]
  by_cases hi : i.val < b <;> by_cases hj : j.val < b
  · rw [padEquiv_symm_inl hba hi, padEquiv_symm_inl hba hj, Matrix.fromBlocks_apply₁₁]
    simp [hi, hj]
  · rw [padEquiv_symm_inl hba hi, padEquiv_symm_inr hba hj, Matrix.fromBlocks_apply₁₂]
    simp [hi, hj]
  · rw [padEquiv_symm_inr hba hi, padEquiv_symm_inl hba hj, Matrix.fromBlocks_apply₂₁]
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hne]
  · rw [padEquiv_symm_inr hba hi, padEquiv_symm_inr hba hj, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · have hne : (⟨i.val - b, by omega⟩ : Fin (a - b)) ≠ ⟨j.val - b, by omega⟩ := fun h ↦
        hij (Fin.ext (by have hval := Fin.mk.inj h; omega))
      simp [hi, hij, hne]

@[simp, grind =]
theorem fromBlocksPad_one {b a : ℕ} (hba : b ≤ a) :
    fromBlocksPad hba (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  ext i j
  rw [fromBlocksPad_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < b <;> simp [hi]
  · by_cases hi : i.val < b <;> by_cases hj : j.val < b
    · have hne : (⟨i.val, hi⟩ : Fin b) ≠ ⟨j.val, hj⟩ :=
        fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin b → ℕ) h))
      simp [hi, hj, hij, hne]
    · simp [hi, hj, hij]
    · simp [hi, hij]
    · simp [hi, hij]

/-- `fromBlocksPad` is multiplicative: `diag(M, I) * diag(N, I) = diag(M * N, I)`. -/
theorem fromBlocksPad_mul {b a : ℕ} (hba : b ≤ a) (M N : Matrix (Fin b) (Fin b) ℝ) :
    fromBlocksPad hba M * fromBlocksPad hba N = fromBlocksPad hba (M * N) := by
  rw [fromBlocksPad_def, fromBlocksPad_def, fromBlocksPad_def,
    Matrix.submatrix_mul_equiv _ _ _
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))).symm,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

/-- Transposing commutes with `fromBlocksPad`. -/
theorem fromBlocksPad_transpose {b a : ℕ} (hba : b ≤ a) (M : Matrix (Fin b) (Fin b) ℝ) :
    (fromBlocksPad hba M)ᵀ = fromBlocksPad hba Mᵀ := by
  rw [fromBlocksPad_def, fromBlocksPad_def, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_one]
  simp only [Matrix.transpose_zero]

/-- `fromBlocksPad hba M` is a unit if and only if `M` is a unit. -/
theorem isUnit_fromBlocksPad {b a : ℕ} (hba : b ≤ a) {M : Matrix (Fin b) (Fin b) ℝ} :
    IsUnit (fromBlocksPad hba M) ↔ IsUnit M := by
  let e : Fin b ⊕ Fin (a - b) ≃ Fin a :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hba))
  have hsub_fromBlocks : (fromBlocksPad hba M).submatrix e e =
      Matrix.fromBlocks M (0 : Matrix (Fin b) (Fin (a - b)) ℝ) 0
        (1 : Matrix (Fin (a - b)) (Fin (a - b)) ℝ) := by
    rw [fromBlocksPad_def, Matrix.submatrix_submatrix]
    ext (i | i) (j | j) <;> simp [e]
  constructor
  · rintro ⟨u, hu⟩
    let Ublk : Matrix (Fin b ⊕ Fin (a - b)) (Fin b ⊕ Fin (a - b)) ℝ :=
      (↑u⁻¹ : Matrix (Fin a) (Fin a) ℝ).submatrix e e
    have hmul₁ :
        Matrix.fromBlocks M (0 : Matrix (Fin b) (Fin (a - b)) ℝ) 0
            (1 : Matrix (Fin (a - b)) (Fin (a - b)) ℝ) * Ublk = 1 := by
      have hsub := congrArg (fun X : Matrix (Fin a) (Fin a) ℝ ↦ X.submatrix e e)
        (hu ▸ u.mul_inv)
      rw [← hsub_fromBlocks, Matrix.submatrix_mul_equiv _ _ e e e]
      simpa only [Matrix.submatrix_one_equiv] using hsub
    have hmul₂ :
        Ublk * Matrix.fromBlocks M (0 : Matrix (Fin b) (Fin (a - b)) ℝ) 0
            (1 : Matrix (Fin (a - b)) (Fin (a - b)) ℝ) = 1 := by
      have hsub := congrArg (fun X : Matrix (Fin a) (Fin a) ℝ ↦ X.submatrix e e)
        (hu ▸ u.inv_mul)
      rw [← hsub_fromBlocks, Matrix.submatrix_mul_equiv _ _ e e e]
      simpa only [Matrix.submatrix_one_equiv] using hsub
    rw [← Matrix.fromBlocks_toBlocks Ublk, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      at hmul₁ hmul₂
    have h₁ := Matrix.fromBlocks_inj.mp hmul₁
    have h₂ := Matrix.fromBlocks_inj.mp hmul₂
    refine ⟨⟨M, Ublk.toBlocks₁₁, ?_, ?_⟩, rfl⟩
    · simpa only [Matrix.zero_mul, add_zero] using h₁.1
    · simpa only [Matrix.mul_zero, add_zero] using h₂.1
  · rintro ⟨u, hu⟩
    refine ⟨⟨fromBlocksPad hba M, fromBlocksPad hba (↑u⁻¹ : Matrix (Fin b) (Fin b) ℝ),
      ?_, ?_⟩, rfl⟩
    · rw [fromBlocksPad_mul, ← hu, Units.mul_inv, fromBlocksPad_one]
    · rw [fromBlocksPad_mul, ← hu, Units.inv_mul, fromBlocksPad_one]

/-- Right-multiplying `padColsZero hkn M` by `fromBlocksPad hkn N` yields
`padColsZero hkn (M * N)`. -/
theorem padColsZero_mul_fromBlocksPad {m k n : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin k) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    padColsZero hkn M * fromBlocksPad hkn N = padColsZero hkn (M * N) := by
  ext i j
  rw [Matrix.mul_apply, padColsZero_apply]
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte, Matrix.mul_apply]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun l : Fin n ↦ l.val < k)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun l hl ↦ ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ _ l₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun l _ ↦ ⟨⟨l.val, lt_of_lt_of_le l.isLt hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩)
        (fun l hl ↦ ?_)
      have hlk : l.val < k := (Finset.mem_filter.mp hl).2
      simp [hlk, hj]
    · intro l _ hl
      have hlk : ¬ l.val < k := by simpa using hl
      simp [hlk]
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlk : l.val < k
    · simp [hlk, hj]
    · simp [hlk]

/-- Right-multiplying `padRightZero hab M` by `fromBlocksPad hab N` yields
`padRightZero hab (M * N)`. -/
theorem padRightZero_mul_fromBlocksPad {a b : ℕ} (hab : b ≤ a)
    (M N : Matrix (Fin b) (Fin b) ℝ) :
    padRightZero hab M * fromBlocksPad hab N = padRightZero hab (M * N) :=
  padColsZero_mul_fromBlocksPad hab M N

end BlockHelpers

/-! ### 2. Block-Diagonal GSVD Factors (`gsvdSigmaB`, `gsvdSigmaC`) -/

section GSVDFactors

/-- First GSVD block-diagonal factor `Σ_B = diag(I_r, diag(β), 0)` of size `m × k`. -/
def gsvdSigmaB (m k r s : ℕ) (β : Fin s → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val ∧ i.val < r then 1
    else if h : r ≤ i.val ∧ i.val = j.val ∧ i.val < r + s then β ⟨i.val - r, by omega⟩
    else 0

/-- Definitional expansion of `Matrix.gsvdSigmaB`. -/
theorem gsvdSigmaB_def (m k r s : ℕ) (β : Fin s → ℝ) :
    gsvdSigmaB m k r s β =
      Matrix.of fun i j ↦
        if i.val = j.val ∧ i.val < r then 1
        else if h : r ≤ i.val ∧ i.val = j.val ∧ i.val < r + s then β ⟨i.val - r, by omega⟩
        else 0 :=
  rfl

@[simp, grind =]
theorem gsvdSigmaB_apply (m k r s : ℕ) (β : Fin s → ℝ) (i : Fin m) (j : Fin k) :
    gsvdSigmaB m k r s β i j =
      if i.val = j.val ∧ i.val < r then 1
      else if h : r ≤ i.val ∧ i.val = j.val ∧ i.val < r + s then β ⟨i.val - r, by omega⟩
      else 0 :=
  rfl

/-- Second GSVD block-diagonal factor `Σ_C = [[O_C, 0, 0], [0, diag(γ), 0], [0, 0, I_{k-r-s}]]`
of size `p × k`. -/
def gsvdSigmaC (p k r s : ℕ) (γ : Fin s → ℝ) : Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : r ≤ j.val ∧ j.val < r + s ∧ i.val + k = j.val + p then γ ⟨j.val - r, by omega⟩
    else if r + s ≤ j.val ∧ j.val < k ∧ i.val + k = j.val + p then 1
    else 0

/-- Definitional expansion of `Matrix.gsvdSigmaC`. -/
theorem gsvdSigmaC_def (p k r s : ℕ) (γ : Fin s → ℝ) :
    gsvdSigmaC p k r s γ =
      Matrix.of fun i j ↦
        if h : r ≤ j.val ∧ j.val < r + s ∧ i.val + k = j.val + p then γ ⟨j.val - r, by omega⟩
        else if r + s ≤ j.val ∧ j.val < k ∧ i.val + k = j.val + p then 1
        else 0 :=
  rfl

@[simp, grind =]
theorem gsvdSigmaC_apply (p k r s : ℕ) (γ : Fin s → ℝ) (i : Fin p) (j : Fin k) :
    gsvdSigmaC p k r s γ i j =
      if h : r ≤ j.val ∧ j.val < r + s ∧ i.val + k = j.val + p then γ ⟨j.val - r, by omega⟩
      else if r + s ≤ j.val ∧ j.val < k ∧ i.val + k = j.val + p then 1
      else 0 :=
  rfl

/-- Gram matrix of `gsvdSigmaB` when `r + s ≤ m`:
`(gsvdSigmaB m k r s β)ᵀ * gsvdSigmaB m k r s β = diag(I_r, diag(β ^ 2), 0)`. -/
theorem gsvdSigmaB_transpose_mul_self {m k r s : ℕ} (hrs_m : r + s ≤ m) (β : Fin s → ℝ) :
    (gsvdSigmaB m k r s β)ᵀ * gsvdSigmaB m k r s β =
      Matrix.diagonal fun j : Fin k ↦
        if hr : j.val < r then 1
        else if h : j.val < r + s then β ⟨j.val - r, by omega⟩ ^ 2
        else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases har : a.val < r
    · simp only [har, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · simp [har]
      · intro i _ hi
        have hne : i.val ≠ a.val := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [har, ↓reduceDIte]
      by_cases has : a.val < r + s
      · simp only [has, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
        · have hge : r ≤ a.val := by omega
          simp [har, has, hge, sq]
        · intro i _ hi
          have hne : i.val ≠ a.val := fun h ↦ hi (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [has, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hia : i.val = a.val
        · have h1 : ¬ i.val < r := by omega
          have h2 : ¬ i.val < r + s := by omega
          simp [h1, h2]
        · simp [hia]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.val = a.val
    · have hib : i.val ≠ b.val := fun h ↦ hab (Fin.ext (hia.symm.trans h))
      simp [hib]
    · simp [hia]

/-- Gram matrix of `gsvdSigmaC` when `k - r ≤ p`:
`(gsvdSigmaC p k r s γ)ᵀ * gsvdSigmaC p k r s γ = diag(0, diag(γ ^ 2), I_{k-r-s})`. -/
theorem gsvdSigmaC_transpose_mul_self {p k r s : ℕ} (hkrp : k - r ≤ p) (γ : Fin s → ℝ) :
    (gsvdSigmaC p k r s γ)ᵀ * gsvdSigmaC p k r s γ =
      Matrix.diagonal fun j : Fin k ↦
        if hr : j.val < r then 0
        else if h : j.val < r + s then γ ⟨j.val - r, by omega⟩ ^ 2
        else 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases har : a.val < r
    · simp only [har, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : ¬ r ≤ a.val := by omega
      have h2 : ¬ r + s ≤ a.val := by omega
      simp [h1, h2]
    · simp only [har, ↓reduceDIte]
      let i₀ : Fin p := ⟨a.val + p - k, by omega⟩
      have hi₀ : i₀.val + k = a.val + p := by simp only [i₀]; omega
      by_cases has : a.val < r + s
      · simp only [has, ↓reduceDIte]
        rw [Finset.sum_eq_single i₀]
        · have hge : r ≤ a.val := by omega
          simp [hge, has, hi₀, sq]
        · intro i _ hi
          have hne : i.val + k ≠ a.val + p := fun h ↦ hi (Fin.ext (by omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [has, ↓reduceDIte]
        rw [Finset.sum_eq_single i₀]
        · have hge : r + s ≤ a.val := by omega
          simp [has, hge, a.isLt, hi₀]
        · intro i _ hi
          have hne : i.val + k ≠ a.val + p := fun h ↦ hi (Fin.ext (by omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.val + k = a.val + p
    · have hib : i.val + k ≠ b.val + p := fun h ↦ hab (Fin.ext (by omega))
      simp [hib]
    · simp [hia]

/-- Orthogonality Gram identity for the GSVD diagonal factors:
`(Σ_B)ᵀ * Σ_B + (Σ_C)ᵀ * Σ_C = 1`. -/
theorem gsvdSigmaB_transpose_mul_self_add_sigmaC {m p k r s : ℕ}
    (hrs_m : r + s ≤ m) (hkrp : k - r ≤ p)
    {β γ : Fin s → ℝ} (hbg : ∀ i, β i ^ 2 + γ i ^ 2 = 1) :
    (gsvdSigmaB m k r s β)ᵀ * gsvdSigmaB m k r s β +
        (gsvdSigmaC p k r s γ)ᵀ * gsvdSigmaC p k r s γ = 1 := by
  ext a b
  rw [Matrix.add_apply, gsvdSigmaB_transpose_mul_self hrs_m, gsvdSigmaC_transpose_mul_self hkrp,
    Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases har : a.val < r
    · simp [har]
    · by_cases has : a.val < r + s
      · simp only [har, ↓reduceDIte, has]
        exact hbg ⟨a.val - r, by omega⟩
      · simp [har, has]
  · simp [hab]

end GSVDFactors

/-! ### 3. Paige–Saunders Generalized Singular Value Decomposition -/

section PaigeSaundersGSVD

private lemma fin_antitone_downset_card_iff {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f)
    {P : ℝ → Prop} [DecidablePred P] (hP : ∀ {x y : ℝ}, P x → x ≤ y → P y) :
    let S := Finset.univ.filter fun i : Fin N ↦ P (f i)
    ∀ i : Fin N, P (f i) ↔ i.val < S.card := by
  intro S i
  have hdown : ∀ a b : Fin N, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hP hb (hf hab)
  by_cases hne : S.Nonempty
  · let M := S.max' hne
    have hS_eq : S = Finset.univ.filter fun x : Fin N ↦ x.val ≤ M.val := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ S.le_max' x hx, fun hx ↦ hdown x M hx (S.max'_mem hne)⟩
    have hcard : S.card = M.val + 1 := by
      rw [hS_eq]
      simpa only [Nat.lt_succ_iff] using
        (Fin.card_filter_val_lt (n := N) (m := M.val + 1)).trans (min_eq_right M.isLt)
    rw [hcard, Nat.lt_succ_iff]
    exact ⟨fun hi ↦ S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hi ↦ (Finset.mem_filter.mp (hdown i M hi (S.max'_mem hne))).2⟩
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hS_empty, Finset.card_empty]
    exact ⟨fun hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hne,
      fun hi ↦ absurd hi (Nat.not_lt_zero _)⟩

private lemma fin_sigma_diag_singularValues {k : ℕ} (s : Fin k → ℝ) (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_anti : Antitone s) (i : Fin k) :
    (toEuclideanLin (Matrix.diagonal s)).singularValues i = s i := by
  let U₀ : Matrix (Fin k) (Fin (min k k)) ℝ :=
    Matrix.of fun a b ↦ if a.val = b.val then 1 else 0
  let s₀ : Fin (min k k) → ℝ := s ∘ Fin.cast (min_self k)
  let D : CompactSVD k k (min k k) := ⟨U₀, s₀, U₀⟩
  have hU₀ : U₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.cast (min_self k) a)]
      · simp [U₀]
      · intro l _ hl
        have hne : l.val ≠ a.val := fun h ↦ hl (Fin.ext (by simpa using h))
        simp [U₀, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hla : l.val = a.val
      · have hlb : l.val ≠ b.val := fun h ↦ hab (Fin.ext (hla.symm.trans h))
        simp [U₀, hlb]
      · simp [U₀, hla]
  have hD : D.IsOrderedThinSVD (Matrix.diagonal s) := by
    refine ⟨⟨hU₀, hU₀, fun j ↦ hs_nonneg _, ?_⟩,
      fun a b hab ↦ hs_anti (show Fin.cast (min_self k) a ≤ Fin.cast (min_self k) b from hab)⟩
    ext a b
    rw [CompactSVD.eval_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.cast (min_self k).symm a)]
      · simp [D, U₀, s₀]
      · intro l _ hl
        have hne : a.val ≠ l.val := fun h ↦ hl (Fin.ext (by simpa using h.symm))
        simp [D, U₀, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hal : a.val = l.val
      · have hbl : b.val ≠ l.val := fun h ↦ hab (Fin.ext (hal.trans h.symm))
        simp [D, U₀, hbl]
      · simp [D, U₀, hal]
  have heq := hD.singularValues_eq (Fin.cast (min_self k).symm i)
  simpa only [D, s₀, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
    using heq.symm

private lemma gsvd_stage1_qr {m n p : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) :
    let K := stackRows B Cᵀ
    let k := K.rank
    ∃ (hk_le_n : k ≤ n)
      (P₁ : Matrix (Fin m) (Fin k) ℝ) (P₂ : Matrix (Fin p) (Fin k) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      k ≤ m + p ∧
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      P₁ᵀ * P₁ + P₂ᵀ * P₂ = 1 ∧
      IsUnit R ∧
      (∀ i : Fin k, (toEuclideanLin R).singularValues i = (toEuclideanLin K).singularValues i) ∧
      B * Q = P₁ * padRightZero hk_le_n R ∧
      Cᵀ * Q = P₂ * padRightZero hk_le_n R := by
  intro K k
  have hk_le_n : k ≤ n := rank_stackRows_le_right B Cᵀ
  have hk_le_mp : k ≤ m + p := rank_stackRows_le_left B Cᵀ
  have hk_le_min : k ≤ min (m + p) n := le_min hk_le_mp hk_le_n
  obtain ⟨D_K, hD_K⟩ := exists_fullSVD K
  rcases hD_K with ⟨hP_mem, hQ_mem, hσ_nonneg, hσ_anti, hK_eval⟩
  let P := D_K.U
  let Q := D_K.V
  let σ := D_K.s
  have hD_K_full : D_K.IsFullSVD K := ⟨hP_mem, hQ_mem, hσ_nonneg, hσ_anti, hK_eval⟩
  have hσ_pos_iff : ∀ i : Fin (min (m + p) n), 0 < σ i ↔ i.val < k :=
    fun i ↦ hD_K_full.toOrderedThinSVD.singularValues_pos_iff_lt_rank i
  let σ_k : Fin k → ℝ := fun i ↦ σ ⟨i.val, lt_of_lt_of_le i.isLt hk_le_min⟩
  have hσ_k_pos : ∀ i : Fin k, 0 < σ_k i :=
    fun i ↦ (hσ_pos_iff ⟨i.val, lt_of_lt_of_le i.isLt hk_le_min⟩).mpr i.isLt
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal σ_k
  have hR_unit : IsUnit R := by
    refine ⟨⟨R, Matrix.diagonal (fun i ↦ (σ_k i)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      exact mul_inv_cancel₀ (hσ_k_pos _).ne'
    · rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      exact inv_mul_cancel₀ (hσ_k_pos _).ne'
  have hR_sv : ∀ i : Fin k,
      (toEuclideanLin R).singularValues i = (toEuclideanLin K).singularValues i := fun i ↦ by
    rw [fin_sigma_diag_singularValues σ_k (fun j ↦ (hσ_k_pos j).le) (fun _ _ h ↦ hσ_anti h) i]
    exact hD_K_full.singularValues_eq ⟨i.val, lt_of_lt_of_le i.isLt hk_le_min⟩
  let P₁ : Matrix (Fin m) (Fin k) ℝ := P.submatrix (Fin.castAdd p) (Fin.castLE hk_le_mp)
  let P₂ : Matrix (Fin p) (Fin k) ℝ := P.submatrix (Fin.natAdd m) (Fin.castLE hk_le_mp)
  have hstackP : stackRows P₁ P₂ = P.submatrix id (Fin.castLE hk_le_mp) := by
    ext i j
    rw [stackRows_apply, Matrix.submatrix_apply, id_eq]
    split_ifs with hi
    · rfl
    · simp only [P₂, Matrix.submatrix_apply]
      congr 2; ext; simp only [Fin.val_natAdd]; omega
  have hP_gram : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + p)) ℝ).mp hP_mem
  have hP₁₂_gram : P₁ᵀ * P₁ + P₂ᵀ * P₂ = 1 := by
    rw [← transpose_stackRows_mul_stackRows, hstackP]
    ext a b
    have hab := congrFun (congrFun hP_gram (Fin.castLE hk_le_mp a)) (Fin.castLE hk_le_mp b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hk_le_mp).eq_iff] using hab
  have hQ_gram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ_mem
  have hKQ_eq : K * Q = stackRows P₁ P₂ * padRightZero hk_le_n R := by
    have hKQ₁ : K * Q = P * D_K.sigmaMatrix := by
      rw [hK_eval, FullSVD.eval_def, Matrix.mul_assoc, Matrix.mul_assoc, hQ_gram, Matrix.mul_one]
    rw [hKQ₁, hstackP]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hjk : j.val < k
    · rw [Finset.sum_eq_single ⟨j.val, lt_of_lt_of_le hjk hk_le_mp⟩]
      · rw [Finset.sum_eq_single ⟨j.val, hjk⟩]
        · simp only [FullSVD.sigmaMatrix_apply, Matrix.submatrix_apply, id_eq, Fin.castLE_mk,
            padRightZero_apply, R, Matrix.diagonal_apply_eq, hjk, ↓reduceDIte]
          rfl
        · intro l _ hl; simp [R, hjk, hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        have hne : l.val ≠ j.val := fun h ↦ hl (Fin.ext h)
        simp [FullSVD.sigmaMatrix_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro l _; simp [padRightZero_apply, hjk]
      · intro l _
        by_cases hlj : l.val = j.val
        · have hl_not_lt : ¬ l.val < k := fun h ↦ hjk (hlj ▸ h)
          have hσ_zero : σ ⟨l.val, Nat.lt_min.2 ⟨l.isLt, hlj ▸ j.isLt⟩⟩ = 0 := by
            have hle := hσ_nonneg ⟨l.val, Nat.lt_min.2 ⟨l.isLt, hlj ▸ j.isLt⟩⟩
            have hnotpos : ¬ 0 < σ ⟨l.val, Nat.lt_min.2 ⟨l.isLt, hlj ▸ j.isLt⟩⟩ :=
              mt (hσ_pos_iff _).mp hl_not_lt
            linarith
          have hσ_eq : D_K.s ⟨j.val, Nat.lt_min.2 ⟨hlj ▸ l.isLt, j.isLt⟩⟩ = 0 := by
            convert hσ_zero using 2; exact Fin.ext hlj.symm
          simp [FullSVD.sigmaMatrix_apply, hlj, hσ_eq]
        · simp [FullSVD.sigmaMatrix_apply, hlj]
  have hBC_eq : B * Q = P₁ * padRightZero hk_le_n R ∧ Cᵀ * Q = P₂ * padRightZero hk_le_n R := by
    rw [← stackRows_eq_iff, ← stackRows_mul, ← stackRows_mul]
    exact hKQ_eq
  exact ⟨hk_le_n, P₁, P₂, Q, R, hk_le_mp, hQ_mem, hP₁₂_gram, hR_unit, hR_sv, hBC_eq.1, hBC_eq.2⟩

private lemma gsvd_stage2_V {p k r s : ℕ} (P₂' : Matrix (Fin p) (Fin k) ℝ)
    (d : Fin k → ℝ) (γ : Fin s → ℝ) (hrs_k : r + s ≤ k)
    (hP₂'_gram : P₂'ᵀ * P₂' = Matrix.diagonal fun j ↦ 1 - d j)
    (h_d_r : ∀ j : Fin k, j.val < r → d j = 1)
    (h_d_s : ∀ a : Fin (k - r), ∀ has : a.val < s, 1 - d ⟨r + a.val, by omega⟩ = γ ⟨a.val, has⟩ ^ 2)
    (h_d_tail : ∀ a : Fin (k - r), ¬ a.val < s → d ⟨r + a.val, by omega⟩ = 0)
    (hγ_pos : ∀ i : Fin s, 0 < γ i) :
    ∃ V : Matrix (Fin p) (Fin p) ℝ,
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      k - r ≤ p ∧
      Vᵀ * P₂' = gsvdSigmaC p k r s γ := by
  let scale : Fin (k - r) → ℝ := fun a ↦ if h : a.val < s then γ ⟨a.val, h⟩ else 1
  have hscale_pos : ∀ a : Fin (k - r), 0 < scale a := fun a ↦ by
    dsimp [scale]; split_ifs with h
    · exact hγ_pos ⟨a.val, h⟩
    · exact zero_lt_one
  have hscale_sq : ∀ a : Fin (k - r), scale a ^ 2 = 1 - d ⟨r + a.val, by omega⟩ := fun a ↦ by
    dsimp only [scale]; split_ifs with has
    · exact (h_d_s a has).symm
    · rw [h_d_tail a has]; norm_num
  let V₂ : Matrix (Fin p) (Fin (k - r)) ℝ :=
    Matrix.of fun i a ↦ (scale a)⁻¹ * P₂' i ⟨r + a.val, by omega⟩
  have hV₂_orth : V₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : (∑ i : Fin p, V₂ᵀ a i * V₂ i b) =
        (scale a)⁻¹ * (scale b)⁻¹ *
          (P₂'ᵀ * P₂') ⟨r + a.val, by omega⟩ ⟨r + b.val, by omega⟩ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, V₂, Matrix.of_apply]; ring
    rw [hmul, hP₂'_gram, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, ← hscale_sq a]
      have hne : scale a ≠ 0 := (hscale_pos a).ne'
      field_simp [hne]
    · have hne : (⟨r + a.val, by omega⟩ : Fin k) ≠ ⟨r + b.val, by omega⟩ :=
        fun h ↦ hab (Fin.ext (by simpa [Fin.ext_iff] using h))
      simp [hab, hne]
  have hkrp : k - r ≤ p := hV₂_orth.le_of_fin
  obtain ⟨V_perp, hVp_orth, hV₂p_orth, _⟩ := exists_isOrthonormalCols_compl hV₂_orth
  have hVp_gram : V_perpᵀ * V_perp = 1 := Matrix.isOrthonormalCols_iff.mp hVp_orth
  have hV₂_gram : V₂ᵀ * V₂ = 1 := Matrix.isOrthonormalCols_iff.mp hV₂_orth
  have hVp₂_orth : V_perpᵀ * V₂ = 0 := by
    have ht := congrArg Matrix.transpose hV₂p_orth
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht
  let p₀ := p - (k - r)
  let V : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
    if h : j.val < p₀ then V_perp i ⟨j.val, h⟩ else V₂ i ⟨j.val - p₀, by omega⟩
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a.val < p₀ <;> by_cases hb : b.val < p₀
    · have hsum : (∑ i : Fin p, Vᵀ a i * V i b) = (V_perpᵀ * V_perp) ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [V, ha, hb]
      rw [hsum, hVp_gram, Matrix.one_apply]; simp [Fin.ext_iff]
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      have hsum : (∑ i : Fin p, Vᵀ a i * V i b) =
          (V_perpᵀ * V₂) ⟨a.val, ha⟩ ⟨b.val - p₀, by omega⟩ := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [V, ha, hb]
      rw [hsum, hVp₂_orth, Matrix.zero_apply]; simp [hne]
    · have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
      have hsum : (∑ i : Fin p, Vᵀ a i * V i b) =
          (V₂ᵀ * V_perp) ⟨a.val - p₀, by omega⟩ ⟨b.val, hb⟩ := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [V, ha, hb]
      rw [hsum, hV₂p_orth, Matrix.zero_apply]; simp [hne]
    · have hsum : (∑ i : Fin p, Vᵀ a i * V i b) =
          (V₂ᵀ * V₂) ⟨a.val - p₀, by omega⟩ ⟨b.val - p₀, by omega⟩ := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [V, ha, hb]
      rw [hsum, hV₂_gram, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.val - p₀, by omega⟩ : Fin (k - r)) ≠ ⟨b.val - p₀, by omega⟩ :=
          fun h ↦ hab (Fin.ext (by have h1 := congrArg Fin.val h; dsimp at h1; omega))
        simp [hab, hne]
  have hVP₂' : Vᵀ * P₂' = gsvdSigmaC p k r s γ := by
    ext i j
    rw [Matrix.mul_apply, gsvdSigmaC_apply]
    by_cases hjr : j.val < r
    · have hcol_sq : ∑ l : Fin p, P₂' l j ^ 2 = 0 := by
        have hjj := congrFun (congrFun hP₂'_gram j) j
        rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, h_d_r j hjr, sub_self] at hjj
        simpa only [Matrix.transpose_apply, ← sq] using hjj
      have hcol_zero : ∀ l : Fin p, P₂' l j = 0 := fun l ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg (P₂' a j))).mp
          hcol_sq l (Finset.mem_univ l))
      have h1 : ¬ (r ≤ j.val ∧ j.val < r + s ∧ i.val + k = j.val + p) := fun h ↦ by omega
      have h2 : ¬ (r + s ≤ j.val ∧ j.val < k ∧ i.val + k = j.val + p) := fun h ↦ by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hcol_zero l]
    · let a : Fin (k - r) := ⟨j.val - r, by omega⟩
      have hP₂'_col : ∀ l : Fin p, P₂' l j = scale a * V₂ l a := fun l ↦ by
        have hj_eq : (⟨r + a.val, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [a]; omega)
        simp only [V₂, Matrix.of_apply, hj_eq]
        have hne : scale a ≠ 0 := (hscale_pos a).ne'
        field_simp [hne]
      have hsum_eq :
          (∑ l : Fin p, Vᵀ i l * P₂' l j) = scale a * ∑ l : Fin p, V l i * V₂ l a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.transpose_apply, hP₂'_col l]; ring
      rw [hsum_eq]
      by_cases hip : i.val < p₀
      · have hne : i.val + k ≠ j.val + p := by omega
        have hsum0 : ∑ l : Fin p, V l i * V₂ l a = 0 := by
          have h := congrFun (congrFun hVp₂_orth ⟨i.val, hip⟩) a
          rw [Matrix.mul_apply, Matrix.zero_apply] at h
          convert h using 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [V, hip]
        simp [hsum0, hne]
      · have hsum_V₂ :
            (∑ l : Fin p, V l i * V₂ l a) = (V₂ᵀ * V₂) ⟨i.val - p₀, by omega⟩ a := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [V, hip]
        rw [hsum_V₂, hV₂_gram, Matrix.one_apply]
        by_cases heq : i.val + k = j.val + p
        · have ha_eq : (⟨i.val - p₀, by omega⟩ : Fin (k - r)) = a :=
            Fin.ext (by dsimp [a, p₀]; omega)
          simp only [ha_eq, ↓reduceIte, mul_one]
          by_cases hjs : j.val < r + s
          · have hge : r ≤ j.val := by omega
            have has : a.val < s := by dsimp [a]; omega
            simp only [hge, hjs, heq, and_self, ↓reduceDIte, scale, has]; rfl
          · have hge : r + s ≤ j.val := by omega
            have has : ¬ a.val < s := by dsimp [a]; omega
            simp [hjs, hge, j.isLt, heq, scale, has]
        · have ha_ne : (⟨i.val - p₀, by omega⟩ : Fin (k - r)) ≠ a := fun h ↦
            heq (by have hval := congrArg Fin.val h; dsimp [a, p₀] at hval; omega)
          simp [ha_ne, heq]
  exact ⟨V, hV_mem, hkrp, hVP₂'⟩

private lemma gsvd_stage2_csd {m p k : ℕ} (P₁ : Matrix (Fin m) (Fin k) ℝ)
    (P₂ : Matrix (Fin p) (Fin k) ℝ) (hP₁₂ : P₁ᵀ * P₁ + P₂ᵀ * P₂ = 1) :
    ∃ (r s : ℕ) (β γ : Fin s → ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
      (W : Matrix (Fin k) (Fin k) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      W ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      r + s ≤ k ∧ r + s ≤ m ∧ k - r ≤ p ∧
      (∀ i : Fin s, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      Antitone β ∧ Monotone γ ∧
      Uᵀ * P₁ * W = gsvdSigmaB m k r s β ∧
      Vᵀ * P₂ * W = gsvdSigmaC p k r s γ := by
  obtain ⟨D₁, hD₁⟩ := exists_fullSVD P₁
  rcases hD₁ with ⟨hU_mem, hW_mem, hc_nonneg, hc_anti, hP₁_eval⟩
  let U := D₁.U; let W := D₁.V; let c := D₁.s
  have hU_mul_t : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU_mem
  have hU_t_mul : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU_mem
  have hW_t_mul : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hW_mem
  have hUDW : Uᵀ * P₁ * W = D₁.sigmaMatrix := by
    rw [hP₁_eval, FullSVD.eval_def]
    calc
      Uᵀ * (U * D₁.sigmaMatrix * Wᵀ) * W = (Uᵀ * U) * D₁.sigmaMatrix * (Wᵀ * W) := by
        simp only [Matrix.mul_assoc]
      _ = D₁.sigmaMatrix := by rw [hU_t_mul, hW_t_mul, Matrix.one_mul, Matrix.mul_one]
  let P₂' : Matrix (Fin p) (Fin k) ℝ := P₂ * W
  have hD₁_P₂'_gram : D₁.sigmaMatrixᵀ * D₁.sigmaMatrix + P₂'ᵀ * P₂' = 1 := by
    calc
      D₁.sigmaMatrixᵀ * D₁.sigmaMatrix + P₂'ᵀ * P₂'
          = (Uᵀ * P₁ * W)ᵀ * (Uᵀ * P₁ * W) + (P₂ * W)ᵀ * (P₂ * W) := by rw [hUDW]
      _ = Wᵀ * (P₁ᵀ * (U * Uᵀ) * P₁ + P₂ᵀ * P₂) * W := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            Matrix.mul_add, Matrix.add_mul]
      _ = Wᵀ * (P₁ᵀ * P₁ + P₂ᵀ * P₂) * W := by rw [hU_mul_t, Matrix.mul_one]
      _ = 1 := by rw [hP₁₂, Matrix.mul_one, hW_t_mul]
  let d : Fin k → ℝ := fun j ↦ if hj : j.val < min m k then c ⟨j.val, hj⟩ ^ 2 else 0
  have hD₁_gram : D₁.sigmaMatrixᵀ * D₁.sigmaMatrix = Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      dsimp only [d]
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le ha (min_le_left _ _)⟩]
        · simp [FullSVD.sigmaMatrix_apply, sq, c]
        · intro i _ hi
          have hne : i.val ≠ a.val := fun h ↦ hi (Fin.ext h)
          simp [FullSVD.sigmaMatrix_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : i.val ≠ a.val := fun h ↦ ha (Nat.lt_min.2 ⟨h ▸ i.isLt, a.isLt⟩)
        simp [FullSVD.sigmaMatrix_apply, hne]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i.val = a.val
      · have hib : i.val ≠ b.val := fun h ↦ hab (Fin.ext (hia.symm.trans h))
        simp [FullSVD.sigmaMatrix_apply, hib]
      · simp [FullSVD.sigmaMatrix_apply, hia]
  have hP₂'_gram : P₂'ᵀ * P₂' = Matrix.diagonal fun j ↦ 1 - d j := by
    have h := congrArg (· - Matrix.diagonal d) hD₁_P₂'_gram
    rw [hD₁_gram, add_sub_cancel_left] at h
    rw [h, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hd_le_one : ∀ j : Fin k, d j ≤ 1 := fun j ↦ by
    have hjj := congrFun (congrFun hP₂'_gram j) j
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at hjj
    have hsum_nonneg : 0 ≤ ∑ i : Fin p, P₂'ᵀ j i * P₂' i j :=
      Finset.sum_nonneg fun i _ ↦ by rw [Matrix.transpose_apply, ← sq]; exact sq_nonneg _
    linarith
  have hc_le_one : ∀ i : Fin (min m k), c i ≤ 1 := fun i ↦ by
    have hd := hd_le_one ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m k)⟩
    have hsq : c i ^ 2 ≤ 1 := by dsimp only [d] at hd; simpa [i.isLt] using hd
    nlinarith [hc_nonneg i]
  let S₁ := Finset.univ.filter fun i : Fin (min m k) ↦ (1 : ℝ) ≤ c i
  let S₂ := Finset.univ.filter fun i : Fin (min m k) ↦ (0 : ℝ) < c i
  let r := S₁.card; let t := S₂.card
  have hr_iff : ∀ i : Fin (min m k), 1 ≤ c i ↔ i.val < r :=
    fin_antitone_downset_card_iff hc_anti (fun {x y : ℝ} hxy hyz ↦ hxy.trans hyz)
  have ht_iff : ∀ i : Fin (min m k), 0 < c i ↔ i.val < t :=
    fin_antitone_downset_card_iff hc_anti (fun {x y : ℝ} hxy hyz ↦ lt_of_lt_of_le hxy hyz)
  have hrt : r ≤ t := Finset.card_le_card fun i hi ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  have ht_le : t ≤ min m k := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S₂
  let s := t - r
  have hrs_eq_t : r + s = t := Nat.add_sub_of_le hrt
  have hrs_le_min : r + s ≤ min m k := hrs_eq_t ▸ ht_le
  have hrs_le_m : r + s ≤ m := le_trans hrs_le_min (min_le_left m k)
  have hrs_le_k : r + s ≤ k := le_trans hrs_le_min (min_le_right m k)
  have hc_one_iff : ∀ i : Fin (min m k), c i = 1 ↔ i.val < r := fun i ↦
    ⟨fun h ↦ (hr_iff i).mp (le_of_eq h.symm), fun h ↦ le_antisymm (hc_le_one i) ((hr_iff i).mpr h)⟩
  have hc_zero_iff : ∀ i : Fin (min m k), c i = 0 ↔ r + s ≤ i.val := fun i ↦ by
    rw [hrs_eq_t, ← not_lt, ← ht_iff i]
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) (hc_nonneg i)⟩
  let β : Fin s → ℝ := fun i ↦ c ⟨r + i.val, lt_of_lt_of_le (by omega) hrs_le_min⟩
  let γ : Fin s → ℝ := fun i ↦ Real.sqrt (1 - β i ^ 2)
  have hβ_bounds : ∀ i : Fin s, 0 < β i ∧ β i < 1 := fun i ↦ by
    have hpos : 0 < β i := (ht_iff _).mpr (by dsimp; omega)
    have hlt : β i < 1 := lt_of_le_of_ne (hc_le_one _) fun h ↦ by
      have := (hc_one_iff _).mp h; dsimp at this; omega
    exact ⟨hpos, hlt⟩
  have hbg_sq : ∀ i : Fin s, β i ^ 2 + γ i ^ 2 = 1 := fun i ↦ by
    have h1 : 0 ≤ 1 - β i ^ 2 := by nlinarith [(hβ_bounds i).1, (hβ_bounds i).2]
    dsimp [γ]; rw [Real.sq_sqrt h1]; ring
  have hγ_bounds : ∀ i : Fin s, 0 < γ i ∧ γ i < 1 := fun i ↦ by
    have hpos : 0 < γ i := Real.sqrt_pos.mpr (by nlinarith [(hβ_bounds i).1, (hβ_bounds i).2])
    have hlt : γ i < 1 := by
      have hsq : γ i ^ 2 < 1 := by nlinarith [hbg_sq i, (hβ_bounds i).1]
      nlinarith
    exact ⟨hpos, hlt⟩
  have hβ_anti : Antitone β := fun a b hab ↦
    hc_anti (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) r))
  have hγ_mono : Monotone γ := fun a b hab ↦ by
    apply Real.sqrt_le_sqrt
    have hba : β b ≤ β a := hβ_anti hab
    nlinarith [(hβ_bounds a).1, (hβ_bounds b).1]
  have hUPW : Uᵀ * P₁ * W = gsvdSigmaB m k r s β := by
    rw [hUDW]
    ext i j
    simp only [FullSVD.sigmaMatrix_apply, gsvdSigmaB_apply]
    by_cases hij : i.val = j.val
    · have himk : i.val < min m k := Nat.lt_min.2 ⟨i.isLt, hij ▸ j.isLt⟩
      by_cases hir : i.val < r
      · simp only [← hij, hir, and_self, ↓reduceDIte, ↓reduceIte]
        exact (hc_one_iff ⟨i.val, himk⟩).mpr hir
      · by_cases his : i.val < r + s
        · have hge : r ≤ i.val := by omega
          simp only [← hij, hir, and_false, ↓reduceDIte, ↓reduceIte, hge, his, and_self]
          exact congrArg c (Fin.ext (by dsimp [β]; omega))
        · simp only [← hij, hir, and_false, ↓reduceDIte, ↓reduceIte, his]
          exact (hc_zero_iff ⟨i.val, himk⟩).mpr (Nat.le_of_not_lt his)
    · simp [hij]
  obtain ⟨V, hV_mem, hkrp, hVP₂'⟩ := gsvd_stage2_V P₂' d γ hrs_le_k hP₂'_gram
    (fun j hjr ↦ by
      have hj_min : j.val < min m k :=
        Nat.lt_min.2 ⟨lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r s) hrs_le_m), j.isLt⟩
      simp only [d, hj_min, ↓reduceDIte, (hc_one_iff ⟨j.val, hj_min⟩).mpr hjr, one_pow])
    (fun a has ↦ by
      have hmin : r + a.val < min m k := lt_of_lt_of_le (by omega) hrs_le_min
      have hβ_eq : c ⟨r + a.val, hmin⟩ = β ⟨a.val, has⟩ := rfl
      dsimp only [d]; simp only [hmin, ↓reduceDIte, hβ_eq]
      linarith [hbg_sq ⟨a.val, has⟩])
    (fun a has ↦ by
      dsimp only [d]; split_ifs with hmin
      · have hc0 : c ⟨r + a.val, hmin⟩ = 0 :=
          (hc_zero_iff ⟨r + a.val, hmin⟩).mpr (by change r + s ≤ r + a.val; omega)
        simp [hc0]
      · rfl)
    (fun i ↦ (hγ_bounds i).1)
  have hVPW : Vᵀ * P₂ * W = gsvdSigmaC p k r s γ := by
    rw [Matrix.mul_assoc]; exact hVP₂'
  exact ⟨r, s, β, γ, U, V, W, hU_mem, hV_mem, hW_mem, hrs_le_k, hrs_le_m, hkrp,
    fun i ↦ ⟨(hβ_bounds i).1, (hβ_bounds i).2, (hγ_bounds i).1, (hγ_bounds i).2, hbg_sq i⟩,
    hβ_anti, hγ_mono, hUPW, hVPW⟩

/-- **Paige–Saunders Generalized Singular Value Decomposition**: for any
`B : Matrix (Fin m) (Fin n) ℝ` and `C : Matrix (Fin n) (Fin p) ℝ`, setting
`K = stackRows B Cᵀ` and `k = K.rank`, there exist partition sizes `r, s`, weights
`β, γ : Fin s → ℝ`, orthogonal matrices `U, V, W, Q`, and a nonsingular `k × k` matrix `R` with
the same singular values as the `k` nonzero singular values of `K` such that
`Uᵀ * B * Q = Σ_B * [Wᵀ * R, 0]` and `Vᵀ * Cᵀ * Q = Σ_C * [Wᵀ * R, 0]`. -/
theorem exists_paigeSaundersGSVD {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin p) ℝ) :
    let K := stackRows B Cᵀ
    let k := K.rank
    ∃ (hk_le_n : k ≤ n) (r s : ℕ) (β γ : Fin s → ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
      (W : Matrix (Fin k) (Fin k) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
      (R : Matrix (Fin k) (Fin k) ℝ),
      k ≤ m + p ∧
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      W ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      r + s ≤ k ∧ r + s ≤ m ∧ k - r ≤ p ∧
      IsUnit R ∧
      (∀ i : Fin k, (toEuclideanLin R).singularValues i = (toEuclideanLin K).singularValues i) ∧
      (∀ i : Fin s, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      Antitone β ∧ Monotone γ ∧
      Uᵀ * B * Q = gsvdSigmaB m k r s β * padRightZero hk_le_n (Wᵀ * R) ∧
      Vᵀ * Cᵀ * Q = gsvdSigmaC p k r s γ * padRightZero hk_le_n (Wᵀ * R) := by
  intro K k
  obtain ⟨hk_le_n, P₁, P₂, Q, R, hk_le_mp, hQ_mem, hP₁₂, hR_unit, hR_sv, hBQ, hCQ⟩ :=
    gsvd_stage1_qr B C
  obtain ⟨r, s, β, γ, U, V, W, hU_mem, hV_mem, hW_mem, hrs_le_k, hrs_le_m, hkrp, hbg,
    hβ_anti, hγ_mono, hUPW, hVPW⟩ := gsvd_stage2_csd P₁ P₂ hP₁₂
  have hW_mul_t : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hW_mem
  have hB_final : Uᵀ * B * Q = gsvdSigmaB m k r s β * padRightZero hk_le_n (Wᵀ * R) := by
    calc
      Uᵀ * B * Q = Uᵀ * (B * Q) := Matrix.mul_assoc Uᵀ B Q
      _ = Uᵀ * (P₁ * padRightZero hk_le_n R) := by rw [hBQ]
      _ = (Uᵀ * P₁ * (W * Wᵀ)) * padRightZero hk_le_n R := by
          rw [hW_mul_t, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Uᵀ * P₁ * W) * (Wᵀ * padRightZero hk_le_n R) := by simp only [Matrix.mul_assoc]
      _ = gsvdSigmaB m k r s β * padRightZero hk_le_n (Wᵀ * R) := by
          rw [hUPW, mul_padRightZero]
  have hC_final : Vᵀ * Cᵀ * Q = gsvdSigmaC p k r s γ * padRightZero hk_le_n (Wᵀ * R) := by
    calc
      Vᵀ * Cᵀ * Q = Vᵀ * (Cᵀ * Q) := Matrix.mul_assoc Vᵀ Cᵀ Q
      _ = Vᵀ * (P₂ * padRightZero hk_le_n R) := by rw [hCQ]
      _ = (Vᵀ * P₂ * (W * Wᵀ)) * padRightZero hk_le_n R := by
          rw [hW_mul_t, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Vᵀ * P₂ * W) * (Wᵀ * padRightZero hk_le_n R) := by simp only [Matrix.mul_assoc]
      _ = gsvdSigmaC p k r s γ * padRightZero hk_le_n (Wᵀ * R) := by
          rw [hVPW, mul_padRightZero]
  exact ⟨hk_le_n, r, s, β, γ, U, V, W, Q, R, hk_le_mp,
    hU_mem, hV_mem, hW_mem, hQ_mem, hrs_le_k, hrs_le_m, hkrp, hR_unit, hR_sv,
    hbg, hβ_anti, hγ_mono, hB_final, hC_final⟩

/-- Invertible equivalence transformation `M = Q * fromBlocksPad hk_le_n (R⁻¹ * W)` turning a
Paige–Saunders GSVD into `Uᵀ * B * M = [Σ_B, 0]` and `Vᵀ * Cᵀ * M = [Σ_C, 0]`. -/
theorem paigeSaundersGSVD_equivM_of {m n p k r s : ℕ} (hk_le_n : k ≤ n)
    {B : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin n) (Fin p) ℝ}
    {β γ : Fin s → ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {W : Matrix (Fin k) (Fin k) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hR : IsUnit R)
    (hB : Uᵀ * B * Q = gsvdSigmaB m k r s β * padRightZero hk_le_n (Wᵀ * R))
    (hC : Vᵀ * Cᵀ * Q = gsvdSigmaC p k r s γ * padRightZero hk_le_n (Wᵀ * R)) :
    let M := Q * fromBlocksPad hk_le_n (R⁻¹ * W)
    IsUnit M ∧
      Uᵀ * B * M = padColsZero hk_le_n (gsvdSigmaB m k r s β) ∧
      Vᵀ * Cᵀ * M = padColsZero hk_le_n (gsvdSigmaC p k r s γ) := by
  intro M
  have hQ_unit : IsUnit Q :=
    ⟨⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ⟩, rfl⟩
  have hW_unit : IsUnit W :=
    ⟨⟨W, Wᵀ, (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hW,
      (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hW⟩, rfl⟩
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRinv_unit : IsUnit R⁻¹ :=
    ⟨⟨R⁻¹, R, Matrix.nonsing_inv_mul R hR_det, Matrix.mul_nonsing_inv R hR_det⟩, rfl⟩
  have hM_unit : IsUnit M :=
    hQ_unit.mul ((isUnit_fromBlocksPad hk_le_n).mpr (hRinv_unit.mul hW_unit))
  have hcancel : (Wᵀ * R) * (R⁻¹ * W) = 1 := by
    calc
      (Wᵀ * R) * (R⁻¹ * W) = Wᵀ * (R * R⁻¹) * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
      _ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hW
  have hB_M : Uᵀ * B * M = padColsZero hk_le_n (gsvdSigmaB m k r s β) := by
    calc
      Uᵀ * B * M = (Uᵀ * B * Q) * fromBlocksPad hk_le_n (R⁻¹ * W) := by
          simp only [M, Matrix.mul_assoc]
      _ = gsvdSigmaB m k r s β * (padRightZero hk_le_n (Wᵀ * R) *
            fromBlocksPad hk_le_n (R⁻¹ * W)) := by rw [hB, Matrix.mul_assoc]
      _ = gsvdSigmaB m k r s β * padRightZero hk_le_n 1 := by
          rw [padRightZero_mul_fromBlocksPad, hcancel]
      _ = padColsZero hk_le_n (gsvdSigmaB m k r s β) := by
          rw [mul_padRightZero_eq_padColsZero, Matrix.mul_one]
  have hC_M : Vᵀ * Cᵀ * M = padColsZero hk_le_n (gsvdSigmaC p k r s γ) := by
    calc
      Vᵀ * Cᵀ * M = (Vᵀ * Cᵀ * Q) * fromBlocksPad hk_le_n (R⁻¹ * W) := by
          simp only [M, Matrix.mul_assoc]
      _ = gsvdSigmaC p k r s γ * (padRightZero hk_le_n (Wᵀ * R) *
            fromBlocksPad hk_le_n (R⁻¹ * W)) := by rw [hC, Matrix.mul_assoc]
      _ = gsvdSigmaC p k r s γ * padRightZero hk_le_n 1 := by
          rw [padRightZero_mul_fromBlocksPad, hcancel]
      _ = padColsZero hk_le_n (gsvdSigmaC p k r s γ) := by
          rw [mul_padRightZero_eq_padColsZero, Matrix.mul_one]
  exact ⟨hM_unit, hB_M, hC_M⟩

/-- Invertible-equivalence form of the Paige–Saunders GSVD: there exist orthogonal `U, V` and an
invertible `n × n` matrix `M = Q * fromBlocksPad hk_le_n (R⁻¹ * W)` simultaneously diagonalizing
`B` and `Cᵀ` as `Uᵀ * B * M = [Σ_B, 0]` and `Vᵀ * Cᵀ * M = [Σ_C, 0]`. -/
theorem exists_paigeSaundersGSVD_equivM {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin p) ℝ) :
    let K := stackRows B Cᵀ
    let k := K.rank
    ∃ (hk_le_n : k ≤ n) (r s : ℕ) (β γ : Fin s → ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      IsUnit M ∧
      r + s ≤ k ∧ r + s ≤ m ∧ k - r ≤ p ∧
      (∀ i : Fin s, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      Antitone β ∧ Monotone γ ∧
      Uᵀ * B * M = padColsZero hk_le_n (gsvdSigmaB m k r s β) ∧
      Vᵀ * Cᵀ * M = padColsZero hk_le_n (gsvdSigmaC p k r s γ) := by
  intro K k
  obtain ⟨hk_le_n, r, s, β, γ, U, V, W, Q, R, _, hU, hV, hW, hQ, hrsk, hrsm, hkrp, hR, _,
    hbg, hβ, hγ, hB, hC⟩ := exists_paigeSaundersGSVD B C
  obtain ⟨hM_unit, hB_M, hC_M⟩ := paigeSaundersGSVD_equivM_of hk_le_n hW hQ hR hB hC
  exact ⟨hk_le_n, r, s, β, γ, U, V, Q * fromBlocksPad hk_le_n (R⁻¹ * W),
    hU, hV, hM_unit, hrsk, hrsm, hkrp, hbg, hβ, hγ, hB_M, hC_M⟩

end PaigeSaundersGSVD

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma fin_one_inv_sqrt2_bounds :
    let w : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt 2
    ∀ i : Fin 1, 0 < w i ∧ w i < 1 ∧ 0 < w i ∧ w i < 1 ∧ w i ^ 2 + w i ^ 2 = 1 := by
  intro w i
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt1
  have hsq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hpos, hlt, hpos, hlt, hsq⟩

/-- Non-vacuity `Fin 2` witness for `gsvdSigmaB`, `gsvdSigmaC`, and their Gram identity
`Σ_Bᵀ * Σ_B + Σ_Cᵀ * Σ_C = 1` with active block sizes `r = 1` and `s = 1`. -/
theorem exists_gsvdSigmaB_sigmaC_gram_fin_two :
    ∃ (β γ : Fin 1 → ℝ),
      (∀ i, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      (gsvdSigmaB 2 2 1 1 β)ᵀ * gsvdSigmaB 2 2 1 1 β +
        (gsvdSigmaC 2 2 1 1 γ)ᵀ * gsvdSigmaC 2 2 1 1 γ = 1 :=
  ⟨_, _, fin_one_inv_sqrt2_bounds, gsvdSigmaB_transpose_mul_self_add_sigmaC
    (by decide) (by decide) (fun i ↦ (fin_one_inv_sqrt2_bounds i).2.2.2.2)⟩

/-- Sharpness `Fin 2` witness: dropping `∀ i, β i ^ 2 + γ i ^ 2 = 1` violates
`Σ_Bᵀ * Σ_B + Σ_Cᵀ * Σ_C = 1`. -/
theorem exists_not_gsvdSigmaB_sigmaC_gram_fin_two :
    ∃ (β γ : Fin 1 → ℝ),
      (gsvdSigmaB 2 2 1 1 β)ᵀ * gsvdSigmaB 2 2 1 1 β +
        (gsvdSigmaC 2 2 1 1 γ)ᵀ * gsvdSigmaC 2 2 1 1 γ ≠ 1 := by
  refine ⟨0, 0, fun h ↦ ?_⟩
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, gsvdSigmaB_apply,
    gsvdSigmaC_apply, Fin.sum_univ_two] at h11

/-- Nontrivial `Fin 2` witness for `exists_paigeSaundersGSVD` on `B = 1` and
`C = Matrix.diagonal ![0, 1]`, exhibiting an active `s = 1` case with `r = 1`, `k = 2`,
`β 0 = 1 / √2 ∈ (0, 1)`, `γ 0 = 1 / √2 ∈ (0, 1)`, and explicit singular values `(√2, 1)`. -/
theorem exists_paigeSaundersGSVD_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let K := stackRows B Cᵀ
    K.rank = 2 ∧
    ∃ (hk_le_n : K.rank ≤ 2) (r s : ℕ) (β γ : Fin s → ℝ)
      (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (W R : Matrix (Fin K.rank) (Fin K.rank) ℝ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ),
      s = 1 ∧ r = 1 ∧
      U ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      W ∈ Matrix.orthogonalGroup (Fin K.rank) ℝ ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      IsUnit R ∧
      (∀ i : Fin K.rank,
        (toEuclideanLin R).singularValues i = (toEuclideanLin K).singularValues i) ∧
      (∀ i : Fin s, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      Antitone β ∧ Monotone γ ∧
      Uᵀ * B * Q = gsvdSigmaB 2 K.rank r s β * padRightZero hk_le_n (Wᵀ * R) ∧
      Vᵀ * Cᵀ * Q = gsvdSigmaC 2 K.rank r s γ * padRightZero hk_le_n (Wᵀ * R) := by
  intro B C K
  let s₀ : Fin 2 → ℝ := ![Real.sqrt 2, 1]
  have hs₀_pos : ∀ i, 0 < s₀ i := fun i ↦ by fin_cases i <;> dsimp [s₀] <;> positivity
  have hs₀_anti : Antitone s₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [s₀]
  let swap2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val + j.val = 1 then 1 else 0
  have hswap2_mem : swap2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]
  have hswap2_orth : swap2.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hswap2_mem)
  let P_K : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j.val = 0 then (if i.val = 1 ∨ i.val = 3 then 1 / Real.sqrt 2 else 0)
    else (if i.val = 0 then 1 else 0)
  have hPK_orth : P_K.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, P_K, Matrix.of_apply,
        Fin.sum_univ_four, Fin.val_zero, Fin.val_one] <;> norm_num
    exact hsq
  let D_K : CompactSVD 4 2 (min 4 2) := ⟨P_K, s₀, swap2⟩
  have hD_K : D_K.IsOrderedThinSVD K := by
    refine ⟨⟨hPK_orth, hswap2_orth, fun i ↦ (hs₀_pos i).le, ?_⟩, hs₀_anti⟩
    ext i j
    rw [CompactSVD.eval_apply, Fintype.sum_equiv (finCongr (by decide : min 4 2 = 2))
      (fun l ↦ D_K.U i l * D_K.s l * D_K.V j l)
      (fun l ↦ D_K.U i (Fin.cast (by decide : 2 = min 4 2) l) *
        D_K.s (Fin.cast (by decide : 2 = min 4 2) l) *
        D_K.V j (Fin.cast (by decide : 2 = min 4 2) l))
      (fun _ ↦ rfl), Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [K, B, C, D_K, P_K, swap2, s₀, stackRows_apply, Matrix.one_apply]
  have hK_rank : K.rank = 2 := by
    rw [← hD_K.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 4 2) ↦ 0 < D_K.s i) = Finset.univ := by
      ext i; fin_cases i <;> simp [D_K, s₀]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; decide
  refine ⟨hK_rank, ?_⟩
  have hk_le_2 : K.rank ≤ 2 := hK_rank.le
  let W₀ : Matrix (Fin K.rank) (Fin K.rank) ℝ :=
    swap2.submatrix (Fin.cast hK_rank) (Fin.cast hK_rank)
  let R₀ : Matrix (Fin K.rank) (Fin K.rank) ℝ :=
    Matrix.diagonal (s₀ ∘ Fin.cast hK_rank)
  have hW₀_mem : W₀ ∈ Matrix.orthogonalGroup (Fin K.rank) ℝ := by
    have hgen : ∀ (k : ℕ) (hk : k = 2),
        swap2.submatrix (Fin.cast hk) (Fin.cast hk) ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
      rintro _ rfl; simpa using hswap2_mem
    exact hgen K.rank hK_rank
  have hR₀_unit : IsUnit R₀ := by
    have hgen : ∀ (k : ℕ) (hk : k = 2),
        IsUnit (Matrix.diagonal (s₀ ∘ Fin.cast hk)) := by
      rintro _ rfl
      refine ⟨⟨Matrix.diagonal s₀, Matrix.diagonal (fun i ↦ (s₀ i)⁻¹), ?_, ?_⟩, rfl⟩
      · rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one
        exact mul_inv_cancel₀ (hs₀_pos _).ne'
      · rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one
        exact inv_mul_cancel₀ (hs₀_pos _).ne'
    exact hgen K.rank hK_rank
  have hR₀_sv : ∀ i : Fin K.rank,
      (toEuclideanLin R₀).singularValues i = (toEuclideanLin K).singularValues i := fun i ↦ by
    have h1 := fin_sigma_diag_singularValues (s₀ ∘ Fin.cast hK_rank)
      (fun j ↦ (hs₀_pos _).le) (fun _ _ hab ↦ hs₀_anti hab) i
    have h2 := hD_K.singularValues_eq ⟨i.val, by omega⟩
    have hs_eq : (s₀ ∘ Fin.cast hK_rank) i = D_K.s ⟨i.val, by omega⟩ := rfl
    rw [h1, hs_eq, h2]
  let β : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt 2
  have hB_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B * swap2 =
      gsvdSigmaB 2 K.rank 1 1 β * padRightZero hk_le_2 (W₀ᵀ * R₀) := by
    have hgen : ∀ (k : ℕ) (hk : k = 2) (hk2 : k ≤ 2),
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B * swap2 =
          gsvdSigmaB 2 k 1 1 β *
            padRightZero hk2 ((swap2.submatrix (Fin.cast hk) (Fin.cast hk))ᵀ *
              Matrix.diagonal (s₀ ∘ Fin.cast hk)) := by
      rintro _ rfl hk2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, swap2, gsvdSigmaB_apply, padRightZero_apply, β, s₀,
          Matrix.mul_apply, Fin.sum_univ_two]
    exact hgen K.rank hK_rank hk_le_2
  have hC_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Cᵀ * swap2 =
      gsvdSigmaC 2 K.rank 1 1 β * padRightZero hk_le_2 (W₀ᵀ * R₀) := by
    have hgen : ∀ (k : ℕ) (hk : k = 2) (hk2 : k ≤ 2),
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Cᵀ * swap2 =
          gsvdSigmaC 2 k 1 1 β *
            padRightZero hk2 ((swap2.submatrix (Fin.cast hk) (Fin.cast hk))ᵀ *
              Matrix.diagonal (s₀ ∘ Fin.cast hk)) := by
      rintro _ rfl hk2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, swap2, gsvdSigmaC_apply, padRightZero_apply, β, s₀,
          Matrix.mul_apply, Fin.sum_univ_two]
    exact hgen K.rank hK_rank hk_le_2
  exact ⟨hk_le_2, 1, 1, β, β, 1, 1, W₀, R₀, swap2, rfl, rfl,
    OneMemClass.one_mem _, OneMemClass.one_mem _, hW₀_mem, hswap2_mem,
    hR₀_unit, hR₀_sv, fin_one_inv_sqrt2_bounds, antitone_const, monotone_const, hB_eq, hC_eq⟩

end Witnesses

end Matrix

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HadamardMatrix.PlugIn

import Mathlib.Tactic.FinCases

/-!
# Weighing Matrices and Skew-Hadamard Matrices

This module defines real/ring-valued weighing matrices `Matrix.IsWeighingMatrix` of weight `k`
over a finite index type `n` and skew-Hadamard matrices `Matrix.IsSkewHadamard`, and establishes
their foundational structural theory:

1. **Weighing matrices (`Matrix.IsWeighingMatrix`)**: a square matrix `W : Matrix n n R` over a
   ring `R` has weight `k : ℕ` if every entry belongs to `{-1, 0, 1}` and `W * Wᵀ = (k : R) • 1`.
   Basic closure under negation, reindexing, submatrix equivalences, block-diagonal direct sums
   (`Matrix.fromBlocks`), Kronecker products (`Matrix.kronecker`), integer ring casts, and
   characterizations of the `1 × 1`, `0 × 0`, and Sylvester `2 × 2` weighing matrices.
2. **Characteristic-zero domain properties**: column orthogonality `Wᵀ * W = (k : R) • 1`,
   transpose closure, row and column squared-sum identities `∑ j, (W i j)^2 = k`, row/column
   support cardinality, weight bound `k ≤ Fintype.card n`, and the exact equivalence between
   weight-`card n` weighing matrices and Hadamard matrices (`Matrix.IsHadamard`).
3. **Skew-Hadamard matrices (`Matrix.IsSkewHadamard`) and doubling**: Hadamard matrices satisfying
   `H + Hᵀ = 2 • 1`, diagonal `1` and off-diagonal skew-symmetry, passing to weight-`(n - 1)`
   weighing matrices `H - 1`, construction from skew-conference matrices `1 + S`, and the
   order-doubling construction `H' = [[H, H], [-Hᵀ, Hᵀ]]`.
4. **Sharpness and concrete witnesses**: concrete order-`4` skew-Hadamard and `W(4, 3)` witnesses
   together with negative witnesses showing failure of orthogonality and skew-symmetry.

## Main declarations

- `Matrix.IsWeighingMatrix`, `Matrix.isWeighingMatrix_def`, `Matrix.isWeighingMatrix_iff`,
  `Matrix.IsWeighingMatrix.apply_mem`, `Matrix.IsWeighingMatrix.mul_transpose`,
  `Matrix.IsWeighingMatrix.apply_sq_eq_zero_or_one`, `Matrix.IsWeighingMatrix.neg`,
  `Matrix.IsWeighingMatrix.reindex`, `Matrix.isWeighingMatrix_submatrix_equiv_iff`,
  `Matrix.isWeighingMatrix_one`, `Matrix.isWeighingMatrix_zero`,
  `Matrix.IsWeighingMatrix.fromBlocks_zero`, `Matrix.IsWeighingMatrix.map_intCast`,
  `Matrix.IsWeighingMatrix.kronecker`: definition and ring/semiring API for weighing matrices.
- `Matrix.IsWeighingMatrix.transpose_mul`, `Matrix.IsWeighingMatrix.transpose`,
  `Matrix.isWeighingMatrix_transpose_iff`, `Matrix.IsWeighingMatrix.row_sq_sum_eq`,
  `Matrix.IsWeighingMatrix.col_sq_sum_eq`, `Matrix.IsWeighingMatrix.weight_le_card`,
  `Matrix.isWeighingMatrix_card_iff_isHadamard`, `Matrix.isWeighingMatrix_sylvesterTwoMatrix`:
  characteristic-zero orthogonality, weight bounds, and Hadamard equivalence.
- `Matrix.IsSkewHadamard`, `Matrix.isSkewHadamard_def`, `Matrix.isSkewHadamard_iff`,
  `Matrix.IsSkewHadamard.isHadamard`, `Matrix.IsSkewHadamard.skew_sum`,
  `Matrix.IsSkewHadamard.diag_eq_one`, `Matrix.IsSkewHadamard.offDiag_skew`,
  `Matrix.IsSkewHadamard.sub_one_isWeighingMatrix`, `Matrix.skewHadamardDouble`,
  `Matrix.skewHadamardDouble_def`, `Matrix.IsSkewHadamard.skewHadamardDouble`,
  `Matrix.isSkewHadamard_one_add_of_skew`: skew-Hadamard API, `H - 1` weighing matrices, and
  doubling.
- `Matrix.skewHadamardFour`, `Matrix.isSkewHadamard_skewHadamardFour`,
  `Matrix.isWeighingMatrix_skewHadamardFour_sub_one`, `Matrix.not_isWeighingMatrix_ones_fin_four`,
  `Matrix.not_isSkewHadamard_hadamardFour`: concrete positive and sharpness witnesses.

## References

* Adrián Macías-Quintero, *Explicit weighing matrices $W(n,k)$ for all $n \equiv 0 \pmod 4$ with
  $4 \le n \le 108$, and all $1 \le k \le n$*, arXiv:2610.33976 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker BigOperators Finset

/-! ### 1. Definition and Structural Closure of Weighing Matrices -/

section Ring

variable {m n m' n' R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Ring R]

/-- A square matrix `W : Matrix n n R` is a weighing matrix of weight `k : ℕ` if every entry lies
in `{-1, 0, 1}` and `W * Wᵀ = (k : R) • 1`. -/
def IsWeighingMatrix (W : Matrix n n R) (k : ℕ) : Prop :=
  (∀ i j : n, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * Wᵀ = (k : R) • (1 : Matrix n n R)

/-- Definitional expansion of `Matrix.IsWeighingMatrix`. -/
theorem isWeighingMatrix_def (W : Matrix n n R) (k : ℕ) :
    W.IsWeighingMatrix k =
      ((∀ i j : n, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
        W * Wᵀ = (k : R) • (1 : Matrix n n R)) :=
  rfl

/-- Characterization of `Matrix.IsWeighingMatrix`. -/
@[simp, grind =]
theorem isWeighingMatrix_iff {W : Matrix n n R} {k : ℕ} :
    W.IsWeighingMatrix k ↔
      (∀ i j : n, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
        W * Wᵀ = (k : R) • (1 : Matrix n n R) :=
  Iff.rfl

/-- Every entry of a weighing matrix lies in `{-1, 0, 1}`. -/
theorem IsWeighingMatrix.apply_mem {W : Matrix n n R} {k : ℕ} (hW : W.IsWeighingMatrix k)
    (i j : n) : W i j = -1 ∨ W i j = 0 ∨ W i j = 1 :=
  hW.1 i j

/-- A weighing matrix of weight `k` satisfies `W * Wᵀ = (k : R) • 1`. -/
theorem IsWeighingMatrix.mul_transpose {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) : W * Wᵀ = (k : R) • (1 : Matrix n n R) :=
  hW.2

/-- The square of any entry of a weighing matrix is either `0` or `1`. -/
theorem IsWeighingMatrix.apply_sq_eq_zero_or_one {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) (i j : n) : W i j ^ 2 = 0 ∨ W i j ^ 2 = 1 := by
  rcases hW.apply_mem i j with h | h | h
  · right; simp [h]
  · left; simp [h]
  · right; simp [h]

/-- Over any ring, every entry `(W i j)^2` equals `1` if `W i j ≠ 0` and `0` otherwise. -/
private lemma sq_apply_eq_one_of_ne_zero {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) {i j : n} (hij : W i j ≠ 0) : W i j ^ 2 = 1 := by
  rcases hW.apply_mem i j with h | h | h
  · simp [h]
  · exact (hij h).elim
  · simp [h]

/-- The sum of squares of entries in every row of a weighing matrix equals its weight `k`. -/
theorem IsWeighingMatrix.row_sq_sum_eq {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) (i : n) : ∑ j : n, W i j ^ 2 = (k : R) := by
  have h := congr($hW.mul_transpose i i)
  simpa [Matrix.mul_apply, sq] using h

/-- Negating a weighing matrix preserves its weight. -/
theorem IsWeighingMatrix.neg {W : Matrix n n R} {k : ℕ} (hW : W.IsWeighingMatrix k) :
    (-W).IsWeighingMatrix k := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases hW.apply_mem i j with h | h | h
    · exact Or.inr (Or.inr (by simp [h]))
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])
  · simpa [Matrix.transpose_neg] using hW.mul_transpose

/-- Reindexing rows and columns of a weighing matrix by equivalences yields a weighing matrix
of the same weight. -/
theorem IsWeighingMatrix.reindex [Fintype m'] [DecidableEq m'] {W : Matrix n n R} {k : ℕ}
    (e₁ e₂ : n ≃ m') (hW : W.IsWeighingMatrix k) :
    (Matrix.reindex e₁ e₂ W).IsWeighingMatrix k := by
  refine ⟨fun i j ↦ hW.apply_mem _ _, ?_⟩
  ext i j
  have hmul : (Matrix.reindex e₁ e₂ W * (Matrix.reindex e₁ e₂ W)ᵀ) i j =
      (W * Wᵀ) (e₁.symm i) (e₁.symm j) := by
    simp only [Matrix.mul_apply, transpose_apply, Matrix.reindex_apply, submatrix_apply]
    exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl
  rw [hmul, hW.mul_transpose, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Submatrix reindexing by equivalences preserves `Matrix.IsWeighingMatrix`. -/
@[grind =]
theorem isWeighingMatrix_submatrix_equiv_iff [Fintype m'] [DecidableEq m']
    {W : Matrix n n R} {k : ℕ} (e₁ e₂ : m' ≃ n) :
    (W.submatrix e₁ e₂).IsWeighingMatrix k ↔ W.IsWeighingMatrix k :=
  ⟨fun h ↦ by simpa [Matrix.reindex_apply] using h.reindex e₁ e₂,
    fun h ↦ by simpa [Matrix.reindex_apply] using h.reindex e₁.symm e₂.symm⟩

/-- The identity matrix is a weighing matrix of weight `1`. -/
theorem isWeighingMatrix_one : (1 : Matrix n n R).IsWeighingMatrix 1 := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp

/-- The zero matrix is a weighing matrix of weight `0`. -/
theorem isWeighingMatrix_zero : (0 : Matrix n n R).IsWeighingMatrix 0 :=
  ⟨fun _ _ ↦ Or.inr (Or.inl rfl), by simp⟩

/-- The block-diagonal direct sum `fromBlocks W₁ 0 0 W₂` of two weighing matrices of the same
weight `k` is a weighing matrix of weight `k`. -/
theorem IsWeighingMatrix.fromBlocks_zero {W₁ : Matrix m m R} {W₂ : Matrix n n R} {k : ℕ}
    (h₁ : W₁.IsWeighingMatrix k) (h₂ : W₂.IsWeighingMatrix k) :
    (fromBlocks W₁ 0 0 W₂).IsWeighingMatrix k := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · cases i <;> cases j
    · exact h₁.apply_mem _ _
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact h₂.apply_mem _ _
  · rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₁.mul_transpose,
      h₂.mul_transpose]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]

/-- Mapping an integer weighing matrix into any ring `R` via `Int.cast` preserves weight `k`. -/
theorem IsWeighingMatrix.map_intCast {W : Matrix n n ℤ} {k : ℕ}
    (hW : W.IsWeighingMatrix k) : (W.map (Int.cast : ℤ → R)).IsWeighingMatrix k := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases hW.apply_mem i j with h | h | h <;> simp [h]
  · ext i j
    have hij := congr($hW.mul_transpose i j)
    have hcast := congrArg (Int.cast : ℤ → R) hij
    simpa [Matrix.mul_apply, Matrix.one_apply] using hcast

end Ring

section CommRing

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- The Kronecker product of weighing matrices of weights `k₁` and `k₂` over a commutative ring
is a weighing matrix of weight `k₁ * k₂`. -/
theorem IsWeighingMatrix.kronecker {W₁ : Matrix m m R} {W₂ : Matrix n n R} {k₁ k₂ : ℕ}
    (h₁ : W₁.IsWeighingMatrix k₁) (h₂ : W₂.IsWeighingMatrix k₂) :
    (W₁ ⊗ₖ W₂).IsWeighingMatrix (k₁ * k₂) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases h₁.apply_mem i.1 j.1 with a | a | a <;> rcases h₂.apply_mem i.2 j.2 with b | b | b <;>
      simp [a, b]
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, h₁.mul_transpose,
      h₂.mul_transpose, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      smul_smul, Nat.cast_mul]

end CommRing

/-! ### 2. Characteristic-Zero Domain Properties and Hadamard Equivalence -/

section CharZeroDomain

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, a weighing matrix `W` of weight `k` satisfies
`Wᵀ * W = (k : R) • 1`. -/
theorem IsWeighingMatrix.transpose_mul {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) : Wᵀ * W = (k : R) • (1 : Matrix n n R) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · have hzero : W = 0 := by
      ext i j
      by_contra hij
      have hdiag := congr($hW.mul_transpose i i)
      simp only [Nat.cast_zero, zero_smul, Matrix.zero_apply, Matrix.mul_apply,
        transpose_apply] at hdiag
      have hsum : ∑ x : n, (if W i x = 0 then (0 : ℤ) else 1) = 0 := by
        apply Int.cast_injective (α := R)
        calc
          ((∑ x : n, (if W i x = 0 then (0 : ℤ) else 1) : ℤ) : R)
            = ∑ x : n, (if W i x = 0 then (0 : R) else 1) := by push_cast; rfl
          _ = ∑ x : n, W i x * W i x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rcases hW.apply_mem i x with h | h | h <;> simp [h]
          _ = ((0 : ℤ) : R) := by rw [hdiag, Int.cast_zero]
      have hnonneg : ∀ x ∈ (Finset.univ : Finset n),
          (0 : ℤ) ≤ if W i x = 0 then 0 else 1 := fun x _ ↦ by split_ifs <;> omega
      have hterm := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum j (Finset.mem_univ j)
      simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hterm
      exact hij hterm
    simp [hzero]
  · have hreg : IsRegular (k : R) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hk)
    have hdet : IsRegular (W.det * W.det) := by
      have hd := congr(det $hW.mul_transpose)
      rw [det_mul, det_transpose, det_smul, det_one, mul_one] at hd
      rw [hd]
      exact hreg.pow _
    have hwreg : IsLeftRegular W := (isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
    exact hwreg <| show W * (Wᵀ * W) = W * ((k : R) • 1) by
      rw [← mul_assoc, hW.mul_transpose, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Over a characteristic-zero integral domain, the transpose of a weighing matrix is a weighing
matrix of the same weight. -/
theorem IsWeighingMatrix.transpose {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) : Wᵀ.IsWeighingMatrix k :=
  ⟨fun i j ↦ hW.apply_mem j i, by simpa using hW.transpose_mul⟩

/-- Transpose preserves `Matrix.IsWeighingMatrix` over a characteristic-zero integral domain. -/
theorem isWeighingMatrix_transpose_iff {W : Matrix n n R} {k : ℕ} :
    Wᵀ.IsWeighingMatrix k ↔ W.IsWeighingMatrix k :=
  ⟨fun h ↦ by simpa using h.transpose, IsWeighingMatrix.transpose⟩

/-- The sum of squares of entries in every column of a weighing matrix equals its weight `k`. -/
theorem IsWeighingMatrix.col_sq_sum_eq {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) (j : n) : ∑ i : n, W i j ^ 2 = (k : R) :=
  hW.transpose.row_sq_sum_eq j

end CharZeroDomain

section RingCharZero

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [CharZero R]

/-- The number of nonzero entries in each row of a weighing matrix equals `k`. -/
theorem IsWeighingMatrix.card_row_filter_ne_zero [DecidableEq R] {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) (i : n) :
    #(Finset.univ.filter fun j : n ↦ W i j ≠ 0) = k := by
  apply Nat.cast_injective (R := R)
  calc
    (#(Finset.univ.filter fun j : n ↦ W i j ≠ 0) : R)
      = ∑ _j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), (1 : R) := by simp
    _ = ∑ j : n, W i j ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : n ↦ W i j ≠ 0)
          (fun j ↦ W i j ^ 2)]
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), W i j ^ 2 =
            ∑ _j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), (1 : R) :=
          Finset.sum_congr rfl fun j hj ↦ sq_apply_eq_one_of_ne_zero hW (Finset.mem_filter.mp hj).2
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : n ↦ ¬ W i j ≠ 0), W i j ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have h0 : W i j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
            simp [h0]
        rw [h1, h2, add_zero]
    _ = (k : R) := hW.row_sq_sum_eq i

/-- If a nonempty weighing matrix of weight `k` exists on `n`, then `k ≤ Fintype.card n`. -/
theorem IsWeighingMatrix.weight_le_card [Nonempty n] {W : Matrix n n R} {k : ℕ}
    (hW : W.IsWeighingMatrix k) : k ≤ Fintype.card n := by
  classical
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [← hW.card_row_filter_ne_zero i]
  exact Finset.card_filter_le Finset.univ _

end RingCharZero

section HadamardBridge

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] [TrivialStar R]
  [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain with trivial star involution, a matrix is a
weighing matrix of weight `Fintype.card n` if and only if it is a Hadamard matrix. -/
theorem isWeighingMatrix_card_iff_isHadamard {H : Matrix n n R} :
    H.IsWeighingMatrix (Fintype.card n) ↔ H.IsHadamard := by
  classical
  constructor
  · intro hH
    have hpm : H.IsPmOne := by
      rw [isPmOne_iff]
      intro i j
      have hcard := hH.card_row_filter_ne_zero i
      have hsub : Finset.univ.filter (fun x : n ↦ H i x ≠ 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le
          (Finset.filter_subset (fun x : n ↦ H i x ≠ 0) Finset.univ)
          (by rw [hcard, Finset.card_univ])
      have hmem : j ∈ Finset.univ.filter (fun x : n ↦ H i x ≠ 0) := by
        rw [hsub]; exact Finset.mem_univ j
      have hne : H i j ≠ 0 := (Finset.mem_filter.mp hmem).2
      rcases hH.apply_mem i j with h | h | h
      · exact Or.inr h
      · exact (hne h).elim
      · exact Or.inl h
    have hentry : ∀ i j, H i j ∈ unitary R := fun i j ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
    have hmul : H * Hᴴ = (Fintype.card n : R) • (1 : Matrix n n R) := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hH.mul_transpose
    have hmul' : Hᴴ * H = (Fintype.card n : R) • (1 : Matrix n n R) := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hH.transpose_mul
    exact ⟨hentry, hmul, hmul'⟩
  · intro hH
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · simpa [conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose

/-- The `2 × 2` Sylvester matrix `Matrix.sylvesterTwoMatrix` is a weighing matrix of weight `2`. -/
theorem isWeighingMatrix_sylvesterTwoMatrix : sylvesterTwoMatrix.IsWeighingMatrix 2 := by
  simpa using isWeighingMatrix_card_iff_isHadamard.mpr isHadamard_sylvesterTwoMatrix

end HadamardBridge

/-! ### 3. Skew-Hadamard Matrices and Doubling -/

section SkewHadamardDoubleDef

variable {n R : Type*} [Neg R]

/-- The skew-Hadamard doubling `[[H, H], [-Hᵀ, Hᵀ]]` on `Bool × n`. -/
def skewHadamardDouble (H : Matrix n n R) : Matrix (Bool × n) (Bool × n) R :=
  Matrix.of fun (b₁, i) (b₂, j) ↦
    match b₁, b₂ with
    | false, false => H i j
    | false, true => H i j
    | true, false => -H j i
    | true, true => H j i

/-- Definitional expansion of `Matrix.skewHadamardDouble`. -/
theorem skewHadamardDouble_def (H : Matrix n n R) :
    skewHadamardDouble H = Matrix.of fun (b₁, i) (b₂, j) ↦
      match b₁, b₂ with
      | false, false => H i j
      | false, true => H i j
      | true, false => -H j i
      | true, true => H j i :=
  rfl

@[simp, grind =]
theorem skewHadamardDouble_false_false (H : Matrix n n R) (i j : n) :
    skewHadamardDouble H (false, i) (false, j) = H i j := rfl

@[simp, grind =]
theorem skewHadamardDouble_false_true (H : Matrix n n R) (i j : n) :
    skewHadamardDouble H (false, i) (true, j) = H i j := rfl

@[simp, grind =]
theorem skewHadamardDouble_true_false (H : Matrix n n R) (i j : n) :
    skewHadamardDouble H (true, i) (false, j) = -H j i := rfl

@[simp, grind =]
theorem skewHadamardDouble_true_true (H : Matrix n n R) (i j : n) :
    skewHadamardDouble H (true, i) (true, j) = H j i := rfl

end SkewHadamardDoubleDef

section SkewHadamard

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- A matrix `H : Matrix n n R` is skew-Hadamard if it is Hadamard and `H + Hᵀ = (2 : R) • 1`. -/
def IsSkewHadamard (H : Matrix n n R) : Prop :=
  H.IsHadamard ∧ H + Hᵀ = (2 : R) • (1 : Matrix n n R)

/-- Definitional expansion of `Matrix.IsSkewHadamard`. -/
theorem isSkewHadamard_def (H : Matrix n n R) :
    H.IsSkewHadamard = (H.IsHadamard ∧ H + Hᵀ = (2 : R) • (1 : Matrix n n R)) :=
  rfl

/-- Characterization of `Matrix.IsSkewHadamard`. -/
@[simp, grind =]
theorem isSkewHadamard_iff {H : Matrix n n R} :
    H.IsSkewHadamard ↔ H.IsHadamard ∧ H + Hᵀ = (2 : R) • (1 : Matrix n n R) :=
  Iff.rfl

/-- A skew-Hadamard matrix is Hadamard. -/
theorem IsSkewHadamard.isHadamard {H : Matrix n n R} (hH : H.IsSkewHadamard) : H.IsHadamard :=
  hH.1

/-- A skew-Hadamard matrix satisfies `H + Hᵀ = 2 • 1`. -/
theorem IsSkewHadamard.skew_sum {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    H + Hᵀ = (2 : R) • (1 : Matrix n n R) :=
  hH.2

/-- Every off-diagonal entry of a skew-Hadamard matrix satisfies `H j i = -H i j`. -/
theorem IsSkewHadamard.offDiag_skew {H : Matrix n n R} (hH : H.IsSkewHadamard) {i j : n}
    (hij : i ≠ j) : H j i = -H i j := by
  have h := congr($hH.skew_sum i j)
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right_iff.mpr (fun heq ↦ False.elim (hij heq)), smul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Over a characteristic-zero integral domain, every diagonal entry of a skew-Hadamard matrix
equals `1`. -/
theorem IsSkewHadamard.diag_eq_one [IsDomain R] [CharZero R] {H : Matrix n n R}
    (hH : H.IsSkewHadamard) (i : n) : H i i = 1 := by
  have h := congr($hH.skew_sum i i)
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  have h2 : (2 : R) * H i i = (2 : R) * 1 := by rw [two_mul, h, mul_one]
  exact mul_left_cancel₀ (by norm_num) h2

/-- Subtracting the identity from a nonempty skew-Hadamard matrix over a characteristic-zero
integral domain with trivial star yields a weighing matrix of weight `Fintype.card n - 1`. -/
theorem IsSkewHadamard.sub_one_isWeighingMatrix [TrivialStar R] [IsDomain R] [CharZero R]
    [Nonempty n] {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    (H - 1).IsWeighingMatrix (Fintype.card n - 1) := by
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  have hpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.isHadamard.apply_mem i j)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp [hH.diag_eq_one i]
    · rcases hpm i j with h | h <;> simp [hij, h]
  · have hmul : H * Hᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHadamard.mul_conjTranspose
    calc
      (H - 1) * (H - 1)ᵀ = H * Hᵀ - (H + Hᵀ) + 1 := by
        rw [transpose_sub, transpose_one, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]
        abel
      _ = (Fintype.card n : R) • 1 - (2 : R) • 1 + 1 := by rw [hmul, hH.skew_sum]
      _ = ((Fintype.card n - 1 : ℕ) : R) • (1 : Matrix n n R) := by
        rw [Nat.cast_sub hcard, Nat.cast_one, sub_smul, one_smul, two_smul]
        abel

/-- Doubling a skew-Hadamard matrix yields a skew-Hadamard matrix of twice the order. -/
theorem IsSkewHadamard.skewHadamardDouble [TrivialStar R] [IsDomain R] [CharZero R]
    {H : Matrix n n R} (hH : H.IsSkewHadamard) :
    (Matrix.skewHadamardDouble H).IsSkewHadamard := by
  have hmul : H * Hᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHadamard.mul_conjTranspose
  have htmul : Hᵀ * H = (Fintype.card n : R) • (1 : Matrix n n R) := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHadamard.conjTranspose_mul
  have hentry : ∀ u v : Bool × n, Matrix.skewHadamardDouble H u v ∈ unitary R := by
    rintro ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂
    · exact hH.isHadamard.apply_mem i j
    · exact hH.isHadamard.apply_mem i j
    · rw [skewHadamardDouble_true_false, Unitary.mem_iff]
      simp only [star_neg, neg_mul, mul_neg, neg_neg,
        Unitary.star_mul_self_of_mem (hH.isHadamard.apply_mem j i),
        Unitary.mul_star_self_of_mem (hH.isHadamard.apply_mem j i), and_self]
    · exact hH.isHadamard.apply_mem j i
  have hprod : Matrix.skewHadamardDouble H * (Matrix.skewHadamardDouble H)ᴴ =
      (Fintype.card (Bool × n) : R) • (1 : Matrix (Bool × n) (Bool × n) R) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]
    have h11 : ∑ x : n, H i x * H j x = (H * Hᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h22 : ∑ x : n, H x i * H x j = (Hᵀ * H) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    cases b₁ <;> cases b₂
    · simp only [Fintype.sum_bool, skewHadamardDouble_false_false, skewHadamardDouble_false_true]
      rw [h11, hmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij, two_mul]
    · simp only [Fintype.sum_bool, skewHadamardDouble_false_false, skewHadamardDouble_true_false,
        skewHadamardDouble_false_true, skewHadamardDouble_true_true]
      simp [mul_neg, add_neg_cancel]
    · simp only [Fintype.sum_bool, skewHadamardDouble_true_false, skewHadamardDouble_false_false,
        skewHadamardDouble_true_true, skewHadamardDouble_false_true]
      simp [neg_mul]
    · simp only [Fintype.sum_bool, skewHadamardDouble_true_false, skewHadamardDouble_true_true,
        neg_mul, mul_neg, neg_neg]
      rw [h22, htmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij, two_mul]
  have hhad : (Matrix.skewHadamardDouble H).IsHadamard := by
    refine ⟨hentry, hprod, ?_⟩
    rw [conjTranspose_eq_transpose_of_trivial] at hprod ⊢
    by_cases h0 : Fintype.card n = 0
    · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      ext ⟨_, i⟩; exact hempty.elim i
    · have h2n : (Fintype.card (Bool × n) : R) ≠ 0 := by
        simp [Fintype.card_prod, h0]
      have hreg : IsRegular (Fintype.card (Bool × n) : R) := IsRegular.of_ne_zero h2n
      have htmul' := (IsHadamard.of_mul_conjTranspose hentry (by
        simpa [conjTranspose_eq_transpose_of_trivial] using hprod) hreg).conjTranspose_mul
      simpa [conjTranspose_eq_transpose_of_trivial] using htmul'
  refine ⟨hhad, ?_⟩
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
  cases b₁ <;> cases b₂
  · have h := congr($hH.skew_sum i j)
    simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using h
  · simp
  · simp
  · have h := congr($hH.skew_sum j i)
    simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm] using h

/-- Adding the identity to a skew-symmetric weighing matrix of weight `Fintype.card n - 1`
with zero diagonal produces a skew-Hadamard matrix. -/
theorem isSkewHadamard_one_add_of_skew [TrivialStar R] [IsDomain R] [CharZero R] [Nonempty n]
    {S : Matrix n n R} (hS : S.IsWeighingMatrix (Fintype.card n - 1)) (hskew : Sᵀ = -S) :
    (1 + S).IsSkewHadamard := by
  classical
  have hdiag : ∀ i : n, S i i = 0 := fun i ↦ by
    have hi := congr($hskew i i)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    have h2 : (2 : R) * S i i = 0 := by
      rw [two_mul]
      conv_lhs => rhs; rw [hi]
      exact add_neg_cancel (S i i)
    exact mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) (by simpa using h2)
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  have hentry : ∀ i j : n, (1 + S) i j ∈ unitary R := by
    intro i j
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · have hnonzero : S i j ≠ 0 := by
        intro h0
        have hcard2 : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
        have hcnt := hS.card_row_filter_ne_zero i
        have hsub : Finset.univ.filter (fun x : n ↦ S i x ≠ 0) ⊆ Finset.univ.erase i ∩
            Finset.univ.erase j := by
          intro x hx
          have hx0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun hxi ↦ hx0 (hxi ▸ hdiag i),
            Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨fun hxj ↦ hx0 (hxj ▸ h0), Finset.mem_univ _⟩⟩
        have hle := Finset.card_le_card hsub
        have hle2 : #(Finset.univ.erase i ∩ Finset.univ.erase j) ≤ Fintype.card n - 2 := by
          have : Finset.univ.erase i ∩ Finset.univ.erase j = (Finset.univ.erase i).erase j := by
            ext x; simp [and_comm]
          rw [this,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
          omega
        omega
      rcases hS.apply_mem i j with h | h | h
      · exact Or.inr (by simp [hij, h])
      · exact (hnonzero h).elim
      · exact Or.inl (by simp [hij, h])
  have hmul : (1 + S) * (1 + S)ᴴ = (Fintype.card n : R) • (1 : Matrix n n R) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_one, add_mul, mul_add,
      mul_add, one_mul, one_mul, mul_one, hS.mul_transpose, hskew]
    rw [Nat.cast_sub hcard, Nat.cast_one, sub_smul, one_smul]
    abel
  have hreg : IsRegular (Fintype.card n : R) :=
    IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard))
  refine ⟨IsHadamard.of_mul_conjTranspose hentry hmul hreg, ?_⟩
  rw [transpose_add, transpose_one, hskew, two_smul]
  abel

end SkewHadamard

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete `4 × 4` skew-Hadamard matrix constructed from the order-`3` Paley skew-conference
matrix. -/
def skewHadamardFour : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 then 1
    else if j = 0 then -1
    else if (j.val + 3 - i.val) % 3 = 1 then 1 else -1

/-- `Matrix.skewHadamardFour` is skew-Hadamard over `ℤ`. -/
theorem isSkewHadamard_skewHadamardFour : skewHadamardFour.IsSkewHadamard := by
  refine ⟨?_, ?_⟩
  · rw [isHadamard_int_iff_isPmOne]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Subtracting the identity from `Matrix.skewHadamardFour` yields an explicit `W(4, 3)` weighing
matrix over `ℤ`. -/
theorem isWeighingMatrix_skewHadamardFour_sub_one :
    (skewHadamardFour - 1).IsWeighingMatrix 3 :=
  isSkewHadamard_skewHadamardFour.sub_one_isWeighingMatrix

/-- Sharpness: the `4 × 4` all-ones matrix is not a weighing matrix of weight `4`. -/
theorem not_isWeighingMatrix_ones_fin_four :
    ¬ (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℤ)).IsWeighingMatrix 4 := by
  intro h
  have h01 := congr($h.mul_transpose 0 1)
  revert h01
  decide

/-- Sharpness: `Matrix.hadamardFour` is Hadamard but not skew-Hadamard. -/
theorem not_isSkewHadamard_hadamardFour : ¬ hadamardFour.IsSkewHadamard := by
  intro h
  have h01 := congr($h.skew_sum 0 1)
  revert h01
  decide

end Witnesses

end Matrix

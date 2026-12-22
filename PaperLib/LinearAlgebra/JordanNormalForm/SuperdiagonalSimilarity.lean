/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Upper-Triangular Superdiagonal Powers and Single-Block Jordan Similarity

This module extends `PaperLib.LinearAlgebra.JordanNormalForm` with two structural results
for upper-triangular matrices having a constant first superdiagonal:

1. **Superdiagonal power propagation (`Matrix.upperTriangular_superdiagonal_pow`)**: over an
   arbitrary semiring `R`, if `A : Matrix (Fin n) (Fin n) R` is strictly upper triangular with
   constant first superdiagonal `a`, then for `1 ≤ k ≤ n - 1`, diagonals `1, ..., k - 1` of
   `A ^ k` vanish while the `k`-th superdiagonal of `A ^ k` is constantly `a ^ k`.
2. **Single-block similarity criterion (`Matrix.diag_eq_of_isSimilar_upperJordanBlock`,
   `Matrix.isSimilar_upperJordanBlock_iff_of_superdiag`)**: over an arbitrary field `K`, any
   upper-triangular `M : Matrix (Fin n) (Fin n) K` similar to `Matrix.upperJordanBlock n μ`
   must have all diagonal entries equal to `μ`, and when `2 ≤ n` and `M` has constant first
   superdiagonal `a`, `Matrix.IsSimilar M (Matrix.upperJordanBlock n μ)` holds if and only if
   `a ≠ 0` and every diagonal entry of `M` equals `μ`.

## Main declarations

* `Matrix.upperTriangular_superdiagonal_pow`
* `Matrix.diag_eq_of_isSimilar_upperJordanBlock`
* `Matrix.isSimilar_upperJordanBlock_iff_of_superdiag`
* `Matrix.isSimilar_upperJordanBlock_fin_one_witness`
* `Matrix.not_isSimilar_upperJordanBlock_diag_fin_two_witness`

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section SemiringPowers

variable {R : Type*} [Semiring R]

private lemma pow_apply_add_of_isUpperTriangular_of_diag_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hU : A.IsUpperTriangular) (h0 : ∀ i, A i i = 0) {a : R}
    (h1 : ∀ (i j : Fin n), (j : ℕ) = (i : ℕ) + 1 → A i j = a) (k : ℕ) (i j : Fin n)
    (hij : (j : ℕ) = (i : ℕ) + k) : (A ^ k) i j = a ^ k := by
  induction k generalizing j with
  | zero =>
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hlt : (i : ℕ) + k < n := by have := j.isLt; omega
    let l₀ : Fin n := ⟨(i : ℕ) + k, hlt⟩
    rw [Finset.sum_eq_single l₀]
    · rw [ih l₀ rfl, h1 l₀ j (by dsimp only [l₀]; omega), ← pow_succ]
    · intro l _ hl
      have hl' : (l : ℕ) ≠ (i : ℕ) + k := fun heq ↦ hl (Fin.ext heq)
      rcases lt_or_gt_of_ne hl' with hlt_l | hgt_l
      · rw [Matrix.pow_apply_eq_zero_of_isUpperTriangular_of_diag_eq_zero hU h0 k i l hlt_l,
          zero_mul]
      · rcases eq_or_lt_of_le (show (j : ℕ) ≤ (l : ℕ) by omega) with heq_jl | hlt_jl
        · have hlj : l = j := Fin.ext heq_jl.symm
          subst hlj
          rw [h0 l, mul_zero]
        · rw [hU (show j < l from hlt_jl), mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ l₀))

/-- Over any semiring `R`, if `A : Matrix (Fin n) (Fin n) R` is upper triangular with zero
diagonal and constant first superdiagonal `a`, then for `1 ≤ k ≤ n - 1`, diagonals
`1, ..., k - 1` of `A ^ k` vanish and the `k`-th superdiagonal of `A ^ k` equals `a ^ k`. -/
theorem upperTriangular_superdiagonal_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hU : A.IsUpperTriangular) (h0 : ∀ i, A i i = 0) {a : R}
    (h1 : ∀ (i j : Fin n), (j : ℕ) = (i : ℕ) + 1 → A i j = a) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    (∀ r, 1 ≤ r → r < k → ∀ (i j : Fin n), (j : ℕ) = (i : ℕ) + r → (A ^ k) i j = 0) ∧
      (∀ (i j : Fin n), (j : ℕ) = (i : ℕ) + k → (A ^ k) i j = a ^ k) :=
  ⟨fun _ _ hrk i j hij ↦
      Matrix.pow_apply_eq_zero_of_isUpperTriangular_of_diag_eq_zero hU h0 k i j
        (by have := hk1; have := hkn; omega),
    fun i j hij ↦ pow_apply_add_of_isUpperTriangular_of_diag_eq_zero hU h0 h1 k i j hij⟩

end SemiringPowers

section FieldSingleBlock

variable {K : Type*} [Field K]

/-- Over any field `K`, if an upper-triangular `n × n` matrix `M` is similar to
`Matrix.upperJordanBlock n μ`, then every diagonal entry of `M` equals `μ`. -/
theorem diag_eq_of_isSimilar_upperJordanBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (htri : M.IsUpperTriangular) {μ : K} (hsim : IsSimilar M (upperJordanBlock n μ)) :
    ∀ i : Fin n, M i i = μ := by
  intro i₀
  have hsub : IsSimilar (M - algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀))
      (upperJordanBlock n μ - algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀)) :=
    hsim.sub_algebraMap (M i₀ i₀)
  have hdet := hsub.det_eq
  have hMsub_tri :
      (M - algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀)).IsUpperTriangular := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact htri.sub (Matrix.blockTriangular_diagonal _)
  have hJsub_tri :
      (upperJordanBlock n μ -
        algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀)).IsUpperTriangular := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact (upperJordanBlock_isUpperTriangular n μ).sub (Matrix.blockTriangular_diagonal _)
  rw [Matrix.det_of_isUpperTriangular hMsub_tri, Matrix.det_of_isUpperTriangular hJsub_tri] at hdet
  have hzero :
      (∏ i : Fin n, (M - algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀)) i i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Matrix.algebraMap_matrix_apply])
  have hprod :
      (∏ i : Fin n,
          (upperJordanBlock n μ -
            algebraMap K (Matrix (Fin n) (Fin n) K) (M i₀ i₀)) i i) =
        (μ - M i₀ i₀) ^ n := by
    simp [Matrix.algebraMap_matrix_apply]
  rw [hzero, hprod] at hdet
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdet.symm)).symm

/-- For `2 ≤ n` over any field `K`, an upper-triangular matrix `M : Matrix (Fin n) (Fin n) K`
with constant first superdiagonal `a` is similar to `Matrix.upperJordanBlock n μ` if and only if
`a ≠ 0` and every diagonal entry of `M` equals `μ`. -/
theorem isSimilar_upperJordanBlock_iff_of_superdiag {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (htri : M.IsUpperTriangular) (a μ : K)
    (hsuper : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → M i j = a) :
    IsSimilar M (upperJordanBlock n μ) ↔ a ≠ 0 ∧ ∀ i : Fin n, M i i = μ := by
  constructor
  · intro hsim
    have hdiag := diag_eq_of_isSimilar_upperJordanBlock M htri hsim
    refine ⟨fun ha ↦ ?_, hdiag⟩
    exact not_isSimilar_upperJordanBlock_of_superdiag_eq_zero hn M htri μ a hdiag hsuper ha μ hsim
  · rintro ⟨ha, hdiag⟩
    exact isSimilar_upperJordanBlock_of_superdiag_ne_zero M htri μ a hdiag hsuper ha

/-- Sharpness witness for `2 ≤ n` in `Matrix.isSimilar_upperJordanBlock_iff_of_superdiag`:
at `n = 1`, `M = 0` vacuously has superdiagonal `0` yet is similar to `upperJordanBlock 1 0`. -/
theorem isSimilar_upperJordanBlock_fin_one_witness :
    let M : Matrix (Fin 1) (Fin 1) ℚ := 0
    M.IsUpperTriangular ∧
      (∀ i j : Fin 1, (j : ℕ) = (i : ℕ) + 1 → M i j = 0) ∧
      IsSimilar M (upperJordanBlock 1 0) := by
  refine ⟨fun _ _ _ ↦ rfl, fun i j h ↦ by omega, ?_⟩
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℚ) = upperJordanBlock 1 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [h0]

/-- Non-vacuous `Fin 2` counterexample illustrating
`Matrix.isSimilar_upperJordanBlock_iff_of_superdiag`: the diagonal scalar matrix
`algebraMap ℚ _ 3` has `a = 0` on the superdiagonal and is not similar to
`upperJordanBlock 2 3`. -/
theorem not_isSimilar_upperJordanBlock_diag_fin_two_witness :
    ¬ IsSimilar (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3) (upperJordanBlock 2 3) := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3
  have htri : M.IsUpperTriangular := by
    dsimp only [M]
    rw [Matrix.algebraMap_eq_diagonal]
    exact Matrix.blockTriangular_diagonal _
  have hsuper : ∀ i j : Fin 2, (j : ℕ) = (i : ℕ) + 1 → M i j = 0 := fun i j h ↦ by
    have hne : i ≠ j := fun heq ↦ by subst heq; omega
    simp [M, Matrix.algebraMap_matrix_apply, hne]
  intro hsim
  have hiff := (isSimilar_upperJordanBlock_iff_of_superdiag le_rfl M htri 0 3 hsuper).mp hsim
  exact hiff.1 rfl

end FieldSingleBlock

end Matrix

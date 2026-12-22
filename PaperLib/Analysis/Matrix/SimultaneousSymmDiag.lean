/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import PaperLib.Analysis.Matrix.SimultaneousDiagonalization

/-!
# Simultaneous Orthogonal Diagonalization of Commuting Real Symmetric Matrices

This module proves the simultaneous orthogonal diagonalization theorem for arbitrary pairwise
commuting families of real symmetric matrices: a family `ℱ : Set (Matrix n n ℝ)` of symmetric
matrices is simultaneously diagonalizable by a single real orthogonal matrix `Q ∈ orthogonalGroup
n ℝ` if and only if all matrices in `ℱ` commute pairwise.

## Main declarations

- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute`: every pairwise commuting
  set of real symmetric matrices is simultaneously orthogonally diagonalizable.
- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute`: full `iff`
  characterization of simultaneous orthogonal diagonalizability via pairwise commutativity.
- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute`: indexed-family
  version (for arbitrary index types `ι`).
- `Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute`: two-matrix specialization.
- `Matrix.exists_orthonormal_eigenvectors_of_isSymm_commute`: column-eigenvector and spectral
  reconstruction form `A = Q * diagonal d * Qᵀ`.

## References

* Daniel de Roux, Zedong Peng, David E. Bernal Neira, *Spectral Outer-Approximation Algorithms
  for Binary Semidefinite Problems*, arXiv:2506.18265 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**:
any pairwise commuting set `ℱ` of real symmetric `n × n` matrices is simultaneously diagonalizable
by a single orthogonal matrix `Q ∈ orthogonalGroup n ℝ`. -/
theorem exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)}
    (hSymm : ∀ A ∈ ℱ, A.IsSymm) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᵀ * A * Q = diagonal d := by
  have hS : ∀ A : ℱ, (A : Matrix n n ℝ).IsSymm := fun A ↦ hSymm A.val A.property
  have hC : ∀ A B : ℱ, Commute (A : Matrix n n ℝ) B.val := fun A B ↦ by
    by_cases h : A = B
    · subst h; exact Commute.refl _
    · exact hcomm A.property B.property (Subtype.coe_ne_coe.mpr h)
  obtain ⟨Q, lam, hQ, _, hdiagT, _, _, _⟩ :=
    Matrix.IsSymm.exists_orthogonal_simultaneous_diag hS hC
  exact ⟨Q, hQ, fun A hA ↦ ⟨lam ⟨A, hA⟩, hdiagT ⟨A, hA⟩⟩⟩

/-- **Characterization of simultaneous orthogonal diagonalizability**:
a set `ℱ` of real symmetric `n × n` matrices is simultaneously orthogonally diagonalizable if and
only if its elements commute pairwise. -/
theorem exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)} (hSymm : ∀ A ∈ ℱ, A.IsSymm) :
    (∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᵀ * A * Q = diagonal d) ↔
      ℱ.Pairwise Commute := by
  refine ⟨?_, exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymm⟩
  rintro ⟨Q, hQ, hdiag⟩ A hA B hB _
  obtain ⟨dA, hdA⟩ := hdiag A hA
  obtain ⟨dB, hdB⟩ := hdiag B hB
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hQ_unit : IsUnit Q := isUnit_iff_exists.mpr ⟨Qᵀ, hQQ, hQtQ⟩
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQtQ
  exact Matrix.commute_of_simultaneous_diag hQ_unit (hinv.symm ▸ hdA) (hinv.symm ▸ hdB)

/-- Indexed-family version of simultaneous orthogonal diagonalization for pairwise commuting real
symmetric matrices (the index type `ι` need not be finite). -/
theorem exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute {n ι : Type*}
    [Fintype n] [DecidableEq n] (F : ι → Matrix n n ℝ)
    (hSymm : ∀ r : ι, (F r).IsSymm) (hcomm : Pairwise fun r s ↦ Commute (F r) (F s)) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ r : ι, ∃ d : n → ℝ, Qᵀ * F r * Q = diagonal d := by
  have hSymmSet : ∀ A ∈ Set.range F, A.IsSymm := by
    rintro _ ⟨r, rfl⟩; exact hSymm r
  have hcommSet : (Set.range F).Pairwise Commute := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact hcomm fun h ↦ hne (congrArg F h)
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymmSet hcommSet
  exact ⟨Q, hQ, fun r ↦ hdiag (F r) ⟨r, rfl⟩⟩

/-- Two-matrix characterization of simultaneous orthogonal diagonalizability for real symmetric
matrices `A, B`. -/
theorem exists_mem_orthogonalGroup_diagonal_pair_iff_commute {n : Type*}
    [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∃ Q ∈ orthogonalGroup n ℝ, ∃ dA dB : n → ℝ,
      Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB) ↔ Commute A B := by
  have hSymm : ∀ M ∈ ({A, B} : Set (Matrix n n ℝ)), M.IsSymm := by
    rintro M (rfl | rfl) <;> assumption
  have hiff := exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute hSymm
  have hpair : ({A, B} : Set (Matrix n n ℝ)).Pairwise Commute ↔ Commute A B := by
    refine ⟨fun h ↦ ?_, fun h M hM N hN hne ↦ ?_⟩
    · by_cases hAB : A = B
      · subst hAB; rfl
      · exact h (by simp) (by simp) hAB
    · rcases hM with rfl | rfl <;> rcases hN with rfl | rfl
      · exact absurd rfl hne
      · exact h
      · exact h.symm
      · exact absurd rfl hne
  rw [hpair] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨Q, hQ, dA, dB, hQA, hQB⟩
    refine ⟨Q, hQ, ?_⟩
    rintro M (rfl | rfl)
    · exact ⟨dA, hQA⟩
    · exact ⟨dB, hQB⟩
  · rintro ⟨Q, hQ, hdiag⟩
    obtain ⟨dA, hQA⟩ := hdiag A (by simp)
    obtain ⟨dB, hQB⟩ := hdiag B (by simp)
    exact ⟨Q, hQ, dA, dB, hQA, hQB⟩

/-- Column-eigenvector and spectral reconstruction form of simultaneous orthogonal diagonalization
for a pairwise commuting set of real symmetric matrices. -/
theorem exists_orthonormal_eigenvectors_of_isSymm_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)}
    (hSymm : ∀ A ∈ ℱ, A.IsSymm) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ,
      A = Q * diagonal d * Qᵀ ∧ ∀ j : n, A *ᵥ (fun i ↦ Q i j) = d j • (fun i ↦ Q i j) := by
  obtain ⟨Q, hQ, hdiag⟩ := exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymm hcomm
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  refine ⟨Q, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdiag A hA
  have hA_eq : A = Q * diagonal d * Qᵀ := by
    calc A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal d * Qᵀ := by rw [hd]
  refine ⟨d, hA_eq, fun j ↦ ?_⟩
  have hmul : A * Q = Q * diagonal d := by
    calc A * Q = (Q * diagonal d * Qᵀ) * Q := by rw [hA_eq]
      _ = Q * diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal d := by rw [(mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.mul_one]
  ext i
  have hij := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hij
  simpa [mulVec, dotProduct, mul_comm] using hij

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2` -/

/-- Positive `Fin 2` witness: two non-diagonal commuting symmetric matrices are simultaneously
orthogonally diagonalizable. -/
private theorem simultaneousSymmDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    A.IsSymm ∧ B.IsSymm ∧ Commute A B ∧
      ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, ∃ dA dB : Fin 2 → ℝ,
        Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB := by
  intro A B
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcomm : Commute A B := by
    rw [commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply]
  exact ⟨hA, hB, hcomm, (exists_mem_orthogonalGroup_diagonal_pair_iff_commute hA hB).mpr hcomm⟩

/-- Negative `Fin 2` witness: two non-commuting symmetric matrices are not simultaneously
orthogonally diagonalizable. -/
private theorem not_simultaneousSymmDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    A.IsSymm ∧ B.IsSymm ∧ ¬ Commute A B ∧
      ¬ ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, ∃ dA dB : Fin 2 → ℝ,
        Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB := by
  intro A B
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hnc : ¬ Commute A B := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [A, B, Matrix.mul_apply] at h01
  exact ⟨hA, hB, hnc, mt (exists_mem_orthogonalGroup_diagonal_pair_iff_commute hA hB).mp hnc⟩

end Matrix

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
# Simultaneous Unitary Diagonalization of Commuting Hermitian Matrices

This module proves the simultaneous unitary diagonalization theorem for arbitrary pairwise
commuting families of Hermitian (and real symmetric) matrices over `[RCLike 𝕜]`: a family
`ℱ : Set (Matrix n n 𝕜)` of Hermitian matrices is simultaneously diagonalizable by a single
unitary matrix `Q ∈ unitaryGroup n 𝕜` if and only if all matrices in `ℱ` commute pairwise.

## Main declarations

- `Matrix.exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute`: every pairwise commuting
  set of Hermitian matrices over `𝕜` is simultaneously unitarily diagonalizable with real
  diagonal entries.
- `Matrix.exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute`: full `iff`
  characterization of simultaneous unitary diagonalizability via pairwise commutativity.
- `Matrix.exists_mem_unitaryGroup_forall_diagonal_of_pairwise_commute`: indexed-family version
  (for arbitrary index types `ι`).
- `Matrix.exists_mem_unitaryGroup_diagonal_pair_iff_commute`: two-matrix specialization.
- `Matrix.exists_orthonormal_eigenvectors_of_isHermitian_commute`: column-eigenvector and spectral
  reconstruction form `A = Q * diagonal (fun j ↦ (d j : 𝕜)) * Qᴴ`.

## References

* Joao Basso, Shirshendu Ganguly, Alistair Sinclair, Nikhil Srivastava, Zachary Stier, et al.,
  *On quantum to classical comparison for Davies generators*, arXiv:2510.07267 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

/-- **Simultaneous unitary diagonalization of commuting Hermitian matrices**: any pairwise
commuting set `ℱ` of Hermitian `n × n` matrices over `𝕜` (`[RCLike 𝕜]`) is simultaneously
diagonalizable by a single unitary matrix `Q ∈ unitaryGroup n 𝕜` with real eigenvalues. -/
theorem exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)}
    (hHerm : ∀ A ∈ ℱ, A.IsHermitian) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ unitaryGroup n 𝕜,
      ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᴴ * A * Q = diagonal (fun i ↦ (d i : 𝕜)) := by
  have hH : ∀ A : ℱ, (A : Matrix n n 𝕜).IsHermitian := fun A ↦ hHerm A.val A.property
  have hC : ∀ A B : ℱ, Commute (A : Matrix n n 𝕜) B.val := fun A B ↦ by
    by_cases h : A = B
    · subst h; exact Commute.refl _
    · exact hcomm A.property B.property (Subtype.coe_ne_coe.mpr h)
  obtain ⟨Q, lam, hQ, _, hdiag, _⟩ :=
    Matrix.IsHermitian.exists_unitary_simultaneous_diag hH hC
  refine ⟨Q, hQ, fun A hA ↦ ⟨lam ⟨A, hA⟩, ?_⟩⟩
  simpa [Matrix.star_eq_conjTranspose] using hdiag ⟨A, hA⟩

/-- **Characterization of simultaneous unitary diagonalizability**: a set `ℱ` of Hermitian `n × n`
matrices over `𝕜` is simultaneously unitarily diagonalizable if and only if its elements commute
pairwise. -/
theorem exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)} (hHerm : ∀ A ∈ ℱ, A.IsHermitian) :
    (∃ Q ∈ unitaryGroup n 𝕜,
      ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᴴ * A * Q = diagonal (fun i ↦ (d i : 𝕜))) ↔
      ℱ.Pairwise Commute := by
  refine ⟨?_, exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHerm⟩
  rintro ⟨Q, hQ, hdiag⟩ A hA B hB _
  obtain ⟨dA, hdA⟩ := hdiag A hA
  obtain ⟨dB, hdB⟩ := hdiag B hB
  have hU_mul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hmul_U : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQ_unit : IsUnit Q := isUnit_iff_exists.mpr ⟨Qᴴ, hU_mul, hmul_U⟩
  have hinv : Q⁻¹ = Qᴴ := Matrix.inv_eq_left_inv hmul_U
  exact Matrix.commute_of_simultaneous_diag hQ_unit (hinv.symm ▸ hdA) (hinv.symm ▸ hdB)

/-- Indexed-family version of simultaneous unitary diagonalization for pairwise commuting
Hermitian matrices over `𝕜` (the index type `ι` need not be finite). -/
theorem exists_mem_unitaryGroup_forall_diagonal_of_pairwise_commute {𝕜 n ι : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (F : ι → Matrix n n 𝕜)
    (hHerm : ∀ r : ι, (F r).IsHermitian) (hcomm : Pairwise fun r s ↦ Commute (F r) (F s)) :
    ∃ Q ∈ unitaryGroup n 𝕜,
      ∀ r : ι, ∃ d : n → ℝ, Qᴴ * F r * Q = diagonal (fun i ↦ (d i : 𝕜)) := by
  have hHermSet : ∀ A ∈ Set.range F, A.IsHermitian := by
    rintro _ ⟨r, rfl⟩; exact hHerm r
  have hcommSet : (Set.range F).Pairwise Commute := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact hcomm fun h ↦ hne (congrArg F h)
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHermSet hcommSet
  exact ⟨Q, hQ, fun r ↦ hdiag (F r) ⟨r, rfl⟩⟩

/-- Two-matrix characterization of simultaneous unitary diagonalizability for Hermitian matrices
`A, B` over `𝕜`. -/
theorem exists_mem_unitaryGroup_diagonal_pair_iff_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∃ Q ∈ unitaryGroup n 𝕜, ∃ dA dB : n → ℝ,
      Qᴴ * A * Q = diagonal (fun i ↦ (dA i : 𝕜)) ∧
      Qᴴ * B * Q = diagonal (fun i ↦ (dB i : 𝕜))) ↔ Commute A B := by
  have hHerm : ∀ M ∈ ({A, B} : Set (Matrix n n 𝕜)), M.IsHermitian := by
    rintro M (rfl | rfl) <;> assumption
  have hiff := exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute hHerm
  have hpair : ({A, B} : Set (Matrix n n 𝕜)).Pairwise Commute ↔ Commute A B := by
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

/-- Column-eigenvector and spectral reconstruction form of simultaneous unitary diagonalization
for a pairwise commuting set of Hermitian matrices over `𝕜`. -/
theorem exists_orthonormal_eigenvectors_of_isHermitian_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)}
    (hHerm : ∀ A ∈ ℱ, A.IsHermitian) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ unitaryGroup n 𝕜, ∀ A ∈ ℱ, ∃ d : n → ℝ,
      A = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ ∧
      ∀ j : n, A *ᵥ (fun i ↦ Q i j) = (d j : 𝕜) • (fun i ↦ Q i j) := by
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHerm hcomm
  have hQQ : Q * Qᴴ = 1 := (mem_unitaryGroup_iff).mp hQ
  refine ⟨Q, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdiag A hA
  have hA_eq : A = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ := by
    calc A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ := by rw [hd]
  refine ⟨d, hA_eq, fun j ↦ ?_⟩
  have hmul : A * Q = Q * diagonal (fun i ↦ (d i : 𝕜)) := by
    have hQhQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hQ
    calc A * Q = (Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ) * Q := by rw [hA_eq]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) := by rw [hQhQ, Matrix.mul_one]
  ext i
  have hij := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hij
  simpa [mulVec, dotProduct, mul_comm] using hij

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2` -/

/-- Positive `Fin 2` witness: two non-diagonal commuting complex Hermitian matrices (e.g., Pauli
`Y` and `I + 2Y`) are simultaneously unitarily diagonalizable. -/
private theorem simultaneousHermitianDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, -2 * Complex.I; 2 * Complex.I, 1]
    A.IsHermitian ∧ B.IsHermitian ∧ Commute A B ∧
      ∃ Q ∈ unitaryGroup (Fin 2) ℂ, ∃ dA dB : Fin 2 → ℝ,
        Qᴴ * A * Q = diagonal (fun i ↦ (dA i : ℂ)) ∧
        Qᴴ * B * Q = diagonal (fun i ↦ (dB i : ℂ)) := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hcomm : Commute A B := by
    rw [commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply] <;> ring
  exact ⟨hA, hB, hcomm, (exists_mem_unitaryGroup_diagonal_pair_iff_commute hA hB).mpr hcomm⟩

/-- Negative `Fin 2` witness: two non-commuting complex Hermitian matrices (Pauli `Z` and `Y`) are
not simultaneously unitarily diagonalizable. -/
private theorem not_simultaneousHermitianDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    A.IsHermitian ∧ B.IsHermitian ∧ ¬ Commute A B ∧
      ¬ ∃ Q ∈ unitaryGroup (Fin 2) ℂ, ∃ dA dB : Fin 2 → ℝ,
        Qᴴ * A * Q = diagonal (fun i ↦ (dA i : ℂ)) ∧
        Qᴴ * B * Q = diagonal (fun i ↦ (dB i : ℂ)) := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hnc : ¬ Commute A B := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  exact ⟨hA, hB, hnc, mt (exists_mem_unitaryGroup_diagonal_pair_iff_commute hA hB).mp hnc⟩

end Matrix

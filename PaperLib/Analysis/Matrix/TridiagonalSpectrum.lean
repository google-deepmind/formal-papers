/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Symmetric and Periodic Tridiagonal Matrices: Spectral Enclosures, Truncation, and Block Bounds

This module develops Layer 3 infrastructure for real symmetric tridiagonal matrices
(`Matrix.symTridiag`) and periodic symmetric tridiagonal matrices (`Matrix.periodicSymTridiag`),
including spectral radius (`Matrix.IsHermitian.spectralRadius`), Gershgorin/Rayleigh/Frobenius
spectral enclosures, entrywise threshold truncation (`Matrix.entryTruncateGe`,
`Matrix.entryTruncateLt`) with deterministic `3 * τ` top-eigenvalue bounds, zero-off-diagonal
contiguous block decomposition (`Matrix.symTridiagMaxBlockSize`) with window Frobenius bounds,
cyclic-shift orthogonal similarity for periodic tridiagonal matrices with a vanishing off-diagonal
weight, and concrete `Fin 2` and `Fin 3` witnesses.

## Main declarations

- **Tridiagonal constructors**: `Matrix.symTridiag`, `Matrix.periodicSymTridiag`, entry lemmas,
  `IsSymm`/`IsHermitian`, linearity, continuity, measurability, and
  `Matrix.periodicSymTridiag_eq_symTridiag_of_last_eq_zero`.
- **Spectral radius and general enclosures**: `Matrix.IsHermitian.spectralRadius`,
  `Matrix.IsHermitian.spectralRadius_eq_l2_opNorm`,
  `Matrix.IsHermitian.apply_self_le_maxEigenvalue`, `Matrix.IsHermitian.sup'_diag_le_maxEigenvalue`,
  `Matrix.IsHermitian.abs_eigenvalues₀_le_sup'_rowAbsSum`,
  `Matrix.IsHermitian.spectralRadius_le_sup'_rowAbsSum`,
  `Matrix.IsHermitian.abs_eigenvalues₀_zero_add_sub_le_spectralRadius`,
  `Matrix.IsSymm.trace_mul_self_eq_sum_sq`,
  `Matrix.IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues₀`,
  `Matrix.IsHermitian.sq_eigenvalues₀_le_trace_mul_self`,
  `Matrix.IsHermitian.abs_eigenvalues₀_le_sqrt_trace_mul_self`.
- **Tridiagonal spectral enclosures**: `Matrix.trace_symTridiag_mul_self`,
  `Matrix.trace_periodicSymTridiag_mul_self`, `Matrix.symTridiag_spectral_inclusion`,
  `Matrix.periodicSymTridiag_spectral_inclusion`.
- **Entrywise threshold truncation**: `Matrix.entryTruncateGe`, `Matrix.entryTruncateLt`,
  `Matrix.entryTruncateGe_symTridiag`, `Matrix.entryTruncateGe_periodicSymTridiag`,
  `Matrix.abs_maxEigenvalue_symTridiag_sub_entryTruncateGe_le`,
  `Matrix.abs_maxEigenvalue_periodicSymTridiag_sub_entryTruncateGe_le`.
- **Block decomposition**: `Matrix.symTridiagMaxBlockSize`, `Matrix.le_symTridiagMaxBlockSize_iff`,
  `Matrix.sq_maxEigenvalue_symTridiag_le_window_of_maxBlockSize_le`,
  `Matrix.sq_maxEigenvalue_symTridiag_le_cyclic_window_of_maxBlockSize_le`.
- **Cyclic shift orthogonal similarity**: `Matrix.cyclicShiftPerm`,
  `Matrix.periodicSymTridiag_eq_permMatrix_mul_symTridiag_mul_transpose`,
  `Matrix.eigenvalues₀_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero`,
  `Matrix.maxEigenvalue_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero`.
- **Witnesses**: `Matrix.symTridiag_fin_two_witness`, `Matrix.symTridiag_fin_three_block_witness`,
  `Matrix.periodicSymTridiag_fin_three_cyclic_shift_witness`.

## References

* Junaid Majeed Bhat, Gaëtan Cane, Cédric Bernardin, Abhishek Dhar, *Heat Transport in an
  Ordered Harmonic Chain in Presence of a Uniform Magnetic Field*, arXiv:2106.12069 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Symmetric Tridiagonal and Periodic Symmetric Tridiagonal Matrices -/

section TridiagonalMatrices

/-- Real `N × N` symmetric tridiagonal matrix with diagonal entries `a : Fin N → ℝ` and
superdiagonal and subdiagonal entries `b : Fin (N - 1) → ℝ`. -/
def symTridiag (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if h₁ : i.val + 1 = j.val then b ⟨i.val, by omega⟩
    else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩
    else 0

/-- Definitional expansion of `Matrix.symTridiag`. -/
theorem symTridiag_def (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    symTridiag N a b = Matrix.of fun i j ↦
      if i = j then a i
      else if h₁ : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else 0 := rfl

private lemma symTridiag_apply_eq {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (i j : Fin N) :
    symTridiag N a b i j =
      if i = j then a i
      else if h₁ : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else 0 := rfl

@[simp, grind =] theorem symTridiag_apply_self {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (i : Fin N) : symTridiag N a b i i = a i := by
  simp [symTridiag_apply_eq]

/-- Diagonal entries of `Matrix.symTridiag`. -/
theorem symTridiag_diag {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    diag (symTridiag N a b) = a :=
  funext (symTridiag_apply_self a b)

@[simp, grind =] theorem symTridiag_succ {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    symTridiag N a b ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = b i := by
  have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [symTridiag_apply_eq]
  split_ifs with h0 h1
  · exact absurd h0 hne
  · rfl
  · exfalso; exact h1 rfl
  · exfalso; exact h1 rfl

@[simp, grind =] theorem symTridiag_pred {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    symTridiag N a b ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = b i := by
  have hne : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [symTridiag_apply_eq]
  split_ifs with h0 h1 h2
  · exact absurd h0 hne
  · dsimp at h1; omega
  · rfl
  · exfalso; exact h2 rfl

/-- Entries of `Matrix.symTridiag` outside the main diagonal and adjacent off-diagonals vanish. -/
theorem symTridiag_eq_zero_of_dist_gt_one {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    {i j : Fin N} (hij : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    symTridiag N a b i j = 0 := by
  rw [symTridiag_apply_eq]
  simp only [hij, h1, h2, ↓reduceIte, ↓reduceDIte]

@[simp, grind =] theorem symTridiag_transpose {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b)ᵀ = symTridiag N a b := by
  ext i j
  rw [transpose_apply, symTridiag_apply_eq, symTridiag_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · have h2 : j.val + 1 ≠ i.val := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, hji, h1, h2]

/-- Every `Matrix.symTridiag N a b` is symmetric. -/
theorem isSymm_symTridiag (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).IsSymm := symTridiag_transpose a b

/-- Every `Matrix.symTridiag N a b` is Hermitian over `ℝ`. -/
theorem isHermitian_symTridiag (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).IsHermitian := symTridiag_transpose a b

@[simp] theorem symTridiag_zero (N : ℕ) :
    symTridiag N (0 : Fin N → ℝ) (0 : Fin (N - 1) → ℝ) = 0 := by
  ext i j; rw [Matrix.zero_apply, symTridiag_apply_eq]; split_ifs <;> rfl

theorem symTridiag_add {N : ℕ} (a₁ a₂ : Fin N → ℝ) (b₁ b₂ : Fin (N - 1) → ℝ) :
    symTridiag N a₁ b₁ + symTridiag N a₂ b₂ = symTridiag N (a₁ + a₂) (b₁ + b₂) := by
  ext i j; rw [Matrix.add_apply, symTridiag_apply_eq, symTridiag_apply_eq, symTridiag_apply_eq]
  split_ifs <;> simp

theorem symTridiag_smul {N : ℕ} (c : ℝ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    c • symTridiag N a b = symTridiag N (c • a) (c • b) := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, symTridiag_apply_eq, symTridiag_apply_eq]
  split_ifs <;> simp

theorem symTridiag_neg {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    -symTridiag N a b = symTridiag N (-a) (-b) := by
  simpa [neg_one_smul] using symTridiag_smul (-1) a b

theorem symTridiag_sub {N : ℕ} (a₁ a₂ : Fin N → ℝ) (b₁ b₂ : Fin (N - 1) → ℝ) :
    symTridiag N a₁ b₁ - symTridiag N a₂ b₂ = symTridiag N (a₁ - a₂) (b₁ - b₂) := by
  simp only [sub_eq_add_neg, symTridiag_neg, symTridiag_add]

/-- `Matrix.symTridiag` is continuous in `(a, b)`. -/
@[fun_prop] theorem continuous_symTridiag (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦ symTridiag N p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [symTridiag_apply_eq]
  split_ifs
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

/-- `Matrix.symTridiag` is Borel measurable in `(a, b)`. -/
@[fun_prop] theorem measurable_symTridiag (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦ symTridiag N p.1 p.2) :=
  (continuous_symTridiag N).measurable

/-- Real `N × N` periodic symmetric tridiagonal matrix with diagonal entries `a : Fin N → ℝ`
and cyclic off-diagonal weights `b : Fin N → ℝ`. For `N ≥ 3`, the entry `(i, i + 1 mod N)` and
its transpose `(i + 1 mod N, i)` equal `b i`; for all `N`, the symmetrized formula guarantees
`IsSymm` and `IsHermitian`. -/
def periodicSymTridiag (N : ℕ) (a b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else (if (i.val + 1) % N = j.val then b i else 0) + (if (j.val + 1) % N = i.val then b j else 0)

/-- Definitional expansion of `Matrix.periodicSymTridiag`. -/
theorem periodicSymTridiag_def (N : ℕ) (a b : Fin N → ℝ) :
    periodicSymTridiag N a b = Matrix.of fun i j ↦
      if i = j then a i
      else (if (i.val + 1) % N = j.val then b i else 0) +
        (if (j.val + 1) % N = i.val then b j else 0) := rfl

private lemma periodicSymTridiag_apply_eq {N : ℕ} (a b : Fin N → ℝ) (i j : Fin N) :
    periodicSymTridiag N a b i j =
      if i = j then a i
      else (if (i.val + 1) % N = j.val then b i else 0) +
        (if (j.val + 1) % N = i.val then b j else 0) := rfl

@[simp, grind =] theorem periodicSymTridiag_apply_self {N : ℕ} (a b : Fin N → ℝ) (i : Fin N) :
    periodicSymTridiag N a b i i = a i := by simp [periodicSymTridiag_apply_eq]

/-- Diagonal entries of `Matrix.periodicSymTridiag`. -/
theorem periodicSymTridiag_diag {N : ℕ} (a b : Fin N → ℝ) :
    diag (periodicSymTridiag N a b) = a :=
  funext (periodicSymTridiag_apply_self a b)

private lemma mod_succ_ne_self {N : ℕ} (hN : 2 ≤ N) {i : ℕ} (hi : i < N) :
    (i + 1) % N ≠ i := by
  by_cases h1 : i + 1 < N
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [show i + 1 = N by omega, Nat.mod_self]; omega

private lemma mod_succ_succ_ne_self {N : ℕ} (hN : 3 ≤ N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : (i + 1) % N = j) : (j + 1) % N ≠ i := by
  by_cases h1 : i + 1 < N
  · rw [Nat.mod_eq_of_lt h1] at hij; subst hij
    by_cases h2 : i + 1 + 1 < N
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [show i + 1 + 1 = N by omega, Nat.mod_self]; omega
  · rw [show i + 1 = N by omega, Nat.mod_self] at hij; subst hij
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma prev_succ_mod {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ((i.val + N - 1) % N + 1) % N = i.val := by
  rw [Nat.mod_add_mod, show i.val + N - 1 + 1 = i.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private lemma eq_prev_of_succ_mod_eq {N : ℕ} (hN : 1 ≤ N) {i j : Fin N}
    (h : (j.val + 1) % N = i.val) : j = ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩ := by
  apply Fin.ext; dsimp
  have hmod : ((j.val + 1) % N + (N - 1)) % N = (i.val + (N - 1)) % N :=
    congrArg (fun x ↦ (x + (N - 1)) % N) h
  rw [Nat.mod_add_mod, show j.val + 1 + (N - 1) = j.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt, show i.val + (N - 1) = i.val + N - 1 by omega] at hmod
  exact hmod

@[simp, grind =] theorem periodicSymTridiag_apply_succ_mod {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → ℝ)
    (i : Fin N) :
    periodicSymTridiag N a b i ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = b i := by
  have hne : i ≠ ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := fun h ↦
    mod_succ_ne_self (by omega) i.isLt (congrArg Fin.val h).symm
  have hnot : (((i.val + 1) % N) + 1) % N ≠ i.val :=
    mod_succ_succ_ne_self hN i.isLt (Nat.mod_lt _ (by omega)) rfl
  rw [periodicSymTridiag_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]

@[simp, grind =] theorem periodicSymTridiag_apply_pred_mod {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → ℝ)
    (i : Fin N) :
    periodicSymTridiag N a b ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ i = b i := by
  have hne : ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ ≠ i := fun h ↦
    mod_succ_ne_self (by omega) i.isLt (congrArg Fin.val h)
  have hnot : (((i.val + 1) % N) + 1) % N ≠ i.val :=
    mod_succ_succ_ne_self hN i.isLt (Nat.mod_lt _ (by omega)) rfl
  rw [periodicSymTridiag_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]

/-- Off-diagonal entries of `Matrix.periodicSymTridiag` outside the cyclic neighbors vanish. -/
theorem periodicSymTridiag_eq_zero_of_not_adj {N : ℕ} (a b : Fin N → ℝ) {i j : Fin N}
    (hij : i ≠ j) (h1 : (i.val + 1) % N ≠ j.val) (h2 : (j.val + 1) % N ≠ i.val) :
    periodicSymTridiag N a b i j = 0 := by
  rw [periodicSymTridiag_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]

@[simp, grind =] theorem periodicSymTridiag_transpose {N : ℕ} (a b : Fin N → ℝ) :
    (periodicSymTridiag N a b)ᵀ = periodicSymTridiag N a b := by
  ext i j; rw [transpose_apply, periodicSymTridiag_apply_eq, periodicSymTridiag_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_comm]

/-- Every `Matrix.periodicSymTridiag N a b` is symmetric. -/
theorem isSymm_periodicSymTridiag (N : ℕ) (a b : Fin N → ℝ) :
    (periodicSymTridiag N a b).IsSymm := periodicSymTridiag_transpose a b

/-- Every `Matrix.periodicSymTridiag N a b` is Hermitian over `ℝ`. -/
theorem isHermitian_periodicSymTridiag (N : ℕ) (a b : Fin N → ℝ) :
    (periodicSymTridiag N a b).IsHermitian := periodicSymTridiag_transpose a b

@[simp] theorem periodicSymTridiag_zero (N : ℕ) :
    periodicSymTridiag N (0 : Fin N → ℝ) (0 : Fin N → ℝ) = 0 := by
  ext i j; rw [Matrix.zero_apply, periodicSymTridiag_apply_eq]; split_ifs <;> simp

theorem periodicSymTridiag_add {N : ℕ} (a₁ a₂ b₁ b₂ : Fin N → ℝ) :
    periodicSymTridiag N a₁ b₁ + periodicSymTridiag N a₂ b₂ =
      periodicSymTridiag N (a₁ + a₂) (b₁ + b₂) := by
  ext i j
  rw [Matrix.add_apply, periodicSymTridiag_apply_eq, periodicSymTridiag_apply_eq,
    periodicSymTridiag_apply_eq]
  simp only [Pi.add_apply]; split_ifs <;> ring

theorem periodicSymTridiag_smul {N : ℕ} (c : ℝ) (a b : Fin N → ℝ) :
    c • periodicSymTridiag N a b = periodicSymTridiag N (c • a) (c • b) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, periodicSymTridiag_apply_eq, periodicSymTridiag_apply_eq]
  simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem periodicSymTridiag_neg {N : ℕ} (a b : Fin N → ℝ) :
    -periodicSymTridiag N a b = periodicSymTridiag N (-a) (-b) := by
  simpa [neg_one_smul] using periodicSymTridiag_smul (-1) a b

theorem periodicSymTridiag_sub {N : ℕ} (a₁ a₂ b₁ b₂ : Fin N → ℝ) :
    periodicSymTridiag N a₁ b₁ - periodicSymTridiag N a₂ b₂ =
      periodicSymTridiag N (a₁ - a₂) (b₁ - b₂) := by
  simp only [sub_eq_add_neg, periodicSymTridiag_neg, periodicSymTridiag_add]

/-- `Matrix.periodicSymTridiag` is continuous in `(a, b)`. -/
@[fun_prop] theorem continuous_periodicSymTridiag (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ periodicSymTridiag N p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [periodicSymTridiag_apply_eq]
  split_ifs
  · exact (continuous_apply i).comp continuous_fst
  · exact ((continuous_apply i).comp continuous_snd).add ((continuous_apply j).comp continuous_snd)
  · exact ((continuous_apply i).comp continuous_snd).add continuous_const
  · exact continuous_const.add ((continuous_apply j).comp continuous_snd)
  · exact continuous_const

/-- `Matrix.periodicSymTridiag` is Borel measurable in `(a, b)`. -/
@[fun_prop] theorem measurable_periodicSymTridiag (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ periodicSymTridiag N p.1 p.2) :=
  (continuous_periodicSymTridiag N).measurable

end TridiagonalMatrices

/-! ### 2. Spectral Radius and General Hermitian Spectral Enclosures -/

section SpectralEnclosures

section GeneralHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The spectral radius of a Hermitian matrix on a nonempty finite index type, defined as
`max |λ_max(A)| |λ_min(A)|` and equal to the Euclidean `ℓ²` operator norm `‖A‖`. -/
noncomputable def IsHermitian.spectralRadius {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  max |hA.maxEigenvalue| |hA.minEigenvalue|

/-- Definitional expansion of `Matrix.IsHermitian.spectralRadius`. -/
theorem IsHermitian.spectralRadius_def {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.spectralRadius = max |hA.maxEigenvalue| |hA.minEigenvalue| := rfl

/-- The spectral radius of a Hermitian matrix coincides with its Euclidean operator norm `‖A‖`. -/
theorem IsHermitian.spectralRadius_eq_l2_opNorm {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.spectralRadius = ‖A‖ := by
  rw [spectralRadius_def, max_comm, ← hA.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]

/-- `Matrix.IsHermitian.spectralRadius` is nonnegative. -/
theorem IsHermitian.spectralRadius_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    0 ≤ hA.spectralRadius := le_max_of_le_left (abs_nonneg _)

/-- Every eigenvalue `hA.eigenvalues₀ k` has absolute value at most `hA.spectralRadius`. -/
theorem IsHermitian.abs_eigenvalues₀_le_spectralRadius {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) : |hA.eigenvalues₀ k| ≤ hA.spectralRadius := by
  rw [spectralRadius_def, abs_le]
  exact ⟨by linarith [hA.minEigenvalue_le_eigenvalues₀ k, neg_abs_le hA.minEigenvalue,
      le_max_right |hA.maxEigenvalue| |hA.minEigenvalue|],
    by linarith [hA.eigenvalues₀_le_maxEigenvalue k, le_abs_self hA.maxEigenvalue,
      le_max_left |hA.maxEigenvalue| |hA.minEigenvalue|]⟩

/-- The largest eigenvalue is bounded above by the spectral radius. -/
theorem IsHermitian.maxEigenvalue_le_spectralRadius {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.maxEigenvalue ≤ hA.spectralRadius := (le_abs_self _).trans (le_max_left _ _)

/-- The absolute value of the largest eigenvalue is at most the spectral radius. -/
theorem IsHermitian.abs_maxEigenvalue_le_spectralRadius {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    |hA.maxEigenvalue| ≤ hA.spectralRadius := le_max_left _ _

/-- The absolute value of the smallest eigenvalue is at most the spectral radius. -/
theorem IsHermitian.abs_minEigenvalue_le_spectralRadius {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    |hA.minEigenvalue| ≤ hA.spectralRadius := le_max_right _ _

/-- Weyl perturbation bound for `maxEigenvalue` in terms of `spectralRadius`:
`|λ_max(A + B) - λ_max(A)| ≤ ρ_sp(B)`. -/
theorem IsHermitian.abs_maxEigenvalue_add_sub_le_spectralRadius {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(hA.add hB).maxEigenvalue - hA.maxEigenvalue| ≤ hB.spectralRadius := by
  rw [hB.spectralRadius_eq_l2_opNorm]
  simpa only [add_sub_cancel_left] using (hA.add hB).abs_maxEigenvalue_sub_le_l2_opNorm hA

/-- Weyl perturbation bound for `eigenvalues₀ ⟨0, _⟩` in terms of `spectralRadius`. -/
theorem IsHermitian.abs_eigenvalues₀_zero_add_sub_le_spectralRadius {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤ hB.spectralRadius := by
  rw [← IsHermitian.maxEigenvalue_def, ← IsHermitian.maxEigenvalue_def]
  exact hA.abs_maxEigenvalue_add_sub_le_spectralRadius hB

/-- Gershgorin upper bound on every sorted eigenvalue of a Hermitian matrix over `[RCLike 𝕜]`. -/
theorem IsHermitian.abs_eigenvalues₀_le_sup'_rowNormSum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k| ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [(hA.eigenvalues_apply_equivOfCardEq k).symm]
  have hv_ne : (hA.eigenvectorBasis (e k)).ofLp ≠ 0 := fun h0 ↦ by
    have h1 := hA.eigenvectorBasis.norm_eq_one (e k)
    rw [show hA.eigenvectorBasis (e k) = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) ((hA.eigenvalues (e k) : ℝ) : 𝕜) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    change A *ᵥ (hA.eigenvectorBasis (e k)).ofLp =
      ((hA.eigenvalues (e k) : ℝ) : 𝕜) • (hA.eigenvectorBasis (e k)).ofLp
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hA.mulVec_eigenvectorBasis (e k)
  obtain ⟨i, hi⟩ := _root_.eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have htri := norm_add_le (((hA.eigenvalues (e k) : ℝ) : 𝕜) - A i i) (A i i)
  rw [sub_add_cancel, RCLike.norm_ofReal] at htri
  exact (by linarith : |hA.eigenvalues (e k)| ≤ ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖).trans
    (Finset.le_sup' (fun m ↦ ‖A m m‖ + ∑ j ∈ Finset.univ.erase m, ‖A m j‖) (Finset.mem_univ i))

/-- Gershgorin upper bound on the spectral radius of a Hermitian matrix over `[RCLike 𝕜]`. -/
theorem IsHermitian.spectralRadius_le_sup'_rowNormSum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.spectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ‖A i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  rw [spectralRadius_def, maxEigenvalue_def, minEigenvalue_eq_eigenvalues₀_last]
  exact max_le (hA.abs_eigenvalues₀_le_sup'_rowNormSum _)
    (hA.abs_eigenvalues₀_le_sup'_rowNormSum _)

end GeneralHermitian

section RealHermitian

/-- For a real symmetric matrix `A`, `(A * A).trace = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem IsSymm.trace_mul_self_eq_sum_sq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : (A * A).trace = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply j i, sq]

section FintypeOnly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real Hermitian matrix `A`, `(A * A).trace = ∑ k, (hA.eigenvalues₀ k) ^ 2`. -/
theorem IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ k : Fin (Fintype.card ι), (hA.eigenvalues₀ k) ^ 2 := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hsq : A * A = U * diagonal (fun i ↦ (hA.eigenvalues i) ^ 2) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    calc (U * diagonal hA.eigenvalues * star U) * (U * diagonal hA.eigenvalues * star U)
        = U * diagonal hA.eigenvalues * (star U * U) * diagonal hA.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * star U := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hA.eigenvalues i) ^ 2) * star U := by
          rw [diagonal_mul_diagonal,
            show (fun i ↦ hA.eigenvalues i * hA.eigenvalues i) = fun i ↦ (hA.eigenvalues i) ^ 2
              from funext fun _ ↦ (sq _).symm]
  rw [hsq, trace_mul_cycle, hU_mul, Matrix.one_mul, trace_diagonal,
    ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hA.eigenvalues_apply_equivOfCardEq]

/-- Frobenius trace upper bound on `(hA.eigenvalues₀ k) ^ 2`. -/
theorem IsHermitian.sq_eigenvalues₀_le_trace_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) : (hA.eigenvalues₀ k) ^ 2 ≤ (A * A).trace := by
  rw [hA.trace_mul_self_eq_sum_sq_eigenvalues₀]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (hA.eigenvalues₀ j)) (Finset.mem_univ k)

/-- Frobenius trace upper bound on `|hA.eigenvalues₀ k|`. -/
theorem IsHermitian.abs_eigenvalues₀_le_sqrt_trace_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) : |hA.eigenvalues₀ k| ≤ Real.sqrt ((A * A).trace) :=
  Real.abs_le_sqrt (hA.sq_eigenvalues₀_le_trace_mul_self k)

end FintypeOnly

section NonemptyRealHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Diagonal lower bound `A i i ≤ hA.maxEigenvalue` for every `i`. -/
theorem IsHermitian.apply_self_le_maxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A i i ≤ hA.maxEigenvalue := by
  have h := hA.dotProduct_le_maxEigenvalue_mul (Pi.single i 1)
  rwa [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one,
    single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h

/-- Maximum diagonal lower bound `sup'_i A i i ≤ hA.maxEigenvalue`. -/
theorem IsHermitian.sup'_diag_le_maxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i i) ≤ hA.maxEigenvalue :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hA.apply_self_le_maxEigenvalue i

/-- Real Gershgorin upper bound on every sorted eigenvalue `|hA.eigenvalues₀ k|`. -/
theorem IsHermitian.abs_eigenvalues₀_le_sup'_rowAbsSum {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k| ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |A i i| + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  simpa only [Real.norm_eq_abs] using hA.abs_eigenvalues₀_le_sup'_rowNormSum k

/-- Real Gershgorin upper bound on `hA.spectralRadius`. -/
theorem IsHermitian.spectralRadius_le_sup'_rowAbsSum {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.spectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |A i i| + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  simpa only [Real.norm_eq_abs] using hA.spectralRadius_le_sup'_rowNormSum

/-- Frobenius trace upper bound on `(hA.maxEigenvalue) ^ 2`. -/
theorem IsHermitian.sq_maxEigenvalue_le_trace_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.maxEigenvalue ^ 2 ≤ (A * A).trace := by
  rw [IsHermitian.maxEigenvalue_def]
  exact hA.sq_eigenvalues₀_le_trace_mul_self ⟨0, Fintype.card_pos⟩

/-- Frobenius trace upper bound on `hA.spectralRadius ^ 2`. -/
theorem IsHermitian.sq_spectralRadius_le_trace_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.spectralRadius ^ 2 ≤ (A * A).trace := by
  rw [IsHermitian.spectralRadius_def, IsHermitian.maxEigenvalue_def,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  rcases le_total |hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩|
      |hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| with h | h
  · rw [max_eq_right h, sq_abs]; exact hA.sq_eigenvalues₀_le_trace_mul_self _
  · rw [max_eq_left h, sq_abs]; exact hA.sq_eigenvalues₀_le_trace_mul_self _

/-- Frobenius trace upper bound on `hA.spectralRadius`. -/
theorem IsHermitian.spectralRadius_le_sqrt_trace_mul_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.spectralRadius ≤ Real.sqrt ((A * A).trace) :=
  (abs_of_nonneg hA.spectralRadius_nonneg) ▸
    Real.abs_le_sqrt hA.sq_spectralRadius_le_trace_mul_self

end NonemptyRealHermitian

end RealHermitian

section TridiagonalSpecializations

private lemma sum_erase_indicator_eq_of_unique {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (g : Fin N → ℝ) (i q : Fin N) (hqi : q ≠ i) (hq : ∀ j : Fin N, P j ↔ j = q) :
    (∑ j ∈ Finset.univ.erase i, if P j then g j else 0) = g q := by
  rw [Finset.sum_eq_single q]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd ((hq q).mpr rfl) h
  · intro j _ hjq; exact ite_eq_right_iff.mpr fun h ↦ absurd ((hq j).mp h) hjq
  · intro hnm; exact absurd (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩) hnm

private lemma sum_erase_eq_two_neighbors_of_symTridiag (N : ℕ) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i, f (symTridiag N a b i j)) =
      (if h : 0 < i.val then f (b ⟨i.val - 1, by omega⟩) else 0) +
        (if h : i.val + 1 < N then f (b ⟨i.val, by omega⟩) else 0) := by
  have hsplit : ∑ j ∈ Finset.univ.erase i, f (symTridiag N a b i j) =
      (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then f (symTridiag N a b i j) else 0) +
        (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then f (symTridiag N a b i j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases h1 : j.val + 1 = i.val
    · simp [h1, show i.val + 1 ≠ j.val by omega]
    · by_cases h2 : i.val + 1 = j.val
      · simp [h1, h2]
      · simp [h1, h2, symTridiag_eq_zero_of_dist_gt_one _ _ (Finset.mem_erase.mp hj).1.symm h2 h1,
          hf0]
  rw [hsplit]
  congr 1
  · split_ifs with hi0
    · rw [sum_erase_indicator_eq_of_unique (fun j : Fin N ↦ j.val + 1 = i.val)
        (fun j ↦ f (symTridiag N a b i j)) i ⟨i.val - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun j ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩)]
      have hpred := symTridiag_pred a b ⟨i.val - 1, by omega⟩
      rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i from Fin.ext (by dsimp; omega)] at hpred
      exact congrArg f hpred
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · split_ifs with hiN
    · rw [sum_erase_indicator_eq_of_unique (fun j : Fin N ↦ i.val + 1 = j.val)
        (fun j ↦ f (symTridiag N a b i j)) i ⟨i.val + 1, hiN⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩)]
      exact congrArg f (symTridiag_succ a b ⟨i.val, by omega⟩)
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Explicit squared Frobenius trace identity for a symmetric tridiagonal matrix:
`((symTridiag N a b) * (symTridiag N a b)).trace = ∑ i, (a i)^2 + 2 * ∑ i, (b i)^2`. -/
theorem trace_symTridiag_mul_self (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    ((symTridiag N a b) * (symTridiag N a b)).trace =
      (∑ i : Fin N, (a i) ^ 2) + 2 * ∑ i : Fin (N - 1), (b i) ^ 2 := by
  rw [(isSymm_symTridiag N a b).trace_mul_self_eq_sum_sq]
  have hrow : ∀ i : Fin N, (∑ j : Fin N, (symTridiag N a b i j) ^ 2) =
      (a i) ^ 2 + (if h : 0 < i.val then (b ⟨i.val - 1, by omega⟩) ^ 2 else 0) +
        (if h : i.val + 1 < N then (b ⟨i.val, by omega⟩) ^ 2 else 0) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), symTridiag_apply_self,
      sum_erase_eq_two_neighbors_of_symTridiag N (· ^ 2) (by norm_num) a b i, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]
  cases N with
  | zero => simp
  | succ n =>
    have hs1 : (∑ i : Fin (n + 1), if h : 0 < i.val then (b ⟨i.val - 1, by omega⟩) ^ 2 else 0) =
        ∑ k : Fin (n + 1 - 1), (b k) ^ 2 := by rw [Fin.sum_univ_succ]; simp
    have hs2 : (∑ i : Fin (n + 1), if h : i.val + 1 < n + 1 then (b ⟨i.val, by omega⟩) ^ 2 else 0) =
        ∑ k : Fin (n + 1 - 1), (b k) ^ 2 := by rw [Fin.sum_univ_castSucc]; simp
    rw [hs1, hs2]; ring

/-- Explicit squared Frobenius trace identity for a periodic symmetric tridiagonal matrix (`3 ≤ N`):
`((periodicSymTridiag N a b) * (periodicSymTridiag N a b)).trace = ∑ i, (a i)^2 + 2 * ∑ i, (b i)^2`.
-/
theorem trace_periodicSymTridiag_mul_self {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → ℝ) :
    ((periodicSymTridiag N a b) * (periodicSymTridiag N a b)).trace =
      (∑ i : Fin N, (a i) ^ 2) + 2 * ∑ i : Fin N, (b i) ^ 2 := by
  rw [(isSymm_periodicSymTridiag N a b).trace_mul_self_eq_sum_sq]
  let nxt (i : Fin N) : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  let prv (i : Fin N) : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_succ : ∀ i : Fin N, ((prv i).val + 1) % N = i.val := prev_succ_mod (by omega)
  have hrow : ∀ i : Fin N, (∑ j : Fin N, (periodicSymTridiag N a b i j) ^ 2) =
      (a i) ^ 2 + (b (prv i)) ^ 2 + (b i) ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), periodicSymTridiag_apply_self]
    have hsplit : ∑ j ∈ Finset.univ.erase i, (periodicSymTridiag N a b i j) ^ 2 =
        (∑ j ∈ Finset.univ.erase i,
          if (j.val + 1) % N = i.val then (periodicSymTridiag N a b i j) ^ 2 else 0) +
        (∑ j ∈ Finset.univ.erase i,
          if (i.val + 1) % N = j.val then (periodicSymTridiag N a b i j) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases h1 : (j.val + 1) % N = i.val
      · simp [h1, mod_succ_succ_ne_self hN j.isLt i.isLt h1]
      · by_cases h2 : (i.val + 1) % N = j.val
        · simp [h1, h2]
        · simp [h1, h2, periodicSymTridiag_eq_zero_of_not_adj _ _
            (Finset.mem_erase.mp hj).1.symm h2 h1]
    have h1 : (∑ j ∈ Finset.univ.erase i,
        if (j.val + 1) % N = i.val then (periodicSymTridiag N a b i j) ^ 2 else 0) =
        (b (prv i)) ^ 2 := by
      rw [sum_erase_indicator_eq_of_unique (fun j : Fin N ↦ (j.val + 1) % N = i.val)
        (fun j ↦ (periodicSymTridiag N a b i j) ^ 2) i (prv i)
        (fun h ↦ mod_succ_ne_self (by omega) i.isLt (by have h' := hprv_succ i; rwa [h] at h'))
        (fun j ↦ ⟨eq_prev_of_succ_mod_eq (by omega), fun h ↦ by rw [h]; exact hprv_succ i⟩)]
      have hp := periodicSymTridiag_apply_pred_mod hN a b (prv i)
      rw [show (⟨((prv i).val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i from
        Fin.ext (hprv_succ i)] at hp
      rw [hp]
    have h2 : (∑ j ∈ Finset.univ.erase i,
        if (i.val + 1) % N = j.val then (periodicSymTridiag N a b i j) ^ 2 else 0) = (b i) ^ 2 := by
      rw [sum_erase_indicator_eq_of_unique (fun j : Fin N ↦ (i.val + 1) % N = j.val)
        (fun j ↦ (periodicSymTridiag N a b i j) ^ 2) i (nxt i)
        (fun h ↦ mod_succ_ne_self (by omega) i.isLt (congrArg Fin.val h))
        (fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩),
        periodicSymTridiag_apply_succ_mod hN a b i]
    rw [hsplit, h1, h2, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hperm : (∑ i : Fin N, (b (prv i)) ^ 2) = ∑ i : Fin N, (b i) ^ 2 :=
    Finset.sum_nbij' prv nxt (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Fin.ext (hprv_succ i))
      (fun _ _ ↦ (eq_prev_of_succ_mod_eq (by omega) rfl).symm) (fun _ _ ↦ rfl)
  rw [hperm]; ring

/-- **Two-sided spectral enclosure for symmetric tridiagonal matrices**:
`sup'_i a_i ≤ λ_max(J) ≤ ρ_sp(J) ≤ sup'_i (|a_i| + |b_left i| + |b_right i|)`. -/
theorem symTridiag_spectral_inclusion {N : ℕ} [NeZero N] (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    let hJ := isHermitian_symTridiag N a b
    let bLeft : Fin N → ℝ := fun i ↦ if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ else 0
    let bRight : Fin N → ℝ := fun i ↦ if h : i.val + 1 < N then b ⟨i.val, by omega⟩ else 0
    Finset.univ.sup' Finset.univ_nonempty a ≤ hJ.maxEigenvalue ∧
      hJ.maxEigenvalue ≤ hJ.spectralRadius ∧
      hJ.spectralRadius ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i| + |bLeft i| + |bRight i|) := by
  dsimp only
  set hJ := isHermitian_symTridiag N a b
  refine ⟨by simpa only [symTridiag_apply_self] using hJ.sup'_diag_le_maxEigenvalue,
    hJ.maxEigenvalue_le_spectralRadius,
    hJ.spectralRadius_le_sup'_rowAbsSum.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)⟩
  rw [symTridiag_apply_self, sum_erase_eq_two_neighbors_of_symTridiag N abs abs_zero a b i]
  have hL : (if h : 0 < i.val then |b ⟨i.val - 1, by omega⟩| else 0) =
      |if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ else 0| := by split_ifs <;> simp
  have hR : (if h : i.val + 1 < N then |b ⟨i.val, by omega⟩| else 0) =
      |if h : i.val + 1 < N then b ⟨i.val, by omega⟩ else 0| := by split_ifs <;> simp
  rw [hL, hR, ← add_assoc]
  exact Finset.le_sup' (fun k : Fin N ↦ |a k| +
    |if h : 0 < k.val then b ⟨k.val - 1, by omega⟩ else 0| +
    |if h : k.val + 1 < N then b ⟨k.val, by omega⟩ else 0|) (Finset.mem_univ i)

private lemma sum_erase_indicator_le {N : ℕ} (i q : Fin N) {c : ℝ} (hc : 0 ≤ c) :
    (∑ j ∈ Finset.univ.erase i, if j = q then c else 0) ≤ c := by
  by_cases hq : q ∈ Finset.univ.erase i
  · rw [Finset.sum_eq_single q (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
      (fun h ↦ absurd hq h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
    · exact hc
    · split_ifs with h
      · exact absurd (h ▸ hj) hq
      · rfl

/-- **Two-sided spectral enclosure for periodic symmetric tridiagonal matrices**:
`sup'_i a_i ≤ λ_max(J_per) ≤ ρ_sp(J_per) ≤ sup'_i (|a_i| + |b_{i - 1 mod N}| + |b_i|)`. -/
theorem periodicSymTridiag_spectral_inclusion {N : ℕ} [NeZero N] (a b : Fin N → ℝ) :
    let hJ := isHermitian_periodicSymTridiag N a b
    let prev : Fin N → Fin N := fun i ↦ ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
    Finset.univ.sup' Finset.univ_nonempty a ≤ hJ.maxEigenvalue ∧
      hJ.maxEigenvalue ≤ hJ.spectralRadius ∧
      hJ.spectralRadius ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i| + |b (prev i)| + |b i|) := by
  dsimp only
  set hJ := isHermitian_periodicSymTridiag N a b
  let prev : Fin N → Fin N := fun i ↦ ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  refine ⟨by simpa only [periodicSymTridiag_apply_self] using hJ.sup'_diag_le_maxEigenvalue,
    hJ.maxEigenvalue_le_spectralRadius,
    hJ.spectralRadius_le_sup'_rowAbsSum.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)⟩
  rw [periodicSymTridiag_apply_self]
  have hN : 1 ≤ N := NeZero.pos N
  let q : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  have hterm : ∀ j ∈ Finset.univ.erase i, |periodicSymTridiag N a b i j| ≤
      (if j = q then |b i| else 0) + (if j = prev i then |b (prev i)| else 0) := fun j hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [periodicSymTridiag_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : (i.val + 1) % N = j.val
      · simp [h, show j = q from Fin.ext h.symm]
      · simp [h, show j ≠ q from fun h' ↦ h (congrArg Fin.val h').symm]
    · by_cases h : (j.val + 1) % N = i.val
      · have hjp : j = prev i := eq_prev_of_succ_mod_eq hN h
        subst hjp; simp [h]
      · simp [h, show j ≠ prev i from fun h' ↦ h (by rw [h']; exact prev_succ_mod hN i)]
  have hrow : ∑ j ∈ Finset.univ.erase i, |periodicSymTridiag N a b i j| ≤
      |b i| + |b (prev i)| := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_erase_indicator_le i q (abs_nonneg _))
      (sum_erase_indicator_le i (prev i) (abs_nonneg _))
  exact (by linarith : |a i| + ∑ j ∈ Finset.univ.erase i, |periodicSymTridiag N a b i j| ≤
      |a i| + |b (prev i)| + |b i|).trans
    (Finset.le_sup' (fun k ↦ |a k| + |b (prev k)| + |b k|) (Finset.mem_univ i))

end TridiagonalSpecializations

end SpectralEnclosures

/-! ### 3. Entrywise Threshold Truncation and Perturbation Bound -/

section EntryTruncation

variable {ι κ : Type*}

/-- Entrywise threshold truncation retaining entries of `A` with `τ ≤ |A i j|`. -/
noncomputable def entryTruncateGe (τ : ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if τ ≤ |A i j| then A i j else 0

/-- Entrywise threshold truncation retaining entries of `A` with `|A i j| < τ`. -/
noncomputable def entryTruncateLt (τ : ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if |A i j| < τ then A i j else 0

/-- Definitional expansion of `Matrix.entryTruncateGe`. -/
theorem entryTruncateGe_def (τ : ℝ) (A : Matrix ι κ ℝ) :
    A.entryTruncateGe τ = Matrix.of fun i j ↦ if τ ≤ |A i j| then A i j else 0 := rfl

/-- Definitional expansion of `Matrix.entryTruncateLt`. -/
theorem entryTruncateLt_def (τ : ℝ) (A : Matrix ι κ ℝ) :
    A.entryTruncateLt τ = Matrix.of fun i j ↦ if |A i j| < τ then A i j else 0 := rfl

@[simp, grind =] theorem entryTruncateGe_apply (τ : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    A.entryTruncateGe τ i j = if τ ≤ |A i j| then A i j else 0 := rfl

@[simp, grind =] theorem entryTruncateLt_apply (τ : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    A.entryTruncateLt τ i j = if |A i j| < τ then A i j else 0 := rfl

/-- Splitting `A` into entries `≥ τ` and `< τ` in absolute value:
`A.entryTruncateGe τ + A.entryTruncateLt τ = A`. -/
theorem entryTruncateGe_add_entryTruncateLt (τ : ℝ) (A : Matrix ι κ ℝ) :
    A.entryTruncateGe τ + A.entryTruncateLt τ = A := by
  ext i j
  rw [Matrix.add_apply, entryTruncateGe_apply, entryTruncateLt_apply]
  by_cases h : τ ≤ |A i j|
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Complement identity `A - A.entryTruncateGe τ = A.entryTruncateLt τ`. -/
theorem sub_entryTruncateGe_eq_entryTruncateLt (τ : ℝ) (A : Matrix ι κ ℝ) :
    A - A.entryTruncateGe τ = A.entryTruncateLt τ :=
  sub_eq_of_eq_add' (A.entryTruncateGe_add_entryTruncateLt τ).symm

@[simp] theorem entryTruncateGe_transpose (τ : ℝ) (A : Matrix ι κ ℝ) :
    (A.entryTruncateGe τ)ᵀ = Aᵀ.entryTruncateGe τ := by
  ext i j; rw [transpose_apply, entryTruncateGe_apply, entryTruncateGe_apply, transpose_apply]

@[simp] theorem entryTruncateLt_transpose (τ : ℝ) (A : Matrix ι κ ℝ) :
    (A.entryTruncateLt τ)ᵀ = Aᵀ.entryTruncateLt τ := by
  ext i j; rw [transpose_apply, entryTruncateLt_apply, entryTruncateLt_apply, transpose_apply]

/-- Entrywise threshold truncation preserves matrix symmetry. -/
theorem IsSymm.entryTruncateGe {A : Matrix ι ι ℝ} (hA : A.IsSymm) (τ : ℝ) :
    (A.entryTruncateGe τ).IsSymm := by rw [IsSymm, entryTruncateGe_transpose, hA.eq]

/-- Entrywise small-entry truncation preserves matrix symmetry. -/
theorem IsSymm.entryTruncateLt {A : Matrix ι ι ℝ} (hA : A.IsSymm) (τ : ℝ) :
    (A.entryTruncateLt τ).IsSymm := by rw [IsSymm, entryTruncateLt_transpose, hA.eq]

/-- Entrywise threshold truncation preserves `IsHermitian` over `ℝ`. -/
theorem IsHermitian.entryTruncateGe {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    (A.entryTruncateGe τ).IsHermitian := IsSymm.entryTruncateGe hA τ

/-- Entrywise small-entry truncation preserves `IsHermitian` over `ℝ`. -/
theorem IsHermitian.entryTruncateLt {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    (A.entryTruncateLt τ).IsHermitian := IsSymm.entryTruncateLt hA τ

theorem abs_entryTruncateGe_le (τ : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A.entryTruncateGe τ i j| ≤ |A i j| := by rw [entryTruncateGe_apply]; split_ifs <;> simp

theorem abs_entryTruncateLt_le (τ : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A.entryTruncateLt τ i j| ≤ |A i j| := by rw [entryTruncateLt_apply]; split_ifs <;> simp

theorem abs_entryTruncateLt_lt {τ : ℝ} (hτ : 0 < τ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A.entryTruncateLt τ i j| < τ := by
  rw [entryTruncateLt_apply]
  split_ifs with h
  · exact h
  · simpa using hτ

theorem abs_entryTruncateLt_le_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (A : Matrix ι κ ℝ) (i : ι)
    (j : κ) : |A.entryTruncateLt τ i j| ≤ τ := by
  rw [entryTruncateLt_apply]
  split_ifs with h
  · exact h.le
  · simpa using hτ

/-- Threshold truncation of a symmetric tridiagonal matrix acts entrywise on `(a, b)`. -/
theorem entryTruncateGe_symTridiag (τ : ℝ) (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).entryTruncateGe τ =
      symTridiag N (fun i ↦ if τ ≤ |a i| then a i else 0)
        (fun i ↦ if τ ≤ |b i| then b i else 0) := by
  ext i j; rw [entryTruncateGe_apply, symTridiag_apply_eq, symTridiag_apply_eq]; split_ifs <;> simp

/-- Small-entry truncation of a symmetric tridiagonal matrix acts entrywise on `(a, b)`. -/
theorem entryTruncateLt_symTridiag (τ : ℝ) (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).entryTruncateLt τ =
      symTridiag N (fun i ↦ if |a i| < τ then a i else 0)
        (fun i ↦ if |b i| < τ then b i else 0) := by
  ext i j; rw [entryTruncateLt_apply, symTridiag_apply_eq, symTridiag_apply_eq]; split_ifs <;> simp

private lemma map_periodicSymTridiag_of_zero {N : ℕ} (hN : 3 ≤ N) (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (a b : Fin N → ℝ) :
    Matrix.of (fun i j ↦ g (periodicSymTridiag N a b i j)) =
      periodicSymTridiag N (g ∘ a) (g ∘ b) := by
  ext i j; rw [of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : (i.val + 1) % N = j.val
    · rw [periodicSymTridiag_apply_eq, periodicSymTridiag_apply_eq]
      simp [hij, h1, mod_succ_succ_ne_self hN i.isLt j.isLt h1]
    · by_cases h2 : (j.val + 1) % N = i.val
      · rw [periodicSymTridiag_apply_eq, periodicSymTridiag_apply_eq]; simp [hij, h1, h2]
      · simp [periodicSymTridiag_eq_zero_of_not_adj _ _ hij h1 h2, hg0]

/-- Threshold truncation of a periodic symmetric tridiagonal matrix (`N ≥ 3`) acts entrywise
on `(a, b)`. -/
theorem entryTruncateGe_periodicSymTridiag (τ : ℝ) {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → ℝ) :
    (periodicSymTridiag N a b).entryTruncateGe τ =
      periodicSymTridiag N (fun i ↦ if τ ≤ |a i| then a i else 0)
        (fun i ↦ if τ ≤ |b i| then b i else 0) :=
  map_periodicSymTridiag_of_zero hN (fun x ↦ if τ ≤ |x| then x else 0) (by simp) a b

/-- Small-entry truncation of a periodic symmetric tridiagonal matrix (`N ≥ 3`) acts entrywise
on `(a, b)`. -/
theorem entryTruncateLt_periodicSymTridiag (τ : ℝ) {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → ℝ) :
    (periodicSymTridiag N a b).entryTruncateLt τ =
      periodicSymTridiag N (fun i ↦ if |a i| < τ then a i else 0)
        (fun i ↦ if |b i| < τ then b i else 0) :=
  map_periodicSymTridiag_of_zero hN (fun x ↦ if |x| < τ then x else 0) (by simp) a b

private lemma abs_maxEigenvalue_sub_entryTruncateGe_le_three_mul {N : ℕ} [NeZero N] {τ : ℝ}
    (hτ : 0 ≤ τ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hsparse : ∀ i : Fin N, ∃ j₁ j₂ : Fin N, ∀ j : Fin N, j ≠ i → j ≠ j₁ → j ≠ j₂ → A i j = 0) :
    |hA.maxEigenvalue - (hA.entryTruncateGe τ).maxEigenvalue| ≤ 3 * τ := by
  set S := A.entryTruncateLt τ
  have hS : S.IsHermitian := hA.entryTruncateLt τ
  have hweyl := hA.abs_maxEigenvalue_sub_le_l2_opNorm (hA.entryTruncateGe τ)
  rw [A.sub_entryTruncateGe_eq_entryTruncateLt τ, ← hS.spectralRadius_eq_l2_opNorm] at hweyl
  refine hweyl.trans (hS.spectralRadius_le_sup'_rowAbsSum.trans ?_)
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  obtain ⟨j₁, j₂, hj⟩ := hsparse i
  have hdiag : |S i i| ≤ τ := abs_entryTruncateLt_le_of_nonneg hτ A i i
  have hfilt : ∑ j ∈ Finset.univ.erase i, |S i j| =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j = j₁ ∨ j = j₂), |S i j| := by
    refine (Finset.sum_filter_of_ne fun j hj_mem hne ↦ ?_).symm
    by_contra hnot; push Not at hnot
    have hzero : S i j = 0 := by
      rw [show S i j = A.entryTruncateLt τ i j from rfl, entryTruncateLt_apply,
        hj j (Finset.mem_erase.mp hj_mem).1 hnot.1 hnot.2]; simp
    exact hne (by simp [hzero])
  have hsub_fin : (Finset.univ.erase i).filter (fun j ↦ j = j₁ ∨ j = j₂) ⊆ {j₁, j₂} := by
    intro j hj_mem; rcases (Finset.mem_filter.mp hj_mem).2 with rfl | rfl <;> simp
  have hoff : ∑ j ∈ Finset.univ.erase i, |S i j| ≤ 2 * τ := by
    rw [hfilt]
    calc ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j = j₁ ∨ j = j₂), |S i j|
        ≤ ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j = j₁ ∨ j = j₂), (fun _ ↦ τ) j :=
          Finset.sum_le_sum fun j _ ↦ abs_entryTruncateLt_le_of_nonneg hτ A i j
      _ ≤ ∑ j ∈ ({j₁, j₂} : Finset (Fin N)), (fun _ ↦ τ) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ hτ
      _ = ((({j₁, j₂} : Finset (Fin N)).card : ℕ) : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * τ := by
          gcongr; exact_mod_cast (Finset.card_le_two : ({j₁, j₂} : Finset (Fin N)).card ≤ 2)
  linarith

/-- Deterministic `3 * τ` top-eigenvalue perturbation bound under entrywise threshold truncation
of a symmetric tridiagonal matrix. -/
theorem abs_maxEigenvalue_symTridiag_sub_entryTruncateGe_le {N : ℕ} [NeZero N] {τ : ℝ}
    (hτ : 0 ≤ τ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    |(isHermitian_symTridiag N a b).maxEigenvalue -
        ((isHermitian_symTridiag N a b).entryTruncateGe τ).maxEigenvalue| ≤ 3 * τ := by
  refine abs_maxEigenvalue_sub_entryTruncateGe_le_three_mul hτ (isHermitian_symTridiag N a b)
    fun i ↦ ?_
  have hN : 1 ≤ N := NeZero.pos N
  refine ⟨⟨i.val - 1, by omega⟩, ⟨min (i.val + 1) (N - 1), by omega⟩, fun j hij h1 h2 ↦
    symTridiag_eq_zero_of_dist_gt_one _ _ hij.symm
      (fun h ↦ h2 (Fin.ext (by dsimp; omega))) (fun h ↦ h1 (Fin.ext (by dsimp; omega)))⟩

/-- Deterministic `3 * τ` top-eigenvalue perturbation bound under entrywise threshold truncation
of a periodic symmetric tridiagonal matrix. -/
theorem abs_maxEigenvalue_periodicSymTridiag_sub_entryTruncateGe_le {N : ℕ} [NeZero N] {τ : ℝ}
    (hτ : 0 ≤ τ) (a b : Fin N → ℝ) :
    |(isHermitian_periodicSymTridiag N a b).maxEigenvalue -
        ((isHermitian_periodicSymTridiag N a b).entryTruncateGe τ).maxEigenvalue| ≤ 3 * τ := by
  refine abs_maxEigenvalue_sub_entryTruncateGe_le_three_mul hτ
    (isHermitian_periodicSymTridiag N a b) fun i ↦ ?_
  have hN : 1 ≤ N := NeZero.pos N
  exact ⟨⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩, ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩,
    fun j hij h1 h2 ↦ periodicSymTridiag_eq_zero_of_not_adj _ _ hij.symm
      (fun h ↦ h1 (Fin.ext h.symm)) (fun h ↦ h2 (eq_prev_of_succ_mod_eq hN h))⟩

end EntryTruncation

/-! ### 4. Zero-Off-Diagonal Block Decomposition and Run-Length Eigenvalue Bound -/

section BlockDecomposition

/-- Maximum contiguous block size `r - l + 1` of a symmetric tridiagonal matrix with off-diagonal
entries `b : Fin (N - 1) → ℝ` (intervals `[l, r] ⊆ [0, N - 1]` with `b_k ≠ 0` for `l ≤ k < r`).
Equals `0` for `N = 0` and `1` when `N ≥ 1` and all `b_k = 0`. -/
noncomputable def symTridiagMaxBlockSize (N : ℕ) (b : Fin (N - 1) → ℝ) : ℕ :=
  (Finset.range (N + 1)).sup fun d ↦
    @ite ℕ (∃ i : ℕ, ∃ hi : i + d ≤ N, ∀ k : ℕ, (hk : k + 1 < d) →
      b ⟨i + k, Nat.lt_sub_of_add_lt (by omega)⟩ ≠ 0) (Classical.propDecidable _) d 0

/-- Definitional expansion of `Matrix.symTridiagMaxBlockSize`. -/
theorem symTridiagMaxBlockSize_def (N : ℕ) (b : Fin (N - 1) → ℝ) :
    symTridiagMaxBlockSize N b =
      (Finset.range (N + 1)).sup fun d ↦
        @ite ℕ (∃ i : ℕ, ∃ hi : i + d ≤ N, ∀ k : ℕ, (hk : k + 1 < d) →
          b ⟨i + k, Nat.lt_sub_of_add_lt (by omega)⟩ ≠ 0) (Classical.propDecidable _) d 0 := rfl

@[simp] theorem symTridiagMaxBlockSize_zero (b : Fin 0 → ℝ) :
    symTridiagMaxBlockSize 0 b = 0 := by simp [symTridiagMaxBlockSize_def]

theorem symTridiagMaxBlockSize_le_card (N : ℕ) (b : Fin (N - 1) → ℝ) :
    symTridiagMaxBlockSize N b ≤ N := by
  rw [symTridiagMaxBlockSize_def]
  refine Finset.sup_le fun d hd ↦ ?_
  split_ifs
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  · exact Nat.zero_le _

/-- Equivalence characterizing `d ≤ symTridiagMaxBlockSize N b` for `1 ≤ d`:
a block of size at least `d` exists iff some `i` with `i + d ≤ N` has `d - 1` consecutive nonzero
off-diagonal entries starting at `i`. -/
theorem le_symTridiagMaxBlockSize_iff {N d : ℕ} (hd : 1 ≤ d) (b : Fin (N - 1) → ℝ) :
    d ≤ symTridiagMaxBlockSize N b ↔
      ∃ i : ℕ, ∃ hi : i + d ≤ N, ∀ k : ℕ, (hk : k + 1 < d) →
        b ⟨i + k, Nat.lt_sub_of_add_lt (by omega)⟩ ≠ 0 := by
  classical
  rw [symTridiagMaxBlockSize_def]
  set f : ℕ → ℕ := fun m ↦
    @ite ℕ (∃ i : ℕ, ∃ hi : i + m ≤ N, ∀ k : ℕ, (hk : k + 1 < m) →
      b ⟨i + k, Nat.lt_sub_of_add_lt (by omega)⟩ ≠ 0) (Classical.propDecidable _) m 0
  constructor
  · intro hle
    obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup _ Finset.nonempty_range_add_one f
    rw [hm_eq] at hle; dsimp only [f] at hle
    split_ifs at hle with hcond
    · obtain ⟨i, hi_le, hi_nz⟩ := hcond
      exact ⟨i, by omega, fun k hk ↦ hi_nz k (by omega)⟩
    · omega
  · intro hcond
    rcases hcond with ⟨i, hi_le, hi_nz⟩
    refine le_trans ?_ (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega : d < N + 1)))
    dsimp only [f]
    split_ifs with h
    · exact le_rfl
    · exact absurd ⟨i, hi_le, hi_nz⟩ h

theorem one_le_symTridiagMaxBlockSize {N : ℕ} (hN : 1 ≤ N) (b : Fin (N - 1) → ℝ) :
    1 ≤ symTridiagMaxBlockSize N b :=
  (le_symTridiagMaxBlockSize_iff le_rfl b).mpr ⟨0, by omega, fun k hk ↦ by omega⟩

/-- **Block Frobenius eigenvalue bound** for any eigenvalue `μ` of a symmetric tridiagonal matrix
`symTridiag N a b` whose maximum contiguous block size is at most `d`:
`μ ^ 2` is bounded by the Frobenius norm squared of a window of length at most `d`. -/
theorem sq_eigenvalue_le_window_of_symTridiagMaxBlockSize_le {N d : ℕ} (hd : 1 ≤ d)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (hblk : symTridiagMaxBlockSize N b ≤ d)
    {μ : ℝ} {v : Fin N → ℝ} (hv_ne : v ≠ 0) (hv_eig : symTridiag N a b *ᵥ v = μ • v) :
    ∃ i : ℕ, ∃ hi : i < N,
      μ ^ 2 ≤ (∑ j : Fin (min d (N - i)), (a ⟨i + j.val, by omega⟩) ^ 2) +
        2 * ∑ j : Fin (min (d - 1) (N - 1 - i)), (b ⟨i + j.val, by omega⟩) ^ 2 := by
  classical
  obtain ⟨p, hp_ne⟩ := Function.ne_iff.mp hv_ne
  have hex_left : ∃ m : ℕ, ∃ hm : m ≤ p.val, ∀ k : ℕ, m ≤ k → (hkp : k < p.val) →
      b ⟨k, by omega⟩ ≠ 0 := ⟨p.val, le_rfl, fun k hk1 hk2 ↦ by omega⟩
  let l : ℕ := Nat.find hex_left
  have hl_spec := Nat.find_spec hex_left
  have hl_le : l ≤ p.val := hl_spec.1
  have hl_nz : ∀ k : ℕ, l ≤ k → (hkp : k < p.val) → b ⟨k, by omega⟩ ≠ 0 := hl_spec.2
  have hl_bdry : (hl0 : 0 < l) → b ⟨l - 1, by omega⟩ = 0 := fun hl0 ↦ by
    by_contra hnz
    refine Nat.find_min hex_left (Nat.sub_lt hl0 Nat.one_pos) ⟨by omega, fun k hk1 hk2 ↦ ?_⟩
    by_cases hkl : k = l - 1
    · subst hkl; exact hnz
    · exact hl_nz k (by omega) hk2
  let S_right : Finset ℕ := (Finset.range N).filter fun m ↦
    ∃ hm : m < N, p.val ≤ m ∧ ∀ k : ℕ, p.val ≤ k → (hkm : k < m) → b ⟨k, by omega⟩ ≠ 0
  have hp_mem : p.val ∈ S_right :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.isLt, p.isLt, le_rfl, fun k hk1 hk2 ↦ by omega⟩
  let r : ℕ := S_right.max' ⟨p.val, hp_mem⟩
  obtain ⟨hr_lt, hr_ge, hr_nz⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_right ⟨p.val, hp_mem⟩)).2
  have hr_bdry : (hr1 : r + 1 < N) → b ⟨r, by omega⟩ = 0 := fun hr1 ↦ by
    by_contra hnz
    have hmem : r + 1 ∈ S_right := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1, hr1, by omega,
      fun k hk1 hk2 ↦ by
        by_cases hkr : k = r
        · subst hkr; exact hnz
        · exact hr_nz k hk1 (by omega)⟩
    have := Finset.le_max' S_right (r + 1) hmem; omega
  let m : ℕ := r - l + 1
  have hm_eq : m = r - l + 1 := rfl
  have hm_le_d : m ≤ d := by
    refine le_trans ((le_symTridiagMaxBlockSize_iff (by omega) b).mpr ⟨l, by omega, fun k hk ↦ ?_⟩)
      hblk
    by_cases hkp : l + k < p.val
    · exact hl_nz (l + k) (by omega) hkp
    · exact hr_nz (l + k) (by omega) (by omega)
  let a' : Fin m → ℝ := fun j ↦ a ⟨l + j.val, by omega⟩
  let b' : Fin (m - 1) → ℝ := fun j ↦ b ⟨l + j.val, by omega⟩
  let B : Matrix (Fin m) (Fin m) ℝ := symTridiag m a' b'
  let w : Fin m → ℝ := fun j ↦ v ⟨l + j.val, by omega⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hp_ne <| by
    have hw_at := congrFun h0 ⟨p.val - l, by omega⟩
    dsimp [w] at hw_at
    rwa [show (⟨l + (p.val - l), by omega⟩ : Fin N) = p from Fin.ext (by dsimp; omega)] at hw_at
  have hw_dot_pos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j))
      fun h ↦ hw_ne (dotProduct_self_eq_zero.mp h.symm)
  have hB_eig : B *ᵥ w = μ • w := by
    ext j
    have hj_bound : j.val < r - l + 1 := j.isLt
    let iN : Fin N := ⟨l + j.val, by omega⟩
    have hiN_val : iN.val = l + j.val := rfl
    have hJ_at := congrFun hv_eig iN
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hJ_at ⊢
    have hB_entry : ∀ j' : Fin m, B j j' = symTridiag N a b iN ⟨l + j'.val, by omega⟩ := fun j' ↦ by
      change symTridiag m a' b' j j' = symTridiag N a b iN ⟨l + j'.val, by omega⟩
      rw [symTridiag_apply_eq, symTridiag_apply_eq]
      by_cases hjj' : j = j'
      · subst hjj'; simp [iN, a']
      · have hval : j.val ≠ j'.val := fun h ↦ hjj' (Fin.ext h)
        have hN_ne : iN ≠ ⟨l + j'.val, by omega⟩ := fun h ↦
          hval (by have h' := congrArg Fin.val h; dsimp [iN] at h'; omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjj'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hN_ne)]
        by_cases h1 : j.val + 1 = j'.val
        · simp only [h1, hiN_val, show l + j.val + 1 = l + j'.val by omega, ↓reduceDIte, b']
        · by_cases h2 : j'.val + 1 = j.val
          · simp only [h1, h2, hiN_val, show l + j.val + 1 ≠ l + j'.val by omega,
              show l + j'.val + 1 = l + j.val by omega, ↓reduceDIte, b']
          · simp only [h1, h2, hiN_val, show l + j.val + 1 ≠ l + j'.val by omega,
              show l + j'.val + 1 ≠ l + j.val by omega, ↓reduceDIte]
    have hsplit : (∑ q : Fin N, symTridiag N a b iN q * v q) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ l ≤ q.val ∧ q.val ≤ r),
          symTridiag N a b iN q * v q := by
      refine (Finset.sum_filter_of_ne fun q _ hq_nz ↦ ?_).symm
      by_contra hnot; push Not at hnot
      have hzero : symTridiag N a b iN q = 0 := by
        by_cases hql : q.val < l
        · by_cases h2 : q.val + 1 = iN.val
          · have hpred := symTridiag_pred a b ⟨l - 1, by omega⟩
            rw [show (⟨l - 1 + 1, by omega⟩ : Fin N) = iN from Fin.ext (by dsimp; omega),
              show (⟨l - 1, by omega⟩ : Fin N) = q from Fin.ext (by dsimp; omega)] at hpred
            exact hpred.trans (hl_bdry (by omega))
          · exact symTridiag_eq_zero_of_dist_gt_one _ _
              (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) h2
        · have hqr : r < q.val := hnot (by omega)
          by_cases h1 : iN.val + 1 = q.val
          · have hsucc := symTridiag_succ a b ⟨r, by omega⟩
            rw [show (⟨r, by omega⟩ : Fin N) = iN from Fin.ext (by dsimp; omega),
              show (⟨r + 1, by omega⟩ : Fin N) = q from Fin.ext (by dsimp; omega)] at hsucc
            exact hsucc.trans (hr_bdry (by omega))
          · exact symTridiag_eq_zero_of_dist_gt_one _ _
              (fun h ↦ by have := congrArg Fin.val h; omega) h1 (by omega)
      exact hq_nz (by rw [hzero, zero_mul])
    have hreindex : (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ l ≤ q.val ∧ q.val ≤ r),
        symTridiag N a b iN q * v q) = ∑ j' : Fin m, B j j' * w j' := by
      refine Finset.sum_nbij' (fun q ↦ ⟨min (q.val - l) (m - 1), by omega⟩)
        (fun j' ↦ ⟨l + j'.val, by have := j'.isLt; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun j' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega, by have := j'.isLt; dsimp; omega⟩)
        (fun q hq ↦ by obtain ⟨_, _⟩ := (Finset.mem_filter.mp hq).2; apply Fin.ext; dsimp; omega)
        (fun j' _ ↦ by have := j'.isLt; apply Fin.ext; dsimp; omega) fun q hq ↦ ?_
      obtain ⟨hql, hqr⟩ := (Finset.mem_filter.mp hq).2
      rw [hB_entry ⟨min (q.val - l) (m - 1), by omega⟩]; dsimp [w]
      rw [show (⟨l + min (q.val - l) (m - 1), by omega⟩ : Fin N) = q from Fin.ext (by dsimp; omega)]
    rw [← hreindex, ← hsplit]; exact hJ_at
  have hcs : μ ^ 2 * (w ⬝ᵥ w) ≤ (∑ j : Fin m, ∑ j' : Fin m, (B j j') ^ 2) * (w ⬝ᵥ w) := by
    calc μ ^ 2 * (w ⬝ᵥ w)
        = ∑ j : Fin m, (μ * w j) ^ 2 := by
          rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin m, (∑ j' : Fin m, B j j' * w j') ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            change (μ * w j) ^ 2 = ((B *ᵥ w) j) ^ 2; rw [hB_eig, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ j : Fin m, (∑ j' : Fin m, (B j j') ^ 2) * (∑ j' : Fin m, (w j') ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B j) w
      _ = (∑ j : Fin m, ∑ j' : Fin m, (B j j') ^ 2) * (w ⬝ᵥ w) := by
          rw [← Finset.sum_mul]; congr 1; simp only [dotProduct, sq]
  have hmu_sq : μ ^ 2 ≤ (∑ j : Fin m, (a' j) ^ 2) + 2 * ∑ j : Fin (m - 1), (b' j) ^ 2 := by
    have h1 := le_of_mul_le_mul_right hcs hw_dot_pos
    rwa [← (isSymm_symTridiag m a' b').trace_mul_self_eq_sum_sq, trace_symTridiag_mul_self] at h1
  have ha_sum : (∑ j : Fin m, (a' j) ^ 2) ≤
      ∑ j : Fin (min d (N - l)), (a ⟨l + j.val, by omega⟩) ^ 2 := by
    have hmap := Finset.sum_map Finset.univ (Fin.castLEEmb (le_min hm_le_d (by omega)))
      (fun j : Fin (min d (N - l)) ↦ (a ⟨l + j.val, by omega⟩) ^ 2)
    simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hmap; rw [← hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hm1_min : m - 1 ≤ min (d - 1) (N - 1 - l) := le_min (by omega) (by omega)
  have hb_sum : (∑ j : Fin (m - 1), (b' j) ^ 2) ≤
      ∑ j : Fin (min (d - 1) (N - 1 - l)), (b ⟨l + j.val, by omega⟩) ^ 2 := by
    have hmap := Finset.sum_map Finset.univ (Fin.castLEEmb hm1_min)
      (fun j : Fin (min (d - 1) (N - 1 - l)) ↦ (b ⟨l + j.val, by omega⟩) ^ 2)
    simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hmap; rw [← hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact ⟨l, by omega,
    hmu_sq.trans (add_le_add ha_sum (mul_le_mul_of_nonneg_left hb_sum (by norm_num)))⟩

private lemma exists_unit_eigenvector_of_eigenvalues₀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin N))) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧ A *ᵥ v = hA.eigenvalues₀ k • v := by
  let ek : Fin N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) k
  refine ⟨(hA.eigenvectorBasis ek).ofLp, fun h0 ↦ ?_, ?_⟩
  · have h1 := hA.eigenvectorBasis.norm_eq_one ek
    rw [show hA.eigenvectorBasis ek = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  · rw [(hA.eigenvalues_apply_equivOfCardEq k).symm]; exact hA.mulVec_eigenvectorBasis ek

/-- **Block Frobenius bound for the top eigenvalue** (non-modular window form):
if `1 ≤ N`, `1 ≤ d`, and `symTridiagMaxBlockSize N b ≤ d`, then `(λ_max(symTridiag N a b)) ^ 2`
is bounded by the Frobenius trace squared on some contiguous window of length `≤ d`. -/
theorem sq_maxEigenvalue_symTridiag_le_window_of_maxBlockSize_le {N d : ℕ} [NeZero N] (hd : 1 ≤ d)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (hblk : symTridiagMaxBlockSize N b ≤ d) :
    ∃ i : ℕ, ∃ hi : i < N,
      (isHermitian_symTridiag N a b).maxEigenvalue ^ 2 ≤
        (∑ j : Fin (min d (N - i)), (a ⟨i + j.val, by omega⟩) ^ 2) +
          2 * ∑ j : Fin (min (d - 1) (N - 1 - i)), (b ⟨i + j.val, by omega⟩) ^ 2 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_unit_eigenvector_of_eigenvalues₀ (symTridiag N a b)
    (isHermitian_symTridiag N a b) ⟨0, Fintype.card_pos⟩
  rw [← IsHermitian.maxEigenvalue_def] at hv_eig
  exact sq_eigenvalue_le_window_of_symTridiagMaxBlockSize_le hd a b hblk hv_ne hv_eig

/-- **Block Frobenius bound for the top eigenvalue** (modular cyclic-window form):
if `1 ≤ N`, `1 ≤ d`, and `symTridiagMaxBlockSize N b ≤ d`, then `(λ_max(symTridiag N a b)) ^ 2`
is bounded by the modular window sum of length `d` starting at some `i : Fin N`. -/
theorem sq_maxEigenvalue_symTridiag_le_cyclic_window_of_maxBlockSize_le {N d : ℕ} [NeZero N]
    (hd : 1 ≤ d) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (hblk : symTridiagMaxBlockSize N b ≤ d) :
    ∃ i : Fin N,
      (isHermitian_symTridiag N a b).maxEigenvalue ^ 2 ≤
        ∑ j ∈ Finset.range d, ((a ⟨(i.val + j) % N, Nat.mod_lt _ (NeZero.pos N)⟩) ^ 2 +
          2 * (if h : (i.val + j) % N + 1 < N then
            (b ⟨(i.val + j) % N, by omega⟩) ^ 2 else 0)) := by
  obtain ⟨i, hi_lt, hwin⟩ := sq_maxEigenvalue_symTridiag_le_window_of_maxBlockSize_le hd a b hblk
  refine ⟨⟨i, hi_lt⟩, hwin.trans ?_⟩
  dsimp only; rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [show (∑ j : Fin (min d (N - i)), (a ⟨i + j.val, by omega⟩) ^ 2) =
        ∑ j ∈ Finset.range (min d (N - i)),
          (a ⟨(i + j) % N, Nat.mod_lt _ (NeZero.pos N)⟩) ^ 2 by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦
        congrArg (· ^ 2) (congrArg a (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _))
      fun _ _ _ ↦ sq_nonneg _
  · have hmap : 2 * (∑ j : Fin (min (d - 1) (N - 1 - i)), (b ⟨i + j.val, by omega⟩) ^ 2) =
        ∑ j ∈ Finset.range (min (d - 1) (N - 1 - i)),
          2 * (if h : (i + j) % N + 1 < N then (b ⟨(i + j) % N, by omega⟩) ^ 2 else 0) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (i + j.val) % N = i + j.val := Nat.mod_eq_of_lt (by omega)
      have hlt1 : (i + j.val) % N + 1 < N := by rw [hmod]; omega
      simp only [hlt1, ↓reduceDIte]
      exact congrArg (2 * · ^ 2) (congrArg b (Fin.ext hmod.symm))
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_trans (min_le_left _ _) (Nat.sub_le d 1))) fun _ _ _ ↦ ?_
    split_ifs <;> positivity

/-- **Block Frobenius bound for the spectral radius** (non-modular window form). -/
theorem sq_spectralRadius_symTridiag_le_window_of_maxBlockSize_le {N d : ℕ} [NeZero N]
    (hd : 1 ≤ d) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (hblk : symTridiagMaxBlockSize N b ≤ d) :
    ∃ i : ℕ, ∃ hi : i < N,
      (isHermitian_symTridiag N a b).spectralRadius ^ 2 ≤
        (∑ j : Fin (min d (N - i)), (a ⟨i + j.val, by omega⟩) ^ 2) +
          2 * ∑ j : Fin (min (d - 1) (N - 1 - i)), (b ⟨i + j.val, by omega⟩) ^ 2 := by
  set hJ := isHermitian_symTridiag N a b
  have hex : ∃ k : Fin (Fintype.card (Fin N)), hJ.spectralRadius ^ 2 = (hJ.eigenvalues₀ k) ^ 2 := by
    rw [IsHermitian.spectralRadius_def, IsHermitian.maxEigenvalue_def,
      IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    rcases le_total |hJ.eigenvalues₀ ⟨0, Fintype.card_pos⟩|
        |hJ.eigenvalues₀ ⟨Fintype.card (Fin N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩|
        with h | h
    · exact ⟨_, by rw [max_eq_right h, sq_abs]⟩
    · exact ⟨_, by rw [max_eq_left h, sq_abs]⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_unit_eigenvector_of_eigenvalues₀ _ hJ k
  obtain ⟨i, hi_lt, hwin⟩ :=
    sq_eigenvalue_le_window_of_symTridiagMaxBlockSize_le hd a b hblk hv_ne hv_eig
  exact ⟨i, hi_lt, hk ▸ hwin⟩

end BlockDecomposition

/-! ### 5. Cyclic Shift Orthogonal Similarity for Periodic Tridiagonal Matrices -/

section CyclicShift

/-- Cyclic shift permutation `j ↦ s + j` on `Fin N` (when `[NeZero N]`). -/
def cyclicShiftPerm (N : ℕ) [NeZero N] (s : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.addLeft s

@[simp, grind =] theorem cyclicShiftPerm_apply {N : ℕ} [NeZero N] (s j : Fin N) :
    (cyclicShiftPerm N s j).val = (s.val + j.val) % N := by simp [cyclicShiftPerm, Fin.val_add]

@[simp, grind =] theorem cyclicShiftPerm_symm_apply {N : ℕ} [NeZero N] (s j : Fin N) :
    ((cyclicShiftPerm N s).symm j).val = (j.val + (N - s.val)) % N := by
  simp only [cyclicShiftPerm, Equiv.addLeft_symm, Equiv.coe_addLeft]
  rw [Fin.val_add, Fin.val_neg', Nat.mod_add_mod, add_comm]

/-- For `N ≥ 3` and `k : Fin N` with `b k = 0`, reindexing `periodicSymTridiag N a b` by the
cyclic shift `j ↦ (k + 1 + j) mod N` produces the non-periodic symmetric tridiagonal matrix
`symTridiag N a' b'`. -/
theorem periodicSymTridiag_submatrix_cyclicShift_eq_symTridiag {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℝ) {k : Fin N} (hb : b k = 0) :
    let _ : NeZero N := ⟨by omega⟩
    let σ := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    (periodicSymTridiag N a b).submatrix σ σ =
      symTridiag N (fun j ↦ a (σ j)) (fun j ↦ b (σ ⟨j.val, by omega⟩)) := by
  let _ : NeZero N := ⟨by omega⟩
  set σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hσ_val : ∀ j : Fin N, (σ j).val = (k.val + 1 + j.val) % N := fun j ↦ by
    rw [cyclicShiftPerm_apply]; dsimp; rw [Nat.mod_add_mod]
  have hσ_succ : ∀ j : Fin N, ((σ j).val + 1) % N =
      (σ ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩).val := fun j ↦ by
    rw [hσ_val, hσ_val]; dsimp; rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  ext i j; rw [submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hσ_ne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    by_cases h1 : i.val + 1 = j.val
    · have hσj : σ j = ⟨((σ i).val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; rw [hσ_succ, show (⟨(i.val +
            1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = j
          from Fin.ext (Nat.mod_eq_of_lt (by omega) |>.trans h1)])
      have hsym := symTridiag_succ (fun m ↦ a (σ m))
        (fun m : Fin (N - 1) ↦ b (σ ⟨m.val, by omega⟩)) ⟨i.val, by omega⟩
      rw [show (⟨i.val, by omega⟩ : Fin N) = i from rfl,
        show (⟨i.val + 1, by omega⟩ : Fin N) = j from Fin.ext h1] at hsym
      rw [hσj, periodicSymTridiag_apply_succ_mod hN, hsym]
    · by_cases h2 : j.val + 1 = i.val
      · have hσi : σ i = ⟨((σ j).val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hσ_succ, show (⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)
            = i from Fin.ext (Nat.mod_eq_of_lt (by omega) |>.trans h2)])
        have hsym := symTridiag_pred (fun m ↦ a (σ m))
          (fun m : Fin (N - 1) ↦ b (σ ⟨m.val, by omega⟩)) ⟨j.val, by omega⟩
        rw [show (⟨j.val + 1, by omega⟩ : Fin N) = i from Fin.ext h2,
          show (⟨j.val, by omega⟩ : Fin N) = j from rfl] at hsym
        rw [hσi, periodicSymTridiag_apply_pred_mod hN, hsym]
      · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2,
          periodicSymTridiag_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne)]
        have hwrap : ∀ u v : Fin N, u.val + 1 ≠ v.val → ((σ u).val + 1) % N = (σ v).val →
            σ u = k := fun u v huv hmod ↦ by
          have hv_eq : v = ⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
            σ.injective (Fin.ext (by rw [← hmod, hσ_succ]))
          have hu_last : u.val = N - 1 := by
            by_cases hlt : u.val + 1 < N
            · exfalso; apply huv
              have hval := congrArg Fin.val hv_eq; dsimp at hval
              rw [Nat.mod_eq_of_lt hlt] at hval; exact hval.symm
            · omega
          exact Fin.ext (by rw [hσ_val, hu_last, show k.val + 1 + (N - 1) = k.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
        have ht1 : (if ((σ i).val + 1) % N = (σ j).val then b (σ i) else 0) = 0 := by
          split_ifs with c1
          · rw [hwrap i j h1 c1, hb]
          · rfl
        have ht2 : (if ((σ j).val + 1) % N = (σ i).val then b (σ j) else 0) = 0 := by
          split_ifs with c2
          · rw [hwrap j i h2 c2, hb]
          · rfl
        rw [ht1, ht2, add_zero]

/-- For `N ≥ 3`, when the wrap-around entry `b ⟨N - 1, _⟩` vanishes,
`periodicSymTridiag N a b` equals `symTridiag N a (fun i ↦ b ⟨i.1, _⟩)`. -/
theorem periodicSymTridiag_eq_symTridiag_of_last_eq_zero {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℝ) (hlast : b ⟨N - 1, by omega⟩ = 0) :
    periodicSymTridiag N a b = symTridiag N a (fun i ↦ b ⟨i.val, by omega⟩) := by
  let _ : NeZero N := ⟨by omega⟩
  have hsub := periodicSymTridiag_submatrix_cyclicShift_eq_symTridiag hN a b hlast
  dsimp only at hsub
  have hid : cyclicShiftPerm N ⟨(N - 1 + 1) % N, Nat.mod_lt _ (by omega)⟩ = Equiv.refl _ := by
    ext j; rw [cyclicShiftPerm_apply]; dsimp
    rw [show N - 1 + 1 = N by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt j.isLt]
  simpa [hid] using hsub

/-- **Cyclic shift orthogonal similarity** for `periodicSymTridiag`: for `N ≥ 3` and `k : Fin N`
with `b k = 0`, `periodicSymTridiag N a b = P * symTridiag N a' b' * Pᵀ` for the orthogonal
permutation matrix `P = Equiv.Perm.permMatrix ℝ σ⁻¹`. -/
theorem periodicSymTridiag_eq_permMatrix_mul_symTridiag_mul_transpose {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℝ) {k : Fin N} (hb : b k = 0) :
    let _ : NeZero N := ⟨by omega⟩
    let σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    let P : Matrix (Fin N) (Fin N) ℝ := Equiv.Perm.permMatrix ℝ σ⁻¹
    P ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
      periodicSymTridiag N a b =
        P * symTridiag N (fun j ↦ a (σ j)) (fun j ↦ b (σ ⟨j.val, by omega⟩)) * Pᵀ := by
  let _ : NeZero N := ⟨by omega⟩
  set σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  set P : Matrix (Fin N) (Fin N) ℝ := Equiv.Perm.permMatrix ℝ σ⁻¹
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin N) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ⁻¹
  have hP_mul : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hP_orth
  have hconj : Pᵀ * periodicSymTridiag N a b * P = (periodicSymTridiag N a b).submatrix σ σ := by
    have hPT : Pᵀ = σ.toPEquiv.toMatrix := by
      simp [P, Matrix.transpose_permMatrix, Equiv.Perm.permMatrix]
    rw [hPT, show P = σ⁻¹.toPEquiv.toMatrix from rfl,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    rw [submatrix_apply, submatrix_apply, submatrix_apply, id, id,
      show σ⁻¹.symm = σ from rfl]
  refine ⟨hP_orth, ?_⟩
  calc periodicSymTridiag N a b
      = (P * Pᵀ) * periodicSymTridiag N a b * (P * Pᵀ) := by
          rw [hP_mul, Matrix.one_mul, Matrix.mul_one]
    _ = P * (Pᵀ * periodicSymTridiag N a b * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = P * symTridiag N (fun j ↦ a (σ j)) (fun j ↦ b (σ ⟨j.val, by omega⟩)) * Pᵀ := by
          rw [hconj, periodicSymTridiag_submatrix_cyclicShift_eq_symTridiag hN a b hb]

/-- **Isospectrality under cyclic shift**: when `N ≥ 3` and `b k = 0`, `periodicSymTridiag N a b`
and its cyclic-shifted `symTridiag N a' b'` have identical sorted eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℝ) {k : Fin N} (hb : b k = 0) :
    let _ : NeZero N := ⟨by omega⟩
    let σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    (isHermitian_periodicSymTridiag N a b).eigenvalues₀ =
      (isHermitian_symTridiag N (fun j ↦ a (σ j))
        (fun j ↦ b (σ ⟨j.val, by omega⟩))).eigenvalues₀ := by
  let _ : NeZero N := ⟨by omega⟩
  set σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hP, hP_eq⟩ := periodicSymTridiag_eq_permMatrix_mul_symTridiag_mul_transpose hN a b hb
  set P : Matrix (Fin N) (Fin N) ℝ := Equiv.Perm.permMatrix ℝ σ⁻¹
  have hPT_conj : Pᵀᴴ * Pᵀ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff _ _).mp hP
  have hT_eq : periodicSymTridiag N a b =
      Pᵀᴴ * symTridiag N (fun j ↦ a (σ j)) (fun j ↦ b (σ ⟨j.val, by omega⟩)) * Pᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]; exact hP_eq
  ext idx
  rw [← (isHermitian_periodicSymTridiag N a b).eigenvaluesInc_rev_eq_eigenvalues₀,
    ← (isHermitian_symTridiag N (fun j ↦ a (σ j))
      (fun j ↦ b (σ ⟨j.val, by omega⟩))).eigenvaluesInc_rev_eq_eigenvalues₀,
    IsHermitian.eigenvaluesInc_congr hT_eq (isHermitian_periodicSymTridiag N a b)
      (isHermitian_conjTranspose_mul_mul Pᵀ (isHermitian_symTridiag N _ _))]
  exact (isHermitian_symTridiag N _ _).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hPT_conj _

/-- Under `N ≥ 3` and `b k = 0`, `periodicSymTridiag N a b` and its cyclic-shifted `symTridiag`
share the exact same top eigenvalue `maxEigenvalue`. -/
theorem maxEigenvalue_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℝ) {k : Fin N} (hb : b k = 0) :
    let _ : NeZero N := ⟨by omega⟩
    let σ : Equiv.Perm (Fin N) := cyclicShiftPerm N ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    (isHermitian_periodicSymTridiag N a b).maxEigenvalue =
      (isHermitian_symTridiag N (fun j ↦ a (σ j))
        (fun j ↦ b (σ ⟨j.val, by omega⟩))).maxEigenvalue := by
  let _ : NeZero N := ⟨by omega⟩
  dsimp only; rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def]
  exact congrFun (eigenvalues₀_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero hN a b hb) _

end CyclicShift

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` spectral enclosure witness**: for `J₂ = symTridiag 2 ![1, 1] ![2]`,
the diagonal lower bound `1` is strictly below `λ_max(J₂) = 3 = ρ_sp(J₂)`, and the Gershgorin
upper bound `|1| + |2| = 3` is attained with equality. -/
theorem symTridiag_fin_two_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 1 → ℝ := ![2]
    let hJ := isHermitian_symTridiag 2 a b
    Finset.univ.sup' Finset.univ_nonempty a = 1 ∧
      hJ.maxEigenvalue = 3 ∧ hJ.minEigenvalue = -1 ∧ hJ.spectralRadius = 3 ∧
      ((symTridiag 2 a b) * (symTridiag 2 a b)).trace = 10 := by
  dsimp only
  set a : Fin 2 → ℝ := ![1, 1]; set b : Fin 1 → ℝ := ![2]
  set J := symTridiag 2 a b
  have hJ : J.IsHermitian := isHermitian_symTridiag 2 a b
  have hsup : Finset.univ.sup' Finset.univ_nonempty a = 1 :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp [a])
      (le_of_eq_of_le (by simp [a]) (Finset.le_sup' a (Finset.mem_univ 0)))
  have htrJ : J.trace = 2 := by simp [Matrix.trace, Fin.sum_univ_two, J, a]; norm_num
  have hdetJ : J.det = -3 := by
    rw [Matrix.det_fin_two]
    have h01 : J 0 1 = 2 := symTridiag_succ a b 0
    have h10 : J 1 0 = 2 := symTridiag_pred a b 0
    rw [h01, h10]; simp [J, a]; norm_num
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : hJ.maxEigenvalue = 3 := by
    rw [maxEigenvalue_fin_two_of_isSymm (isSymm_symTridiag 2 a b), htrJ, hdetJ]; norm_num [hsqrt16]
  have hmin : hJ.minEigenvalue = -1 := by
    rw [minEigenvalue_fin_two_of_isSymm (isSymm_symTridiag 2 a b), htrJ, hdetJ]; norm_num [hsqrt16]
  refine ⟨hsup, hmax, hmin, ?_, ?_⟩
  · rw [IsHermitian.spectralRadius_def, hmax, hmin]; norm_num
  · rw [trace_symTridiag_mul_self, Fin.sum_univ_two, Fin.sum_univ_one]; simp [a, b]; norm_num

/-- **Concrete `Fin 3` block-decomposition and truncation witness**: for
`J₃ = symTridiag 3 ![2, 1, 1] ![0, 3]`, `symTridiagMaxBlockSize 3 ![0, 3] = 2 < 3` and
truncating at threshold `τ = 5/2` zeros the diagonal entries while preserving `3`. -/
theorem symTridiag_fin_three_block_witness :
    let a : Fin 3 → ℝ := ![2, 1, 1]
    let b : Fin 2 → ℝ := ![0, 3]
    symTridiagMaxBlockSize 3 b = 2 ∧
      (symTridiag 3 a b).entryTruncateGe (5 / 2) = symTridiag 3 ![0, 0, 0] ![0, 3] := by
  dsimp only
  set a : Fin 3 → ℝ := ![2, 1, 1]; set b : Fin 2 → ℝ := ![0, 3]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · by_contra hgt
    obtain ⟨i, hi, hnz⟩ :=
      (le_symTridiagMaxBlockSize_iff (N := 3) (d := 3) (by decide) b).mp (by omega)
    have hi0 : i = 0 := by omega
    subst hi0; exact hnz 0 (by decide) (by simp [b])
  · refine (le_symTridiagMaxBlockSize_iff (N := 3) (d := 2) (by decide) b).mpr
      ⟨1, by decide, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; simp [b]
  · rw [entryTruncateGe_symTridiag]; congr 1
    · ext i; fin_cases i <;> norm_num [a]
    · ext i; fin_cases i <;> norm_num [b]

/-- **Concrete `Fin 3` cyclic-shift witness**: for `a = ![2, 1, 5]` and `b = ![0, 3, 4]`,
`b 0 = 0`, so `periodicSymTridiag 3 a b` is orthogonally conjugate via cyclic shift by `1` to
`symTridiag 3 ![1, 5, 2] ![3, 4]` and shares its `maxEigenvalue`. -/
theorem periodicSymTridiag_fin_three_cyclic_shift_witness :
    let a : Fin 3 → ℝ := ![2, 1, 5]
    let b : Fin 3 → ℝ := ![0, 3, 4]
    (isHermitian_periodicSymTridiag 3 a b).maxEigenvalue =
      (isHermitian_symTridiag 3 ![1, 5, 2] ![3, 4]).maxEigenvalue := by
  have h := maxEigenvalue_periodicSymTridiag_eq_symTridiag_of_entry_eq_zero (by decide : 3 ≤ 3)
    ![2, 1, 5] ![0, 3, 4] (k := 0) (by simp)
  dsimp only at h ⊢; rw [h]; congr 2
  · ext j; fin_cases j <;> simp [cyclicShiftPerm]
  · ext j; fin_cases j <;> simp [cyclicShiftPerm]

end Witnesses

end Matrix

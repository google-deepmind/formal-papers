/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.CanonicalData
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod

/-!
# Rectangular Jordan--Sylvester Equations and Arnold Sparse Complements

This module develops the matrix-level theory of rectangular Jordan--Sylvester operators and
Arnold's block-sparse linear complements to the commutator image (similarity-orbit tangent space)
of a canonical Jordan matrix:
1. **Rectangular sparse and Toeplitz subspaces** (`Matrix.zeroLeftSubmodule`,
   `Matrix.zeroDownSubmodule`, `Matrix.upperToeplitzSparseSubmodule`,
   `Matrix.lowerToeplitzSparseSubmodule`): first-column, last-row, and constant-diagonal upper and
   lower Toeplitz subspaces of `Matrix (Fin m) (Fin r) R`, with explicit coordinate linear
   equivalences and `Module.finrank` formulas.
2. **Rectangular Jordan--Sylvester operator** (`Matrix.rectNilpotentSylvester`,
   `Matrix.rectJordanSylvester`): shift-commutator nilpotency, bijectivity
   (`Matrix.rectJordanSylvesterEquiv`) for `lam ≠ mu`, intertwiner kernel characterization via
   `upperToeplitzSparseSubmodule`, diagonal-sum invariants and trace duality, and direct-sum
   complements `zeroDownSubmodule` (`r ≤ m`), `zeroLeftSubmodule` (`m ≤ r`), and
   `lowerToeplitzSparseSubmodule` (when `1, …, min m r` are units in `K`, e.g. `[CharZero K]`).
3. **Global Arnold and Toeplitz complements on `J.toMatrix`** (`Matrix.rightCommutator`,
   `Matrix.JordanForm.extractBlock`, `Matrix.JordanForm.blockDecompEquiv`,
   `Matrix.JordanForm.arnoldSubmodule`, `Matrix.JordanForm.arnoldToeplitzSubmodule`): conformal
   block decomposition intertwining `rightCommutator J.toMatrix` with `rectJordanSylvester`,
   direct-sum decompositions, coordinate parameterizations (`arnoldParamEquiv`,
   `arnoldToeplitzParamEquiv`), centralizer and codimension identities, and prime-characteristic
   sharpness witnesses.

## Main declarations

* `Matrix.zeroLeftSubmodule`, `Matrix.zeroLeftEquiv`, `Matrix.zeroDownSubmodule`,
  `Matrix.zeroDownEquiv`, `Matrix.upperToeplitzSparseSubmodule`, `Matrix.upperToeplitzEquiv`,
  `Matrix.lowerToeplitzSparseSubmodule`, `Matrix.lowerToeplitzEquiv`.
* `Matrix.rectNilpotentSylvester`, `Matrix.rectJordanSylvester`,
  `Matrix.bijective_rectJordanSylvester_of_ne`, `Matrix.rectJordanSylvesterEquiv`,
  `Matrix.ker_rectJordanSylvester_self`, `Matrix.finrank_ker_rectJordanSylvester_self`,
  `Matrix.isCompl_range_rectJordanSylvester_zeroDownSubmodule`,
  `Matrix.isCompl_range_rectJordanSylvester_zeroLeftSubmodule`,
  `Matrix.isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule_of_isUnit`,
  `Matrix.isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule`.
* `Matrix.rightCommutator`, `Matrix.JordanForm.extractBlock`, `Matrix.JordanForm.blockDecompEquiv`,
  `Matrix.JordanForm.arnoldSubmodule`, `Matrix.JordanForm.arnoldToeplitzSubmodule`,
  `Matrix.JordanForm.isCompl_range_rightCommutator_arnoldSubmodule`,
  `Matrix.JordanForm.isCompl_range_rightCommutator_arnoldToeplitzSubmodule`,
  `Matrix.JordanForm.finrank_arnoldSubmodule`,
  `Matrix.JordanForm.finrank_arnoldSubmodule_eq_finrank_ker_rightCommutator`,
  `Matrix.JordanForm.arnoldParamEquiv`, `Matrix.JordanForm.arnoldToeplitzParamEquiv`,
  `Matrix.one_mem_range_rightCommutator_inf_lowerToeplitz_zmod`.

## References

* Andrii Dmytryshyn, *Versal deformations: A tool of linear algebra*, arXiv:2312.14910 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix

namespace Matrix

/-! ### 1. Rectangular Sparse and Toeplitz Matrix Subspaces -/

section SparseSemiring

/-- The first-column rectangular sparse submodule $0^\leftarrow_{m, r}(R) \le M_{m \times r}(R)$,
consisting of $m \times r$ matrices vanishing outside column `0`. -/
def zeroLeftSubmodule (R : Type*) [Semiring R] (m r : ℕ) :
    Submodule R (Matrix (Fin m) (Fin r) R) where
  carrier := { M | ∀ (a : Fin m) (b : Fin r), (b : ℕ) ≠ 0 → M a b = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {M₁ M₂} h₁ h₂ a b hb := by simp [h₁ a b hb, h₂ a b hb]
  smul_mem' c {M} h a b hb := by simp [h a b hb]

/-- Definitional carrier description of `Matrix.zeroLeftSubmodule`. -/
theorem zeroLeftSubmodule_def (R : Type*) [Semiring R] (m r : ℕ) :
    (zeroLeftSubmodule R m r : Set (Matrix (Fin m) (Fin r) R)) =
      { M | ∀ (a : Fin m) (b : Fin r), (b : ℕ) ≠ 0 → M a b = 0 } := by rfl

theorem mem_zeroLeftSubmodule_iff {R : Type*} [Semiring R] {m r : ℕ}
    {M : Matrix (Fin m) (Fin r) R} :
    M ∈ zeroLeftSubmodule R m r ↔ ∀ (a : Fin m) (b : Fin r), (b : ℕ) ≠ 0 → M a b = 0 := by rfl

/-- Coordinate linear equivalence `(Fin m → R) ≃ₗ[R] zeroLeftSubmodule R m r` when `0 < r`. -/
def zeroLeftEquivOfPos (R : Type*) [Semiring R] (m : ℕ) {r : ℕ} (hr : 0 < r) :
    (Fin m → R) ≃ₗ[R] zeroLeftSubmodule R m r where
  toFun v := ⟨of fun a b ↦ if (b : ℕ) = 0 then v a else 0, fun _ _ hb ↦ by simp [hb]⟩
  invFun M a := M.val a ⟨0, hr⟩
  left_inv v := funext fun _ ↦ by simp
  right_inv M := Subtype.ext <| ext fun a b ↦ by
    by_cases hb : (b : ℕ) = 0
    · obtain rfl : b = ⟨0, hr⟩ := Fin.ext hb; simp
    · simp [hb, M.property a b hb]
  map_add' _ _ := Subtype.ext <| ext fun _ b ↦ by by_cases hb : (b : ℕ) = 0 <;> simp [hb]
  map_smul' _ _ := Subtype.ext <| ext fun _ b ↦ by by_cases hb : (b : ℕ) = 0 <;> simp [hb]

/-- Coordinate linear equivalence `(Fin (if r = 0 then 0 else m) → R) ≃ₗ[R] zeroLeftSubmodule R m r`
for arbitrary `m, r : ℕ`. -/
def zeroLeftEquiv (R : Type*) [Semiring R] (m r : ℕ) :
    (Fin (if r = 0 then 0 else m) → R) ≃ₗ[R] zeroLeftSubmodule R m r where
  toFun v := ⟨of fun a b ↦
    if (b : ℕ) = 0 then v ⟨a.val, by have := b.isLt; split_ifs <;> [omega; exact a.isLt]⟩
    else 0, fun _ _ hb ↦ by simp [hb]⟩
  invFun M x := if hr : r = 0 then (Fin.cast (by simp [hr]) x).elim0
    else M.val (Fin.cast (by simp [hr]) x) ⟨0, Nat.pos_of_ne_zero hr⟩
  left_inv v := funext fun x ↦ by
    by_cases hr : r = 0 <;> [exact (Fin.cast (by simp [hr]) x).elim0; simp [hr]]
  right_inv M := Subtype.ext <| ext fun a b ↦ by
    by_cases hb : (b : ℕ) = 0
    · have hr : r ≠ 0 := by have := b.isLt; omega
      obtain rfl : b = ⟨0, Nat.pos_of_ne_zero hr⟩ := Fin.ext hb; simp [hr]
    · simp [hb, M.property a b hb]
  map_add' _ _ := Subtype.ext <| ext fun _ b ↦ by by_cases hb : (b : ℕ) = 0 <;> simp [hb]
  map_smul' _ _ := Subtype.ext <| ext fun _ b ↦ by by_cases hb : (b : ℕ) = 0 <;> simp [hb]

@[simp] theorem finrank_zeroLeftSubmodule (R : Type*) [Semiring R] [StrongRankCondition R]
    (m r : ℕ) : Module.finrank R (zeroLeftSubmodule R m r) = if r = 0 then 0 else m := by
  rw [← (zeroLeftEquiv R m r).finrank_eq, Module.finrank_fin_fun]

/-- Whenever `m ≤ r`, `zeroLeftSubmodule R m r` has rank `m`. -/
theorem finrank_zeroLeftSubmodule_of_le (R : Type*) [Semiring R] [StrongRankCondition R]
    {m r : ℕ} (hmr : m ≤ r) : Module.finrank R (zeroLeftSubmodule R m r) = m := by
  rw [finrank_zeroLeftSubmodule]; split_ifs <;> omega

/-- The last-row rectangular sparse submodule $0^\downarrow_{m, r}(R) \le M_{m \times r}(R)$,
consisting of $m \times r$ matrices supported on row `m - 1`. -/
def zeroDownSubmodule (R : Type*) [Semiring R] (m r : ℕ) :
    Submodule R (Matrix (Fin m) (Fin r) R) where
  carrier := { M | ∀ (a : Fin m) (b : Fin r), (a : ℕ) + 1 ≠ m → M a b = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {M₁ M₂} h₁ h₂ a b ha := by simp [h₁ a b ha, h₂ a b ha]
  smul_mem' c {M} h a b ha := by simp [h a b ha]

/-- Definitional carrier description of `Matrix.zeroDownSubmodule`. -/
theorem zeroDownSubmodule_def (R : Type*) [Semiring R] (m r : ℕ) :
    (zeroDownSubmodule R m r : Set (Matrix (Fin m) (Fin r) R)) =
      { M | ∀ (a : Fin m) (b : Fin r), (a : ℕ) + 1 ≠ m → M a b = 0 } := by rfl

theorem mem_zeroDownSubmodule_iff {R : Type*} [Semiring R] {m r : ℕ}
    {M : Matrix (Fin m) (Fin r) R} :
    M ∈ zeroDownSubmodule R m r ↔ ∀ (a : Fin m) (b : Fin r), (a : ℕ) + 1 ≠ m → M a b = 0 := by rfl

/-- Coordinate linear equivalence `(Fin r → R) ≃ₗ[R] zeroDownSubmodule R m r` when `0 < m`. -/
def zeroDownEquivOfPos (R : Type*) [Semiring R] {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (Fin r → R) ≃ₗ[R] zeroDownSubmodule R m r where
  toFun v := ⟨of fun a b ↦ if (a : ℕ) + 1 = m then v b else 0, fun _ _ ha ↦ by simp [ha]⟩
  invFun M b := M.val ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ b
  left_inv v := funext fun _ ↦ by simp [Nat.sub_add_cancel hm]
  right_inv M := Subtype.ext <| ext fun a b ↦ by
    by_cases ha : (a : ℕ) + 1 = m
    · obtain rfl : a = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      simp [Nat.sub_add_cancel hm]
    · simp [ha, M.property a b ha]
  map_add' _ _ := Subtype.ext <| ext fun a _ ↦ by by_cases ha : (a : ℕ) + 1 = m <;> simp [ha]
  map_smul' _ _ := Subtype.ext <| ext fun a _ ↦ by by_cases ha : (a : ℕ) + 1 = m <;> simp [ha]

/-- Coordinate linear equivalence `(Fin (if m = 0 then 0 else r) → R) ≃ₗ[R] zeroDownSubmodule R m r`
for arbitrary `m, r : ℕ`. -/
def zeroDownEquiv (R : Type*) [Semiring R] (m r : ℕ) :
    (Fin (if m = 0 then 0 else r) → R) ≃ₗ[R] zeroDownSubmodule R m r where
  toFun v := ⟨of fun a b ↦
    if (a : ℕ) + 1 = m then v ⟨b.val, by have := a.isLt; split_ifs <;> [omega; exact b.isLt]⟩
    else 0, fun _ _ ha ↦ by simp [ha]⟩
  invFun M x := if hm : m = 0 then (Fin.cast (by simp [hm]) x).elim0
    else M.val ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.zero_lt_one⟩
      (Fin.cast (by simp [hm]) x)
  left_inv v := funext fun x ↦ by
    by_cases hm : m = 0
    · exact (Fin.cast (by simp [hm]) x).elim0
    · simp [hm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
  right_inv M := Subtype.ext <| ext fun a b ↦ by
    by_cases ha : (a : ℕ) + 1 = m
    · have hm : m ≠ 0 := by omega
      obtain rfl : a = ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    · simp [ha, M.property a b ha]
  map_add' _ _ := Subtype.ext <| ext fun a _ ↦ by by_cases ha : (a : ℕ) + 1 = m <;> simp [ha]
  map_smul' _ _ := Subtype.ext <| ext fun a _ ↦ by by_cases ha : (a : ℕ) + 1 = m <;> simp [ha]

@[simp] theorem finrank_zeroDownSubmodule (R : Type*) [Semiring R] [StrongRankCondition R]
    (m r : ℕ) : Module.finrank R (zeroDownSubmodule R m r) = if m = 0 then 0 else r := by
  rw [← (zeroDownEquiv R m r).finrank_eq, Module.finrank_fin_fun]

/-- Whenever `r ≤ m`, `zeroDownSubmodule R m r` has rank `r`. -/
theorem finrank_zeroDownSubmodule_of_le (R : Type*) [Semiring R] [StrongRankCondition R]
    {m r : ℕ} (hrm : r ≤ m) : Module.finrank R (zeroDownSubmodule R m r) = r := by
  rw [finrank_zeroDownSubmodule]; split_ifs <;> omega

/-- Upper Toeplitz diagonal basis matrix $E^{\mathrm{up}}_{m, r}(t) \in M_{m \times r}(R)$. -/
def upperToeplitzBasisMatrix (R : Type*) [Semiring R] (m r t : ℕ) : Matrix (Fin m) (Fin r) R :=
  of fun a b ↦ if (b : ℕ) = (a : ℕ) + t then 1 else 0

@[simp, grind =] theorem upperToeplitzBasisMatrix_apply (R : Type*) [Semiring R] (m r t : ℕ)
    (a : Fin m) (b : Fin r) :
    upperToeplitzBasisMatrix R m r t a b = if (b : ℕ) = (a : ℕ) + t then 1 else 0 := by rfl

/-- Lower Toeplitz diagonal basis matrix $E^{\mathrm{low}}_{m, r}(s) \in M_{m \times r}(R)$. -/
def lowerToeplitzBasisMatrix (R : Type*) [Semiring R] (m r s : ℕ) : Matrix (Fin m) (Fin r) R :=
  of fun a b ↦ if (a : ℕ) = (b : ℕ) + s then 1 else 0

@[simp, grind =] theorem lowerToeplitzBasisMatrix_apply (R : Type*) [Semiring R] (m r s : ℕ)
    (a : Fin m) (b : Fin r) :
    lowerToeplitzBasisMatrix R m r s a b = if (a : ℕ) = (b : ℕ) + s then 1 else 0 := by rfl

@[simp] theorem transpose_upperToeplitzBasisMatrix (R : Type*) [Semiring R] (m r s : ℕ) :
    (upperToeplitzBasisMatrix R r m s)ᵀ = lowerToeplitzBasisMatrix R m r s := by ext; simp

@[simp] theorem transpose_lowerToeplitzBasisMatrix (R : Type*) [Semiring R] (m r s : ℕ) :
    (lowerToeplitzBasisMatrix R m r s)ᵀ = upperToeplitzBasisMatrix R r m s := by ext; simp

/-- Upper Toeplitz diagonal sparse submodule $\mathcal{T}^{\mathrm{up}}_{m, r}(R)$, supported on
the `min m r` upper-right diagonals `r - min m r ≤ b - a < r` and constant along each diagonal. -/
def upperToeplitzSparseSubmodule (R : Type*) [Semiring R] (m r : ℕ) :
    Submodule R (Matrix (Fin m) (Fin r) R) where
  carrier := { M |
    (∀ (a : Fin m) (b : Fin r), ((b : ℕ) < (a : ℕ) ∨ (b : ℕ) + m < (a : ℕ) + r) → M a b = 0) ∧
    (∀ (a a' : Fin m) (b b' : Fin r), (a : ℕ) + (b' : ℕ) = (a' : ℕ) + (b : ℕ) → M a b = M a' b') }
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' {M₁ M₂} h₁ h₂ := ⟨fun a b h ↦ by simp [h₁.1 a b h, h₂.1 a b h],
    fun a a' b b' h ↦ by simp [h₁.2 a a' b b' h, h₂.2 a a' b b' h]⟩
  smul_mem' c {M} h := ⟨fun a b hab ↦ by simp [h.1 a b hab],
    fun a a' b b' hab ↦ by simp [h.2 a a' b b' hab]⟩

theorem mem_upperToeplitzSparseSubmodule_iff {R : Type*} [Semiring R] {m r : ℕ}
    {M : Matrix (Fin m) (Fin r) R} :
    M ∈ upperToeplitzSparseSubmodule R m r ↔
      (∀ (a : Fin m) (b : Fin r), ((b : ℕ) < (a : ℕ) ∨ (b : ℕ) + m < (a : ℕ) + r) → M a b = 0) ∧
      (∀ (a a' : Fin m) (b b' : Fin r),
        (a : ℕ) + (b' : ℕ) = (a' : ℕ) + (b : ℕ) → M a b = M a' b') := by rfl

/-- Lower Toeplitz diagonal sparse submodule $\mathcal{T}^{\mathrm{low}}_{m, r}(R)$, supported on
the `min m r` lower-left diagonals `m - min m r ≤ a - b < m` and constant along each diagonal. -/
def lowerToeplitzSparseSubmodule (R : Type*) [Semiring R] (m r : ℕ) :
    Submodule R (Matrix (Fin m) (Fin r) R) where
  carrier := { M |
    (∀ (a : Fin m) (b : Fin r), ((a : ℕ) < (b : ℕ) ∨ (a : ℕ) + r < (b : ℕ) + m) → M a b = 0) ∧
    (∀ (a a' : Fin m) (b b' : Fin r), (a : ℕ) + (b' : ℕ) = (a' : ℕ) + (b : ℕ) → M a b = M a' b') }
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' {M₁ M₂} h₁ h₂ := ⟨fun a b h ↦ by simp [h₁.1 a b h, h₂.1 a b h],
    fun a a' b b' h ↦ by simp [h₁.2 a a' b b' h, h₂.2 a a' b b' h]⟩
  smul_mem' c {M} h := ⟨fun a b hab ↦ by simp [h.1 a b hab],
    fun a a' b b' hab ↦ by simp [h.2 a a' b b' hab]⟩

/-- Definitional carrier description of `Matrix.lowerToeplitzSparseSubmodule`. -/
theorem lowerToeplitzSparseSubmodule_def (R : Type*) [Semiring R] (m r : ℕ) :
    (lowerToeplitzSparseSubmodule R m r : Set (Matrix (Fin m) (Fin r) R)) =
      { M | (∀ (a : Fin m) (b : Fin r),
          ((a : ℕ) < (b : ℕ) ∨ (a : ℕ) + r < (b : ℕ) + m) → M a b = 0) ∧
        (∀ (a a' : Fin m) (b b' : Fin r),
          (a : ℕ) + (b' : ℕ) = (a' : ℕ) + (b : ℕ) → M a b = M a' b') } := by rfl

theorem mem_lowerToeplitzSparseSubmodule_iff {R : Type*} [Semiring R] {m r : ℕ}
    {M : Matrix (Fin m) (Fin r) R} :
    M ∈ lowerToeplitzSparseSubmodule R m r ↔
      (∀ (a : Fin m) (b : Fin r), ((a : ℕ) < (b : ℕ) ∨ (a : ℕ) + r < (b : ℕ) + m) → M a b = 0) ∧
      (∀ (a a' : Fin m) (b b' : Fin r),
        (a : ℕ) + (b' : ℕ) = (a' : ℕ) + (b : ℕ) → M a b = M a' b') := by rfl

/-- Matrix transposition maps `upperToeplitzSparseSubmodule R r m` onto
`lowerToeplitzSparseSubmodule R m r`. -/
theorem transpose_mem_lowerToeplitzSparseSubmodule_iff {R : Type*} [Semiring R] {m r : ℕ}
    {M : Matrix (Fin r) (Fin m) R} :
    Mᵀ ∈ lowerToeplitzSparseSubmodule R m r ↔ M ∈ upperToeplitzSparseSubmodule R r m :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun b a h ↦ h1 a b h, fun b b' a a' h ↦ h2 a a' b b' (by omega)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨fun a b h ↦ h1 b a h, fun a a' b b' h ↦ h2 b b' a a' (by omega)⟩⟩

/-- Coordinate linear equivalence `(Fin (min m r) → R) ≃ₗ[R] lowerToeplitzSparseSubmodule R m r`
expanding along `lowerToeplitzBasisMatrix R m r (m - min m r + k)`. -/
def lowerToeplitzEquiv (R : Type*) [Semiring R] (m r : ℕ) :
    (Fin (min m r) → R) ≃ₗ[R] lowerToeplitzSparseSubmodule R m r where
  toFun v := ⟨∑ k : Fin (min m r), v k • lowerToeplitzBasisMatrix R m r (m - min m r + k), by
    refine ⟨fun a b hab ↦ ?_, fun a a' b b' hab ↦ ?_⟩
    · rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.smul_apply, lowerToeplitzBasisMatrix_apply, smul_eq_mul,
        ite_eq_right_iff.mpr fun h ↦ by have := k.isLt; omega, mul_zero]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, lowerToeplitzBasisMatrix_apply]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (v k • ·) (if_congr (by omega) rfl rfl)⟩
  invFun M k := M.val ⟨m - min m r + k, by have := k.isLt; omega⟩ ⟨0, by have := k.isLt; omega⟩
  left_inv v := funext fun k ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, lowerToeplitzBasisMatrix_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · exact fun k' _ hk' ↦ by simp [Fin.ext_iff.symm, hk'.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ k))
  right_inv M := Subtype.ext <| ext fun a b ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, lowerToeplitzBasisMatrix_apply, smul_eq_mul]
    by_cases hab : (a : ℕ) < (b : ℕ) ∨ (a : ℕ) + r < (b : ℕ) + m
    · rw [M.property.1 a b hab, Finset.sum_eq_zero]
      exact fun k _ ↦ by
        simp [show (a : ℕ) ≠ (b : ℕ) + (m - min m r + (k : ℕ)) by have := k.isLt; omega]
    · let k₀ : Fin (min m r) :=
        ⟨(a : ℕ) - (b : ℕ) - (m - min m r), by have := a.isLt; have := b.isLt; omega⟩
      rw [Finset.sum_eq_single k₀]
      · have heq : (a : ℕ) = (b : ℕ) + (m - min m r + (k₀ : ℕ)) := by dsimp [k₀]; omega
        simp only [heq, ↓reduceIte, mul_one]; exact M.property.2 _ a _ b (by dsimp [k₀]; omega)
      · exact fun k _ hk ↦ by
          simp [show (a : ℕ) ≠ (b : ℕ) + (m - min m r + (k : ℕ)) from
            fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
      · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))
  map_add' _ _ := Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| by simp [mul_smul, Finset.smul_sum]

@[simp] theorem lowerToeplitzEquiv_coe (R : Type*) [Semiring R] (m r : ℕ) (v : Fin (min m r) → R) :
    (lowerToeplitzEquiv R m r v : Matrix (Fin m) (Fin r) R) =
      ∑ k : Fin (min m r), v k • lowerToeplitzBasisMatrix R m r (m - min m r + k) := by rfl

@[simp] theorem finrank_lowerToeplitzSparseSubmodule (R : Type*) [Semiring R]
    [StrongRankCondition R] (m r : ℕ) :
    Module.finrank R (lowerToeplitzSparseSubmodule R m r) = min m r := by
  rw [← (lowerToeplitzEquiv R m r).finrank_eq, Module.finrank_fin_fun]

/-- `lowerToeplitzSparseSubmodule R m r` equals the `R`-span of `lowerToeplitzBasisMatrix R m r s`
for `m - r ≤ s < m`. -/
theorem lowerToeplitzSparseSubmodule_eq_span (R : Type*) [Semiring R] (m r : ℕ) :
    lowerToeplitzSparseSubmodule R m r =
      Submodule.span R (lowerToeplitzBasisMatrix R m r '' { s : ℕ | m - r ≤ s ∧ s < m }) := by
  apply le_antisymm
  · intro M hM
    have hEq := congrArg Subtype.val ((lowerToeplitzEquiv R m r).apply_symm_apply ⟨M, hM⟩)
    dsimp only at hEq; rw [← hEq, lowerToeplitzEquiv_coe]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨m - min m r + k, ⟨by omega, by have := k.isLt; omega⟩, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨fun a b hab ↦ by simp [show (a : ℕ) ≠ (b : ℕ) + s by omega], fun a a' b b' hab ↦ ?_⟩
    simp only [lowerToeplitzBasisMatrix_apply]; exact if_congr (by omega) rfl rfl

/-- Coordinate linear equivalence `(Fin (min m r) → R) ≃ₗ[R] upperToeplitzSparseSubmodule R m r`
induced by transposing `Matrix.lowerToeplitzEquiv R r m`. -/
def upperToeplitzEquiv (R : Type*) [Semiring R] (m r : ℕ) :
    (Fin (min m r) → R) ≃ₗ[R] upperToeplitzSparseSubmodule R m r :=
  (LinearEquiv.funCongrLeft R R (finCongr (Nat.min_comm r m))).trans <|
    (lowerToeplitzEquiv R r m).trans
      { toFun M := ⟨M.valᵀ, transpose_mem_lowerToeplitzSparseSubmodule_iff.mp
          (by rw [transpose_transpose]; exact M.property)⟩
        invFun M := ⟨M.valᵀ, transpose_mem_lowerToeplitzSparseSubmodule_iff.mpr M.property⟩
        left_inv M := Subtype.ext (transpose_transpose M.val)
        right_inv M := Subtype.ext (transpose_transpose M.val)
        map_add' _ _ := Subtype.ext (transpose_add _ _)
        map_smul' _ _ := Subtype.ext (transpose_smul _ _) }

@[simp] theorem finrank_upperToeplitzSparseSubmodule (R : Type*) [Semiring R]
    [StrongRankCondition R] (m r : ℕ) :
    Module.finrank R (upperToeplitzSparseSubmodule R m r) = min m r := by
  rw [← (upperToeplitzEquiv R m r).finrank_eq, Module.finrank_fin_fun]

end SparseSemiring

/-! ### 2. Rectangular Jordan--Sylvester Operator -/

section RectSylvesterCommRing

variable {R : Type*} [CommRing R]

/-- Rectangular nilpotent shift commutator $\mathcal{N}_{m, r}(Y) = Y N_r - N_m Y$ on
`Matrix (Fin m) (Fin r) R`. -/
def rectNilpotentSylvester (m r : ℕ) : Matrix (Fin m) (Fin r) R →ₗ[R] Matrix (Fin m) (Fin r) R where
  toFun Y := Y * TauCeti.superdiagonalShift r - TauCeti.superdiagonalShift m * Y
  map_add' _ _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- Definitional evaluation of `Matrix.rectNilpotentSylvester`. -/
theorem rectNilpotentSylvester_def (m r : ℕ) (Y : Matrix (Fin m) (Fin r) R) :
    rectNilpotentSylvester m r Y =
      Y * TauCeti.superdiagonalShift r - TauCeti.superdiagonalShift m * Y := by rfl

@[simp, grind =] theorem rectNilpotentSylvester_apply (m r : ℕ) (Y : Matrix (Fin m) (Fin r) R)
    (a : Fin m) (b : Fin r) :
    rectNilpotentSylvester m r Y a b =
      (if hb : 0 < (b : ℕ) then Y a ⟨(b : ℕ) - 1, by omega⟩ else 0) -
        (if ha : (a : ℕ) + 1 < m then Y ⟨(a : ℕ) + 1, ha⟩ b else 0) := by
  change (Y * (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R)) a b -
    ((TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) R) * Y) a b = _
  rw [Matrix.mul_apply, Matrix.mul_apply]; congr 1
  · by_cases hb : 0 < (b : ℕ)
    · rw [dite_eq_left_of_eq_true (eq_true hb), Finset.sum_eq_single ⟨(b : ℕ) - 1, by omega⟩]
      · rw [TauCeti.superdiagonalShift_apply,
          ite_eq_left_iff.mpr fun hn ↦ by dsimp at hn; omega, mul_one]
      · exact fun c _ hc ↦ by
          simp [TauCeti.superdiagonalShift_apply,
            show (b : ℕ) ≠ (c : ℕ) + 1 from fun h ↦ hc (Fin.ext (by dsimp; omega))]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right_of_eq_false (eq_false hb)]; exact Finset.sum_eq_zero fun c _ ↦ by
        simp [TauCeti.superdiagonalShift_apply, show (b : ℕ) ≠ (c : ℕ) + 1 by omega]
  · by_cases ha : (a : ℕ) + 1 < m
    · rw [dite_eq_left_of_eq_true (eq_true ha), Finset.sum_eq_single ⟨(a : ℕ) + 1, ha⟩]
      · simp [TauCeti.superdiagonalShift_apply]
      · exact fun c _ hc ↦ by
          simp [TauCeti.superdiagonalShift_apply,
            show (c : ℕ) ≠ (a : ℕ) + 1 from fun h ↦ hc (Fin.ext h)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right_of_eq_false (eq_false ha)]; exact Finset.sum_eq_zero fun c _ ↦ by
        simp [TauCeti.superdiagonalShift_apply, show (c : ℕ) ≠ (a : ℕ) + 1 by have := c.isLt; omega]

/-- `rectNilpotentSylvester m r` is nilpotent of exponent at most `m + r`. -/
@[simp] theorem pow_rectNilpotentSylvester_eq_zero (m r : ℕ) :
    (rectNilpotentSylvester m r : Module.End R (Matrix (Fin m) (Fin r) R)) ^ (m + r) = 0 := by
  let rShift : Module.End R (Matrix (Fin m) (Fin r) R) :=
    { toFun Y := Y * TauCeti.superdiagonalShift r
      map_add' _ _ := Matrix.add_mul _ _ _, map_smul' _ _ := Matrix.smul_mul _ _ _ }
  let lShift : Module.End R (Matrix (Fin m) (Fin r) R) :=
    { toFun Y := TauCeti.superdiagonalShift m * Y
      map_add' _ _ := Matrix.mul_add _ _ _, map_smul' _ _ := Matrix.mul_smul _ _ _ }
  have hr_pow (d : ℕ) (Y : Matrix (Fin m) (Fin r) R) :
      (rShift ^ d) Y = Y * (TauCeti.superdiagonalShift r) ^ d := by
    induction d generalizing Y with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
      simp only [rShift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  have hl_pow (d : ℕ) (Y : Matrix (Fin m) (Fin r) R) :
      (lShift ^ d) Y = (TauCeti.superdiagonalShift m) ^ d * Y := by
    induction d generalizing Y with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      simp only [lShift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  have hcomm : Commute rShift (-lShift) := Commute.neg_right <| LinearMap.ext fun Y ↦
    Matrix.mul_assoc (TauCeti.superdiagonalShift m) Y (TauCeti.superdiagonalShift r)
  have heq : (rectNilpotentSylvester m r : Module.End R (Matrix (Fin m) (Fin r) R)) =
      rShift + (-lShift) := LinearMap.ext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, hcomm.add_pow]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hir : r ≤ i
  · have h0 : rShift ^ i = 0 := LinearMap.ext fun Y ↦ by
      rw [hr_pow, PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le hir, Matrix.mul_zero,
        LinearMap.zero_apply]
    simp [h0]
  · have h0 : lShift ^ (m + r - i) = 0 := LinearMap.ext fun Y ↦ by
      rw [hl_pow, PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (by omega), Matrix.zero_mul,
        LinearMap.zero_apply]
    rw [neg_pow, h0]; simp

/-- Rectangular Jordan--Sylvester linear operator $L_{m, r; \lambda, \mu}(Y) =
Y J_r(\mu) - J_m(\lambda) Y$ on `Matrix (Fin m) (Fin r) R`. -/
def rectJordanSylvester (m r : ℕ) (lam mu : R) :
    Matrix (Fin m) (Fin r) R →ₗ[R] Matrix (Fin m) (Fin r) R where
  toFun Y := Y * upperJordanBlock r mu - upperJordanBlock m lam * Y
  map_add' _ _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- Definitional evaluation of `Matrix.rectJordanSylvester`. -/
theorem rectJordanSylvester_def (m r : ℕ) (lam mu : R) (Y : Matrix (Fin m) (Fin r) R) :
    rectJordanSylvester m r lam mu Y = Y * upperJordanBlock r mu - upperJordanBlock m lam * Y :=
  by rfl

/-- Over a commutative ring, `rectJordanSylvester m r lam mu` decomposes into `(mu - lam) • id`
plus `rectNilpotentSylvester m r`. -/
theorem rectJordanSylvester_eq_smul_id_add (m r : ℕ) (lam mu : R) :
    (rectJordanSylvester m r lam mu : Module.End R (Matrix (Fin m) (Fin r) R)) =
      (mu - lam) • LinearMap.id + rectNilpotentSylvester m r := by
  refine LinearMap.ext fun Y ↦ ?_
  rw [rectJordanSylvester_def, upperJordanBlock_eq_smul_one_add,
    upperJordanBlock_eq_smul_one_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, rectNilpotentSylvester_def, sub_smul]; abel

@[simp] theorem rectJordanSylvester_self_eq (m r : ℕ) (lam : R) :
    rectJordanSylvester m r lam lam = (rectNilpotentSylvester m r :
      Matrix (Fin m) (Fin r) R →ₗ[R] Matrix (Fin m) (Fin r) R) := by
  rw [rectJordanSylvester_eq_smul_id_add, sub_self, zero_smul, zero_add]

/-- The kernel of `rectJordanSylvester m r lam lam` is `upperToeplitzSparseSubmodule R m r`. -/
theorem ker_rectJordanSylvester_self (m r : ℕ) (lam : R) :
    LinearMap.ker (rectJordanSylvester m r lam lam) = upperToeplitzSparseSubmodule R m r := by
  ext Y; rw [LinearMap.mem_ker, rectJordanSylvester_self_eq, mem_upperToeplitzSparseSubmodule_iff]
  constructor
  · intro hker
    have hY (a : Fin m) (b : Fin r) :
        (if hb : 0 < (b : ℕ) then Y a ⟨(b : ℕ) - 1, by omega⟩ else 0) =
          (if ha : (a : ℕ) + 1 < m then Y ⟨(a : ℕ) + 1, ha⟩ b else 0) :=
      sub_eq_zero.mp (by simpa [rectNilpotentSylvester_apply] using congrFun (congrFun hker a) b)
    have hconst : ∀ (d : ℕ) (a a' : Fin m) (b b' : Fin r),
        (a' : ℕ) = (a : ℕ) + d → (b' : ℕ) = (b : ℕ) + d → Y a b = Y a' b' := by
      intro d; induction d with
      | zero =>
        intro a a' b b' ha hb
        obtain rfl : a' = a := Fin.ext (by omega); obtain rfl : b' = b := Fin.ext (by omega); rfl
      | succ d ih =>
        intro a a' b b' ha hb
        have ha1 : (a : ℕ) + 1 < m := by have := a'.isLt; omega
        have hb1 : (b : ℕ) + 1 < r := by have := b'.isLt; omega
        have hstep := hY a ⟨(b : ℕ) + 1, hb1⟩; simp only [Nat.succ_pos, ↓reduceDIte, ha1] at hstep
        exact (by simpa using hstep : Y a b = _).trans
          (ih ⟨(a : ℕ) + 1, ha1⟩ a' ⟨(b : ℕ) + 1, hb1⟩ b' (by dsimp; omega) (by dsimp; omega))
    refine ⟨fun a b hab ↦ ?_, fun a a' b b' hab ↦ ?_⟩
    · rcases hab with hba | hbm
      · rw [← hconst b ⟨(a : ℕ) - (b : ℕ), by have := a.isLt; omega⟩ a
          ⟨0, by have := b.isLt; omega⟩ b (by dsimp; omega) (by dsimp; omega)]
        have h0 := hY ⟨(a : ℕ) - (b : ℕ) - 1, by have := a.isLt; omega⟩
          ⟨0, by have := b.isLt; omega⟩
        have hlt : ((⟨(a : ℕ) - (b : ℕ) - 1, by have := a.isLt; omega⟩ : Fin m) : ℕ) + 1 < m := by
          dsimp; have := a.isLt; omega
        simp only [lt_self_iff_false, ↓reduceDIte, hlt] at h0
        convert h0.symm using 2; exact Fin.ext (by dsimp; omega)
      · let d := m - 1 - (a : ℕ)
        rw [hconst d a ⟨m - 1, by have := a.isLt; omega⟩ b
          ⟨(b : ℕ) + d, by dsimp [d]; omega⟩ (by dsimp [d]; have := a.isLt; omega) rfl]
        have h0 := hY ⟨m - 1, by have := a.isLt; omega⟩ ⟨(b : ℕ) + d + 1, by dsimp [d]; omega⟩
        simp only [Nat.succ_pos, ↓reduceDIte,
          show ¬ (((⟨m - 1, by have := a.isLt; omega⟩ : Fin m) : ℕ) + 1 < m) by dsimp; omega] at h0
        simpa using h0
    · by_cases hle : (a : ℕ) ≤ (a' : ℕ)
      · exact hconst ((a' : ℕ) - (a : ℕ)) a a' b b' (by omega) (by omega)
      · exact (hconst ((a : ℕ) - (a' : ℕ)) a' a b' b (by omega) (by omega)).symm
  · rintro ⟨hzero, hconst⟩; ext a b
    change rectNilpotentSylvester m r Y a b = 0; rw [rectNilpotentSylvester_apply, sub_eq_zero]
    by_cases hb : 0 < (b : ℕ) <;> by_cases ha : (a : ℕ) + 1 < m
    · simp only [hb, ha, ↓reduceDIte]
      exact hconst a ⟨(a : ℕ) + 1, ha⟩ ⟨(b : ℕ) - 1, by omega⟩ b (by dsimp; omega)
    · simp only [hb, ha, ↓reduceDIte]
      exact hzero a ⟨(b : ℕ) - 1, by omega⟩
        (Or.inr (by dsimp; have := a.isLt; have := b.isLt; omega))
    · simp only [hb, ha, ↓reduceDIte]
      exact (hzero ⟨(a : ℕ) + 1, ha⟩ b (Or.inl (by dsimp; omega))).symm
    · simp [hb, ha]

/-- Trace-pairing adjointness of `rectJordanSylvester`:
$\mathrm{tr}(Z^T L_{m, r; \lambda, \lambda}(Y)) = -\mathrm{tr}(L_{r, m; \lambda, \lambda}(Z^T) Y)$.
-/
theorem trace_transpose_mul_rectJordanSylvester_self (m r : ℕ) (lam : R)
    (Y Z : Matrix (Fin m) (Fin r) R) :
    (Zᵀ * rectJordanSylvester m r lam lam Y).trace =
      -(rectJordanSylvester r m lam lam Zᵀ * Y).trace := by
  rw [rectJordanSylvester_self_eq, rectJordanSylvester_self_eq, rectNilpotentSylvester_def,
    rectNilpotentSylvester_def, Matrix.mul_sub, trace_sub, Matrix.sub_mul, trace_sub, neg_sub]
  congr 1 <;> [rw [← Matrix.mul_assoc, trace_mul_cycle Zᵀ Y (TauCeti.superdiagonalShift r),
    Matrix.mul_assoc]; rw [Matrix.mul_assoc]]

/-- The `s`-th lower-diagonal entry sum $\sigma_s(W) = \mathrm{tr}(E^{\mathrm{low}}_{m, r}(s)^T W)$
on `Matrix (Fin m) (Fin r) R`. -/
def rectDiagSum (m r s : ℕ) : Matrix (Fin m) (Fin r) R →ₗ[R] R where
  toFun W := ((lowerToeplitzBasisMatrix R m r s)ᵀ * W).trace
  map_add' _ _ := by rw [Matrix.mul_add, trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply]

/-- Explicit entrywise sum formula for `Matrix.rectDiagSum`. -/
theorem rectDiagSum_apply (m r s : ℕ) (W : Matrix (Fin m) (Fin r) R) :
    rectDiagSum m r s W = ∑ a : Fin m, ∑ b : Fin r, if (a : ℕ) = (b : ℕ) + s then W a b else 0 := by
  change (∑ b : Fin r, ((lowerToeplitzBasisMatrix R m r s)ᵀ * W) b b) = _
  simp only [Matrix.mul_apply, transpose_apply, lowerToeplitzBasisMatrix_apply,
    ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm

/-- Every diagonal sum `rectDiagSum m r s` with `m - r ≤ s` vanishes on the image of
`rectJordanSylvester m r lam lam`. -/
theorem rectDiagSum_rectJordanSylvester_self_eq_zero {m r s : ℕ} (hs₁ : m - r ≤ s) (lam : R)
    (Y : Matrix (Fin m) (Fin r) R) : rectDiagSum m r s (rectJordanSylvester m r lam lam Y) = 0 := by
  change ((lowerToeplitzBasisMatrix R m r s)ᵀ * rectJordanSylvester m r lam lam Y).trace = 0
  rw [trace_transpose_mul_rectJordanSylvester_self, transpose_lowerToeplitzBasisMatrix]
  have hmem : upperToeplitzBasisMatrix R r m s ∈
      LinearMap.ker (rectJordanSylvester r m lam lam) := by
    rw [ker_rectJordanSylvester_self, mem_upperToeplitzSparseSubmodule_iff]
    refine ⟨fun a b hab ↦ by simp [show (b : ℕ) ≠ (a : ℕ) + s by omega], fun a a' b b' hab ↦ ?_⟩
    simp only [upperToeplitzBasisMatrix_apply]; exact if_congr (by omega) rfl rfl
  rw [LinearMap.mem_ker.mp hmem, Matrix.zero_mul, trace_zero, neg_zero]

end RectSylvesterCommRing

section RectSylvesterField

variable {K : Type*} [Field K]

private lemma isCompl_of_disjoint_of_finrank_add_eq {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {U V : Submodule K E} (hdisj : Disjoint U V)
    (hdim : Module.finrank K U + Module.finrank K V = Module.finrank K E) : IsCompl U V := by
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup; exact hsup.trans hdim

/-- Over a field `K`, `rectJordanSylvester m r lam mu` is bijective whenever `lam ≠ mu`. -/
theorem bijective_rectJordanSylvester_of_ne (m r : ℕ) {lam mu : K} (hne : lam ≠ mu) :
    Function.Bijective (rectJordanSylvester m r lam mu) := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  let N : Module.End K (Matrix (Fin m) (Fin r) K) := rectNilpotentSylvester m r
  have hnil : IsNilpotent ((mu - lam)⁻¹ • N) :=
    ⟨m + r, by rw [smul_pow, pow_rectNilpotentSylvester_eq_zero, smul_zero]⟩
  have hfact : (rectJordanSylvester m r lam mu : Module.End K (Matrix (Fin m) (Fin r) K)) =
      algebraMap K (Module.End K (Matrix (Fin m) (Fin r) K)) (mu - lam) *
        ((mu - lam)⁻¹ • N + 1) := by
    refine LinearMap.ext fun Y ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, rectJordanSylvester_eq_smul_id_add]
    simp [N, smul_add, smul_smul, mul_inv_cancel₀ hsub, add_comm]
  obtain ⟨u, hu_eq⟩ : IsUnit (rectJordanSylvester m r lam mu : Module.End K _) := by
    rw [hfact]; exact ((IsUnit.mk0 (mu - lam) hsub).map _).mul hnil.isUnit_add_one
  rw [← hu_eq]; refine (Equiv.mk u.val u.inv (fun Y ↦ ?_) (fun Y ↦ ?_)).bijective
  · have h1 := LinearMap.congr_fun u.inv_val Y; rw [mul_apply_eq_comp] at h1; exact h1
  · have h1 := LinearMap.congr_fun u.val_inv Y; rw [mul_apply_eq_comp] at h1; exact h1

/-- Linear equivalence induced by `rectJordanSylvester m r lam mu` when `lam ≠ mu`. -/
noncomputable def rectJordanSylvesterEquiv (m r : ℕ) {lam mu : K} (hne : lam ≠ mu) :
    Matrix (Fin m) (Fin r) K ≃ₗ[K] Matrix (Fin m) (Fin r) K :=
  LinearEquiv.ofBijective (rectJordanSylvester m r lam mu)
    (bijective_rectJordanSylvester_of_ne m r hne)

@[simp] theorem rectJordanSylvesterEquiv_apply (m r : ℕ) {lam mu : K} (hne : lam ≠ mu)
    (Y : Matrix (Fin m) (Fin r) K) :
    rectJordanSylvesterEquiv m r hne Y = rectJordanSylvester m r lam mu Y := by rfl

@[simp] theorem range_rectJordanSylvester_of_ne (m r : ℕ) {lam mu : K} (hne : lam ≠ mu) :
    LinearMap.range (rectJordanSylvester m r lam mu) = ⊤ :=
  LinearMap.range_eq_top.mpr (bijective_rectJordanSylvester_of_ne m r hne).surjective

@[simp] theorem ker_rectJordanSylvester_of_ne (m r : ℕ) {lam mu : K} (hne : lam ≠ mu) :
    LinearMap.ker (rectJordanSylvester m r lam mu) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (bijective_rectJordanSylvester_of_ne m r hne).injective

/-- Over any field `K`, the kernel of `rectJordanSylvester m r lam lam` has dimension `min m r`. -/
@[simp] theorem finrank_ker_rectJordanSylvester_self (m r : ℕ) (lam : K) :
    Module.finrank K (LinearMap.ker (rectJordanSylvester m r lam lam)) = min m r := by
  rw [ker_rectJordanSylvester_self, finrank_upperToeplitzSparseSubmodule]

/-- Over any field `K`, `range (rectJordanSylvester m r lam lam)` has dimension `m * r - min m r`.
-/
@[simp] theorem finrank_range_rectJordanSylvester_self (m r : ℕ) (lam : K) :
    Module.finrank K (LinearMap.range (rectJordanSylvester m r lam lam)) = m * r - min m r := by
  have hrr := (rectJordanSylvester m r lam lam).finrank_range_add_finrank_ker
  rw [finrank_ker_rectJordanSylvester_self, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one] at hrr; omega

private lemma rectDiagSum_of_mem_zeroDownSubmodule {m r : ℕ} (hrm : r ≤ m)
    {Z : Matrix (Fin m) (Fin r) K} (hZ : Z ∈ zeroDownSubmodule K m r) {a : Fin m}
    (ha : (a : ℕ) + 1 = m) (b : Fin r) : rectDiagSum m r (m - 1 - b) Z = Z a b := by
  rw [rectDiagSum_apply, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd (by have := b.isLt; omega) hn
    · exact fun b' _ hb' ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hb' (Fin.ext (by have := b.isLt; have := b'.isLt; omega)))
    · exact fun h ↦ False.elim (h (Finset.mem_univ b))
  · exact fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦ by
      rw [hZ a' b' (fun h ↦ ha' (Fin.ext (by omega))), ite_self]
  · exact fun h ↦ False.elim (h (Finset.mem_univ a))

private lemma rectDiagSum_of_mem_zeroLeftSubmodule {m r : ℕ}
    {Z : Matrix (Fin m) (Fin r) K} (hZ : Z ∈ zeroLeftSubmodule K m r) (a : Fin m) {b : Fin r}
    (hb : (b : ℕ) = 0) : rectDiagSum m r a Z = Z a b := by
  rw [rectDiagSum_apply, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn
    · exact fun b' _ hb' ↦ by rw [hZ a b' (fun h ↦ hb' (Fin.ext (by omega))), ite_self]
    · exact fun h ↦ False.elim (h (Finset.mem_univ b))
  · exact fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦ by
      by_cases hb' : (b' : ℕ) = 0
      · exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha' (Fin.ext (by omega)))
      · rw [hZ a' b' hb', ite_self]
  · exact fun h ↦ False.elim (h (Finset.mem_univ a))

/-- **Last-row Arnold direct-sum complement (`r ≤ m`).** Over every field `K`, when `r ≤ m`,
`zeroDownSubmodule K m r` is a direct-sum complement to `range (rectJordanSylvester m r lam lam)`.
-/
theorem isCompl_range_rectJordanSylvester_zeroDownSubmodule {m r : ℕ} (hrm : r ≤ m) (lam : K) :
    IsCompl (LinearMap.range (rectJordanSylvester m r lam lam)) (zeroDownSubmodule K m r) := by
  refine isCompl_of_disjoint_of_finrank_add_eq (disjoint_iff.mpr (eq_bot_iff.mpr ?_)) ?_
  · rintro Z ⟨⟨Y, hY⟩, hZ⟩; ext a b; by_cases ha : (a : ℕ) + 1 = m
    · rw [← rectDiagSum_of_mem_zeroDownSubmodule hrm hZ ha b, ← hY]
      exact rectDiagSum_rectJordanSylvester_self_eq_zero (by have := b.isLt; omega) lam Y
    · exact hZ a b ha
  · rw [finrank_range_rectJordanSylvester_self, finrank_zeroDownSubmodule_of_le K hrm,
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
      Nat.min_eq_right hrm]
    have : r ≤ m * r := by rcases r with _ | r <;> [simp; exact Nat.le_mul_of_pos_left _ (by omega)]
    omega

/-- **First-column Arnold direct-sum complement (`m ≤ r`).** Over every field `K`, when `m ≤ r`,
`zeroLeftSubmodule K m r` is a direct-sum complement to `range (rectJordanSylvester m r lam lam)`.
-/
theorem isCompl_range_rectJordanSylvester_zeroLeftSubmodule {m r : ℕ} (hmr : m ≤ r) (lam : K) :
    IsCompl (LinearMap.range (rectJordanSylvester m r lam lam)) (zeroLeftSubmodule K m r) := by
  refine isCompl_of_disjoint_of_finrank_add_eq (disjoint_iff.mpr (eq_bot_iff.mpr ?_)) ?_
  · rintro Z ⟨⟨Y, hY⟩, hZ⟩; ext a b; by_cases hb : (b : ℕ) = 0
    · rw [← rectDiagSum_of_mem_zeroLeftSubmodule hZ a hb, ← hY]
      exact rectDiagSum_rectJordanSylvester_self_eq_zero (by omega) lam Y
    · exact hZ a b hb
  · rw [finrank_range_rectJordanSylvester_self, finrank_zeroLeftSubmodule_of_le K hmr,
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
      Nat.min_eq_left hmr]
    have : m ≤ m * r := by
      rcases m with _ | m <;> [simp; exact Nat.le_mul_of_pos_right _ (by omega)]
    omega

/-- Characterization of `range (rectJordanSylvester m r lam lam)` by the vanishing of the `min m r`
diagonal sums `rectDiagSum m r s` (`m - r ≤ s < m`). -/
theorem mem_range_rectJordanSylvester_self_iff (m r : ℕ) (lam : K) (W : Matrix (Fin m) (Fin r) K) :
    W ∈ LinearMap.range (rectJordanSylvester m r lam lam) ↔
      ∀ s : ℕ, m - r ≤ s → s < m → rectDiagSum m r s W = 0 := by
  refine ⟨fun ⟨Y, hY⟩ s hs₁ _ ↦ hY ▸ rectDiagSum_rectJordanSylvester_self_eq_zero hs₁ lam Y,
    fun hW ↦ ?_⟩
  by_cases hrm : r ≤ m
  · obtain ⟨_, ⟨Y, rfl⟩, Z, hZ, rfl⟩ := Submodule.mem_sup.mp
      ((isCompl_range_rectJordanSylvester_zeroDownSubmodule hrm lam).sup_eq_top.symm ▸
        Submodule.mem_top (x := W))
    have hZ0 : Z = 0 := ext fun a b ↦ by
      by_cases ha : (a : ℕ) + 1 = m
      · have hs := hW (m - 1 - b) (by have := b.isLt; omega) (by have := b.isLt; omega)
        rwa [map_add, rectDiagSum_rectJordanSylvester_self_eq_zero (by have := b.isLt; omega),
          zero_add, rectDiagSum_of_mem_zeroDownSubmodule hrm hZ ha b] at hs
      · exact hZ a b ha
    rw [hZ0, add_zero]; exact ⟨Y, rfl⟩
  · have hmr : m ≤ r := by omega
    obtain ⟨_, ⟨Y, rfl⟩, Z, hZ, rfl⟩ := Submodule.mem_sup.mp
      ((isCompl_range_rectJordanSylvester_zeroLeftSubmodule hmr lam).sup_eq_top.symm ▸
        Submodule.mem_top (x := W))
    have hZ0 : Z = 0 := ext fun a b ↦ by
      by_cases hb : (b : ℕ) = 0
      · have hs := hW a (by omega) a.isLt
        rwa [map_add, rectDiagSum_rectJordanSylvester_self_eq_zero (by omega), zero_add,
          rectDiagSum_of_mem_zeroLeftSubmodule hZ a hb] at hs
      · exact hZ a b hb
    rw [hZ0, add_zero]; exact ⟨Y, rfl⟩

private lemma rectDiagSum_lowerToeplitzBasisMatrix {m r s t : ℕ} (ht₁ : m - r ≤ t) (ht₂ : t < m) :
    rectDiagSum m r s (lowerToeplitzBasisMatrix K m r t) =
      if s = t then ((m - t : ℕ) : K) else 0 := by
  rw [rectDiagSum_apply]; by_cases hst : s = t
  · subst hst
    have hrow (a : Fin m) :
        (∑ b : Fin r, if (a : ℕ) = (b : ℕ) + s then lowerToeplitzBasisMatrix K m r s a b else 0) =
          if s ≤ (a : ℕ) then 1 else 0 := by
      by_cases hsa : s ≤ (a : ℕ)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsa hn,
          Finset.sum_eq_single ⟨(a : ℕ) - s, by have := a.isLt; omega⟩]
        · have heq : (a : ℕ) = ((⟨(a : ℕ) - s, by have := a.isLt; omega⟩ : Fin r) : ℕ) + s := by
            dsimp; omega
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd heq hn, lowerToeplitzBasisMatrix_apply,
            ite_eq_left_iff.mpr fun hn ↦ absurd heq hn]
        · exact fun b _ hb ↦ by
            simp [show (a : ℕ) ≠ (b : ℕ) + s from fun h ↦ hb (Fin.ext (by dsimp; omega))]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsa]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [show (a : ℕ) ≠ (b : ℕ) + s by omega]
    simp only [↓reduceIte, hrow, Finset.sum_boole]; congr 1
    let e : {a : Fin m // s ≤ (a : ℕ)} ≃ Fin (m - s) :=
      { toFun a := ⟨(a.val : ℕ) - s, by have := a.val.isLt; have := a.property; omega⟩
        invFun k := ⟨⟨(k : ℕ) + s, by have := k.isLt; omega⟩, by dsimp; omega⟩
        left_inv a := Subtype.ext <| Fin.ext (by dsimp; have := a.property; omega)
        right_inv k := Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_subtype]; exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      by_cases hab : (a : ℕ) = (b : ℕ) + s
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hab hn, lowerToeplitzBasisMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]

/-- **Lower Toeplitz direct-sum complement (unit diagonal lengths).** When every integer
`1 ≤ d ≤ min m r` is invertible in `K`, `lowerToeplitzSparseSubmodule K m r` is an internal
direct-sum complement to `range (rectJordanSylvester m r lam lam)`. -/
theorem isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule_of_isUnit {m r : ℕ}
    (lam : K) (hunit : ∀ d : ℕ, 1 ≤ d → d ≤ min m r → IsUnit (d : K)) :
    IsCompl (LinearMap.range (rectJordanSylvester m r lam lam))
      (lowerToeplitzSparseSubmodule K m r) := by
  refine isCompl_of_disjoint_of_finrank_add_eq (disjoint_iff.mpr (eq_bot_iff.mpr ?_)) ?_
  · rintro Z ⟨hZ_range, hZ_toep⟩
    obtain ⟨v, hv⟩ := (lowerToeplitzEquiv K m r).surjective ⟨Z, hZ_toep⟩
    have hvZ : (lowerToeplitzEquiv K m r v : Matrix (Fin m) (Fin r) K) = Z :=
      congrArg Subtype.val hv
    have hv0 : v = 0 := funext fun k ↦ by
      let s := m - min m r + (k : ℕ)
      have hs₁ : m - r ≤ s := by dsimp [s]; omega
      have hs₂ : s < m := by dsimp [s]; have := k.isLt; omega
      have h0 := (mem_range_rectJordanSylvester_self_iff m r lam Z).mp hZ_range s hs₁ hs₂
      rw [← hvZ, lowerToeplitzEquiv_coe, map_sum, Finset.sum_eq_single k] at h0
      · rw [map_smul, rectDiagSum_lowerToeplitzBasisMatrix hs₁ hs₂,
          ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right
          (hunit (m - s) (by dsimp [s]; have := k.isLt; omega)
            (by dsimp [s]; have := k.isLt; omega)).ne_zero
      · exact fun k' _ hk' ↦ by
          rw [map_smul, rectDiagSum_lowerToeplitzBasisMatrix (by omega) (by have := k'.isLt; omega),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hk' (Fin.ext (by dsimp [s] at h; omega)))),
            smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ k))
    rw [← hvZ, hv0, map_zero]; rfl
  · rw [finrank_range_rectJordanSylvester_self, finrank_lowerToeplitzSparseSubmodule,
      Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
    have : min m r ≤ m * r := by
      rcases m with _ | m <;> [simp; rcases r with _ | r <;>
        [simp; exact le_trans (Nat.min_le_left _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))]]
    omega

/-- **Lower Toeplitz direct-sum complement (`[CharZero K]`).** Over any characteristic-zero field
`K`, `lowerToeplitzSparseSubmodule K m r` is an internal direct-sum complement to
`range (rectJordanSylvester m r lam lam)`. -/
theorem isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule [CharZero K]
    (m r : ℕ) (lam : K) :
    IsCompl (LinearMap.range (rectJordanSylvester m r lam lam))
      (lowerToeplitzSparseSubmodule K m r) :=
  isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule_of_isUnit lam fun d hd₁ _ ↦
    IsUnit.mk0 (d : K) (Nat.cast_ne_zero.mpr (by omega))

end RectSylvesterField

/-! ### 3. Global Arnold and Toeplitz Complements on `J.toMatrix` -/

section RightCommutator

/-- Right commutator linear operator `X ↦ X * A - A * X` on `Matrix (Fin n) (Fin n) R`. -/
def rightCommutator {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := X * A - A * X
  map_add' _ _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' _ _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- Definitional expansion of `Matrix.rightCommutator`. -/
theorem rightCommutator_def {R : Type*} [CommRing R] {n : ℕ} (A X : Matrix (Fin n) (Fin n) R) :
    rightCommutator A X = X * A - A * X := by rfl

@[simp, grind =] theorem rightCommutator_apply {R : Type*} [CommRing R] {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    rightCommutator A X a b = (X * A) a b - (A * X) a b := by rfl

@[simp] theorem rightCommutator_upperJordanBlock_eq {R : Type*} [CommRing R] (k : ℕ) (lam : R) :
    rightCommutator (upperJordanBlock k lam) = rectJordanSylvester k k lam lam := by rfl

end RightCommutator

namespace JordanForm

section ExtractBlock

variable {R : Type*} {n : ℕ}

/-- Extract the rectangular block `((i₁, j₁), (i₂, j₂))` of `M : Matrix (Fin n) (Fin n) R`
conformally with `J : JordanForm R n`. -/
def extractBlock (J : JordanForm R n) (M : Matrix (Fin n) (Fin n) R)
    (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)) :
    Matrix (Fin (J.blockSize i₁ j₁)) (Fin (J.blockSize i₂ j₂)) R :=
  of fun a b ↦ M (J.idxEquiv ⟨i₁, j₁, a⟩) (J.idxEquiv ⟨i₂, j₂, b⟩)

/-- Definitional expansion of `JordanForm.extractBlock`. -/
theorem extractBlock_def (J : JordanForm R n) (M : Matrix (Fin n) (Fin n) R)
    (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)) :
    J.extractBlock M i₁ j₁ i₂ j₂ =
      of fun a b ↦ M (J.idxEquiv ⟨i₁, j₁, a⟩) (J.idxEquiv ⟨i₂, j₂, b⟩) := by rfl

@[simp, grind =] theorem extractBlock_apply (J : JordanForm R n) (M : Matrix (Fin n) (Fin n) R)
    (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂))
    (a : Fin (J.blockSize i₁ j₁)) (b : Fin (J.blockSize i₂ j₂)) :
    J.extractBlock M i₁ j₁ i₂ j₂ a b =
      M (J.idxEquiv ⟨i₁, j₁, a⟩) (J.idxEquiv ⟨i₂, j₂, b⟩) := by rfl

/-- For any antitone sequence `u : Fin t → ℕ`, $\sum_{p, q} \min(u_p, u_q) = \sum_j (2j + 1) u_j$.
-/
theorem sum_min_eq_sum_odd_mul_of_antitone {t : ℕ} {u : Fin t → ℕ} (hu : Antitone u) :
    (∑ p : Fin t, ∑ q : Fin t, min (u p) (u q)) = ∑ j : Fin t, (2 * (j : ℕ) + 1) * u j := by
  induction t with
  | zero => simp
  | succ t ih =>
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have h1 : (∑ p : Fin t, ∑ q : Fin t.succ, min (u p.castSucc) (u q)) =
        (∑ p : Fin t, ∑ q : Fin t, min (u p.castSucc) (u q.castSucc)) + t * u (Fin.last t) := by
      have hrow (p : Fin t) : (∑ q : Fin t.succ, min (u p.castSucc) (u q)) =
          (∑ q : Fin t, min (u p.castSucc) (u q.castSucc)) + u (Fin.last t) := by
        rw [Fin.sum_univ_castSucc, Nat.min_eq_right (hu (Fin.le_last _))]
      simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have h2 : (∑ q : Fin t.succ, min (u (Fin.last t)) (u q)) =
        t * u (Fin.last t) + u (Fin.last t) := by
      rw [Fin.sum_univ_castSucc, min_self]
      simp [fun q : Fin t ↦ Nat.min_eq_left (hu (Fin.le_last _))]
    have hih := ih (u := fun j : Fin t ↦ u j.castSucc)
      (fun _ _ h ↦ hu (Fin.castSucc_le_castSucc_iff.mpr h))
    rw [h1, h2, hih]; simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Combinatorial simplification of the double `min` sum for `J.blockSize i`. -/
theorem sum_min_blockSize_eq_sum_odd_mul (J : JordanForm R n) (i : Fin J.r) :
    (∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
        min (J.blockSize i p) (J.blockSize i q)) =
      ∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j :=
  sum_min_eq_sum_odd_mul_of_antitone (J.antitone_blockSize i)

end ExtractBlock

section BlockDecompCommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Conformal block decomposition linear isomorphism between `Matrix (Fin n) (Fin n) R` and
families of rectangular blocks indexed by `b₁, b₂ : J.BlockPair`. -/
def blockDecompEquiv (J : JordanForm R n) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R]
      ∀ (b₁ b₂ : J.BlockPair), Matrix (Fin (J.blockSize b₁.1 b₁.2))
        (Fin (J.blockSize b₂.1 b₂.2)) R where
  toFun M b₁ b₂ := J.extractBlock M b₁.1 b₁.2 b₂.1 b₂.2
  invFun B := of fun x y ↦
    let p := J.idxEquiv.symm x; let q := J.idxEquiv.symm y
    B ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ p.2.2 q.2.2
  left_inv M := ext fun x y ↦ by
    obtain ⟨⟨i₁, j₁, a⟩, rfl⟩ := J.idxEquiv.surjective x
    obtain ⟨⟨i₂, j₂, b⟩, rfl⟩ := J.idxEquiv.surjective y; simp
  right_inv B := funext fun ⟨i₁, j₁⟩ ↦ funext fun ⟨i₂, j₂⟩ ↦ ext fun a b ↦ by
    dsimp at a b ⊢; rw [extractBlock_apply]; dsimp only [of_apply]
    generalize hp : J.idxEquiv.symm (J.idxEquiv ⟨i₁, j₁, a⟩) = p
    generalize hq : J.idxEquiv.symm (J.idxEquiv ⟨i₂, j₂, b⟩) = q
    rw [J.idxEquiv.symm_apply_apply] at hp hq; subst hp hq; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem blockDecompEquiv_apply (J : JordanForm R n) (M : Matrix (Fin n) (Fin n) R)
    (b₁ b₂ : J.BlockPair) :
    J.blockDecompEquiv M b₁ b₂ = J.extractBlock M b₁.1 b₁.2 b₂.1 b₂.2 := by rfl

@[simp] theorem extractBlock_blockDecompEquiv_symm (J : JordanForm R n)
    (B : ∀ (b₁ b₂ : J.BlockPair),
      Matrix (Fin (J.blockSize b₁.1 b₁.2)) (Fin (J.blockSize b₂.1 b₂.2)) R)
    (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)) :
    J.extractBlock (J.blockDecompEquiv.symm B) i₁ j₁ i₂ j₂ = B ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ :=
  congrFun (congrFun (J.blockDecompEquiv.apply_symm_apply B) ⟨i₁, j₁⟩) ⟨i₂, j₂⟩

/-- `JordanForm.extractBlock` intertwines `rightCommutator J.toMatrix` with `rectJordanSylvester`.
-/
@[simp] theorem extractBlock_rightCommutator_toMatrix (J : JordanForm R n)
    (X : Matrix (Fin n) (Fin n) R)
    (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)) :
    J.extractBlock (rightCommutator J.toMatrix X) i₁ j₁ i₂ j₂ =
      rectJordanSylvester (J.blockSize i₁ j₁) (J.blockSize i₂ j₂)
        (J.eigenval i₁) (J.eigenval i₂) (J.extractBlock X i₁ j₁ i₂ j₂) := by
  ext a b
  rw [extractBlock_apply, rightCommutator_apply, rectJordanSylvester_def, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← J.idxEquiv.sum_comp, ← J.idxEquiv.sum_comp]
  congr 1 <;> simp only [Fintype.sum_sigma, J.toMatrix_idxEquiv_apply]
  · rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single j₂]
      · exact Finset.sum_congr rfl fun c _ ↦ by rw [J.toBlockMatrix_apply_same, extractBlock_apply]
      · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun c _ ↦ by
          rw [J.toBlockMatrix_apply_of_ne (fun h ↦ hj' (Fin.ext (by dsimp at h; exact h.2))),
            mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ j₂))
    · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [J.toBlockMatrix_apply_of_ne (fun h ↦ hi' (by dsimp at h; exact h.1)), mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i₂))
  · rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · exact Finset.sum_congr rfl fun c _ ↦ by rw [J.toBlockMatrix_apply_same, extractBlock_apply]
      · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun c _ ↦ by
          rw [J.toBlockMatrix_apply_of_ne (fun h ↦ hj' (Fin.ext (by dsimp at h; exact h.2.symm))),
            zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ j₁))
    · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [J.toBlockMatrix_apply_of_ne (fun h ↦ hi' (by dsimp at h; exact h.1.symm)), zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i₁))

end BlockDecompCommRing

section GlobalComplements

variable {K : Type*} [Field K] {n : ℕ}

/-- Block-level Arnold sparse submodule on block `(b₁, b₂)` of `J : JordanForm K n`. -/
def arnoldBlockSubmodule (J : JordanForm K n) (b₁ b₂ : J.BlockPair) :
    Submodule K (Matrix (Fin (J.blockSize b₁.1 b₁.2)) (Fin (J.blockSize b₂.1 b₂.2)) K) :=
  if b₁.1 = b₂.1 then
    if (b₁.2 : ℕ) ≤ (b₂.2 : ℕ) then
      zeroDownSubmodule K (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2)
    else zeroLeftSubmodule K (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2)
  else ⊥

/-- Global Arnold block-sparse submodule $\mathcal{D}_{\mathrm{Arnold}}(J) \le M_n(K)$. -/
def arnoldSubmodule (J : JordanForm K n) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
    Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ J.arnoldBlockSubmodule b₁ b₂).comap
      J.blockDecompEquiv.toLinearMap

/-- Definitional expansion of `JordanForm.arnoldSubmodule`. -/
theorem arnoldSubmodule_def (J : JordanForm K n) :
    J.arnoldSubmodule =
      (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ J.arnoldBlockSubmodule b₁ b₂).comap
          J.blockDecompEquiv.toLinearMap := by rfl

@[simp, grind =] theorem mem_arnoldSubmodule_iff (J : JordanForm K n)
    {D : Matrix (Fin n) (Fin n) K} :
    D ∈ J.arnoldSubmodule ↔
      (∀ (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)),
        i₁ ≠ i₂ → J.extractBlock D i₁ j₁ i₂ j₂ = 0) ∧
      (∀ (i : Fin J.r) (p q : Fin (J.numBlocks i)), p ≤ q →
        J.extractBlock D i p i q ∈ zeroDownSubmodule K (J.blockSize i p) (J.blockSize i q)) ∧
      (∀ (i : Fin J.r) (p q : Fin (J.numBlocks i)), q < p →
        J.extractBlock D i p i q ∈ zeroLeftSubmodule K (J.blockSize i p) (J.blockSize i q)) := by
  simp only [arnoldSubmodule_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.mem_pi, Set.mem_univ, forall_true_left, Sigma.forall, blockDecompEquiv_apply,
    arnoldBlockSubmodule]
  refine ⟨fun h ↦ ⟨fun i₁ j₁ i₂ j₂ hne ↦ by simpa [hne] using h i₁ j₁ i₂ j₂,
    fun i p q hpq ↦ by simpa [show (p : ℕ) ≤ (q : ℕ) from hpq] using h i p i q,
    fun i p q hqp ↦ by simpa [show ¬ (p : ℕ) ≤ (q : ℕ) by omega] using h i p i q⟩,
    fun ⟨hoff, hdown, hleft⟩ i₁ j₁ i₂ j₂ ↦ ?_⟩
  by_cases hi : i₁ = i₂
  · subst hi; by_cases hle : (j₁ : ℕ) ≤ (j₂ : ℕ)
    · simpa [hle] using hdown i₁ j₁ j₂ hle
    · simpa [hle] using hleft i₁ j₁ j₂ (by omega)
  · simpa [hi] using hoff i₁ j₁ i₂ j₂ hi

/-- Block-level lower Toeplitz sparse submodule on block `(b₁, b₂)` of `J : JordanForm K n`. -/
def arnoldToeplitzBlockSubmodule (J : JordanForm K n) (b₁ b₂ : J.BlockPair) :
    Submodule K (Matrix (Fin (J.blockSize b₁.1 b₁.2)) (Fin (J.blockSize b₂.1 b₂.2)) K) :=
  if b₁.1 = b₂.1 then
    lowerToeplitzSparseSubmodule K (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2)
  else ⊥

/-- Global constant-diagonal lower Toeplitz block-sparse submodule
$\mathcal{D}_{\mathrm{Toeplitz}}(J) \le M_n(K)$. -/
def arnoldToeplitzSubmodule (J : JordanForm K n) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
    Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ J.arnoldToeplitzBlockSubmodule b₁ b₂).comap
      J.blockDecompEquiv.toLinearMap

/-- Definitional expansion of `JordanForm.arnoldToeplitzSubmodule`. -/
theorem arnoldToeplitzSubmodule_def (J : JordanForm K n) :
    J.arnoldToeplitzSubmodule =
      (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ J.arnoldToeplitzBlockSubmodule b₁ b₂).comap
          J.blockDecompEquiv.toLinearMap := by rfl

@[simp, grind =] theorem mem_arnoldToeplitzSubmodule_iff (J : JordanForm K n)
    {D : Matrix (Fin n) (Fin n) K} :
    D ∈ J.arnoldToeplitzSubmodule ↔
      (∀ (i₁ : Fin J.r) (j₁ : Fin (J.numBlocks i₁)) (i₂ : Fin J.r) (j₂ : Fin (J.numBlocks i₂)),
        i₁ ≠ i₂ → J.extractBlock D i₁ j₁ i₂ j₂ = 0) ∧
      (∀ (i : Fin J.r) (p q : Fin (J.numBlocks i)),
        J.extractBlock D i p i q ∈
          lowerToeplitzSparseSubmodule K (J.blockSize i p) (J.blockSize i q)) := by
  simp only [arnoldToeplitzSubmodule_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.mem_pi, Set.mem_univ, forall_true_left, Sigma.forall, blockDecompEquiv_apply,
    arnoldToeplitzBlockSubmodule]
  refine ⟨fun h ↦ ⟨fun i₁ j₁ i₂ j₂ hne ↦ by simpa [hne] using h i₁ j₁ i₂ j₂,
    fun i p q ↦ by simpa using h i p i q⟩, fun ⟨hoff, hdiag⟩ i₁ j₁ i₂ j₂ ↦ ?_⟩
  by_cases hi : i₁ = i₂ <;> [subst hi; skip] <;> simp [*]

private lemma isCompl_pi_univ {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] {U V : ∀ i, Submodule K (M i)} (h : ∀ i, IsCompl (U i) (V i)) :
    IsCompl (Submodule.pi Set.univ U) (Submodule.pi Set.univ V) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ funext fun i ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have hi : x i ∈ U i ⊓ V i := ⟨hxU i trivial, hxV i trivial⟩
    rwa [disjoint_iff.mp (h i).disjoint, Submodule.mem_bot] at hi
  · have htop (i : ι) : x i ∈ U i ⊔ V i := (h i).sup_eq_top.symm ▸ Submodule.mem_top
    choose u hu v hv huv using fun i ↦ Submodule.mem_sup.mp (htop i)
    exact Submodule.mem_sup.mpr ⟨u, fun i _ ↦ hu i, v, fun i _ ↦ hv i, funext huv⟩

private lemma range_rightCommutator_eq_comap_pi (J : JordanForm K n) :
    LinearMap.range (rightCommutator J.toMatrix) =
      (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦
          LinearMap.range (rectJordanSylvester (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2)
            (J.eigenval b₁.1) (J.eigenval b₂.1))).comap J.blockDecompEquiv.toLinearMap := by
  ext W; simp only [LinearMap.mem_range, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.mem_pi, Set.mem_univ, forall_true_left, blockDecompEquiv_apply]
  refine ⟨fun ⟨X, hX⟩ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ⟨J.extractBlock X i₁ j₁ i₂ j₂, by
      rw [← hX, J.extractBlock_rightCommutator_toMatrix]⟩, fun h ↦ ?_⟩
  choose Y hY using fun b₁ b₂ ↦ h b₁ b₂
  refine ⟨J.blockDecompEquiv.symm Y, J.blockDecompEquiv.injective ?_⟩
  funext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [blockDecompEquiv_apply, J.extractBlock_rightCommutator_toMatrix,
    J.extractBlock_blockDecompEquiv_symm]; exact hY ⟨i₁, j₁⟩ ⟨i₂, j₂⟩

private lemma ker_rightCommutator_eq_comap_pi (J : JordanForm K n) :
    LinearMap.ker (rightCommutator J.toMatrix) =
      (Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦
          LinearMap.ker (rectJordanSylvester (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2)
            (J.eigenval b₁.1) (J.eigenval b₂.1))).comap J.blockDecompEquiv.toLinearMap := by
  ext X; simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.mem_pi, Set.mem_univ, forall_true_left, blockDecompEquiv_apply,
    ← J.extractBlock_rightCommutator_toMatrix]
  exact ⟨fun h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by rw [h]; rfl,
    fun h ↦ J.blockDecompEquiv.injective (funext fun b₁ ↦ funext fun b₂ ↦ h b₁ b₂)⟩

private lemma isCompl_comap_linearEquiv {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (e : E ≃ₗ[K] F) {U V : Submodule K F} (h : IsCompl U V) :
    IsCompl (U.comap e.toLinearMap) (V.comap e.toLinearMap) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [← Submodule.comap_inf, disjoint_iff.mp h.disjoint, Submodule.comap_bot, LinearEquiv.ker]
  · ext x; simp only [Submodule.mem_top, iff_true]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (h.sup_eq_top.symm ▸ Submodule.mem_top (x := e x))
    refine Submodule.mem_sup.mpr ⟨e.symm u, by simpa using hu, e.symm v, by simpa using hv, ?_⟩
    apply e.injective; simp [map_add, huv]

/-- **Global Arnold Direct-Sum Complement.** Over every field `K`, `J.arnoldSubmodule` is an
internal direct-sum complement to `LinearMap.range (rightCommutator J.toMatrix)`. -/
theorem isCompl_range_rightCommutator_arnoldSubmodule (J : JordanForm K n) :
    IsCompl (LinearMap.range (rightCommutator J.toMatrix)) J.arnoldSubmodule := by
  rw [J.range_rightCommutator_eq_comap_pi, J.arnoldSubmodule_def]
  refine isCompl_comap_linearEquiv J.blockDecompEquiv
    (isCompl_pi_univ fun ⟨i₁, j₁⟩ ↦ isCompl_pi_univ fun ⟨i₂, j₂⟩ ↦ ?_)
  dsimp only [arnoldBlockSubmodule]; by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte]; by_cases hle : (j₁ : ℕ) ≤ (j₂ : ℕ)
    · simp only [hle, ↓reduceIte]; exact isCompl_range_rectJordanSylvester_zeroDownSubmodule
        (J.antitone_blockSize i₁ hle) (J.eigenval i₁)
    · simp only [hle, ↓reduceIte]; exact isCompl_range_rectJordanSylvester_zeroLeftSubmodule
        (J.antitone_blockSize i₁ (by omega)) (J.eigenval i₁)
  · simp [hi, range_rectJordanSylvester_of_ne _ _ (J.injective_eigenval.ne hi), isCompl_top_bot]

/-- **Global Toeplitz Direct-Sum Complement (unit diagonal lengths).** Whenever every integer
`1 ≤ d ≤ J.blockSize i j` is invertible in `K`, `J.arnoldToeplitzSubmodule` is an internal
direct-sum complement to `LinearMap.range (rightCommutator J.toMatrix)`. -/
theorem isCompl_range_rightCommutator_arnoldToeplitzSubmodule_of_isUnit (J : JordanForm K n)
    (hunit : ∀ (i : Fin J.r) (j : Fin (J.numBlocks i)) (d : ℕ),
      1 ≤ d → d ≤ J.blockSize i j → IsUnit (d : K)) :
    IsCompl (LinearMap.range (rightCommutator J.toMatrix)) J.arnoldToeplitzSubmodule := by
  rw [J.range_rightCommutator_eq_comap_pi, J.arnoldToeplitzSubmodule_def]
  refine isCompl_comap_linearEquiv J.blockDecompEquiv
    (isCompl_pi_univ fun ⟨i₁, j₁⟩ ↦ isCompl_pi_univ fun ⟨i₂, j₂⟩ ↦ ?_)
  dsimp only [arnoldToeplitzBlockSubmodule]; by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte]
    exact isCompl_range_rectJordanSylvester_lowerToeplitzSparseSubmodule_of_isUnit
      (J.eigenval i₁) fun d hd₁ hd₂ ↦ hunit i₁ j₁ d hd₁ (hd₂.trans (Nat.min_le_left _ _))
  · simp [hi, range_rectJordanSylvester_of_ne _ _ (J.injective_eigenval.ne hi), isCompl_top_bot]

/-- **Global Toeplitz Direct-Sum Complement (`[CharZero K]`).** Over any characteristic-zero field
`K`, `J.arnoldToeplitzSubmodule` is a direct-sum complement to `range (rightCommutator J.toMatrix)`.
-/
theorem isCompl_range_rightCommutator_arnoldToeplitzSubmodule [CharZero K] (J : JordanForm K n) :
    IsCompl (LinearMap.range (rightCommutator J.toMatrix)) J.arnoldToeplitzSubmodule :=
  J.isCompl_range_rightCommutator_arnoldToeplitzSubmodule_of_isUnit fun _ _ d hd₁ _ ↦
    IsUnit.mk0 (d : K) (Nat.cast_ne_zero.mpr (by omega))

private def comapPiTwoEquiv (J : JordanForm K n)
    (S : ∀ (b₁ b₂ : J.BlockPair),
      Submodule K (Matrix (Fin (J.blockSize b₁.1 b₁.2)) (Fin (J.blockSize b₂.1 b₂.2)) K)) :
    ((Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ S b₁ b₂).comap
      J.blockDecompEquiv.toLinearMap) ≃ₗ[K] ∀ (b₁ b₂ : J.BlockPair), S b₁ b₂ where
  toFun M b₁ b₂ := ⟨J.blockDecompEquiv M.val b₁ b₂, M.property b₁ trivial b₂ trivial⟩
  invFun f := ⟨J.blockDecompEquiv.symm fun b₁ b₂ ↦ (f b₁ b₂).val, fun b₁ _ b₂ _ ↦ by simp⟩
  left_inv M := Subtype.ext <| J.blockDecompEquiv.symm_apply_apply M.val
  right_inv f := funext fun b₁ ↦ funext fun b₂ ↦ Subtype.ext <|
    congrFun (congrFun (J.blockDecompEquiv.apply_symm_apply _) b₁) b₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_comapPiTwo_eq_sum_min (J : JordanForm K n)
    (S : ∀ (b₁ b₂ : J.BlockPair),
      Submodule K (Matrix (Fin (J.blockSize b₁.1 b₁.2)) (Fin (J.blockSize b₂.1 b₂.2)) K))
    (hS : ∀ b₁ b₂ : J.BlockPair, Module.finrank K (S b₁ b₂) =
      if b₁.1 = b₂.1 then min (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2) else 0) :
    Module.finrank K ((Submodule.pi Set.univ fun b₁ : J.BlockPair ↦
        Submodule.pi Set.univ fun b₂ : J.BlockPair ↦ S b₁ b₂).comap
      J.blockDecompEquiv.toLinearMap) =
      ∑ i : Fin J.r, ∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
        min (J.blockSize i p) (J.blockSize i q) := by
  rw [(J.comapPiTwoEquiv S).finrank_eq, Module.finrank_pi_fintype]
  have h1 : (∑ b₁ : J.BlockPair, Module.finrank K (∀ b₂ : J.BlockPair, S b₁ b₂)) =
      ∑ b₁ : J.BlockPair, ∑ b₂ : J.BlockPair,
        if b₁.1 = b₂.1 then min (J.blockSize b₁.1 b₁.2) (J.blockSize b₂.1 b₂.2) else 0 :=
    Finset.sum_congr rfl fun b₁ _ ↦ (Module.finrank_pi_fintype K).trans
      (Finset.sum_congr rfl fun b₂ _ ↦ hS b₁ b₂)
  rw [h1]; simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]; simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]

/-- Exact dimension of `J.arnoldSubmodule` as the sum of `min (J.blockSize i p) (J.blockSize i q)`.
-/
@[simp] theorem finrank_arnoldSubmodule (J : JordanForm K n) :
    Module.finrank K J.arnoldSubmodule =
      ∑ i : Fin J.r, ∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
        min (J.blockSize i p) (J.blockSize i q) := by
  rw [J.arnoldSubmodule_def]; refine J.finrank_comapPiTwo_eq_sum_min _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte]; by_cases hle : (j₁ : ℕ) ≤ (j₂ : ℕ)
    · have hsub : J.arnoldBlockSubmodule ⟨i₁, j₁⟩ ⟨i₁, j₂⟩ =
          zeroDownSubmodule K (J.blockSize i₁ j₁) (J.blockSize i₁ j₂) := by
        simp [arnoldBlockSubmodule, hle]
      have hanti := J.antitone_blockSize i₁ hle
      rw [hsub, finrank_zeroDownSubmodule_of_le K hanti, Nat.min_eq_right hanti]
    · have hsub : J.arnoldBlockSubmodule ⟨i₁, j₁⟩ ⟨i₁, j₂⟩ =
          zeroLeftSubmodule K (J.blockSize i₁ j₁) (J.blockSize i₁ j₂) := by
        simp [arnoldBlockSubmodule, hle]
      have hanti := J.antitone_blockSize i₁ (show j₂ ≤ j₁ by omega)
      rw [hsub, finrank_zeroLeftSubmodule_of_le K hanti, Nat.min_eq_left hanti]
  · have hsub : J.arnoldBlockSubmodule ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ = ⊥ := by simp [arnoldBlockSubmodule, hi]
    simp [hi, hsub]

/-- Over every field `K`, `Module.finrank K J.arnoldSubmodule` equals the centralizer dimension
`Module.finrank K (LinearMap.ker (rightCommutator J.toMatrix))`. -/
theorem finrank_arnoldSubmodule_eq_finrank_ker_rightCommutator (J : JordanForm K n) :
    Module.finrank K J.arnoldSubmodule =
      Module.finrank K (LinearMap.ker (rightCommutator J.toMatrix)) := by
  rw [J.ker_rightCommutator_eq_comap_pi, J.finrank_arnoldSubmodule]
  refine (J.finrank_comapPiTwo_eq_sum_min _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_).symm
  by_cases hi : i₁ = i₂ <;> [subst hi; skip]
  · simp
  · simp [hi, ker_rectJordanSylvester_of_ne _ _ (J.injective_eigenval.ne hi)]

/-- Over every field `K`, `Module.finrank K J.arnoldSubmodule` equals the orbit codimension
`n ^ 2 - Module.finrank K (LinearMap.range (rightCommutator J.toMatrix))`. -/
theorem finrank_arnoldSubmodule_eq_sq_sub_finrank_range (J : JordanForm K n) :
    Module.finrank K J.arnoldSubmodule =
      n ^ 2 - Module.finrank K (LinearMap.range (rightCommutator J.toMatrix)) := by
  rw [J.finrank_arnoldSubmodule_eq_finrank_ker_rightCommutator]
  have hrr := (rightCommutator J.toMatrix).finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hrr; omega

@[simp] theorem finrank_arnoldToeplitzSubmodule (J : JordanForm K n) :
    Module.finrank K J.arnoldToeplitzSubmodule = Module.finrank K J.arnoldSubmodule := by
  rw [J.arnoldToeplitzSubmodule_def, J.finrank_arnoldSubmodule]
  refine J.finrank_comapPiTwo_eq_sum_min _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
  by_cases hi : i₁ = i₂
  · subst hi
    have hsub : J.arnoldToeplitzBlockSubmodule ⟨i₁, j₁⟩ ⟨i₁, j₂⟩ =
        lowerToeplitzSparseSubmodule K (J.blockSize i₁ j₁) (J.blockSize i₁ j₂) := by
      simp [arnoldToeplitzBlockSubmodule]
    rw [hsub, finrank_lowerToeplitzSparseSubmodule]; simp
  · have hsub : J.arnoldToeplitzBlockSubmodule ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ = ⊥ := by
      simp [arnoldToeplitzBlockSubmodule, hi]
    rw [hsub, finrank_bot]; simp [hi]

/-- Canonical linear parameterization
`(Fin (Module.finrank K J.arnoldSubmodule) → K) ≃ₗ[K] J.arnoldSubmodule`. -/
noncomputable def arnoldParamEquiv (J : JordanForm K n) :
    (Fin (Module.finrank K J.arnoldSubmodule) → K) ≃ₗ[K] J.arnoldSubmodule :=
  (Module.finBasis K J.arnoldSubmodule).equivFun.symm

/-- Canonical linear parameterization
`(Fin (Module.finrank K J.arnoldToeplitzSubmodule) → K) ≃ₗ[K] J.arnoldToeplitzSubmodule`. -/
noncomputable def arnoldToeplitzParamEquiv (J : JordanForm K n) :
    (Fin (Module.finrank K J.arnoldToeplitzSubmodule) → K) ≃ₗ[K] J.arnoldToeplitzSubmodule :=
  (Module.finBasis K J.arnoldToeplitzSubmodule).equivFun.symm

end GlobalComplements

end JordanForm

/-! ### 4. Positive-Characteristic Sharpness Witness -/

section SharpnessWitness

/-- **Positive-characteristic Toeplitz obstruction.** For every prime `p`, the nonzero identity
matrix `(1 : Matrix (Fin p) (Fin p) (ZMod p))` lies simultaneously in the commutator image of
`upperJordanBlock p (0 : ZMod p)` and in `lowerToeplitzSparseSubmodule (ZMod p) p p`. -/
theorem one_mem_range_rightCommutator_inf_lowerToeplitz_zmod (p : ℕ) [hp : Fact p.Prime] :
    (1 : Matrix (Fin p) (Fin p) (ZMod p)) ≠ 0 ∧
      (1 : Matrix (Fin p) (Fin p) (ZMod p)) ∈
        LinearMap.range (rightCommutator (upperJordanBlock p (0 : ZMod p))) ⊓
          lowerToeplitzSparseSubmodule (ZMod p) p p := by
  refine ⟨fun h10 ↦ one_ne_zero (by
      simpa using congrFun (congrFun h10 ⟨0, hp.out.pos⟩) ⟨0, hp.out.pos⟩ : (1 : ZMod p) = 0),
    Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [rightCommutator_upperJordanBlock_eq, LinearMap.mem_range]
    refine ⟨of fun a b ↦ if (a : ℕ) = (b : ℕ) + 1 then -((a : ℕ) : ZMod p) else 0, ext fun a b ↦ ?_⟩
    rw [rectJordanSylvester_self_eq, rectNilpotentSylvester_apply, Matrix.one_apply]
    change (if hb : 0 < (b : ℕ) then
        (if (a : ℕ) = (b : ℕ) - 1 + 1 then -((a : ℕ) : ZMod p) else 0) else 0) -
      (if ha : (a : ℕ) + 1 < p then
        (if (a : ℕ) + 1 = (b : ℕ) + 1 then -(((a : ℕ) + 1 : ℕ) : ZMod p) else 0) else 0) = _
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      have h1 : (if hb : 0 < (a : ℕ) then
          (if (a : ℕ) = (a : ℕ) - 1 + 1 then -((a : ℕ) : ZMod p) else 0) else 0) =
          -((a : ℕ) : ZMod p) := by
        by_cases hb : 0 < (a : ℕ)
        · rw [dite_eq_left_of_eq_true (eq_true hb),
            ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn]
        · rw [dite_eq_right_of_eq_false (eq_false hb)]; simp [show (a : ℕ) = 0 by omega]
      have h2 : (if ha : (a : ℕ) + 1 < p then -(((a : ℕ) + 1 : ℕ) : ZMod p) else 0) =
          -(((a : ℕ) + 1 : ℕ) : ZMod p) := by
        by_cases ha : (a : ℕ) + 1 < p
        · rw [dite_eq_left_of_eq_true (eq_true ha)]
        · rw [dite_eq_right_of_eq_false (eq_false ha)]
          simp [show (a : ℕ) + 1 = p by have := a.isLt; omega]
      rw [h1, h2]; simp [Nat.cast_add]
    · simp only [hab, ↓reduceIte]
      have h1 : (if hb : 0 < (b : ℕ) then
          (if (a : ℕ) = (b : ℕ) - 1 + 1 then -((a : ℕ) : ZMod p) else 0) else 0) = 0 := by
        by_cases hb : 0 < (b : ℕ)
        · rw [dite_eq_left_of_eq_true (eq_true hb),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hab (Fin.ext (by omega)))]
        · simp [hb]
      have h2 : (if ha : (a : ℕ) + 1 < p then
          (if (a : ℕ) + 1 = (b : ℕ) + 1 then -(((a : ℕ) + 1 : ℕ) : ZMod p) else 0) else 0) = 0 := by
        by_cases ha : (a : ℕ) + 1 < p
        · rw [dite_eq_left_of_eq_true (eq_true ha),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hab (Fin.ext (by omega)))]
        · simp [ha]
      rw [h1, h2, sub_zero]
  · rw [mem_lowerToeplitzSparseSubmodule_iff]
    refine ⟨fun a b _ ↦ by rw [Matrix.one_apply, ite_eq_right_iff]; rintro rfl; omega, ?_⟩
    intro a a' b b' _
    simp only [Matrix.one_apply]; exact if_congr (by simp [Fin.ext_iff]; omega) rfl rfl

/-- Over `ZMod p` for prime `p`, `lowerToeplitzSparseSubmodule (ZMod p) p p` is not a direct-sum
complement to `LinearMap.range (rightCommutator (upperJordanBlock p (0 : ZMod p)))`. -/
theorem not_isCompl_range_rightCommutator_lowerToeplitz_zmod (p : ℕ) [Fact p.Prime] :
    ¬ IsCompl (LinearMap.range (rightCommutator (upperJordanBlock p (0 : ZMod p))))
      (lowerToeplitzSparseSubmodule (ZMod p) p p) := fun h ↦ by
  obtain ⟨hne, hmem⟩ := one_mem_range_rightCommutator_inf_lowerToeplitz_zmod p
  rw [disjoint_iff.mp h.disjoint, Submodule.mem_bot] at hmem; exact hne hmem

end SharpnessWitness

end Matrix

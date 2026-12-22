/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Inv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Jordan Blocks, Ordered Block Indexing, and Shifted-Power Kernel Dimensions

This module develops elementary Jordan blocks, ordered partition index equivalences,
block-diagonal Jordan matrices, and exact shifted-power kernel-dimension formulas over arbitrary
fields:
1. **Elementary Jordan blocks**: `Matrix.elemJordanBlock k μ`, constructed as the sum of the scalar
   diagonal matrix `Matrix.diagonal (fun _ ↦ μ)` and `TauCeti.superdiagonalShift k`, together
   with its entrywise evaluation API, upper triangularity, size-`1` specialization, and
   off-diagonal superdiagonal `1`-entry count `k - 1`.
2. **Ordered partition offsets and flat-index equivalence**: `Matrix.jordanBlockOffset sizes b`
   accumulating block sizes strictly preceding `b`, recurrence and separation bounds, and the
   computable order-preserving bijection `Matrix.jordanBlockIndexEquiv sizes hsum :
   (Σ b : Fin k, Fin (sizes b)) ≃ Fin n`.
3. **Block-diagonal Jordan matrices**: `Matrix.jordanBlockMatrix sizes eigs hsum`, intra-block
   and inter-block `@[simp]` evaluation rules, upper triangularity, and compatibility with
   two-block concatenation via `Matrix.fromBlocks` and `Fin.append`.
4. **Shifted-power kernel-dimension formulas over fields**: exact formulas for
   `Module.finrank K (LinearMap.ker ((Matrix.toLin' (elemJordanBlock k lam) - μ)^d))` and
   `Module.finrank K (LinearMap.ker ((Matrix.toLin' (jordanBlockMatrix sizes eigs hsum) - μ)^d))`.

## Main declarations

- `Matrix.elemJordanBlock`, `Matrix.elemJordanBlock_def`, `Matrix.elemJordanBlock_apply`,
  `Matrix.elemJordanBlock_apply_diag`, `Matrix.elemJordanBlock_apply_superdiag`,
  `Matrix.elemJordanBlock_apply_of_ne`, `Matrix.isUpperTriangular_elemJordanBlock`,
  `Matrix.elemJordanBlock_one_apply`, `Matrix.card_superdiag_ones_elemJordanBlock`: elementary
  Jordan blocks and their combinatorial structure.
- `Matrix.jordanBlockOffset`, `Matrix.jordanBlockOffset_def`, `Matrix.jordanBlockOffset_zero`,
  `Matrix.jordanBlockOffset_succ`, `Matrix.jordanBlockOffset_add_le_of_lt`,
  `Matrix.jordanBlockOffset_add_lt_sum`, `Matrix.jordanBlockOffset_add_lt`,
  `Matrix.bijective_jordanBlockIndexMap`, `Matrix.jordanBlockIndexEquiv`,
  `Matrix.val_jordanBlockIndexEquiv_apply`, `Matrix.jordanBlockIndexEquiv_apply`,
  `Matrix.jordanBlockIndexEquiv_lt_of_block_lt`, `Matrix.jordanBlockIndexEquiv_lt_of_row_lt`:
  cumulative offsets and flat-index bijection.
- `Matrix.jordanBlockMatrix`, `Matrix.jordanBlockMatrix_def`,
  `Matrix.jordanBlockMatrix_apply_block_eq`, `Matrix.jordanBlockMatrix_apply_block_ne`,
  `Matrix.isUpperTriangular_jordanBlockMatrix`, `Matrix.jordanBlockMatrix_append`: block-diagonal
  Jordan matrices, upper triangularity, and block concatenation.
- `Matrix.finrank_ker_toLin'_elemJordanBlock_sub_pow`,
  `Matrix.finrank_ker_toLin'_jordanBlockMatrix_sub_pow`: shifted-power kernel-dimension formulas
  over fields.

## References

* Pingzhi Yuan, Lihua You, *On the similarity of Tensors*, arXiv:1309.5189 (2013) (source
  licensed under CC BY 3.0).
-/

public section

open Finset

namespace Matrix

/-! ### Elementary Jordan blocks -/

section ElemJordanBlockDef

variable {R : Type*} [Zero R] [One R] [Add R]

/-- The `k × k` upper-triangular Jordan block `J_k(μ)` with `μ` on the main diagonal and `1` on
the first superdiagonal, defined as `Matrix.diagonal (fun _ ↦ μ) + TauCeti.superdiagonalShift k`. -/
def elemJordanBlock (k : ℕ) (μ : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.diagonal (fun _ ↦ μ) + TauCeti.superdiagonalShift k

/-- Explicit unfolding of `Matrix.elemJordanBlock` as the sum of a scalar diagonal matrix and
`TauCeti.superdiagonalShift`. -/
theorem elemJordanBlock_def (k : ℕ) (μ : R) :
    elemJordanBlock k μ = Matrix.diagonal (fun _ ↦ μ) + TauCeti.superdiagonalShift k := by
  rw [elemJordanBlock]

@[simp, grind =]
theorem elemJordanBlock_apply (k : ℕ) (μ : R) (i j : Fin k) :
    elemJordanBlock k μ i j =
      (if i = j then μ else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) := by
  simp [elemJordanBlock_def, diagonal_apply, TauCeti.superdiagonalShift_apply]

end ElemJordanBlockDef

section ElemJordanBlockAddZero

variable {R : Type*} [AddZeroClass R] [One R]

/-- Every diagonal entry of `elemJordanBlock k μ` equals `μ`. -/
theorem elemJordanBlock_apply_diag (k : ℕ) (μ : R) (i : Fin k) :
    elemJordanBlock k μ i i = μ := by
  simp

/-- Every entry on the first superdiagonal `(j : ℕ) = (i : ℕ) + 1` of `elemJordanBlock k μ`
equals `1`. -/
theorem elemJordanBlock_apply_superdiag {k : ℕ} (μ : R) {i j : Fin k}
    (h : (j : ℕ) = (i : ℕ) + 1) : elemJordanBlock k μ i j = 1 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [hij, h]

/-- Every entry of `elemJordanBlock k μ` away from both the diagonal and the first superdiagonal
vanishes. -/
theorem elemJordanBlock_apply_of_ne {k : ℕ} (μ : R) {i j : Fin k}
    (hij : i ≠ j) (hsup : (j : ℕ) ≠ (i : ℕ) + 1) : elemJordanBlock k μ i j = 0 := by
  simp [hij, hsup]

/-- Every elementary Jordan block `elemJordanBlock k μ` is upper triangular. -/
theorem isUpperTriangular_elemJordanBlock (k : ℕ) (μ : R) :
    (elemJordanBlock k μ).IsUpperTriangular := by
  intro i j hji
  have hij : i ≠ j := ne_of_gt hji
  have hji' : (j : ℕ) < (i : ℕ) := hji
  exact elemJordanBlock_apply_of_ne μ hij (by omega)

/-- A `1 × 1` elementary Jordan block `elemJordanBlock 1 μ` has sole entry `μ`. -/
theorem elemJordanBlock_one_apply (μ : R) (i j : Fin 1) :
    elemJordanBlock 1 μ i j = μ := by
  rw [Subsingleton.elim i j]
  exact elemJordanBlock_apply_diag 1 μ j

/-- In any additive zero structure with `1 ≠ 0` (in particular, any nontrivial semiring, ring, or
field), the number of off-diagonal entries of `elemJordanBlock k μ` equal to `1` is `k - 1`,
independently of `μ`. -/
theorem card_superdiag_ones_elemJordanBlock [DecidableEq R] [NeZero (1 : R)] (k : ℕ) (μ : R) :
    #{p : Fin k × Fin k | p.1 ≠ p.2 ∧ elemJordanBlock k μ p.1 p.2 = 1} = k - 1 := by
  rcases k with _ | m
  · simp
  · refine (Finset.card_bij (s := (Finset.univ : Finset (Fin m)))
      (fun (t : Fin m) _ ↦ (t.castSucc, t.succ))
      (fun t _ ↦ ?_)
      (fun t₁ _ t₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)).symm.trans (by simp)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega
      · exact elemJordanBlock_apply_superdiag μ (by simp [Fin.val_castSucc, Fin.val_succ])
    · have h1 := congrArg Prod.fst h
      exact Fin.castSucc_injective m h1
    · rw [Finset.mem_filter] at hp
      obtain ⟨_, hne, hval⟩ := hp
      have hsup : (p.2 : ℕ) = (p.1 : ℕ) + 1 := by
        by_contra hnsup
        rw [elemJordanBlock_apply_of_ne μ hne hnsup] at hval
        exact zero_ne_one hval
      have hp1 : (p.1 : ℕ) < m := by
        have hp2 := p.2.isLt
        omega
      refine ⟨⟨p.1, hp1⟩, Finset.mem_univ _, ?_⟩
      ext
      · simp
      · simp [hsup]

end ElemJordanBlockAddZero

/-! ### Ordered partition offsets and flat-index equivalence -/

section BlockIndexing

/-- Cumulative row/column offset `∑ j < b, sizes j` preceding block `b` in an ordered tuple of `k`
block sizes. -/
def jordanBlockOffset {k : ℕ} (sizes : Fin k → ℕ) (b : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < b), sizes j

/-- Explicit unfolding of `Matrix.jordanBlockOffset`. -/
theorem jordanBlockOffset_def {k : ℕ} (sizes : Fin k → ℕ) (b : Fin k) :
    jordanBlockOffset sizes b = ∑ j ∈ Finset.univ.filter (· < b), sizes j := by
  rw [jordanBlockOffset]

@[simp]
theorem jordanBlockOffset_zero {k : ℕ} (sizes : Fin (k + 1) → ℕ) :
    jordanBlockOffset sizes 0 = 0 := by
  rw [jordanBlockOffset_def]
  convert Finset.sum_empty
  ext j
  simp

@[simp]
theorem jordanBlockOffset_succ {k : ℕ} (sizes : Fin (k + 1) → ℕ) (b : Fin k) :
    jordanBlockOffset sizes b.succ = jordanBlockOffset sizes b.castSucc + sizes b.castSucc := by
  rw [jordanBlockOffset_def, jordanBlockOffset_def]
  have hfilter : Finset.univ.filter (· < b.succ) =
      insert b.castSucc (Finset.univ.filter (· < b.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  · omega
  · simp

/-- If `b₁ < b₂`, then the interval `[jordanBlockOffset sizes b₁, jordanBlockOffset sizes b₁ +
sizes b₁)` lies strictly to the left of `jordanBlockOffset sizes b₂`. -/
theorem jordanBlockOffset_add_le_of_lt {k : ℕ} (sizes : Fin k → ℕ) {b₁ b₂ : Fin k}
    (h : b₁ < b₂) :
    jordanBlockOffset sizes b₁ + sizes b₁ ≤ jordanBlockOffset sizes b₂ := by
  rw [jordanBlockOffset_def, jordanBlockOffset_def]
  have hmem : b₁ ∉ Finset.univ.filter (· < b₁) := by simp
  have hsub : insert b₁ (Finset.univ.filter (· < b₁)) ⊆ Finset.univ.filter (· < b₂) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact h
    · exact hj.trans h
  calc
    (∑ j ∈ Finset.univ.filter (· < b₁), sizes j) + sizes b₁
      = ∑ j ∈ insert b₁ (Finset.univ.filter (· < b₁)), sizes j := by
          rw [Finset.sum_insert hmem, add_comm]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < b₂), sizes j :=
          Finset.sum_le_sum_of_subset hsub

/-- Every intra-block index `r < sizes b` maps strictly below the total sum `∑ j, sizes j`. -/
theorem jordanBlockOffset_add_lt_sum {k : ℕ} (sizes : Fin k → ℕ) (b : Fin k) {r : ℕ}
    (hr : r < sizes b) :
    jordanBlockOffset sizes b + r < ∑ j, sizes j := by
  have hmem : b ∉ Finset.univ.filter (· < b) := by simp
  have hle : jordanBlockOffset sizes b + sizes b ≤ ∑ j, sizes j := by
    rw [jordanBlockOffset_def]
    calc
      (∑ j ∈ Finset.univ.filter (· < b), sizes j) + sizes b
        = ∑ j ∈ insert b (Finset.univ.filter (· < b)), sizes j := by
            rw [Finset.sum_insert hmem, add_comm]
      _ ≤ ∑ j ∈ Finset.univ, sizes j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Every intra-block index `r : Fin (sizes b)` maps into `Fin n` when `∑ j, sizes j = n`. -/
theorem jordanBlockOffset_add_lt {k n : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n)
    (b : Fin k) (r : Fin (sizes b)) :
    jordanBlockOffset sizes b + r < n :=
  hsum ▸ jordanBlockOffset_add_lt_sum sizes b r.isLt

/-- The flat-index map `(b, r) ↦ jordanBlockOffset sizes b + r` from `Σ b, Fin (sizes b)` to
`Fin n` is bijective whenever `∑ b, sizes b = n`. -/
theorem bijective_jordanBlockIndexMap {k n : ℕ} (sizes : Fin k → ℕ)
    (hsum : ∑ b, sizes b = n) :
    Function.Bijective (fun p : Σ b : Fin k, Fin (sizes b) ↦
      (⟨jordanBlockOffset sizes p.1 + p.2,
        jordanBlockOffset_add_lt sizes hsum p.1 p.2⟩ : Fin n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ heq
    have hval : jordanBlockOffset sizes b₁ + r₁ = jordanBlockOffset sizes b₂ + r₂ :=
      congrArg Fin.val heq
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have hle := jordanBlockOffset_add_le_of_lt sizes hlt
      have hr₁ := r₁.isLt
      omega
    · ext
      · rfl
      · simp only [heq_eq_eq, Fin.ext_iff]
        omega
    · have hle := jordanBlockOffset_add_le_of_lt sizes hgt
      have hr₂ := r₂.isLt
      omega
  · simp [hsum]

/-- Order-preserving bijection `(Σ b : Fin k, Fin (sizes b)) ≃ Fin n` sending `(b, r)` to the flat
index `jordanBlockOffset sizes b + r` whenever `∑ b, sizes b = n`. -/
def jordanBlockIndexEquiv {k n : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) :
    (Σ b : Fin k, Fin (sizes b)) ≃ Fin n where
  toFun p := ⟨jordanBlockOffset sizes p.1 + p.2, jordanBlockOffset_add_lt sizes hsum p.1 p.2⟩
  invFun := Fintype.bijInv (bijective_jordanBlockIndexMap sizes hsum)
  left_inv := Fintype.leftInverse_bijInv (bijective_jordanBlockIndexMap sizes hsum)
  right_inv := Fintype.rightInverse_bijInv (bijective_jordanBlockIndexMap sizes hsum)

@[simp, grind =]
theorem val_jordanBlockIndexEquiv_apply {k n : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n)
    (p : Σ b : Fin k, Fin (sizes b)) :
    (jordanBlockIndexEquiv sizes hsum p : ℕ) = jordanBlockOffset sizes p.1 + p.2 := by
  rw [jordanBlockIndexEquiv]
  rfl

/-- Explicit `Fin.mk` formula for `jordanBlockIndexEquiv`. -/
theorem jordanBlockIndexEquiv_apply {k n : ℕ} (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n)
    (b : Fin k) (r : Fin (sizes b)) :
    jordanBlockIndexEquiv sizes hsum ⟨b, r⟩ =
      ⟨jordanBlockOffset sizes b + r, jordanBlockOffset_add_lt sizes hsum b r⟩ := by
  rw [jordanBlockIndexEquiv]
  rfl

/-- Strict monotonicity of `jordanBlockIndexEquiv` across distinct blocks `b₁ < b₂`. -/
theorem jordanBlockIndexEquiv_lt_of_block_lt {k n : ℕ} (sizes : Fin k → ℕ)
    (hsum : ∑ b, sizes b = n) {b₁ b₂ : Fin k} (hb : b₁ < b₂)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩ < jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩ := by
  simp only [Fin.lt_def, val_jordanBlockIndexEquiv_apply]
  have hle := jordanBlockOffset_add_le_of_lt sizes hb
  have hr₁ := r₁.isLt
  omega

/-- Strict monotonicity of `jordanBlockIndexEquiv` within a single block when `r₁ < r₂`. -/
theorem jordanBlockIndexEquiv_lt_of_row_lt {k n : ℕ} (sizes : Fin k → ℕ)
    (hsum : ∑ b, sizes b = n) (b : Fin k) {r₁ r₂ : Fin (sizes b)} (hr : r₁ < r₂) :
    jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩ < jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩ := by
  simp only [Fin.lt_def, val_jordanBlockIndexEquiv_apply]
  have hr' : (r₁ : ℕ) < (r₂ : ℕ) := hr
  omega

end BlockIndexing

/-! ### Block-diagonal Jordan matrices -/

section JordanBlockMatrixDef

variable {R : Type*} [Zero R] [One R] [Add R]

/-- The `n × n` block-diagonal Jordan matrix with `k` diagonal blocks
`elemJordanBlock (sizes b) (eigs b)` placed along the ordered index partition
`∑ b, sizes b = n`. -/
def jordanBlockMatrix {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum : ∑ b, sizes b = n) : Matrix (Fin n) (Fin n) R :=
  let e := jordanBlockIndexEquiv sizes hsum
  Matrix.of fun i j ↦
    if h : (e.symm i).1 = (e.symm j).1 then
      elemJordanBlock (sizes (e.symm i).1) (eigs (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg sizes h.symm) (e.symm j).2)
    else 0

/-- Explicit unfolding of `Matrix.jordanBlockMatrix`. -/
theorem jordanBlockMatrix_def {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum : ∑ b, sizes b = n) :
    jordanBlockMatrix sizes eigs hsum =
      Matrix.of fun i j ↦
        let e := jordanBlockIndexEquiv sizes hsum
        if h : (e.symm i).1 = (e.symm j).1 then
          elemJordanBlock (sizes (e.symm i).1) (eigs (e.symm i).1) (e.symm i).2
            (Fin.cast (congrArg sizes h.symm) (e.symm j).2)
        else 0 := by
  rw [jordanBlockMatrix]

@[simp, grind =]
theorem jordanBlockMatrix_apply_block_eq {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum : ∑ b, sizes b = n) (b : Fin k) (r₁ r₂ : Fin (sizes b)) :
    jordanBlockMatrix sizes eigs hsum (jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)
      (jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) =
      elemJordanBlock (sizes b) (eigs b) r₁ r₂ := by
  have hval (x : Fin (sizes b)) :
      (((jordanBlockIndexEquiv sizes hsum).symm
        (jordanBlockIndexEquiv sizes hsum ⟨b, x⟩)).2 : ℕ) = (x : ℕ) :=
    congrArg (fun y : Σ b : Fin k, Fin (sizes b) ↦ (y.2 : ℕ))
      ((jordanBlockIndexEquiv sizes hsum).symm_apply_apply ⟨b, x⟩)
  have hb1 :
      ((jordanBlockIndexEquiv sizes hsum).symm
        (jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)).1 = b :=
    congrArg Sigma.fst ((jordanBlockIndexEquiv sizes hsum).symm_apply_apply ⟨b, r₁⟩)
  dsimp only [jordanBlockMatrix, of_apply]
  split_ifs with h
  · simp only [elemJordanBlock_apply, Fin.ext_iff, Fin.val_cast, hval, hb1]
  · exact absurd (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]) h

@[simp, grind =]
theorem jordanBlockMatrix_apply_block_ne {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum : ∑ b, sizes b = n) {b₁ b₂ : Fin k} (hb : b₁ ≠ b₂)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    jordanBlockMatrix sizes eigs hsum (jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
      (jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = 0 := by
  set e := jordanBlockIndexEquiv sizes hsum
  dsimp only [jordanBlockMatrix, of_apply]
  split_ifs with h
  · rw [e.symm_apply_apply, e.symm_apply_apply] at h
    exact absurd h hb
  · rfl

end JordanBlockMatrixDef

section JordanBlockMatrixAddZero

variable {R : Type*} [AddZeroClass R] [One R]

/-- Every block-diagonal Jordan matrix `jordanBlockMatrix sizes eigs hsum` is upper triangular. -/
theorem isUpperTriangular_jordanBlockMatrix {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum : ∑ b, sizes b = n) :
    (jordanBlockMatrix sizes eigs hsum).IsUpperTriangular := by
  set e := jordanBlockIndexEquiv sizes hsum
  intro i j hji
  obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e.surjective j
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd (jordanBlockIndexEquiv_lt_of_block_lt sizes hsum hlt r₁ r₂) (not_lt_of_gt hji)
  · rw [jordanBlockMatrix_apply_block_eq]
    have hr : r₂ < r₁ := by
      by_contra hnr
      rcases lt_or_eq_of_le (le_of_not_gt hnr) with hrlt | rfl
      · exact absurd (jordanBlockIndexEquiv_lt_of_row_lt sizes hsum b₁ hrlt) (not_lt_of_gt hji)
      · exact lt_irrefl _ hji
    exact isUpperTriangular_elemJordanBlock (sizes b₁) (eigs b₁) hr
  · exact jordanBlockMatrix_apply_block_ne sizes eigs hsum (ne_of_gt hgt) r₁ r₂

/-- Reindexing the block direct sum of two Jordan matrices along `finSumFinEquiv` produces the
single Jordan matrix with concatenated block sizes `Fin.append sizes₁ sizes₂` and eigenvalues
`Fin.append eigs₁ eigs₂`. -/
theorem jordanBlockMatrix_append {k₁ k₂ n₁ n₂ : ℕ} (sizes₁ : Fin k₁ → ℕ) (eigs₁ : Fin k₁ → R)
    (hsum₁ : ∑ b, sizes₁ b = n₁) (sizes₂ : Fin k₂ → ℕ) (eigs₂ : Fin k₂ → R)
    (hsum₂ : ∑ b, sizes₂ b = n₂)
    (hsum : ∑ b, Fin.append sizes₁ sizes₂ b = n₁ + n₂ := by
      rw [Fin.sum_univ_add, ← hsum₁, ← hsum₂]
      simp) :
    (Matrix.fromBlocks (jordanBlockMatrix sizes₁ eigs₁ hsum₁) 0 0
        (jordanBlockMatrix sizes₂ eigs₂ hsum₂)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm =
      jordanBlockMatrix (Fin.append sizes₁ sizes₂) (Fin.append eigs₁ eigs₂) hsum := by
  set sizes := Fin.append sizes₁ sizes₂
  set eigs := Fin.append eigs₁ eigs₂
  set e := jordanBlockIndexEquiv sizes hsum
  set e₁ := jordanBlockIndexEquiv sizes₁ hsum₁
  set e₂ := jordanBlockIndexEquiv sizes₂ hsum₂
  have h_off_left (b : Fin k₁) :
      jordanBlockOffset sizes (Fin.castAdd k₂ b) = jordanBlockOffset sizes₁ b := by
    rw [jordanBlockOffset_def, Finset.sum_filter, Fin.sum_univ_add]
    have hright0 : ∑ i : Fin k₂,
        (if Fin.natAdd k₁ i < Fin.castAdd k₂ b then sizes (Fin.natAdd k₁ i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hlt ↦ ?_
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
      have := b.isLt
      omega
    have hleft_eq : ∑ i : Fin k₁,
        (if Fin.castAdd k₂ i < Fin.castAdd k₂ b then sizes (Fin.castAdd k₂ i) else 0) =
          jordanBlockOffset sizes₁ b := by
      rw [jordanBlockOffset_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : Fin.castAdd k₂ i < Fin.castAdd k₂ b ↔ i < b := by
        simp only [Fin.lt_def, Fin.val_castAdd]
      simp [hiff, sizes]
    rw [hleft_eq, hright0, add_zero]
  have h_off_right (b : Fin k₂) :
      jordanBlockOffset sizes (Fin.natAdd k₁ b) = n₁ + jordanBlockOffset sizes₂ b := by
    rw [jordanBlockOffset_def, Finset.sum_filter, Fin.sum_univ_add]
    have hleft : ∑ i : Fin k₁,
        (if Fin.castAdd k₂ i < Fin.natAdd k₁ b then sizes (Fin.castAdd k₂ i) else 0) = n₁ := by
      rw [← hsum₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : Fin.castAdd k₂ i < Fin.natAdd k₁ b := by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      simp [hlt, sizes]
    have hright : ∑ i : Fin k₂,
        (if Fin.natAdd k₁ i < Fin.natAdd k₁ b then sizes (Fin.natAdd k₁ i) else 0) =
          jordanBlockOffset sizes₂ b := by
      rw [jordanBlockOffset_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sizes]
    rw [hleft, hright]
  have he_left (b : Fin k₁) (r : Fin (sizes₁ b)) :
      e ⟨Fin.castAdd k₂ b, Fin.cast (by simp [sizes]) r⟩ =
        finSumFinEquiv (.inl (e₁ ⟨b, r⟩)) := by
    ext
    simp [e, e₁, h_off_left]
  have he_right (b : Fin k₂) (r : Fin (sizes₂ b)) :
      e ⟨Fin.natAdd k₁ b, Fin.cast (by simp [sizes]) r⟩ =
        finSumFinEquiv (.inr (e₂ ⟨b, r⟩)) := by
    ext
    simp [e, e₂, h_off_right, add_assoc]
  ext i j
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases s₁ with i₁ | i₂ <;> rcases s₂ with j₁ | j₂
  · obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e₁.surjective i₁
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e₁.surjective j₁
    rw [fromBlocks_apply₁₁, ← he_left b₁ r₁, ← he_left b₂ r₂]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [jordanBlockMatrix_apply_block_eq, jordanBlockMatrix_apply_block_eq]
      simp [elemJordanBlock_apply, Fin.ext_iff, sizes, eigs]
    · have hb' : Fin.castAdd k₂ b₁ ≠ Fin.castAdd k₂ b₂ :=
        fun h ↦ hb (Fin.castAdd_injective k₁ k₂ h)
      rw [jordanBlockMatrix_apply_block_ne sizes₁ eigs₁ hsum₁ hb,
        jordanBlockMatrix_apply_block_ne sizes eigs hsum hb']
  · obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e₁.surjective i₁
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e₂.surjective j₂
    rw [fromBlocks_apply₁₂, ← he_left b₁ r₁, ← he_right b₂ r₂]
    have hb' : Fin.castAdd k₂ b₁ ≠ Fin.natAdd k₁ b₂ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      have := b₁.isLt
      omega
    exact (jordanBlockMatrix_apply_block_ne sizes eigs hsum hb' _ _).symm
  · obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e₂.surjective i₂
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e₁.surjective j₁
    rw [fromBlocks_apply₂₁, ← he_right b₁ r₁, ← he_left b₂ r₂]
    have hb' : Fin.natAdd k₁ b₁ ≠ Fin.castAdd k₂ b₂ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      have := b₂.isLt
      omega
    exact (jordanBlockMatrix_apply_block_ne sizes eigs hsum hb' _ _).symm
  · obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e₂.surjective i₂
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e₂.surjective j₂
    rw [fromBlocks_apply₂₂, ← he_right b₁ r₁, ← he_right b₂ r₂]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [jordanBlockMatrix_apply_block_eq, jordanBlockMatrix_apply_block_eq]
      simp [elemJordanBlock_apply, Fin.ext_iff, sizes, eigs]
    · have hb' : Fin.natAdd k₁ b₁ ≠ Fin.natAdd k₁ b₂ :=
        fun h ↦ hb (Fin.natAdd_injective k₂ k₁ h)
      rw [jordanBlockMatrix_apply_block_ne sizes₂ eigs₂ hsum₂ hb,
        jordanBlockMatrix_apply_block_ne sizes eigs hsum hb']

end JordanBlockMatrixAddZero

/-! ### Shifted-power kernel-dimension formulas over fields -/

section KernelDimensions

variable {K : Type*} [Field K]

private theorem superdiagonalShift_pow_mulVec_apply (k d : ℕ) (v : Fin k → K) (i : Fin k) :
    (((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) K) ^ d) *ᵥ v) i =
      if h : (i : ℕ) + d < k then v ⟨(i : ℕ) + d, h⟩ else 0 := by
  induction d generalizing i with
  | zero =>
    simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    by_cases hi1 : (i : ℕ) + 1 < k
    · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi1⟩ : Fin k)]
      · rw [TauCeti.superdiagonalShift_apply]
        simp only [↓reduceIte, one_mul, ih]
        split_ifs with h1 h2 h2
        · congr 1
          ext
          dsimp
          omega
        · omega
        · omega
        · rfl
      · intro j _ hj
        have hjval : (j : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hj (Fin.ext hv)
        rw [TauCeti.superdiagonalShift_apply]
        simp [hjval]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · have hzero : ∀ j : Fin k,
          (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) K) i j = 0 := by
        intro j
        rw [TauCeti.superdiagonalShift_apply]
        have := j.isLt
        simp [show (j : ℕ) ≠ (i : ℕ) + 1 by omega]
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_mul]]
      symm
      exact dite_eq_right_iff.mpr fun h ↦ absurd (by omega) hi1

/-- Over any field `K`, the kernel of `(toLin' (elemJordanBlock k lam) - μ)^d` has dimension
`min d k` when `lam = μ` and `0` when `lam ≠ μ`. -/
theorem finrank_ker_toLin'_elemJordanBlock_sub_pow [DecidableEq K] (k : ℕ) (lam μ : K) (d : ℕ) :
    Module.finrank K
        (LinearMap.ker ((Matrix.toLin' (elemJordanBlock k lam) -
          algebraMap K (Module.End K (Fin k → K)) μ) ^ d)) =
      if lam = μ then min d k else 0 := by
  have halg : Matrix.toLin' (elemJordanBlock k lam) -
      algebraMap K (Module.End K (Fin k → K)) μ =
      Matrix.toLin' (elemJordanBlock k lam - μ • (1 : Matrix (Fin k) (Fin k) K)) := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one]
  rw [halg, Matrix.toLin'_apply', ← Matrix.mulVecLin_pow]
  by_cases hμ : lam = μ
  · subst hμ
    simp only [↓reduceIte]
    have hshift : elemJordanBlock k lam - lam • (1 : Matrix (Fin k) (Fin k) K) =
        TauCeti.superdiagonalShift k := by
      ext i j
      simp only [elemJordanBlock_apply, TauCeti.superdiagonalShift_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    rw [hshift]
    set N : Matrix (Fin k) (Fin k) K := TauCeti.superdiagonalShift k
    have hmem_ker (v : Fin k → K) :
        v ∈ LinearMap.ker (N ^ d).mulVecLin ↔ ∀ j : Fin k, d ≤ (j : ℕ) → v j = 0 := by
      rw [LinearMap.mem_ker, funext_iff]
      simp only [Matrix.mulVecLin_apply, Pi.zero_apply, N, superdiagonalShift_pow_mulVec_apply]
      constructor
      · intro hv j hdj
        have hi : (j : ℕ) - d < k := by omega
        have hspec := hv ⟨(j : ℕ) - d, hi⟩
        have hadd : (j : ℕ) - d + d < k := by omega
        simp only [hadd, ↓reduceDIte] at hspec
        convert hspec using 2
        ext
        dsimp
        omega
      · intro hv i
        split_ifs with hlt
        · exact hv ⟨(i : ℕ) + d, hlt⟩ (by dsimp; omega)
        · rfl
    let eKer : LinearMap.ker (N ^ d).mulVecLin ≃ₗ[K] (Fin (min d k) → K) :=
      { toFun := fun v r ↦ v.val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.min_le_right d k)⟩
        invFun := fun u ↦ ⟨fun j ↦ if hj : (j : ℕ) < min d k then u ⟨j.val, hj⟩ else 0,
          (hmem_ker _).mpr fun j hdj ↦ dite_eq_right_iff.mpr fun hj ↦ by omega⟩
        left_inv := fun v ↦ by
          ext j
          dsimp
          split_ifs with hj
          · rfl
          · symm
            exact (hmem_ker v.val).mp v.property j (by have := j.isLt; omega)
        right_inv := fun u ↦ by
          ext r
          simp [r.isLt]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq eKer, Module.finrank_fin_fun]
  · simp only [hμ, ↓reduceIte]
    set M := elemJordanBlock k lam - μ • (1 : Matrix (Fin k) (Fin k) K)
    have hM_eq : M = elemJordanBlock k (lam - μ) := by
      ext i j
      simp only [M, elemJordanBlock_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    have hdet : IsUnit ((M ^ d).det) := by
      rw [hM_eq, Matrix.det_pow,
        Matrix.det_of_isUpperTriangular (isUpperTriangular_elemJordanBlock k (lam - μ))]
      simp only [elemJordanBlock_apply_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        isUnit_iff_ne_zero]
      exact pow_ne_zero d (pow_ne_zero k (sub_ne_zero.mpr hμ))
    have hinj : Function.Injective (M ^ d).mulVecLin :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
    have hker : LinearMap.ker (M ^ d).mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [hker, finrank_bot]

/-- Over any field `K`, the kernel of `(toLin' (jordanBlockMatrix sizes eigs hsum) - μ)^d` has
dimension `∑ b : Fin k, if eigs b = μ then min d (sizes b) else 0`. -/
theorem finrank_ker_toLin'_jordanBlockMatrix_sub_pow [DecidableEq K] {k n : ℕ}
    (sizes : Fin k → ℕ) (eigs : Fin k → K) (hsum : ∑ b, sizes b = n) (μ : K) (d : ℕ) :
    Module.finrank K
        (LinearMap.ker ((Matrix.toLin' (jordanBlockMatrix sizes eigs hsum) -
          algebraMap K (Module.End K (Fin n → K)) μ) ^ d)) =
      ∑ b : Fin k, if eigs b = μ then min d (sizes b) else 0 := by
  set e := jordanBlockIndexEquiv sizes hsum
  set J := jordanBlockMatrix sizes eigs hsum
  let Φ : (Fin n → K) ≃ₗ[K] (∀ b : Fin k, Fin (sizes b) → K) :=
    { toFun := fun v b r ↦ v (e ⟨b, r⟩)
      invFun := fun u i ↦ u (e.symm i).1 (e.symm i).2
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun u ↦ by
        ext b r
        dsimp
        have h := e.symm_apply_apply ⟨b, r⟩
        exact congrArg (fun p : Σ b : Fin k, Fin (sizes b) ↦ u p.1 p.2) h
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let gBlock (b : Fin k) : Module.End K (Fin (sizes b) → K) :=
    Matrix.toLin' (elemJordanBlock (sizes b) (eigs b)) -
      algebraMap K (Module.End K (Fin (sizes b) → K)) μ
  let gProd : Module.End K (∀ b : Fin k, Fin (sizes b) → K) :=
    LinearMap.pi fun b ↦ (gBlock b).comp (LinearMap.proj b)
  have hintertwine :
      Φ.conj (Matrix.toLin' J - algebraMap K (Module.End K (Fin n → K)) μ) = gProd := by
    refine LinearMap.ext fun u ↦ funext fun b ↦ funext fun r ↦ ?_
    have h_u : Φ.symm u (e ⟨b, r⟩) = u b r := congrFun (congrFun (Φ.apply_symm_apply u) b) r
    have h_lhs : Φ.conj (Matrix.toLin' J - algebraMap K (Module.End K (Fin n → K)) μ) u b r =
        (J *ᵥ Φ.symm u) (e ⟨b, r⟩) - μ * u b r := by
      change Φ ((Matrix.toLin' J - algebraMap K (Module.End K (Fin n → K)) μ) (Φ.symm u)) b r = _
      have hsub : (Matrix.toLin' J - algebraMap K (Module.End K (Fin n → K)) μ) (Φ.symm u) =
          (J *ᵥ Φ.symm u) - μ • Φ.symm u := by
        ext i
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hsub]
      change ((J *ᵥ Φ.symm u) - μ • Φ.symm u) (e ⟨b, r⟩) = _
      simp [h_u]
    have h_rhs : gProd u b r = (elemJordanBlock (sizes b) (eigs b) *ᵥ u b) r - μ * u b r := by
      simp [gProd, gBlock, Algebra.algebraMap_eq_smul_one]
    rw [h_lhs, h_rhs]
    congr 1
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp]
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have h_u' : Φ.symm u (e ⟨b, r'⟩) = u b r' :=
        congrFun (congrFun (Φ.apply_symm_apply u) b) r'
      change jordanBlockMatrix sizes eigs hsum (jordanBlockIndexEquiv sizes hsum ⟨b, r⟩)
          (jordanBlockIndexEquiv sizes hsum ⟨b, r'⟩) * Φ.symm u (e ⟨b, r'⟩) =
        elemJordanBlock (sizes b) (eigs b) r r' * u b r'
      rw [jordanBlockMatrix_apply_block_eq, h_u']
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      change jordanBlockMatrix sizes eigs hsum (jordanBlockIndexEquiv sizes hsum ⟨b, r⟩)
          (jordanBlockIndexEquiv sizes hsum ⟨b', r'⟩) * Φ.symm u (e ⟨b', r'⟩) = 0
      rw [jordanBlockMatrix_apply_block_ne sizes eigs hsum hb'.symm, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ b) hmem
  have hpow_pi : ∀ (m : ℕ) (u : ∀ b : Fin k, Fin (sizes b) → K) (b : Fin k),
      (gProd ^ m) u b = ((gBlock b) ^ m) (u b) := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro u b
      rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
      change gBlock b (((gProd ^ m) u) b) = gBlock b (((gBlock b ^ m) (u b)))
      rw [ih]
  have hpow_conj :
      Φ.conj ((Matrix.toLin' J - algebraMap K (Module.End K (Fin n → K)) μ) ^ d) = gProd ^ d := by
    rw [LinearEquiv.conj_pow, hintertwine]
  have hker_eq :
      Module.finrank K (LinearMap.ker ((Matrix.toLin' J -
        algebraMap K (Module.End K (Fin n → K)) μ) ^ d)) =
      Module.finrank K (LinearMap.ker (gProd ^ d)) := by
    rw [← hpow_conj, LinearEquiv.ker_conj, LinearEquiv.finrank_map_eq]
  rw [hker_eq]
  let eKerProd : LinearMap.ker (gProd ^ d) ≃ₗ[K] ∀ b : Fin k, LinearMap.ker ((gBlock b) ^ d) :=
    { toFun := fun u b ↦ ⟨u.val b, by
        rw [LinearMap.mem_ker, ← hpow_pi]
        exact congrFun u.property b⟩
      invFun := fun w ↦ ⟨fun b ↦ (w b).val, by
        rw [LinearMap.mem_ker]
        ext b r
        have hw : ((gBlock b) ^ d) (w b).val = 0 := (w b).property
        have hpi := hpow_pi d (fun b' ↦ (w b').val) b
        exact congrFun (hpi.trans hw) r⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq eKerProd, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact finrank_ker_toLin'_elemJordanBlock_sub_pow (sizes b) (eigs b) μ d

end KernelDimensions

end Matrix

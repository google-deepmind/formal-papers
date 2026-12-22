/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Thin QR Factorization and QR Retraction Bounds on the Real Stiefel Manifold

This module develops the thin QR factorization `Matrix.stiefelQR` and `Matrix.stiefelQRR` on real
rectangular matrices `Matrix n r ℝ` over a finite linearly ordered column index type `r` via
normalized Gram–Schmidt orthonormalization of columns, proves upper triangularity, positive
diagonal, orthonormal-column, reconstruction, and fixed-point identities, establishes global
Boumal-type first- and second-order retraction bounds `(k₁, k₂) = (2, 4)` for the QR retraction
`fun X Δ ↦ stiefelQR (X + Δ)` on `Matrix.stiefelMatrixSet n r`, and exhibits a non-diagonal
`Fin 3 × Fin 2` witness separating the QR and polar retractions inside `namespace Matrix`.
All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.stiefelQR`: thin QR orthogonal factor `Q : Matrix n r ℝ` whose columns are the
  normalized Gram–Schmidt residuals of the columns of `A`.
* `Matrix.stiefelQRR`: thin QR upper-triangular factor `R : Matrix r r ℝ` defined by
  `(Matrix.stiefelQR A)ᵀ * A`.

## Main results

* **Algebraic API and structural properties**: `Matrix.stiefelQR_def`, `Matrix.stiefelQRR_def`,
  `Matrix.stiefelQR_apply`, `Matrix.stiefelQRR_apply`, `Matrix.stiefelQRR_eq_zero_of_lt`,
  `Matrix.stiefelQRR_diag_eq_norm`.
* **Full-column-rank and rank-card QR factorization theorems**:
  `Matrix.stiefelQR_mem_stiefelMatrixSet`, `Matrix.stiefelQR_mem_stiefelMatrixSet_of_rank_eq_card`,
  `Matrix.stiefelQRR_diag_pos`, `Matrix.stiefelQRR_diag_pos_of_rank_eq_card`,
  `Matrix.stiefelQR_mul_stiefelQRR`, `Matrix.stiefelQR_mul_stiefelQRR_of_rank_eq_card`,
  `Matrix.stiefelQR_self`, `Matrix.stiefelQRR_self`.
* **Global Boumal-type `(2, 4)` retraction bounds for QR retraction**:
  `Matrix.linearIndependent_cols_add_of_mem_stiefelTangentSubspace`,
  `Matrix.stiefelQR_add_mem_stiefelMatrixSet`, `Matrix.one_le_stiefelQRR_diag_add`,
  `Matrix.norm_one_sub_stiefelQRR_add_le`, `Matrix.norm_stiefelQR_add_sub_add_le`,
  `Matrix.norm_stiefelQR_add_sub_le`, `Matrix.hasStiefelRetractionBounds_qr`,
  `Matrix.isStiefelRetraction_qr`.
* **Separation witness**: `Matrix.stiefelQR_witness_fin3_fin2`, exhibiting a non-diagonal
  `Fin 3 × Fin 2` point and tangent direction where the QR and polar retractions differ.

## References

* A. Edelman, T. A. Arias, and S. T. Smith, *The Geometry of Algorithms with Orthogonality
  Constraints*, SIAM J. Matrix Anal. Appl. **20** (1998), no. 2, 303–353,
  `doi:10.1137/s0895479895290954`.
* Å. Björck and G. H. Golub, *Numerical methods for computing angles between linear subspaces*,
  Math. Comp. **27** (1973), 579–594, `doi:10.1090/s0025-5718-1973-0348991-3`.
* L. N. Trefethen and D. Bau, III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  `doi:10.1137/1.9780898719574`.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, `doi:10.1017/9781009166164`.
* Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh Nguyen, *Distributionally Robust Fair Principal
  Components via Geodesic Descents*, arXiv:2202.03071 (2022) (source licensed under CC BY 4.0).

## Tags

QR factorization, Gram–Schmidt orthonormalization, Stiefel manifold, retraction, Boumal bounds
-/

public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

/-! ### 1. Thin QR factorization on real rectangular matrices -/

section ThinQR

private lemma inner_toLp_col_eq {n : Type*} [Fintype n] (u v : n → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ n), (WithLp.toLp 2 v : EuclideanSpace ℝ n)⟫ =
      ∑ i : n, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

@[instance_reducible]
private def linearLocallyFiniteOrderBot (r : Type*) [Fintype r] [LinearOrder r] :
    LocallyFiniteOrderBot r :=
  LocallyFiniteOrderBot.ofIic' r (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)

/-- Thin QR orthogonal factor `Q : Matrix n r ℝ` of a real rectangular matrix `A : Matrix n r ℝ`,
whose `j`-th column is the `j`-th normalized Gram–Schmidt vector of the columns of `A`. -/
@[expose] noncomputable def stiefelQR {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    (A : Matrix n r ℝ) : Matrix n r ℝ :=
  let : LocallyFiniteOrderBot r :=
    LocallyFiniteOrderBot.ofIic' r (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ
      (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j).ofLp i

/-- Thin QR upper-triangular factor `R : Matrix r r ℝ` of a real rectangular matrix
`A : Matrix n r ℝ`, defined by `R = (stiefelQR A)ᵀ * A`. -/
@[expose] noncomputable def stiefelQRR {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    (A : Matrix n r ℝ) : Matrix r r ℝ :=
  (stiefelQR A)ᵀ * A

/-- Definitional expansion of `Matrix.stiefelQR`. -/
theorem stiefelQR_def {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    [inst : LocallyFiniteOrderBot r] (A : Matrix n r ℝ) :
    stiefelQR A = Matrix.of fun i j ↦
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j).ofLp i := by
  let inst₀ : LocallyFiniteOrderBot r :=
    LocallyFiniteOrderBot.ofIic' r (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  obtain rfl : inst₀ = inst := Subsingleton.elim _ _
  rfl

/-- Definitional expansion of `Matrix.stiefelQRR`. -/
theorem stiefelQRR_def {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    (A : Matrix n r ℝ) :
    stiefelQRR A = (stiefelQR A)ᵀ * A := rfl

/-- Entrywise evaluation of `Matrix.stiefelQR`. -/
@[simp, grind =]
theorem stiefelQR_apply {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    [LocallyFiniteOrderBot r] (A : Matrix n r ℝ) (i : n) (j : r) :
    stiefelQR A i j =
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j).ofLp i := by
  rw [stiefelQR_def, Matrix.of_apply]

/-- Entrywise evaluation of `Matrix.stiefelQRR`. -/
@[simp, grind =]
theorem stiefelQRR_apply {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    (A : Matrix n r ℝ) (i j : r) :
    stiefelQRR A i j = ∑ k : n, stiefelQR A k i * A k j := by
  rw [stiefelQRR_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

private lemma toLp_col_stiefelQR {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    [LocallyFiniteOrderBot r] (A : Matrix n r ℝ) (j : r) :
    (WithLp.toLp 2 ((stiefelQR A).col j) : EuclideanSpace ℝ n) =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j := by
  ext i
  simp [stiefelQR_apply]

private lemma stiefelQRR_apply_eq_inner {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    [LocallyFiniteOrderBot r] (A : Matrix n r ℝ) (i j : r) :
    stiefelQRR A i j =
      ⟪InnerProductSpace.gramSchmidtNormed ℝ
          (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) i,
        (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ n)⟫ := by
  rw [stiefelQRR_apply, ← toLp_col_stiefelQR A i, inner_toLp_col_eq]
  rfl

/-- Strict lower entries of `Matrix.stiefelQRR` vanish for every `A : Matrix n r ℝ`:
if `j < i`, then `stiefelQRR A i j = 0`. -/
theorem stiefelQRR_eq_zero_of_lt {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    (A : Matrix n r ℝ) {i j : r} (hij : j < i) : stiefelQRR A i j = 0 := by
  let := linearLocallyFiniteOrderBot r
  let v : r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (A.col k)
  rw [stiefelQRR_apply_eq_inner]
  change ⟪InnerProductSpace.gramSchmidtNormed ℝ v i, v j⟫ = 0
  rw [InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
  have htri : ⟪InnerProductSpace.gramSchmidt ℝ v i, v j⟫ = 0 :=
    InnerProductSpace.gramSchmidt_inv_triangular ℝ v hij
  rw [htri, mul_zero]

/-- Diagonal entries of `Matrix.stiefelQRR` equal the norms of the unnormalized Gram–Schmidt
column residuals. -/
theorem stiefelQRR_diag_eq_norm {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    [LocallyFiniteOrderBot r] (A : Matrix n r ℝ) (j : r) :
    stiefelQRR A j j =
      ‖InnerProductSpace.gramSchmidt ℝ
        (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j‖ := by
  rw [stiefelQRR_apply_eq_inner]
  exact InnerProductSpace.inner_gramSchmidtNormed_eq_norm
    (fun k : r ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace ℝ n)) j

/-- If the columns of `A : Matrix n r ℝ` are linearly independent in `EuclideanSpace ℝ n`, then
`stiefelQR A` belongs to `Matrix.stiefelMatrixSet n r`. -/
theorem stiefelQR_mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {A : Matrix n r ℝ}
    (hA : LinearIndependent ℝ (fun j : r ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ n))) :
    stiefelQR A ∈ stiefelMatrixSet n r := by
  let := linearLocallyFiniteOrderBot r
  let v : r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (A.col k)
  have horth : Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ v) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hA
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j
  have hij : ((stiefelQR A)ᵀ * stiefelQR A) i j =
      ⟪InnerProductSpace.gramSchmidtNormed ℝ v i, InnerProductSpace.gramSchmidtNormed ℝ v j⟫ := by
    rw [← toLp_col_stiefelQR A i, ← toLp_col_stiefelQR A j, inner_toLp_col_eq, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.col_apply]
  rw [hij, (orthonormal_iff_ite.mp horth) i j, Matrix.one_apply]

/-- If the columns of `A : Matrix n r ℝ` are linearly independent in `EuclideanSpace ℝ n`, then
every diagonal entry of `stiefelQRR A` is strictly positive. -/
theorem stiefelQRR_diag_pos {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {A : Matrix n r ℝ}
    (hA : LinearIndependent ℝ (fun j : r ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ n)))
    (j : r) :
    0 < stiefelQRR A j j := by
  let := linearLocallyFiniteOrderBot r
  rw [stiefelQRR_diag_eq_norm A j]
  exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA)

/-- If the columns of `A : Matrix n r ℝ` are linearly independent in `EuclideanSpace ℝ n`, then
`stiefelQR A * stiefelQRR A = A`. -/
theorem stiefelQR_mul_stiefelQRR {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {A : Matrix n r ℝ}
    (hA : LinearIndependent ℝ (fun j : r ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ n))) :
    stiefelQR A * stiefelQRR A = A := by
  let := linearLocallyFiniteOrderBot r
  let v : r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (A.col k)
  let g : r → EuclideanSpace ℝ n := InnerProductSpace.gramSchmidt ℝ v
  let u : r → EuclideanSpace ℝ n := InnerProductSpace.gramSchmidtNormed ℝ v
  -- Step 1: Express column `j` of `A` as the `R`-weighted combination of normalized columns `u`.
  have hcol : ∀ j : r, ∑ k : r, stiefelQRR A k j • u k = v j := by
    intro j
    have hlt : ∀ k ∈ Finset.Iio j,
        stiefelQRR A k j • u k = (⟪g k, v j⟫ / ‖g k‖ ^ 2) • g k := by
      intro k _
      have hgk : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero k hA)
      rw [stiefelQRR_apply_eq_inner]
      change ⟪u k, v j⟫ • u k = (⟪g k, v j⟫ / ‖g k‖ ^ 2) • g k
      simp only [u, g, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left, smul_smul,
        RCLike.ofReal_real_eq_id, id_eq]
      congr 1
      field_simp [hgk]
    have heq : stiefelQRR A j j • u j = g j := by
      have hgj : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA)
      rw [stiefelQRR_diag_eq_norm A j]
      change ‖g j‖ • u j = g j
      simp only [u, g, InnerProductSpace.gramSchmidtNormed, smul_smul,
        RCLike.ofReal_real_eq_id, id_eq]
      rw [mul_inv_cancel₀ hgj, one_smul]
    have hIic_sub : ∑ k ∈ Finset.Iic j, stiefelQRR A k j • u k =
        ∑ k : r, stiefelQRR A k j • u k := by
      refine Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) fun k _ hk ↦ ?_
      have hjk : j < k := lt_of_not_ge (by simpa using hk)
      rw [stiefelQRR_eq_zero_of_lt A hjk, zero_smul]
    have hIic : insert j (Finset.Iio j) = Finset.Iic j := by
      ext k
      simp [le_iff_eq_or_lt]
    rw [← hIic_sub, ← hIic, Finset.sum_insert Finset.notMem_Iio_self, heq,
      Finset.sum_congr rfl hlt]
    exact (InnerProductSpace.gramSchmidt_def'' ℝ v j).symm
  -- Step 2: Evaluate entry `(i, j)` of `stiefelQR A * stiefelQRR A` from `hcol j`.
  ext i j
  rw [Matrix.mul_apply]
  have hij := congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) (hcol j)
  simpa [u, v, stiefelQR_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using hij

private lemma linearIndependent_cols_of_rank_eq_card {n r : Type*} [Finite n] [Fintype r]
    {A : Matrix n r ℝ} (hA : A.rank = Fintype.card r) :
    LinearIndependent ℝ (fun j : r ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ n)) := by
  classical
  have := Fintype.ofFinite n
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ :=
    (rank_eq_card_iff_ker_toEuclideanLin_eq_bot A).mp hA
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let x : EuclideanSpace ℝ r := WithLp.toLp 2 g
  have hx0 : A.toEuclideanLin x = 0 := by
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) hg
    simpa [x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hx_mem : x ∈ LinearMap.ker A.toEuclideanLin := LinearMap.mem_ker.mpr hx0
  rw [hker, Submodule.mem_bot] at hx_mem
  exact congrArg (fun w : EuclideanSpace ℝ r ↦ w.ofLp j) hx_mem

/-- Rank-equality corollary of `Matrix.stiefelQR_mem_stiefelMatrixSet`:
if `A.rank = Fintype.card r`, then `stiefelQR A ∈ stiefelMatrixSet n r`. -/
theorem stiefelQR_mem_stiefelMatrixSet_of_rank_eq_card {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] {A : Matrix n r ℝ} (hA : A.rank = Fintype.card r) :
    stiefelQR A ∈ stiefelMatrixSet n r :=
  stiefelQR_mem_stiefelMatrixSet (linearIndependent_cols_of_rank_eq_card hA)

/-- Rank-equality corollary of `Matrix.stiefelQRR_diag_pos`:
if `A.rank = Fintype.card r`, then `0 < stiefelQRR A j j` for every `j : r`. -/
theorem stiefelQRR_diag_pos_of_rank_eq_card {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] {A : Matrix n r ℝ} (hA : A.rank = Fintype.card r) (j : r) :
    0 < stiefelQRR A j j :=
  stiefelQRR_diag_pos (linearIndependent_cols_of_rank_eq_card hA) j

/-- Rank-equality corollary of `Matrix.stiefelQR_mul_stiefelQRR`:
if `A.rank = Fintype.card r`, then `stiefelQR A * stiefelQRR A = A`. -/
theorem stiefelQR_mul_stiefelQRR_of_rank_eq_card {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] {A : Matrix n r ℝ} (hA : A.rank = Fintype.card r) :
    stiefelQR A * stiefelQRR A = A :=
  stiefelQR_mul_stiefelQRR (linearIndependent_cols_of_rank_eq_card hA)

/-- Every matrix `X ∈ stiefelMatrixSet n r` is fixed by `Matrix.stiefelQR`. -/
theorem stiefelQR_self {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) : stiefelQR X = X := by
  let := linearLocallyFiniteOrderBot r
  let v : r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (X.col k)
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  have hinner : ∀ j k : r, ⟪v j, v k⟫ = if j = k then 1 else 0 := fun j k ↦ by
    have hij := congr_fun (congr_fun hXtX j) k
    rw [inner_toLp_col_eq]
    simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  have horth : ∀ j k : r, j < k → ⟪v j, v k⟫ = 0 := fun j k hjk ↦ by
    simp [hinner j k, ne_of_lt hjk]
  have hnorm : ∀ k : r, ‖v k‖ = 1 := fun k ↦ by
    have hsq : ‖v k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner k k]
      simp
    nlinarith [norm_nonneg (v k)]
  ext i j
  rw [stiefelQR_apply]
  change (InnerProductSpace.gramSchmidtNormed ℝ v j).ofLp i = X i j
  rw [InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero (horth · j) (hnorm j)]
  rfl

/-- Every matrix `X ∈ stiefelMatrixSet n r` satisfies `stiefelQRR X = 1`. -/
theorem stiefelQRR_self {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) : stiefelQRR X = 1 := by
  rw [stiefelQRR_def, stiefelQR_self hX,
    isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)]

end ThinQR

/-! ### 2. Global Boumal-type `(2, 4)` retraction bounds for QR retraction -/

section QRRetractionBounds

/-- For `X ∈ stiefelMatrixSet n r` and `Δ ∈ stiefelTangentSubspace X`, the columns of `X + Δ` are
linearly independent in `EuclideanSpace ℝ n`. -/
theorem linearIndependent_cols_add_of_mem_stiefelTangentSubspace {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] {X Δ : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    LinearIndependent ℝ (fun j : r ↦ (WithLp.toLp 2 ((X + Δ).col j) : EuclideanSpace ℝ n)) := by
  have hgram : (X + Δ)ᵀ * (X + Δ) = 1 + Δᵀ * Δ :=
    transpose_add_mul_add_of_mem_stiefelTangentSubspace hX hΔ
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hmul : (X + Δ) *ᵥ g = 0 := by
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) hg
    simpa [Matrix.mulVec, dotProduct, mul_add, mul_comm] using hi
  have hquad : dotProduct g (((X + Δ)ᵀ * (X + Δ)) *ᵥ g) = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, dotProduct_zero]
  rw [hgram, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hquad
  have hsum : (∑ k : r, (g k) ^ 2) + ∑ i : n, ((Δ *ᵥ g) i) ^ 2 = 0 := by
    simpa only [dotProduct, sq] using hquad
  have hsq0 : (g j) ^ 2 = 0 := by
    have h1 : (g j) ^ 2 ≤ ∑ k : r, (g k) ^ 2 :=
      Finset.single_le_sum (f := fun k : r ↦ (g k) ^ 2) (fun k _ ↦ sq_nonneg (g k))
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : n, ((Δ *ᵥ g) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ((Δ *ᵥ g) i)
    linarith [sq_nonneg (g j)]
  exact sq_eq_zero_iff.mp hsq0

/-- Feasibility of the QR retraction: for `X ∈ stiefelMatrixSet n r` and
`Δ ∈ stiefelTangentSubspace X`, `stiefelQR (X + Δ) ∈ stiefelMatrixSet n r`. -/
theorem stiefelQR_add_mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    stiefelQR (X + Δ) ∈ stiefelMatrixSet n r :=
  stiefelQR_mem_stiefelMatrixSet (linearIndependent_cols_add_of_mem_stiefelTangentSubspace hX hΔ)

private lemma transpose_stiefelQRR_mul_stiefelQRR {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] {X Δ : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    (stiefelQRR (X + Δ))ᵀ * stiefelQRR (X + Δ) = 1 + Δᵀ * Δ := by
  have hli := linearIndependent_cols_add_of_mem_stiefelTangentSubspace hX hΔ
  have hQ : (stiefelQR (X + Δ))ᵀ * stiefelQR (X + Δ) = 1 :=
    isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp (stiefelQR_mem_stiefelMatrixSet hli))
  have hQR : stiefelQR (X + Δ) * stiefelQRR (X + Δ) = X + Δ := stiefelQR_mul_stiefelQRR hli
  calc (stiefelQRR (X + Δ))ᵀ * stiefelQRR (X + Δ)
      = (stiefelQRR (X + Δ))ᵀ * (1 * stiefelQRR (X + Δ)) := by rw [Matrix.one_mul]
    _ = (stiefelQRR (X + Δ))ᵀ * (((stiefelQR (X + Δ))ᵀ * stiefelQR (X + Δ)) *
          stiefelQRR (X + Δ)) := by rw [hQ]
    _ = (stiefelQR (X + Δ) * stiefelQRR (X + Δ))ᵀ *
          (stiefelQR (X + Δ) * stiefelQRR (X + Δ)) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (X + Δ)ᵀ * (X + Δ) := by rw [hQR]
    _ = 1 + Δᵀ * Δ := transpose_add_mul_add_of_mem_stiefelTangentSubspace hX hΔ

private lemma exists_mulVec_stiefelQRR_eq_single {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] (A : Matrix n r ℝ) (hdiag : ∀ i : r, stiefelQRR A i i ≠ 0) (j : r) :
    ∃ v : r → ℝ, stiefelQRR A *ᵥ v = Pi.single j 1 ∧ v j = (stiefelQRR A j j)⁻¹ := by
  classical
  let R := stiefelQRR A
  let F : ∀ i : r, (∀ k : r, i < k → ℝ) → ℝ := fun i f ↦
    (R i i)⁻¹ * ((Pi.single j (1 : ℝ) : r → ℝ) i -
      ∑ k : r, if h : i < k then R i k * f k h else 0)
  let v : r → ℝ := wellFounded_gt.fix F
  have hv_eq : ∀ i : r,
      v i = (R i i)⁻¹ * ((Pi.single j (1 : ℝ) : r → ℝ) i -
        ∑ k : r, if i < k then R i k * v k else 0) := by
    intro i
    change wellFounded_gt.fix F i = _
    rw [wellFounded_gt.fix_eq F i]
    rfl
  have hmul : R *ᵥ v = Pi.single j 1 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ k : r, R i k * v k =
        (∑ k : r, if k = i then R i i * v i else 0) +
          ∑ k : r, (if i < k then R i k * v k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases lt_trichotomy k i with hki | rfl | hik
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_lt hki h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hki h)), zero_add]
        exact mul_eq_zero_of_left (stiefelQRR_eq_zero_of_lt A hki) (v k)
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_gt hik h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hik)), zero_add]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ i))),
      hv_eq i, mul_inv_cancel_left₀ (hdiag i), sub_add_cancel]
  have hv_gt : ∀ i : r, j < i → v i = 0 := by
    intro i
    refine wellFounded_gt.induction (C := fun x ↦ j < x → v x = 0) i ?_
    intro i ih hji
    rw [hv_eq i]
    have hsingle : (Pi.single j (1 : ℝ) : r → ℝ) i = 0 := Pi.single_eq_of_ne (ne_of_gt hji) 1
    have hsum : ∑ k : r, (if i < k then R i k * v k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hik
      · rw [ih k hik (hji.trans hik), mul_zero]
      · rfl
    rw [hsingle, hsum, sub_zero, mul_zero]
  have hvj : v j = (R j j)⁻¹ := by
    rw [hv_eq j]
    have hsum : ∑ k : r, (if j < k then R j k * v k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hjk
      · rw [hv_gt k hjk, mul_zero]
      · rfl
    simp [hsum]
  exact ⟨v, hmul, hvj⟩

private lemma stiefelQRR_sub_one_sq_identity {n r : Type*} [Fintype n] [Fintype r]
    [LinearOrder r] {X Δ : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    let E : Matrix r r ℝ := stiefelQRR (X + Δ) - 1
    E + Eᵀ + Eᵀ * E = Δᵀ * Δ := by
  intro E
  have hR_eq : stiefelQRR (X + Δ) = 1 + E := (add_sub_cancel 1 _).symm
  have h1 : (1 + E)ᵀ * (1 + E) = 1 + Δᵀ * Δ := by
    simpa only [← hR_eq] using transpose_stiefelQRR_mul_stiefelQRR hX hΔ
  rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one] at h1
  have h2 : 1 + (E + Eᵀ + Eᵀ * E) = 1 + Δᵀ * Δ := by
    calc 1 + (E + Eᵀ + Eᵀ * E) = 1 + E + (Eᵀ + Eᵀ * E) := by abel
      _ = 1 + Δᵀ * Δ := h1
  exact add_left_cancel h2

/-- Diagonal lower bound for the QR retraction: for `X ∈ stiefelMatrixSet n r` and
`Δ ∈ stiefelTangentSubspace X`, every diagonal entry of `stiefelQRR (X + Δ)` satisfies
`1 ≤ stiefelQRR (X + Δ) j j`. -/
theorem one_le_stiefelQRR_diag_add {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X)
    (j : r) :
    1 ≤ stiefelQRR (X + Δ) j j := by
  -- Step 1: Solve `R *ᵥ v = e_j` with `v j = (R j j)⁻¹` via back-substitution.
  have hli := linearIndependent_cols_add_of_mem_stiefelTangentSubspace hX hΔ
  have hpos : 0 < stiefelQRR (X + Δ) j j := stiefelQRR_diag_pos hli j
  obtain ⟨v, hRv, hvj⟩ := exists_mulVec_stiefelQRR_eq_single (X + Δ)
    (fun i ↦ (stiefelQRR_diag_pos hli i).ne') j
  -- Step 2: Compare `‖R *ᵥ v‖² = 1` with `vᵀ (I + Δᵀ Δ) v = ‖v‖² + ‖Δ v‖² ≥ (R j j)⁻²`.
  have hnorm_Rv : dotProduct (stiefelQRR (X + Δ) *ᵥ v) (stiefelQRR (X + Δ) *ᵥ v) = 1 := by
    rw [hRv]
    simp [dotProduct, Pi.single_apply]
  have hquad : dotProduct (stiefelQRR (X + Δ) *ᵥ v) (stiefelQRR (X + Δ) *ᵥ v) =
      (∑ k : r, (v k) ^ 2) + ∑ i : n, ((Δ *ᵥ v) i) ^ 2 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      transpose_stiefelQRR_mul_stiefelQRR hX hΔ, Matrix.add_mulVec, Matrix.one_mulVec,
      add_dotProduct, ← Matrix.mulVec_mulVec v Δᵀ Δ, dotProduct_comm (Δᵀ *ᵥ (Δ *ᵥ v)) v,
      dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, sq]
  have hinv_sq : ((stiefelQRR (X + Δ) j j)⁻¹) ^ 2 ≤ 1 := by
    have h1 : (v j) ^ 2 ≤ ∑ k : r, (v k) ^ 2 :=
      Finset.single_le_sum (f := fun k : r ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg (v k))
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : n, ((Δ *ᵥ v) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ((Δ *ᵥ v) i)
    rw [← hvj]
    linarith
  have hinv_le : (stiefelQRR (X + Δ) j j)⁻¹ ≤ 1 := by
    nlinarith [inv_pos.mpr hpos]
  simpa only [inv_inv, inv_one] using inv_anti₀ (inv_pos.mpr hpos) hinv_le

/-- Frobenius norm bound on `1 - stiefelQRR (X + Δ)` for `X ∈ stiefelMatrixSet n r` and
`Δ ∈ stiefelTangentSubspace X`: `‖(1 : Matrix r r ℝ) - stiefelQRR (X + Δ)‖ ≤ ‖Δ‖`. -/
theorem norm_one_sub_stiefelQRR_add_le {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    ‖(1 : Matrix r r ℝ) - stiefelQRR (X + Δ)‖ ≤ ‖Δ‖ := by
  let R := stiefelQRR (X + Δ)
  let E : Matrix r r ℝ := R - 1
  have hquad : E + Eᵀ + Eᵀ * E = Δᵀ * Δ := stiefelQRR_sub_one_sq_identity hX hΔ
  have htr : 2 * E.trace + ‖E‖ ^ 2 = ‖Δ‖ ^ 2 := by
    have hcongr := congrArg Matrix.trace hquad
    have hE : (Eᵀ * E).trace = ‖E‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, ← conjTranspose_eq_transpose_of_trivial]
      exact (frobenius_norm_sq_eq_trace E).symm
    have hΔ' : (Δᵀ * Δ).trace = ‖Δ‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, ← conjTranspose_eq_transpose_of_trivial]
      exact (frobenius_norm_sq_eq_trace Δ).symm
    rw [trace_add, trace_add, trace_transpose, hE, hΔ'] at hcongr
    linarith
  have htr_nn : 0 ≤ E.trace := by
    rw [trace]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    change 0 ≤ R j j - (1 : Matrix r r ℝ) j j
    rw [Matrix.one_apply_eq]
    linarith [one_le_stiefelQRR_diag_add hX hΔ j]
  have hnorm_sq : ‖E‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by linarith
  have hnorm_le : ‖E‖ ≤ ‖Δ‖ := (sq_le_sq₀ (norm_nonneg E) (norm_nonneg Δ)).mp hnorm_sq
  simpa only [E, norm_sub_rev] using hnorm_le

private lemma norm_stiefelQR_add_sub_add_eq {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    ‖stiefelQR (X + Δ) - (X + Δ)‖ = ‖(1 : Matrix r r ℝ) - stiefelQRR (X + Δ)‖ := by
  classical
  have hli := linearIndependent_cols_add_of_mem_stiefelTangentSubspace hX hΔ
  have hQ : stiefelQR (X + Δ) ∈ stiefelMatrixSet n r := stiefelQR_mem_stiefelMatrixSet hli
  have hQR : stiefelQR (X + Δ) * stiefelQRR (X + Δ) = X + Δ := stiefelQR_mul_stiefelQRR hli
  have hdiff : stiefelQR (X + Δ) - (X + Δ) =
      stiefelQR (X + Δ) * ((1 : Matrix r r ℝ) - stiefelQRR (X + Δ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQR]
  rw [hdiff, (mem_stiefelMatrixSet_iff.mp hQ).frobenius_norm_mul_left_eq]

private lemma norm_le_norm_add_transpose_of_upper {r : Type*} [Fintype r] [LinearOrder r]
    {E : Matrix r r ℝ} (hE : ∀ i j : r, j < i → E i j = 0) :
    ‖E‖ ≤ ‖E + Eᵀ‖ := by
  have hinner : 0 ≤ ⟪E, Eᵀ⟫ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, trace]
    simp_rw [Matrix.diag_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hE j i hij, zero_mul]
    · exact mul_self_nonneg (E i i)
    · rw [hE i j hji, mul_zero]
  have hsq : ‖E‖ ^ 2 ≤ ‖E + Eᵀ‖ ^ 2 := by
    rw [norm_add_sq_real, Matrix.frobenius_norm_transpose]
    linarith [sq_nonneg ‖E‖]
  exact (sq_le_sq₀ (norm_nonneg E) (norm_nonneg (E + Eᵀ))).mp hsq

/-- **Second-order QR retraction bound on the Stiefel manifold**:
for `X ∈ stiefelMatrixSet n r` and `Δ ∈ stiefelTangentSubspace X`,
`‖stiefelQR (X + Δ) - (X + Δ)‖ ≤ 2 * ‖Δ‖ ^ 2`. -/
theorem norm_stiefelQR_add_sub_add_le {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    ‖stiefelQR (X + Δ) - (X + Δ)‖ ≤ 2 * ‖Δ‖ ^ 2 := by
  let R := stiefelQRR (X + Δ)
  let E : Matrix r r ℝ := R - 1
  rw [norm_stiefelQR_add_sub_add_eq hX hΔ, norm_sub_rev]
  change ‖E‖ ≤ 2 * ‖Δ‖ ^ 2
  have hE_le : ‖E‖ ≤ ‖Δ‖ := by
    simpa only [E, norm_sub_rev] using norm_one_sub_stiefelQRR_add_le hX hΔ
  by_cases hhalf : 1 / 2 ≤ ‖Δ‖
  · -- Step 1: When `1 / 2 ≤ ‖Δ‖`, the first-order bound `‖E‖ ≤ ‖Δ‖` yields `‖E‖ ≤ 2 * ‖Δ‖²`.
    calc ‖E‖ ≤ ‖Δ‖ := hE_le
      _ = 1 * ‖Δ‖ := (one_mul _).symm
      _ ≤ (2 * ‖Δ‖) * ‖Δ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Δ)
      _ = 2 * ‖Δ‖ ^ 2 := by ring
  · -- Step 2: When `‖Δ‖ < 1 / 2`, upper triangularity gives `‖E‖ ≤ ‖E + Eᵀ‖ ≤ ‖Δ‖² + ‖E‖²`.
    have hlt : ‖Δ‖ < 1 / 2 := lt_of_not_ge hhalf
    have hE_upper : ∀ i j : r, j < i → E i j = 0 := fun i j hij ↦ by
      change R i j - (1 : Matrix r r ℝ) i j = 0
      dsimp only [R]
      rw [stiefelQRR_eq_zero_of_lt (X + Δ) hij, Matrix.one_apply_ne (ne_of_gt hij), sub_zero]
    have hE_tri : ‖E‖ ≤ ‖E + Eᵀ‖ := norm_le_norm_add_transpose_of_upper hE_upper
    have hquad : E + Eᵀ = Δᵀ * Δ - Eᵀ * E :=
      eq_sub_of_add_eq (stiefelQRR_sub_one_sq_identity hX hΔ)
    have hmul_bnd : ‖E + Eᵀ‖ ≤ ‖Δ‖ ^ 2 + ‖E‖ ^ 2 := by
      rw [hquad]
      calc ‖Δᵀ * Δ - Eᵀ * E‖
          ≤ ‖Δᵀ * Δ‖ + ‖Eᵀ * E‖ := norm_sub_le _ _
        _ ≤ ‖Δᵀ‖ * ‖Δ‖ + ‖Eᵀ‖ * ‖E‖ :=
            add_le_add (Matrix.frobenius_norm_mul Δᵀ Δ) (Matrix.frobenius_norm_mul Eᵀ E)
        _ = ‖Δ‖ ^ 2 + ‖E‖ ^ 2 := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose, sq, sq]
    have hE_half : ‖E‖ ≤ 1 / 2 := hE_le.trans hlt.le
    have hE_sq : ‖E‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖E‖ := by
      calc ‖E‖ ^ 2 = ‖E‖ * ‖E‖ := sq ‖E‖
        _ ≤ (1 / 2 : ℝ) * ‖E‖ := mul_le_mul_of_nonneg_right hE_half (norm_nonneg E)
    linarith

/-- **First-order QR retraction bound on the Stiefel manifold**:
for `X ∈ stiefelMatrixSet n r` and `Δ ∈ stiefelTangentSubspace X`,
`‖stiefelQR (X + Δ) - X‖ ≤ 2 * ‖Δ‖`. -/
theorem norm_stiefelQR_add_sub_le {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r]
    {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (hΔ : Δ ∈ stiefelTangentSubspace X) :
    ‖stiefelQR (X + Δ) - X‖ ≤ 2 * ‖Δ‖ := by
  have h1 : ‖(1 : Matrix r r ℝ) - stiefelQRR (X + Δ)‖ ≤ ‖Δ‖ :=
    norm_one_sub_stiefelQRR_add_le hX hΔ
  have h2 : ‖stiefelQR (X + Δ) - X‖ ≤ ‖stiefelQR (X + Δ) - (X + Δ)‖ + ‖Δ‖ := by
    have hvec : stiefelQR (X + Δ) - X = (stiefelQR (X + Δ) - (X + Δ)) + Δ := by abel
    rw [hvec]
    exact norm_add_le _ _
  rw [norm_stiefelQR_add_sub_add_eq hX hΔ] at h2
  linarith

/-- The QR retraction `fun X Δ ↦ stiefelQR (X + Δ)` satisfies
`Matrix.HasStiefelRetractionBounds` with global constants `(k₁, k₂) = (2, 4)`. -/
theorem hasStiefelRetractionBounds_qr {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r] :
    HasStiefelRetractionBounds (fun X Δ : Matrix n r ℝ ↦ stiefelQR (X + Δ)) 2 4 := by
  refine ⟨by norm_num, by norm_num,
    fun X hX Δ hΔ ↦ stiefelQR_add_mem_stiefelMatrixSet hX hΔ,
    fun X hX Δ hΔ ↦ norm_stiefelQR_add_sub_le hX hΔ,
    fun X hX Δ hΔ ↦ ?_⟩
  simpa only [sub_sub, show (1 / 2 : ℝ) * 4 = 2 by norm_num] using
    norm_stiefelQR_add_sub_add_le hX hΔ

/-- The QR retraction `fun X Δ ↦ stiefelQR (X + Δ)` is a Stiefel retraction
(`Matrix.IsStiefelRetraction`). -/
theorem isStiefelRetraction_qr {n r : Type*} [Fintype n] [Fintype r] [LinearOrder r] :
    IsStiefelRetraction (fun X Δ : Matrix n r ℝ ↦ stiefelQR (X + Δ)) :=
  hasStiefelRetractionBounds_qr.isStiefelRetraction

end QRRetractionBounds

/-! ### 3. Nontrivial `Fin 3 × Fin 2` witness separating QR and polar retractions -/

section Witness

private noncomputable def witnessA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 5 / 12
    | 0, 1 => 17 / 48
    | 1, 0 => 7 / 6
    | 1, 1 => 7 / 24
    | 2, 0 => -1 / 6
    | 2, 1 => -31 / 24

private noncomputable def witnessQ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1 / 3
    | 0, 1 => 2 / 15
    | 1, 0 => 14 / 15
    | 1, 1 => -14 / 75
    | 2, 0 => -2 / 15
    | 2, 1 => -73 / 75

private lemma stiefelQR_witness_eval : stiefelQR witnessA = witnessQ := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦ WithLp.toLp 2 (witnessA.col k)
  have hv0_norm : ‖v 0‖ = 5 / 4 := by
    have hsq : ‖v 0‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v, witnessA]
      norm_num
    nlinarith [norm_nonneg (v 0)]
  have hg0 : InnerProductSpace.gramSchmidt ℝ v 0 = v 0 := by
    rw [InnerProductSpace.gramSchmidt_def]
    have hIio : Finset.Iio (0 : Fin 2) = ∅ := by decide
    simp [hIio]
  have hu0 : InnerProductSpace.gramSchmidtNormed ℝ v 0 = (4 / 5 : ℝ) • v 0 := by
    rw [InnerProductSpace.gramSchmidtNormed, hg0, hv0_norm]
    norm_num
  have hinner01 : ⟪InnerProductSpace.gramSchmidt ℝ v 0, v 1⟫ = 45 / 64 := by
    rw [hg0, PiLp.inner_apply, Fin.sum_univ_three]
    simp [v, witnessA]
    norm_num
  have hg1 : InnerProductSpace.gramSchmidt ℝ v 1 = v 1 - (9 / 20 : ℝ) • v 0 := by
    rw [InnerProductSpace.gramSchmidt_def'' ℝ v 1]
    have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [hIio, Finset.sum_singleton, hinner01, hg0, hv0_norm]
    norm_num
  have hg1_norm : ‖InnerProductSpace.gramSchmidt ℝ v 1‖ = 5 / 4 := by
    have hsq : ‖InnerProductSpace.gramSchmidt ℝ v 1‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
      rw [hg1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v, witnessA, Function.swap]
      norm_num
    nlinarith [norm_nonneg (InnerProductSpace.gramSchmidt ℝ v 1)]
  have hu1 : InnerProductSpace.gramSchmidtNormed ℝ v 1 =
      (4 / 5 : ℝ) • (v 1 - (9 / 20 : ℝ) • v 0) := by
    rw [InnerProductSpace.gramSchmidtNormed, hg1_norm, hg1]
    norm_num
  ext i j
  rw [stiefelQR_apply]
  change (InnerProductSpace.gramSchmidtNormed ℝ v j).ofLp i = witnessQ i j
  fin_cases j <;> dsimp
  · rw [hu0]
    fin_cases i <;> dsimp <;> simp [v, witnessA, witnessQ] <;> norm_num
  · rw [hu1]
    fin_cases i <;> dsimp <;> simp [v, witnessA, witnessQ] <;> norm_num

/-- Non-diagonal `Fin 3 × Fin 2` non-degenerate witness showing that the QR retraction and polar
retraction genuinely differ for `r ≥ 2`, while both Stiefel feasibility and the global `(2, 4)`
retraction bounds hold. -/
theorem stiefelQR_witness_fin3_fin2 :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun
      | 0, 0 => 2 / 3
      | 0, 1 => 2 / 3
      | 1, 0 => 2 / 3
      | 1, 1 => -1 / 3
      | 2, 0 => 1 / 3
      | 2, 1 => -2 / 3
    let Δ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun
      | 0, 0 => -1 / 4
      | 0, 1 => -5 / 16
      | 1, 0 => 1 / 2
      | 1, 1 => 5 / 8
      | 2, 0 => -1 / 2
      | 2, 1 => -5 / 8
    X ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      (∀ i j, X i j ≠ 0) ∧
      Δ ≠ 0 ∧
      Δ ∈ stiefelTangentSubspace X ∧
      stiefelQR (X + Δ) ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      stiefelQR (X + Δ) ≠ stiefelPolarFactor (X + Δ) ∧
      HasStiefelRetractionBounds (fun A D : Matrix (Fin 3) (Fin 2) ℝ ↦
        stiefelQR (A + D)) 2 4 ∧
      IsStiefelRetraction (fun A D : Matrix (Fin 3) (Fin 2) ℝ ↦
        stiefelQR (A + D)) := by
  intro X Δ
  -- Step 1: Verify `X ∈ stiefelMatrixSet (Fin 3) (Fin 2)` with nonzero entries and `Δ ≠ 0` tangent.
  have hX : X ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hX_nonzero : ∀ i j, X i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Δ] at h00
  have hΔ : Δ ∈ stiefelTangentSubspace X := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [X, Δ, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  -- Step 2: Evaluate `stiefelQR (X + Δ)` explicitly and verify Stiefel membership.
  have hQR_mem : stiefelQR (X + Δ) ∈ stiefelMatrixSet (Fin 3) (Fin 2) :=
    stiefelQR_add_mem_stiefelMatrixSet hX hΔ
  have hadd_eq : X + Δ = witnessA := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [X, Δ, witnessA] <;> norm_num
  have hQR_eq : stiefelQR (X + Δ) = witnessQ := by
    rw [hadd_eq]
    exact stiefelQR_witness_eval
  -- Step 3: Separate `stiefelQR (X + Δ)` from `stiefelPolarFactor (X + Δ)` using `Y`.
  have hne_polar : stiefelQR (X + Δ) ≠ stiefelPolarFactor (X + Δ) := by
    intro heq
    let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun
      | 0, 0 => 17 / 195
      | 0, 1 => 398 / 975
      | 1, 0 => 194 / 195
      | 1, 1 => 11 / 975
      | 2, 0 => 2 / 39
      | 2, 1 => -178 / 195
    have hY : Y ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
      rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp <;>
        simp [Y, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
    have hproj : stiefelQR (X + Δ) ∈
        NormedSpace.metricProjSet (stiefelMatrixSet (Fin 3) (Fin 2)) (X + Δ) := by
      rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hX hΔ, Set.mem_singleton_iff]
      exact heq
    have hdist_le : dist (X + Δ) (stiefelQR (X + Δ)) ≤ dist (X + Δ) Y :=
      ((NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨Y, hY⟩).mp hproj).2 Y hY
    have hnorm_le : ‖(X + Δ) - stiefelQR (X + Δ)‖ ^ 2 ≤ ‖(X + Δ) - Y‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg hdist_le 2
    have hQR_dist : ‖(X + Δ) - stiefelQR (X + Δ)‖ ^ 2 = 113 / 256 := by
      rw [hQR_eq, hadd_eq]
      trans ((witnessA - witnessQ) * (witnessA - witnessQ)ᴴ).trace
      · exact frobenius_norm_sq_eq_trace _
      · simp [witnessA, witnessQ, conjTranspose_eq_transpose_of_trivial, Matrix.trace,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Function.swap]
        norm_num
    have hY_dist : ‖(X + Δ) - Y‖ ^ 2 = 88829 / 216320 := by
      rw [hadd_eq]
      trans ((witnessA - Y) * (witnessA - Y)ᴴ).trace
      · exact frobenius_norm_sq_eq_trace _
      · simp [witnessA, Y, conjTranspose_eq_transpose_of_trivial, Matrix.trace, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_three, Function.swap]
        norm_num
    linarith
  exact ⟨hX, hX_nonzero, hΔ_ne, hΔ, hQR_mem, hne_polar, hasStiefelRetractionBounds_qr,
    isStiefelRetraction_qr⟩

end Witness

end Matrix

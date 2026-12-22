/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Centrosymmetric Matrix Inverses, Block Decoupling, and Good's Formula

This module develops inversion and block-diagonalization theory for centrosymmetric matrices
`Matrix.IsCentrosymmetric`, extending `PaperLib.LinearAlgebra.Matrix.Centrosymmetric`:

1. **General adjugate, inverse, and equivariant action**:
   over any commutative ring `[CommRing R]`, centrosymmetry is preserved by `Matrix.adjugate`
   (`Matrix.isCentrosymmetric_adjugate`) and by the matrix inverse `M⁻¹`
   (`Matrix.isCentrosymmetric_inv`), without invertibility or parity restrictions. Over any
   semiring, centrosymmetric matrices commute with the reversal action on vectors
   (`Matrix.IsCentrosymmetric.mulVec_reversal`).
2. **Good's symmetric-pair block representation**:
   the parametrization `Matrix.goodBlockMatrix B C` assembling
   `evenBlockMatrix B (C * J_m) (J_m * C) (J_m * B * J_m)` is closed under addition, scalar
   multiplication, identity, and matrix multiplication
   (`Matrix.goodBlockMatrix_mul`, corresponding to `(B₁ B₂ + C₁ C₂, B₁ C₂ + C₁ B₂)`),
   characterizes all even-dimensional centrosymmetric matrices
   (`Matrix.isCentrosymmetric_iff_exists_goodBlockMatrix`), satisfies Aitken's determinant formula
   `(goodBlockMatrix B C).det = (B + C).det * (B - C).det`, and yields the characteristic-free
   unit characterization `IsUnit (goodBlockMatrix B C) ↔ IsUnit (B + C) ∧ IsUnit (B - C)`.
3. **Hadamard-reversal block decoupling and Good's inverse formula**:
   the symmetric orthogonal-type block matrix `Matrix.centroBlockOrth m R` conjugates
   `goodBlockMatrix B C` to the block-diagonal matrix `evenBlockMatrix (B + C) 0 0 (B - C)`
   whenever `2` is invertible (`Matrix.goodBlockMatrix_eq_conj_evenBlockMatrix_diag`), yields
   Good's explicit inverse formula (`Matrix.inv_goodBlockMatrix` and
   `Matrix.inv_goodBlockMatrix_field`), and decouples the `2m × 2m` linear system `A *ᵥ x = b`
   into two independent `m × m` systems in `B + C` and `B - C`
   (`Matrix.goodBlockMatrix_mulVec_iff`).
4. **Non-vacuity and sharpness witnesses**:
   explicit `4 × 4` Good inversion witness over `ℚ`, characteristic-`2` unit witness over
   `ZMod 2`, and singular-difference counterexample over `ℚ` showing necessity of both
   `IsUnit (B + C)` and `IsUnit (B - C)`.

## Main declarations

* `Matrix.isCentrosymmetric_adjugate`, `Matrix.isCentrosymmetric_inv`,
  `Matrix.IsCentrosymmetric.mulVec_reversal`: adjugate/inverse closure and reversal equivariance.
* `Matrix.goodBlockMatrix`, `Matrix.goodBlockMatrix_mul`,
  `Matrix.isCentrosymmetric_iff_exists_goodBlockMatrix`, `Matrix.goodBlockMatrix_det`,
  `Matrix.isUnit_goodBlockMatrix_iff`: Good's symmetric-pair block representation, algebra,
  determinant factorization, and unit equivalence.
* `Matrix.centroBlockOrth`, `Matrix.goodBlockMatrix_mul_centroBlockOrth`,
  `Matrix.inv_goodBlockMatrix`, `Matrix.inv_goodBlockMatrix_field`,
  `Matrix.goodBlockMatrix_mulVec_iff`: block decoupling, Good's explicit inverse formula, and
  half-size linear-system equivalence.
* `Matrix.inv_goodBlockMatrix_fin_four_rat_witness`,
  `Matrix.isUnit_goodBlockMatrix_zmod_two_witness`,
  `Matrix.not_isUnit_goodBlockMatrix_of_sub_singular_witness`: concrete non-vacuity and sharpness
  witnesses.

## References

* T. Thuillier, *Meshing method to build a centrosymmetric matrix to solve partial differential
  equations on an irreducible domain including a planar symmetry*, arXiv:2503.08227 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (reversal reversal_mulVec reversal_mul_apply mul_reversal_apply
  reversal_mul_self reversal_transpose)

/-! ### 1. General adjugate, inverse, and reversal-equivariant action -/

section GeneralInverse

variable {n : ℕ}

/-- Over any semiring, a centrosymmetric matrix commutes with the reversal action `reversal n R *ᵥ`
on column vectors. -/
theorem IsCentrosymmetric.mulVec_reversal {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsCentrosymmetric) (x : Fin n → R) :
    M *ᵥ (reversal n R *ᵥ x) = reversal n R *ᵥ (M *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (isCentrosymmetric_iff_mul_reversal M).mp hM]

/-- Over any semiring, applying a centrosymmetric matrix to a reversed vector reverses the
output vector: `M *ᵥ (x ∘ Fin.rev) = (M *ᵥ x) ∘ Fin.rev`. -/
theorem IsCentrosymmetric.mulVec_comp_rev {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsCentrosymmetric) (x : Fin n → R) :
    M *ᵥ (x ∘ Fin.rev) = (M *ᵥ x) ∘ Fin.rev := by
  rw [← reversal_mulVec, hM.mulVec_reversal x, reversal_mulVec]

/-- Over any commutative ring, the adjugate of a centrosymmetric matrix is centrosymmetric. -/
theorem isCentrosymmetric_adjugate {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) : M.adjugate.IsCentrosymmetric := by
  rw [isCentrosymmetric_iff_submatrix_rev]
  have hsub : M.submatrix Fin.rev Fin.rev = M :=
    (isCentrosymmetric_iff_submatrix_rev M).mp hM
  change M.adjugate.submatrix (Fin.revPerm : Fin n ≃ Fin n) Fin.revPerm = M.adjugate
  rw [← adjugate_submatrix_equiv_self Fin.revPerm M]
  exact congrArg Matrix.adjugate hsub

/-- Over any commutative ring, the inverse `M⁻¹` of a centrosymmetric matrix is
centrosymmetric. -/
theorem isCentrosymmetric_inv {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) : M⁻¹.IsCentrosymmetric := by
  rw [Matrix.inv_def]
  exact (isCentrosymmetric_adjugate hM).smul _

end GeneralInverse

/-! ### 2. Good's symmetric-pair block representation and algebra -/

section GoodBlock

/-- Good's symmetric-pair block parametrization of a `2m × 2m` centrosymmetric matrix:
`evenBlockMatrix B (C * J_m) (J_m * C) (J_m * B * J_m)`. -/
@[expose] def goodBlockMatrix {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  evenBlockMatrix B (C * reversal m R) (reversal m R * C) (reversal m R * B * reversal m R)

/-- Definitional expansion of `Matrix.goodBlockMatrix`. -/
theorem goodBlockMatrix_def {m : ℕ} {R : Type*} [Semiring R] (B C : Matrix (Fin m) (Fin m) R) :
    goodBlockMatrix B C =
      evenBlockMatrix B (C * reversal m R) (reversal m R * C) (reversal m R * B * reversal m R) :=
  rfl

/-- Top-left block entry of `Matrix.goodBlockMatrix`. -/
@[simp]
theorem goodBlockMatrix_apply_inl_inl {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    goodBlockMatrix B C (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inl j)) =
      B i j := by
  rw [goodBlockMatrix_def, evenBlockMatrix_apply_inl_inl]

/-- Top-right block entry of `Matrix.goodBlockMatrix`. -/
@[simp]
theorem goodBlockMatrix_apply_inl_inr {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    goodBlockMatrix B C (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inr j)) =
      C i j.rev := by
  rw [goodBlockMatrix_def, evenBlockMatrix_apply_inl_inr, mul_reversal_apply]

/-- Bottom-left block entry of `Matrix.goodBlockMatrix`. -/
@[simp]
theorem goodBlockMatrix_apply_inr_inl {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    goodBlockMatrix B C (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inl j)) =
      C i.rev j := by
  rw [goodBlockMatrix_def, evenBlockMatrix_apply_inr_inl, reversal_mul_apply]

/-- Bottom-right block entry of `Matrix.goodBlockMatrix`. -/
@[simp]
theorem goodBlockMatrix_apply_inr_inr {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    goodBlockMatrix B C (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inr j)) =
      B i.rev j.rev := by
  rw [goodBlockMatrix_def, evenBlockMatrix_apply_inr_inr, mul_reversal_apply, reversal_mul_apply]

/-- Every `Matrix.goodBlockMatrix B C` is centrosymmetric. -/
@[simp]
theorem isCentrosymmetric_goodBlockMatrix {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) : (goodBlockMatrix B C).IsCentrosymmetric := by
  rw [goodBlockMatrix_def, isCentrosymmetric_evenBlockMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (reversal m R * C), reversal_mul_self,
      Matrix.mul_one]

/-- Zero as a `Matrix.goodBlockMatrix`. -/
@[simp]
theorem goodBlockMatrix_zero {m : ℕ} {R : Type*} [Semiring R] :
    goodBlockMatrix (0 : Matrix (Fin m) (Fin m) R) 0 = 0 := by
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp

/-- Identity matrix as `Matrix.goodBlockMatrix 1 0`. -/
@[simp]
theorem goodBlockMatrix_one {m : ℕ} {R : Type*} [Semiring R] :
    goodBlockMatrix (1 : Matrix (Fin m) (Fin m) R) 0 = 1 := by
  rw [goodBlockMatrix_def, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
    reversal_mul_self, evenBlockMatrix_one]

/-- Addition of `Matrix.goodBlockMatrix`. -/
theorem goodBlockMatrix_add {m : ℕ} {R : Type*} [Semiring R]
    (B₁ C₁ B₂ C₂ : Matrix (Fin m) (Fin m) R) :
    goodBlockMatrix B₁ C₁ + goodBlockMatrix B₂ C₂ =
      goodBlockMatrix (B₁ + B₂) (C₁ + C₂) := by
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp

/-- Scalar multiplication of `Matrix.goodBlockMatrix`. -/
theorem goodBlockMatrix_smul {m : ℕ} {R S : Type*} [Semiring R] [SMul S R]
    (c : S) (B C : Matrix (Fin m) (Fin m) R) :
    c • goodBlockMatrix B C = goodBlockMatrix (c • B) (c • C) := by
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp

/-- Multiplication law for `Matrix.goodBlockMatrix`:
`(B₁, C₁) * (B₂, C₂) = (B₁ * B₂ + C₁ * C₂, B₁ * C₂ + C₁ * B₂)`. -/
theorem goodBlockMatrix_mul {m : ℕ} {R : Type*} [Semiring R]
    (B₁ C₁ B₂ C₂ : Matrix (Fin m) (Fin m) R) :
    goodBlockMatrix B₁ C₁ * goodBlockMatrix B₂ C₂ =
      goodBlockMatrix (B₁ * B₂ + C₁ * C₂) (B₁ * C₂ + C₁ * B₂) := by
  let J : Matrix (Fin m) (Fin m) R := reversal m R
  have hJ : J * J = 1 := reversal_mul_self m R
  rw [goodBlockMatrix_def, goodBlockMatrix_def, goodBlockMatrix_def, evenBlockMatrix_mul]
  congr 1
  · rw [Matrix.mul_assoc C₁ J (J * C₂), ← Matrix.mul_assoc J J C₂, hJ, Matrix.one_mul]
  · calc B₁ * (C₂ * J) + C₁ * J * (J * B₂ * J)
        = B₁ * C₂ * J + C₁ * (J * J) * B₂ * J := by simp only [Matrix.mul_assoc]
      _ = B₁ * C₂ * J + C₁ * B₂ * J := by rw [hJ, Matrix.mul_one]
      _ = (B₁ * C₂ + C₁ * B₂) * J := by rw [Matrix.add_mul]
  · calc J * C₁ * B₂ + J * B₁ * J * (J * C₂)
        = J * (C₁ * B₂) + J * B₁ * (J * J) * C₂ := by simp only [Matrix.mul_assoc]
      _ = J * (C₁ * B₂) + J * (B₁ * C₂) := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc]
      _ = J * (B₁ * C₂ + C₁ * B₂) := by rw [← Matrix.mul_add, add_comm (C₁ * B₂)]
  · calc J * C₁ * (C₂ * J) + J * B₁ * J * (J * B₂ * J)
        = J * (C₁ * C₂) * J + J * (B₁ * (J * J) * B₂) * J := by
          simp only [Matrix.mul_assoc]
      _ = J * (C₁ * C₂) * J + J * (B₁ * B₂) * J := by rw [hJ, Matrix.mul_one]
      _ = J * (B₁ * B₂ + C₁ * C₂) * J := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, add_comm (C₁ * C₂)]

/-- Explicit recovery of a `2m × 2m` centrosymmetric matrix in `Matrix.goodBlockMatrix` form. -/
theorem goodBlockMatrix_toBlocks {m : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsCentrosymmetric) :
    let N := M.submatrix (evenBlockEquiv m) (evenBlockEquiv m)
    M = goodBlockMatrix N.toBlocks₁₁ (N.toBlocks₁₂ * reversal m R) := by
  intro N
  have hMeq := evenBlockMatrix_toBlocks M
  have hN :
      (evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂).IsCentrosymmetric :=
    hMeq ▸ hM
  obtain ⟨h1, h2⟩ := (isCentrosymmetric_evenBlockMatrix_iff _ _ _ _).mp hN
  have hJ : reversal m R * reversal m R = 1 := reversal_mul_self m R
  have h12 : N.toBlocks₁₂ * reversal m R * reversal m R = N.toBlocks₁₂ := by
    rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have h21 : reversal m R * (N.toBlocks₁₂ * reversal m R) = N.toBlocks₂₁ := by
    rw [← Matrix.mul_assoc, ← h2]
  have h22 : reversal m R * N.toBlocks₁₁ * reversal m R = N.toBlocks₂₂ := by
    rw [h1, Matrix.mul_assoc, hJ, Matrix.mul_one]
  rw [goodBlockMatrix_def, h12, h21, h22]
  exact hMeq

/-- A `2m × 2m` matrix over any semiring is centrosymmetric iff it is of the form
`Matrix.goodBlockMatrix B C` for some `m × m` blocks `B, C`. -/
theorem isCentrosymmetric_iff_exists_goodBlockMatrix {m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    M.IsCentrosymmetric ↔ ∃ B C : Matrix (Fin m) (Fin m) R, M = goodBlockMatrix B C := by
  constructor
  · intro hM
    let N := M.submatrix (evenBlockEquiv m) (evenBlockEquiv m)
    exact ⟨N.toBlocks₁₁, N.toBlocks₁₂ * reversal m R, goodBlockMatrix_toBlocks hM⟩
  · rintro ⟨B, C, rfl⟩
    exact isCentrosymmetric_goodBlockMatrix B C

/-- Determinant of `Matrix.goodBlockMatrix B C` over any commutative ring:
`det (goodBlockMatrix B C) = det (B + C) * det (B - C)`. -/
theorem goodBlockMatrix_det {m : ℕ} {R : Type*} [CommRing R]
    (B C : Matrix (Fin m) (Fin m) R) :
    (goodBlockMatrix B C).det = (B + C).det * (B - C).det := by
  have hdet := det_evenBlockMatrix_of_isCentrosymmetric
    (by simpa [goodBlockMatrix_def] using isCentrosymmetric_goodBlockMatrix B C)
  rw [goodBlockMatrix_def, hdet, Matrix.mul_assoc C, reversal_mul_self, Matrix.mul_one]

/-- Over any commutative ring (without requiring `2` to be a unit), `goodBlockMatrix B C` is a
unit iff both `B + C` and `B - C` are units. -/
theorem isUnit_goodBlockMatrix_iff {m : ℕ} {R : Type*} [CommRing R]
    (B C : Matrix (Fin m) (Fin m) R) :
    IsUnit (goodBlockMatrix B C) ↔ IsUnit (B + C) ∧ IsUnit (B - C) := by
  rw [isUnit_iff_isUnit_det, goodBlockMatrix_det, IsUnit.mul_iff,
    ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det]

end GoodBlock

/-! ### 3. Block Hadamard-reversal decoupling and Good's inverse formula -/

section GoodInverse

/-- Symmetric orthogonal-type block transform `evenBlockMatrix 1 1 J_m (-J_m)` decoupling
centrosymmetric matrices of dimension `2m` into `m × m` blocks `B + C` and `B - C`. -/
@[expose] def centroBlockOrth (m : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  evenBlockMatrix 1 1 (reversal m R) (-reversal m R)

/-- Definitional expansion of `Matrix.centroBlockOrth`. -/
theorem centroBlockOrth_def (m : ℕ) (R : Type*) [Ring R] :
    centroBlockOrth m R = evenBlockMatrix 1 1 (reversal m R) (-reversal m R) :=
  rfl

private lemma evenBlockMatrix_transpose {m : ℕ} {α : Type*} (A B C D : Matrix (Fin m) (Fin m) α) :
    (evenBlockMatrix A B C D)ᵀ = evenBlockMatrix Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp [Matrix.transpose_apply]

/-- `Kᵀ * K = (2 : R) • 1` for `K = Matrix.centroBlockOrth m R`. -/
theorem centroBlockOrth_transpose_mul_self (m : ℕ) (R : Type*) [Ring R] :
    (centroBlockOrth m R)ᵀ * centroBlockOrth m R =
      (2 : R) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R) := by
  let J : Matrix (Fin m) (Fin m) R := reversal m R
  have hJ : J * J = 1 := reversal_mul_self m R
  have hJT : Jᵀ = J := reversal_transpose m R
  rw [centroBlockOrth_def, evenBlockMatrix_transpose, Matrix.transpose_one,
    Matrix.transpose_neg, hJT, evenBlockMatrix_mul]
  have h11 : (1 : Matrix (Fin m) (Fin m) R) * 1 + J * J = (2 : R) • 1 := by
    rw [Matrix.one_mul, hJ, two_smul]
  have h12 : (1 : Matrix (Fin m) (Fin m) R) * 1 + J * (-J) = 0 := by
    rw [Matrix.one_mul, Matrix.mul_neg, hJ, add_neg_cancel]
  have h21 : (1 : Matrix (Fin m) (Fin m) R) * 1 + (-J) * J = 0 := by
    rw [Matrix.one_mul, Matrix.neg_mul, hJ, add_neg_cancel]
  have h22 : (1 : Matrix (Fin m) (Fin m) R) * 1 + (-J) * (-J) = (2 : R) • 1 := by
    rw [Matrix.one_mul, neg_mul_neg, hJ, two_smul]
  rw [h11, h12, h21, h22]
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp [Matrix.one_apply]

/-- `K * Kᵀ = (2 : R) • 1` for `K = Matrix.centroBlockOrth m R`. -/
theorem centroBlockOrth_mul_transpose_self (m : ℕ) (R : Type*) [Ring R] :
    centroBlockOrth m R * (centroBlockOrth m R)ᵀ =
      (2 : R) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R) := by
  let J : Matrix (Fin m) (Fin m) R := reversal m R
  have hJ : J * J = 1 := reversal_mul_self m R
  have hJT : Jᵀ = J := reversal_transpose m R
  rw [centroBlockOrth_def, evenBlockMatrix_transpose, Matrix.transpose_one,
    Matrix.transpose_neg, hJT, evenBlockMatrix_mul]
  have h11 : (1 : Matrix (Fin m) (Fin m) R) * 1 + 1 * 1 = (2 : R) • 1 := by
    rw [Matrix.one_mul, two_smul]
  have h12 : (1 : Matrix (Fin m) (Fin m) R) * J + 1 * (-J) = 0 := by
    rw [Matrix.one_mul, Matrix.one_mul, add_neg_cancel]
  have h21 : J * 1 + (-J) * 1 = 0 := by
    rw [Matrix.mul_one, Matrix.mul_one, add_neg_cancel]
  have h22 : J * J + (-J) * (-J) = (2 : R) • 1 := by
    rw [neg_mul_neg, hJ, two_smul]
  rw [h11, h12, h21, h22]
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp [Matrix.one_apply]

/-- Right multiplication by `Matrix.centroBlockOrth m R` intertwines `goodBlockMatrix B C` with
the block-diagonal matrix `evenBlockMatrix (B + C) 0 0 (B - C)`. -/
theorem goodBlockMatrix_mul_centroBlockOrth {m : ℕ} {R : Type*} [Ring R]
    (B C : Matrix (Fin m) (Fin m) R) :
    goodBlockMatrix B C * centroBlockOrth m R =
      centroBlockOrth m R * evenBlockMatrix (B + C) 0 0 (B - C) := by
  have hJ : reversal m R * reversal m R = 1 := reversal_mul_self m R
  rw [goodBlockMatrix_def, centroBlockOrth_def, evenBlockMatrix_mul, evenBlockMatrix_mul]
  congr 1
  · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hJ]
  · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_assoc, hJ, sub_eq_add_neg]
  · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hJ, Matrix.mul_add,
      add_comm (reversal m R * C)]
  · simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, hJ]
    rw [Matrix.mul_sub]
    abel

/-- Conjugating `goodBlockMatrix B C` by `Matrix.centroBlockOrth m R` yields
`evenBlockMatrix ((2 : R) • (B + C)) 0 0 ((2 : R) • (B - C))` over any ring. -/
theorem centroBlockOrth_transpose_mul_goodBlockMatrix_mul_centroBlockOrth {m : ℕ} {R : Type*}
    [Ring R] (B C : Matrix (Fin m) (Fin m) R) :
    (centroBlockOrth m R)ᵀ * goodBlockMatrix B C * centroBlockOrth m R =
      evenBlockMatrix ((2 : R) • (B + C)) 0 0 ((2 : R) • (B - C)) := by
  rw [Matrix.mul_assoc, goodBlockMatrix_mul_centroBlockOrth, ← Matrix.mul_assoc,
    centroBlockOrth_transpose_mul_self, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;> simp [mul_add, mul_sub]

private lemma matrix_mul_invOf_two_smul {n : ℕ} {R : Type*} [Ring R] [Invertible (2 : R)]
    (A B : Matrix (Fin n) (Fin n) R) :
    A * (⅟(2 : R) • B) = ⅟(2 : R) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : A i k * ⅟(2 : R) = ⅟(2 : R) * A i k := by
    calc A i k * ⅟(2 : R)
        = ⅟(2 : R) * ((2 : R) * A i k) * ⅟(2 : R) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : R) * (A i k * (2 : R)) * ⅟(2 : R) := by
          rw [two_mul, mul_two]
      _ = ⅟(2 : R) * A i k := by
          rw [mul_assoc, mul_assoc, mul_invOf_self, mul_one]
  rw [← mul_assoc, hcomm, mul_assoc]

/-- Over any ring where `2` is invertible, `goodBlockMatrix B C` is explicitly conjugate to
`evenBlockMatrix (B + C) 0 0 (B - C)`. -/
theorem goodBlockMatrix_eq_conj_evenBlockMatrix_diag {m : ℕ} {R : Type*} [Ring R]
    [Invertible (2 : R)] (B C : Matrix (Fin m) (Fin m) R) :
    goodBlockMatrix B C =
      centroBlockOrth m R * evenBlockMatrix (B + C) 0 0 (B - C) *
        (⅟(2 : R) • (centroBlockOrth m R)ᵀ) := by
  calc goodBlockMatrix B C
      = goodBlockMatrix B C * (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R) := by rw [Matrix.mul_one]
    _ = goodBlockMatrix B C *
          (⅟(2 : R) • ((2 : R) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R))) := by
        rw [smul_smul, invOf_mul_self, one_smul]
    _ = goodBlockMatrix B C * (⅟(2 : R) • (centroBlockOrth m R * (centroBlockOrth m R)ᵀ)) := by
        rw [centroBlockOrth_mul_transpose_self]
    _ = ⅟(2 : R) • (goodBlockMatrix B C * (centroBlockOrth m R * (centroBlockOrth m R)ᵀ)) :=
        matrix_mul_invOf_two_smul _ _
    _ = (goodBlockMatrix B C * centroBlockOrth m R) * (⅟(2 : R) • (centroBlockOrth m R)ᵀ) := by
        rw [← Matrix.mul_assoc, matrix_mul_invOf_two_smul]
    _ = centroBlockOrth m R * evenBlockMatrix (B + C) 0 0 (B - C) *
          (⅟(2 : R) • (centroBlockOrth m R)ᵀ) := by
        rw [goodBlockMatrix_mul_centroBlockOrth]

/-- Explicit two-sided inverse check for Good's (1970) formula over any ring where `2` is
invertible: if `U` is a two-sided inverse of `B + C` and `V` is a two-sided inverse of `B - C`,
then `goodBlockMatrix D E` with `D = ⅟2 • (U + V)` and `E = ⅟2 • (U - V)` is a two-sided
inverse of `goodBlockMatrix B C`. -/
theorem goodBlockMatrix_mul_inv_witness {m : ℕ} {R : Type*} [Ring R] [Invertible (2 : R)]
    {B C U V : Matrix (Fin m) (Fin m) R}
    (hU₁ : (B + C) * U = 1) (hU₂ : U * (B + C) = 1)
    (hV₁ : (B - C) * V = 1) (hV₂ : V * (B - C) = 1) :
    let D := ⅟(2 : R) • (U + V)
    let E := ⅟(2 : R) • (U - V)
    goodBlockMatrix B C * goodBlockMatrix D E = 1 ∧
      goodBlockMatrix D E * goodBlockMatrix B C = 1 := by
  intro D E
  have hDE_add : D + E = U := by
    dsimp [D, E]
    rw [← smul_add, add_add_sub_cancel, ← two_smul R U, smul_smul, invOf_mul_self, one_smul]
  have hDE_sub : D - E = V := by
    dsimp [D, E]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul R V, smul_smul, invOf_mul_self, one_smul]
  have hmul₁ : B * D + C * E = 1 ∧ B * E + C * D = 0 := by
    have hsum : (B + C) * (D + E) = 1 := by rw [hDE_add, hU₁]
    have hdiff : (B - C) * (D - E) = 1 := by rw [hDE_sub, hV₁]
    have hsum_exp : B * D + C * E + (B * E + C * D) = 1 := by
      calc B * D + C * E + (B * E + C * D)
          = (B + C) * (D + E) := by noncomm_ring
        _ = 1 := hsum
    have hdiff_exp : B * D + C * E - (B * E + C * D) = 1 := by
      calc B * D + C * E - (B * E + C * D)
          = (B - C) * (D - E) := by noncomm_ring
        _ = 1 := hdiff
    have h2 : (2 : R) • (B * D + C * E) = (2 : R) • (1 : Matrix (Fin m) (Fin m) R) := by
      rw [two_smul, two_smul]
      calc (B * D + C * E) + (B * D + C * E)
          = (B * D + C * E + (B * E + C * D)) + (B * D + C * E - (B * E + C * D)) := by
            noncomm_ring
        _ = 1 + 1 := by rw [hsum_exp, hdiff_exp]
    have hBD : B * D + C * E = 1 := by
      calc B * D + C * E
          = ⅟(2 : R) • ((2 : R) • (B * D + C * E)) := by
            rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : R) • ((2 : R) • (1 : Matrix (Fin m) (Fin m) R)) := by rw [h2]
        _ = 1 := by rw [smul_smul, invOf_mul_self, one_smul]
    have hBE : B * E + C * D = 0 := by
      calc B * E + C * D
          = (B * D + C * E + (B * E + C * D)) - (B * D + C * E) := by noncomm_ring
        _ = 1 - 1 := by rw [hsum_exp, hBD]
        _ = 0 := sub_self 1
    exact ⟨hBD, hBE⟩
  have hmul₂ : D * B + E * C = 1 ∧ D * C + E * B = 0 := by
    have hsum : (D + E) * (B + C) = 1 := by rw [hDE_add, hU₂]
    have hdiff : (D - E) * (B - C) = 1 := by rw [hDE_sub, hV₂]
    have hsum_exp : D * B + E * C + (D * C + E * B) = 1 := by
      calc D * B + E * C + (D * C + E * B)
          = (D + E) * (B + C) := by noncomm_ring
        _ = 1 := hsum
    have hdiff_exp : D * B + E * C - (D * C + E * B) = 1 := by
      calc D * B + E * C - (D * C + E * B)
          = (D - E) * (B - C) := by noncomm_ring
        _ = 1 := hdiff
    have h2 : (2 : R) • (D * B + E * C) = (2 : R) • (1 : Matrix (Fin m) (Fin m) R) := by
      rw [two_smul, two_smul]
      calc (D * B + E * C) + (D * B + E * C)
          = (D * B + E * C + (D * C + E * B)) + (D * B + E * C - (D * C + E * B)) := by
            noncomm_ring
        _ = 1 + 1 := by rw [hsum_exp, hdiff_exp]
    have hDB : D * B + E * C = 1 := by
      calc D * B + E * C
          = ⅟(2 : R) • ((2 : R) • (D * B + E * C)) := by
            rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : R) • ((2 : R) • (1 : Matrix (Fin m) (Fin m) R)) := by rw [h2]
        _ = 1 := by rw [smul_smul, invOf_mul_self, one_smul]
    have hDC : D * C + E * B = 0 := by
      calc D * C + E * B
          = (D * B + E * C + (D * C + E * B)) - (D * B + E * C) := by noncomm_ring
        _ = 1 - 1 := by rw [hsum_exp, hDB]
        _ = 0 := sub_self 1
    exact ⟨hDB, hDC⟩
  constructor
  · rw [goodBlockMatrix_mul, hmul₁.1, hmul₁.2, goodBlockMatrix_one]
  · rw [goodBlockMatrix_mul, hmul₂.1, hmul₂.2, goodBlockMatrix_one]

/-- **Good's (1970) Centrosymmetric Inverse Formula**: over any commutative ring with
`[Invertible (2 : R)]`, if `B + C` and `B - C` are units, then
`(goodBlockMatrix B C)⁻¹ = goodBlockMatrix D E` where
`D = ⅟2 • ((B + C)⁻¹ + (B - C)⁻¹)` and `E = ⅟2 • ((B + C)⁻¹ - (B - C)⁻¹)`. -/
theorem inv_goodBlockMatrix {m : ℕ} {R : Type*} [CommRing R] [Invertible (2 : R)]
    {B C : Matrix (Fin m) (Fin m) R} (hAdd : IsUnit (B + C)) (hSub : IsUnit (B - C)) :
    (goodBlockMatrix B C)⁻¹ =
      goodBlockMatrix (⅟(2 : R) • ((B + C)⁻¹ + (B - C)⁻¹))
        (⅟(2 : R) • ((B + C)⁻¹ - (B - C)⁻¹)) := by
  have h1 := mul_nonsing_inv (B + C) ((isUnit_iff_isUnit_det _).mp hAdd)
  have h2 := nonsing_inv_mul (B + C) ((isUnit_iff_isUnit_det _).mp hAdd)
  have h3 := mul_nonsing_inv (B - C) ((isUnit_iff_isUnit_det _).mp hSub)
  have h4 := nonsing_inv_mul (B - C) ((isUnit_iff_isUnit_det _).mp hSub)
  obtain ⟨hR, _⟩ := goodBlockMatrix_mul_inv_witness h1 h2 h3 h4
  exact inv_eq_right_inv hR

/-- Field form of Good's (1970) centrosymmetric inverse formula for `(2 : K) ≠ 0`:
`D = (1 / 2 : K) • ((B + C)⁻¹ + (B - C)⁻¹)` and `E = (1 / 2 : K) • ((B + C)⁻¹ - (B - C)⁻¹)`. -/
theorem inv_goodBlockMatrix_field {m : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {B C : Matrix (Fin m) (Fin m) K} (hAdd : IsUnit (B + C)) (hSub : IsUnit (B - C)) :
    (goodBlockMatrix B C)⁻¹ =
      goodBlockMatrix ((1 / 2 : K) • ((B + C)⁻¹ + (B - C)⁻¹))
        ((1 / 2 : K) • ((B + C)⁻¹ - (B - C)⁻¹)) := by
  have := @inv_goodBlockMatrix m K _ (invertibleOfNonzero h2) B C hAdd hSub
  simpa [invOf_eq_inv] using this

end GoodInverse

/-! ### 4. Half-size linear-system decoupling -/

section LinearSystemDecoupling

/-- Upper half of a `2m`-vector `v` under `Matrix.evenBlockEquiv m`. -/
@[expose] def evenVecTop {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ v (evenBlockEquiv m (Sum.inl i))

/-- Definitional expansion of `Matrix.evenVecTop`. -/
theorem evenVecTop_def {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) :
    evenVecTop v = fun i ↦ v (evenBlockEquiv m (Sum.inl i)) :=
  rfl

/-- Evaluation of `Matrix.evenVecTop`. -/
@[simp]
theorem evenVecTop_apply {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) (i : Fin m) :
    evenVecTop v i = v (evenBlockEquiv m (Sum.inl i)) :=
  rfl

/-- Reversed lower half of a `2m`-vector `v` under `Matrix.evenBlockEquiv m`:
`(evenVecBotRev v) i = v (evenBlockEquiv m (Sum.inr i.rev))`. -/
@[expose] def evenVecBotRev {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ v (evenBlockEquiv m (Sum.inr i.rev))

/-- Definitional expansion of `Matrix.evenVecBotRev`. -/
theorem evenVecBotRev_def {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) :
    evenVecBotRev v = fun i ↦ v (evenBlockEquiv m (Sum.inr i.rev)) :=
  rfl

/-- Evaluation of `Matrix.evenVecBotRev`. -/
@[simp]
theorem evenVecBotRev_apply {m : ℕ} {α : Type*} (v : Fin (2 * m) → α) (i : Fin m) :
    evenVecBotRev v i = v (evenBlockEquiv m (Sum.inr i.rev)) :=
  rfl

/-- Two `2m`-vectors coincide iff their `evenVecTop` and `evenVecBotRev` halves coincide. -/
theorem evenVec_ext {m : ℕ} {α : Type*} {u v : Fin (2 * m) → α}
    (htop : evenVecTop u = evenVecTop v) (hbot : evenVecBotRev u = evenVecBotRev v) :
    u = v := by
  ext k
  obtain ⟨sk, rfl⟩ := (evenBlockEquiv m).surjective k
  rcases sk with i | i
  · exact congrFun htop i
  · have h := congrFun hbot i.rev
    simpa [evenVecBotRev_apply] using h

private lemma evenVecTop_goodBlockMatrix_mulVec {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (x : Fin (2 * m) → R) :
    evenVecTop (goodBlockMatrix B C *ᵥ x) = B *ᵥ evenVecTop x + C *ᵥ evenVecBotRev x := by
  ext i
  rw [evenVecTop_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (evenBlockEquiv m), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [goodBlockMatrix_apply_inl_inl, evenVecTop_apply]
  · refine (Equiv.sum_comp Fin.revPerm fun j ↦
      goodBlockMatrix B C (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inr j)) *
        x (evenBlockEquiv m (Sum.inr j))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.revPerm_apply, goodBlockMatrix_apply_inl_inr, Fin.rev_rev, evenVecBotRev_apply]

private lemma evenVecBotRev_goodBlockMatrix_mulVec {m : ℕ} {R : Type*} [Semiring R]
    (B C : Matrix (Fin m) (Fin m) R) (x : Fin (2 * m) → R) :
    evenVecBotRev (goodBlockMatrix B C *ᵥ x) = C *ᵥ evenVecTop x + B *ᵥ evenVecBotRev x := by
  ext i
  rw [evenVecBotRev_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (evenBlockEquiv m), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [goodBlockMatrix_apply_inr_inl, Fin.rev_rev, evenVecTop_apply]
  · refine (Equiv.sum_comp Fin.revPerm fun j ↦
      goodBlockMatrix B C (evenBlockEquiv m (Sum.inr i.rev)) (evenBlockEquiv m (Sum.inr j)) *
        x (evenBlockEquiv m (Sum.inr j))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.revPerm_apply, goodBlockMatrix_apply_inr_inr, Fin.rev_rev, Fin.rev_rev,
      evenVecBotRev_apply]

/-- **Good's linear-system decoupling**: over any ring with `2` invertible, the `2m × 2m`
centrosymmetric system `goodBlockMatrix B C *ᵥ x = b` holds iff the sum and difference half-size
`m × m` systems `(B + C) *ᵥ (x₁ + x₂) = b₁ + b₂` and `(B - C) *ᵥ (x₁ - x₂) = b₁ - b₂` hold. -/
theorem goodBlockMatrix_mulVec_iff {m : ℕ} {R : Type*} [Ring R] [Invertible (2 : R)]
    (B C : Matrix (Fin m) (Fin m) R) (x b : Fin (2 * m) → R) :
    goodBlockMatrix B C *ᵥ x = b ↔
      (B + C) *ᵥ (evenVecTop x + evenVecBotRev x) = evenVecTop b + evenVecBotRev b ∧
      (B - C) *ᵥ (evenVecTop x - evenVecBotRev x) = evenVecTop b - evenVecBotRev b := by
  have h1 : evenVecTop (goodBlockMatrix B C *ᵥ x) + evenVecBotRev (goodBlockMatrix B C *ᵥ x) =
      (B + C) *ᵥ (evenVecTop x + evenVecBotRev x) := by
    rw [evenVecTop_goodBlockMatrix_mulVec, evenVecBotRev_goodBlockMatrix_mulVec,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have h2 : evenVecTop (goodBlockMatrix B C *ᵥ x) - evenVecBotRev (goodBlockMatrix B C *ᵥ x) =
      (B - C) *ᵥ (evenVecTop x - evenVecBotRev x) := by
    rw [evenVecTop_goodBlockMatrix_mulVec, evenVecBotRev_goodBlockMatrix_mulVec,
      Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
    abel
  constructor
  · intro h
    subst h
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨hadd, hsub⟩
    rw [← h1] at hadd
    rw [← h2] at hsub
    set y := goodBlockMatrix B C *ᵥ x
    have h2top : (2 : R) • evenVecTop y = (2 : R) • evenVecTop b := by
      rw [two_smul, two_smul]
      calc evenVecTop y + evenVecTop y
          = (evenVecTop y + evenVecBotRev y) + (evenVecTop y - evenVecBotRev y) := by abel
        _ = (evenVecTop b + evenVecBotRev b) + (evenVecTop b - evenVecBotRev b) := by
            rw [hadd, hsub]
        _ = evenVecTop b + evenVecTop b := by abel
    have h2bot : (2 : R) • evenVecBotRev y = (2 : R) • evenVecBotRev b := by
      rw [two_smul, two_smul]
      calc evenVecBotRev y + evenVecBotRev y
          = (evenVecTop y + evenVecBotRev y) - (evenVecTop y - evenVecBotRev y) := by abel
        _ = (evenVecTop b + evenVecBotRev b) - (evenVecTop b - evenVecBotRev b) := by
            rw [hadd, hsub]
        _ = evenVecBotRev b + evenVecBotRev b := by abel
    have htop : evenVecTop y = evenVecTop b := by
      calc evenVecTop y = ⅟(2 : R) • ((2 : R) • evenVecTop y) := by
            rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : R) • ((2 : R) • evenVecTop b) := by rw [h2top]
        _ = evenVecTop b := by rw [smul_smul, invOf_mul_self, one_smul]
    have hbot : evenVecBotRev y = evenVecBotRev b := by
      calc evenVecBotRev y = ⅟(2 : R) • ((2 : R) • evenVecBotRev y) := by
            rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : R) • ((2 : R) • evenVecBotRev b) := by rw [h2bot]
        _ = evenVecBotRev b := by rw [smul_smul, invOf_mul_self, one_smul]
    exact evenVec_ext htop hbot

end LinearSystemDecoupling

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `4 × 4` (`m = 2`) invertible centrosymmetric matrix witness over `ℚ` verifying Good's
inverse formula and centrosymmetry of the inverse. -/
theorem inv_goodBlockMatrix_fin_four_rat_witness :
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 3 else 1
    let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let A : Matrix (Fin 4) (Fin 4) ℚ := goodBlockMatrix B C
    A.IsCentrosymmetric ∧
      IsUnit (B + C) ∧
      IsUnit (B - C) ∧
      A⁻¹ = goodBlockMatrix ((1 / 2 : ℚ) • ((B + C)⁻¹ + (B - C)⁻¹))
        ((1 / 2 : ℚ) • ((B + C)⁻¹ - (B - C)⁻¹)) ∧
      A⁻¹.IsCentrosymmetric := by
  intro B C A
  have hAdd_eq : B + C = Matrix.of ![![(4 : ℚ), 1], ![1, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C] <;> norm_num
  have hSub_eq : B - C = Matrix.of ![![(2 : ℚ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C] <;> norm_num
  have hAdd : IsUnit (B + C) := by
    rw [isUnit_iff_isUnit_det, hAdd_eq, det_fin_two]
    norm_num
  have hSub : IsUnit (B - C) := by
    rw [isUnit_iff_isUnit_det, hSub_eq, det_fin_two]
    norm_num
  have hA := isCentrosymmetric_goodBlockMatrix B C
  refine ⟨hA, hAdd, hSub, inv_goodBlockMatrix_field (by norm_num) hAdd hSub,
    isCentrosymmetric_inv hA⟩

/-- Characteristic-`2` unit witness over `ZMod 2` demonstrating that
`Matrix.isUnit_goodBlockMatrix_iff` holds without `IsUnit (2 : R)`. -/
theorem isUnit_goodBlockMatrix_zmod_two_witness :
    let B : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    let C : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    IsUnit (goodBlockMatrix B C) ∧ IsUnit (B + C) ∧ IsUnit (B - C) := by
  intro B C
  have hAdd : IsUnit (B + C) := by simp [B, C]
  have hSub : IsUnit (B - C) := by simp [B, C]
  exact ⟨(isUnit_goodBlockMatrix_iff B C).mpr ⟨hAdd, hSub⟩, hAdd, hSub⟩

/-- Sharpness witness over `ℚ` showing that `IsUnit (B + C)` alone does not suffice for
`IsUnit (goodBlockMatrix B C)` when `B - C` is singular. -/
theorem not_isUnit_goodBlockMatrix_of_sub_singular_witness :
    let B : Matrix (Fin 1) (Fin 1) ℚ := 1
    let C : Matrix (Fin 1) (Fin 1) ℚ := 1
    IsUnit (B + C) ∧ ¬ IsUnit (B - C) ∧ ¬ IsUnit (goodBlockMatrix B C) := by
  intro B C
  have hAdd : IsUnit (B + C) := by
    rw [isUnit_iff_isUnit_det, det_unique]
    simp [B, C]
  have hSub : ¬ IsUnit (B - C) := by
    simp [B, C]
  exact ⟨hAdd, hSub, fun h ↦ hSub ((isUnit_goodBlockMatrix_iff B C).mp h).2⟩

end Witnesses

end Matrix

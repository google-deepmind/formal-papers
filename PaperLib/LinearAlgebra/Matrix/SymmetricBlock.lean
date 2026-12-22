/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Symmetric Block Matrices: Sum-Difference Shear Reduction and Spectral Factorization

Develops the unitriangular block shear diagonalization of symmetric `2 × 2` block matrices
`fromBlocks A B B A` over arbitrary rings and commutative rings:

1. **Sum-difference block shears** over any `[Ring R]`: `Matrix.blockSumDiffLeftShear` and
   `Matrix.blockSumDiffRightShear`, their inverse identities, unit determinants over commutative
   rings, and the exact upper-triangular shear reduction
   `P * fromBlocks A B B A * Q = fromBlocks (A + B) B 0 (A - B)`.
2. **Trace, determinant, and characteristic polynomial factorization**:
   `Matrix.trace_fromBlocks_symm`, `Matrix.charpoly_fromBlocks_symm`,
   `Matrix.eval_charpoly_fromBlocks_symm_eq_zero_iff`, and `Matrix.det_reindex_fromBlocks_symm`,
   together with base-change lifts `Matrix.charpoly_fromBlocks_symm_map` and
   `Matrix.eval_charpoly_map_fromBlocks_symm_eq_zero_iff` and `Fin (m + m)` / `Fin 4` reindexings.
3. **Nontrivial concrete witnesses over `ℤ`**: non-commuting `2 × 2` block witnesses verifying
   sum-difference factorization without assuming commutativity of the blocks, plus a `Fin 4`
   spectral factorization witness.

## Main declarations

* `Matrix.blockSumDiffLeftShear`, `Matrix.blockSumDiffRightShear`,
  `Matrix.blockSumDiffLeftShear_mul_rightShear`, `Matrix.blockSumDiffRightShear_mul_leftShear`,
  `Matrix.det_blockSumDiffLeftShear`, `Matrix.det_blockSumDiffRightShear`,
  `Matrix.blockSumDiffLeftShear_mul_fromBlocks_symm_mul_rightShear`.
* `Matrix.trace_fromBlocks_symm`, `Matrix.charpoly_fromBlocks_symm`,
  `Matrix.eval_charpoly_fromBlocks_symm_eq_zero_iff`,
  `Matrix.charpoly_fromBlocks_symm_map`,
  `Matrix.eval_charpoly_map_fromBlocks_symm_eq_zero_iff`.
* `Matrix.det_reindex_fromBlocks_symm`, `Matrix.charpoly_reindex_fromBlocks_symm`,
  `Matrix.charpoly_reindex_fromBlocks_symm_fin_four`.
* `Matrix.exists_fromBlocks_symm_noncomm_witness`,
  `Matrix.charpoly_fromBlocks_symm_fin_four_witness`.

## References

* Indranil Ghosh, Hammed Olawale Fatoyinbo, *Fractional order induced bifurcations in
  Caputo-type denatured Morris-Lecar neurons*, arXiv:2502.17798 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Matrix

open Polynomial

section RingShearDefs

variable (n : Type*) [DecidableEq n] (R : Type*) [Ring R]

/-- Left unitriangular block shear `fromBlocks 1 0 (-1) 1` used to reduce `fromBlocks A B B A`
to block upper-triangular form without dividing by `2`. -/
def blockSumDiffLeftShear : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 0 (-1) 1

/-- Definitional unfolding of `Matrix.blockSumDiffLeftShear`. -/
theorem blockSumDiffLeftShear_def :
    blockSumDiffLeftShear n R = fromBlocks 1 0 (-1) 1 := rfl

/-- Right unitriangular block shear `fromBlocks 1 0 1 1` used to reduce `fromBlocks A B B A`
to block upper-triangular form without dividing by `2`. -/
def blockSumDiffRightShear : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks 1 0 1 1

/-- Definitional unfolding of `Matrix.blockSumDiffRightShear`. -/
theorem blockSumDiffRightShear_def :
    blockSumDiffRightShear n R = fromBlocks 1 0 1 1 := rfl

end RingShearDefs

section RingShearMul

variable (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [Ring R]

/-- Left and right sum-difference block shears satisfy `P * Q = 1`. -/
@[simp]
theorem blockSumDiffLeftShear_mul_rightShear :
    blockSumDiffLeftShear n R * blockSumDiffRightShear n R = 1 := by
  rw [blockSumDiffLeftShear_def, blockSumDiffRightShear_def, fromBlocks_multiply, ← fromBlocks_one]
  simp

/-- Right and left sum-difference block shears satisfy `Q * P = 1`. -/
@[simp]
theorem blockSumDiffRightShear_mul_leftShear :
    blockSumDiffRightShear n R * blockSumDiffLeftShear n R = 1 := by
  rw [blockSumDiffRightShear_def, blockSumDiffLeftShear_def, fromBlocks_multiply, ← fromBlocks_one]
  simp

/-- Unitriangular block shear reduction of a symmetric `2 × 2` block matrix `fromBlocks A B B A`
over any associative ring `R`. -/
theorem blockSumDiffLeftShear_mul_fromBlocks_symm_mul_rightShear (A B : Matrix n n R) :
    blockSumDiffLeftShear n R * fromBlocks A B B A * blockSumDiffRightShear n R =
      fromBlocks (A + B) B 0 (A - B) := by
  rw [blockSumDiffLeftShear_def, blockSumDiffRightShear_def, fromBlocks_multiply,
    fromBlocks_multiply]
  congr 1 <;> simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero] <;> abel

end RingShearMul

section Trace

variable {n : Type*} [Fintype n] {R : Type*} [AddCommMonoid R]

/-- The trace of a symmetric `2 × 2` block matrix `fromBlocks A B B A` is `A.trace + A.trace`. -/
@[simp]
theorem trace_fromBlocks_symm (A B : Matrix n n R) :
    (fromBlocks A B B A).trace = A.trace + A.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

end Trace

section CommRingSpectral

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Over a commutative ring, the left sum-difference shear has determinant `1`. -/
@[simp]
theorem det_blockSumDiffLeftShear :
    (blockSumDiffLeftShear n R).det = 1 := by
  rw [blockSumDiffLeftShear_def, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- Over a commutative ring, the right sum-difference shear has determinant `1`. -/
@[simp]
theorem det_blockSumDiffRightShear :
    (blockSumDiffRightShear n R).det = 1 := by
  rw [blockSumDiffRightShear_def, det_fromBlocks_zero₁₂, det_one, mul_one]

private lemma det_fromBlocks_symm (A B : Matrix n n R) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  have h := congrArg Matrix.det
    (blockSumDiffLeftShear_mul_fromBlocks_symm_mul_rightShear n R A B)
  simpa [det_mul, det_fromBlocks_zero₂₁] using h

private lemma charmatrix_fromBlocks_symm (A B : Matrix n n R) :
    charmatrix (fromBlocks A B B A) =
      fromBlocks (charmatrix A) (-B.map C) (-B.map C) (charmatrix A) := by
  ext (i | i) (j | j) <;>
    simp [charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Characteristic polynomial factorization
`(fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly` over any commutative
ring `R`. -/
theorem charpoly_fromBlocks_symm (A B : Matrix n n R) :
    (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  rw [Matrix.charpoly, charmatrix_fromBlocks_symm, det_fromBlocks_symm]
  have hplus : charmatrix A + -B.map C = charmatrix (A + B) := by
    ext i j
    simp [charmatrix]
    ring
  have hminus : charmatrix A - -B.map C = charmatrix (A - B) := by
    ext i j
    simp [charmatrix]
    ring
  rw [hplus, hminus, Matrix.charpoly, Matrix.charpoly]

/-- Over an integral domain `R`, a scalar `μ : R` is a root of `(fromBlocks A B B A).charpoly`
if and only if it is a root of `(A + B).charpoly` or `(A - B).charpoly`. -/
theorem eval_charpoly_fromBlocks_symm_eq_zero_iff [IsDomain R] (A B : Matrix n n R) (μ : R) :
    (fromBlocks A B B A).charpoly.eval μ = 0 ↔
      (A + B).charpoly.eval μ = 0 ∨ (A - B).charpoly.eval μ = 0 := by
  rw [charpoly_fromBlocks_symm, eval_mul, mul_eq_zero]

/-- Base-change characteristic polynomial factorization of `fromBlocks A B B A` along any ring
homomorphism `f : R →+* S` between commutative rings. -/
theorem charpoly_fromBlocks_symm_map {S : Type*} [CommRing S] (f : R →+* S)
    (A B : Matrix n n R) :
    ((fromBlocks A B B A).map f).charpoly =
      ((A + B).map f).charpoly * ((A - B).map f).charpoly := by
  have hadd : (A + B).map f = A.map f + B.map f := by ext i j; simp
  have hsub : (A - B).map f = A.map f - B.map f := by ext i j; simp
  rw [Matrix.charpoly_map, charpoly_fromBlocks_symm, Polynomial.map_mul, ← Matrix.charpoly_map,
    ← Matrix.charpoly_map, hadd, hsub]

/-- Base-change spectral characterization of `fromBlocks A B B A` over any commutative integral
domain `S` via `f : R →+* S` (for instance `Complex.ofRealHom : ℝ →+* ℂ`). -/
theorem eval_charpoly_map_fromBlocks_symm_eq_zero_iff {S : Type*} [CommRing S] [IsDomain S]
    (f : R →+* S) (A B : Matrix n n R) (μ : S) :
    ((fromBlocks A B B A).map f).charpoly.eval μ = 0 ↔
      ((A + B).map f).charpoly.eval μ = 0 ∨ ((A - B).map f).charpoly.eval μ = 0 := by
  rw [charpoly_fromBlocks_symm_map, eval_mul, mul_eq_zero]

/-- Determinant factorization for a `Fin (m + m)` symmetric `2 × 2` block matrix reindexed via
`finSumFinEquiv`. -/
theorem det_reindex_fromBlocks_symm {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    ((fromBlocks A B B A).reindex finSumFinEquiv finSumFinEquiv).det =
      (A + B).det * (A - B).det := by
  rw [det_reindex_self, det_fromBlocks_symm]

/-- Characteristic polynomial factorization for a `Fin (m + m)` symmetric `2 × 2` block matrix
reindexed via `finSumFinEquiv`. -/
theorem charpoly_reindex_fromBlocks_symm {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    ((fromBlocks A B B A).reindex finSumFinEquiv finSumFinEquiv).charpoly =
      (A + B).charpoly * (A - B).charpoly := by
  rw [charpoly_reindex, charpoly_fromBlocks_symm]

/-- Specialization of `Matrix.charpoly_reindex_fromBlocks_symm` to `4 × 4` real or ring matrices
indexed by `Fin 4`. -/
theorem charpoly_reindex_fromBlocks_symm_fin_four (A B : Matrix (Fin 2) (Fin 2) R) :
    ((fromBlocks A B B A).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).charpoly =
      (A + B).charpoly * (A - B).charpoly :=
  charpoly_reindex_fromBlocks_symm A B

end CommRingSpectral

section Witnesses

/-- Concrete `ℤ`-valued witness showing the symmetric block determinant factorization and
`Matrix.charpoly_fromBlocks_symm` hold for non-commuting `2 × 2` blocks `A` and `B`. -/
theorem exists_fromBlocks_symm_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      A * B ≠ B * A ∧
      (fromBlocks A B B A).det = (A + B).det * (A - B).det ∧
      (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![
    ![1, 2],
    ![0, 3]
  ]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![
    ![0, 1],
    ![1, 0]
  ]
  refine ⟨A, B, ?_, det_fromBlocks_symm A B, charpoly_fromBlocks_symm A B⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at h00

/-- Concrete `Fin 4` spectral witness over `ℤ` verifying `charpoly_reindex_fromBlocks_symm_fin_four`
and `eval_charpoly_map_fromBlocks_symm_eq_zero_iff` with non-zero coupling block `B`. -/
theorem charpoly_fromBlocks_symm_fin_four_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![
      ![2, 1],
      ![0, 1]
    ]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![
      ![1, 0],
      ![0, 0]
    ]
    ((fromBlocks A B B A).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).charpoly =
      (A + B).charpoly * (A - B).charpoly ∧
    ((fromBlocks A B B A).map (Int.castRingHom ℚ)).charpoly.eval (1 : ℚ) = 0 := by
  intro A B
  refine ⟨charpoly_reindex_fromBlocks_symm_fin_four A B, ?_⟩
  rw [eval_charpoly_map_fromBlocks_symm_eq_zero_iff]
  right
  rw [Matrix.eval_charpoly]
  simp only [Matrix.scalar_apply, Matrix.det_fin_two, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.map_apply]
  norm_num [A, B]

end Witnesses

end Matrix

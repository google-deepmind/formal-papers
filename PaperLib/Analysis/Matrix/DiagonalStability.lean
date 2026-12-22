/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Diagonal Stability of Real Matrices

This module develops the general theory of **diagonal stability** (also called Lyapunov diagonal
stability) for finite real square matrices `A : Matrix ι ι ℝ`:

1. **Core definitions, symmetry, diagonal matrix certificates, and quadratic forms**:
   `Matrix.IsDiagonallyStableWith`, `Matrix.IsDiagonallyStable`, their `_def` and `@[simp, grind =]`
   `_iff` APIs, symmetry/Hermiticity of `Aᵀ * diagonal d + diagonal d * A` and its negation,
   equivalence with `∃ D : Matrix ι ι ℝ, D.IsDiag ∧ D.PosDef ∧ (-(Aᵀ * D + D * A)).PosDef`,
   and quadratic-form characterizations `Matrix.isDiagonallyStableWith_iff_dotProduct` and
   `Matrix.isDiagonallyStableWith_iff_dotProduct_diagonal_mul`.
2. **Invariance and structural properties**:
   positive weight rescaling, transpose invariance (`Matrix.isDiagonallyStable_transpose_iff`),
   two-sided positive diagonal scaling (`Matrix.isDiagonallyStable_diagonal_mul_diagonal_iff`),
   simultaneous reindexing and permutation-matrix conjugation
   (`Matrix.isDiagonallyStable_submatrix_equiv_iff`,
   `Matrix.isDiagonallyStable_permMatrix_conj_iff`), and principal submatrix inheritance
   (`Matrix.IsDiagonallyStableWith.submatrix`, `Matrix.IsDiagonallyStable.submatrix`).
3. **Spectral, diagonal, and block-triangular theorems**:
   diagonal stability implies Hurwitz stability (`Matrix.IsDiagonallyStable.isHurwitzStable`) and
   strictly negative diagonal entries (`Matrix.IsDiagonallyStable.diag_neg`), invertibility and
   determinant sign rules, characterization of diagonal matrices
   (`Matrix.isDiagonallyStable_diagonal_neg_iff`), and upper/lower block-triangular stability
   (`Matrix.isDiagonallyStable_fromBlocks_zero₂₁_iff`,
   `Matrix.isDiagonallyStable_fromBlocks_zero₁₂_iff`).
4. **Nontrivial `Fin 2` positive and negative witnesses**:
   non-symmetric, non-triangular diagonally stable witness
   `Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![-1 / 2, -3 / 2]]`, and Hurwitz-stable non-diagonally
   stable witness `Matrix.of ![![(0 : ℝ), 1], ![-1, -2]]`.

## Main declarations

* `Matrix.IsDiagonallyStableWith`, `Matrix.isDiagonallyStableWith_def`,
  `Matrix.isDiagonallyStableWith_iff`, `Matrix.IsDiagonallyStableWith.pos`,
  `Matrix.IsDiagonallyStableWith.neg_posDef`, `Matrix.IsDiagonallyStableWith.diagonal_posDef`,
  `Matrix.IsDiagonallyStableWith.isDiagonallyStable`.
* `Matrix.IsDiagonallyStable`, `Matrix.isDiagonallyStable_def`, `Matrix.isDiagonallyStable_iff`,
  `Matrix.isDiagonallyStable_iff_exists_isDiag`, `Matrix.isDiagonallyStable_iff_exists_matrix`.
* `Matrix.IsSymm.transpose_mul_add_mul`, `Matrix.isSymm_transpose_mul_diagonal_add`,
  `Matrix.isHermitian_transpose_mul_diagonal_add`, `Matrix.isSymm_neg_transpose_mul_diagonal_add`,
  `Matrix.isHermitian_neg_transpose_mul_diagonal_add`,
  `Matrix.dotProduct_transpose_mul_diagonal_add_mulVec`,
  `Matrix.isDiagonallyStableWith_iff_dotProduct`,
  `Matrix.isDiagonallyStableWith_iff_dotProduct_diagonal_mul`.
* `Matrix.IsDiagonallyStableWith.smul`, `Matrix.isDiagonallyStableWith_smul_iff`,
  `Matrix.isDiagonallyStableWith_transpose_iff`, `Matrix.isDiagonallyStable_transpose_iff`,
  `Matrix.isDiagonallyStableWith_diagonal_mul_diagonal_iff`,
  `Matrix.isDiagonallyStable_diagonal_mul_diagonal_iff`,
  `Matrix.isDiagonallyStable_diagonal_mul_iff`, `Matrix.isDiagonallyStable_mul_diagonal_iff`,
  `Matrix.isDiagonallyStable_smul_iff`.
* `Matrix.IsDiagonallyStableWith.submatrix`, `Matrix.IsDiagonallyStable.submatrix`,
  `Matrix.isDiagonallyStableWith_submatrix_equiv_iff`,
  `Matrix.isDiagonallyStable_submatrix_equiv_iff`, `Matrix.isDiagonallyStable_reindex_iff`,
  `Matrix.permMatrix_mul_mul_transpose`, `Matrix.isDiagonallyStableWith_permMatrix_conj_iff`,
  `Matrix.isDiagonallyStable_permMatrix_conj_iff`.
* `Matrix.IsDiagonallyStableWith.isHurwitzStable`, `Matrix.IsDiagonallyStable.isHurwitzStable`,
  `Matrix.IsDiagonallyStable.det_ne_zero`, `Matrix.IsDiagonallyStable.isUnit`,
  `Matrix.IsDiagonallyStable.neg_one_pow_mul_det_pos`, `Matrix.IsDiagonallyStable.trace_neg`,
  `Matrix.IsDiagonallyStableWith.diag_neg`, `Matrix.IsDiagonallyStable.diag_neg`.
* `Matrix.isDiagonallyStableWith_diagonal_iff`, `Matrix.isDiagonallyStable_diagonal_iff`,
  `Matrix.isDiagonallyStable_diagonal_neg_iff`, `Matrix.isDiagonallyStable_neg_one`,
  `Matrix.not_isDiagonallyStable_zero`, `Matrix.not_isDiagonallyStable_one`.
* `Matrix.PosDef.exists_pos_mul_dotProduct_le`,
  `Matrix.isDiagonallyStable_fromBlocks_zero₂₁_iff`,
  `Matrix.isDiagonallyStable_fromBlocks_zero₁₂_iff`,
  `Matrix.isDiagonallyStable_fromBlocks_zero_iff`.
* `Matrix.isDiagonallyStable_fin_two_nonSymm_witness`,
  `Matrix.isHurwitzStable_and_not_isDiagonallyStable_fin_two_witness`.

## References

* John W. Simpson-Porco, Nima Monshizadeh, *Diagonal Stability of Systems with Rank-1
  Interconnections and Application to Automatic Generation Control in Power Systems*,
  arXiv:2105.09912 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Symmetry, Core Definitions, Matrix Certificates, and Quadratic Forms -/

section Symmetry

variable {ι : Type*} [Fintype ι]

/-- For any symmetric real matrix `D`, `Aᵀ * D + D * A` is symmetric. -/
theorem IsSymm.transpose_mul_add_mul {A D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    (Aᵀ * D + D * A).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hD.eq, add_comm]

/-- For any diagonal weight `d`, `Aᵀ * diagonal d + diagonal d * A` is symmetric. -/
theorem isSymm_transpose_mul_diagonal_add [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (Aᵀ * diagonal d + diagonal d * A).IsSymm :=
  IsSymm.transpose_mul_add_mul (diagonal_transpose d)

/-- For any diagonal weight `d`, `Aᵀ * diagonal d + diagonal d * A` is Hermitian. -/
theorem isHermitian_transpose_mul_diagonal_add [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (Aᵀ * diagonal d + diagonal d * A).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_diagonal_add A d)

/-- For any diagonal weight `d`, `-(Aᵀ * diagonal d + diagonal d * A)` is symmetric. -/
theorem isSymm_neg_transpose_mul_diagonal_add [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (-(Aᵀ * diagonal d + diagonal d * A)).IsSymm := by
  rw [IsSymm, transpose_neg, (isSymm_transpose_mul_diagonal_add A d).eq]

/-- For any diagonal weight `d`, `-(Aᵀ * diagonal d + diagonal d * A)` is Hermitian. -/
theorem isHermitian_neg_transpose_mul_diagonal_add [DecidableEq ι] (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (-(Aᵀ * diagonal d + diagonal d * A)).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_neg_transpose_mul_diagonal_add A d)

/-- Quadratic-form identity: `v ⬝ᵥ ((Aᵀ * diagonal d + diagonal d * A) *ᵥ v)` equals
`2 * (v ⬝ᵥ ((diagonal d * A) *ᵥ v))`. -/
theorem dotProduct_transpose_mul_diagonal_add_mulVec [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d v : ι → ℝ) :
    v ⬝ᵥ ((Aᵀ * diagonal d + diagonal d * A) *ᵥ v) = 2 * (v ⬝ᵥ ((diagonal d * A) *ᵥ v)) := by
  rw [add_mulVec, dotProduct_add]
  have hsym : v ⬝ᵥ ((Aᵀ * diagonal d) *ᵥ v) = v ⬝ᵥ ((diagonal d * A) *ᵥ v) := by
    calc
      v ⬝ᵥ ((Aᵀ * diagonal d) *ᵥ v)
          = v ⬝ᵥ (Aᵀ *ᵥ (diagonal d *ᵥ v)) := by rw [mulVec_mulVec]
      _ = (v ᵥ* Aᵀ) ⬝ᵥ (diagonal d *ᵥ v) := dotProduct_mulVec v Aᵀ (diagonal d *ᵥ v)
      _ = (A *ᵥ v) ⬝ᵥ (diagonal d *ᵥ v) := by rw [vecMul_transpose]
      _ = (diagonal d *ᵥ v) ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
      _ = ((diagonal d)ᵀ *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [diagonal_transpose]
      _ = (v ᵥ* diagonal d) ⬝ᵥ (A *ᵥ v) := by rw [mulVec_transpose]
      _ = v ⬝ᵥ (diagonal d *ᵥ (A *ᵥ v)) := (dotProduct_mulVec v (diagonal d) (A *ᵥ v)).symm
      _ = v ⬝ᵥ ((diagonal d * A) *ᵥ v) := by rw [← mulVec_mulVec]
  rw [hsym, two_mul]

end Symmetry

section CoreDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is **diagonally stable with weight vector `d`** if every entry of
`d` is strictly positive and `-(Aᵀ * diagonal d + diagonal d * A)` is positive definite. -/
def IsDiagonallyStableWith (A : Matrix ι ι ℝ) (d : ι → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧ (-(Aᵀ * diagonal d + diagonal d * A)).PosDef

/-- Definitional unfolding of `Matrix.IsDiagonallyStableWith`. -/
theorem isDiagonallyStableWith_def (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    A.IsDiagonallyStableWith d =
      ((∀ i, 0 < d i) ∧ (-(Aᵀ * diagonal d + diagonal d * A)).PosDef) := by rfl

/-- Characterization of `Matrix.IsDiagonallyStableWith`. -/
@[simp, grind =]
theorem isDiagonallyStableWith_iff {A : Matrix ι ι ℝ} {d : ι → ℝ} :
    A.IsDiagonallyStableWith d ↔
      (∀ i, 0 < d i) ∧ (-(Aᵀ * diagonal d + diagonal d * A)).PosDef := by rfl

/-- Coordinatewise positivity of the diagonal Lyapunov weight vector. -/
theorem IsDiagonallyStableWith.pos {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) (i : ι) : 0 < d i :=
  h.1 i

/-- Positive definiteness of the negated Lyapunov form `-(Aᵀ * diagonal d + diagonal d * A)`. -/
theorem IsDiagonallyStableWith.neg_posDef {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) : (-(Aᵀ * diagonal d + diagonal d * A)).PosDef :=
  h.2

/-- The diagonal Lyapunov matrix `diagonal d` of a diagonally stable witness is positive
definite. -/
theorem IsDiagonallyStableWith.diagonal_posDef {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) : (diagonal d).PosDef :=
  posDef_diagonal_iff.mpr h.1

/-- A real square matrix `A` is **diagonally stable** if there exists a strictly positive diagonal
weight vector `d` such that `-(Aᵀ * diagonal d + diagonal d * A)` is positive definite. -/
def IsDiagonallyStable (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, A.IsDiagonallyStableWith d

/-- Definitional unfolding of `Matrix.IsDiagonallyStable`. -/
theorem isDiagonallyStable_def (A : Matrix ι ι ℝ) :
    A.IsDiagonallyStable = ∃ d : ι → ℝ, A.IsDiagonallyStableWith d := by rfl

/-- Characterization of `Matrix.IsDiagonallyStable`. -/
@[simp, grind =]
theorem isDiagonallyStable_iff {A : Matrix ι ι ℝ} :
    A.IsDiagonallyStable ↔ ∃ d : ι → ℝ, A.IsDiagonallyStableWith d := by rfl

/-- Witness projection from `Matrix.IsDiagonallyStableWith` to `Matrix.IsDiagonallyStable`. -/
theorem IsDiagonallyStableWith.isDiagonallyStable {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) : A.IsDiagonallyStable :=
  ⟨d, h⟩

/-- Bridge between vector weights and diagonal matrix certificates using `Matrix.IsDiag`:
`A` is diagonally stable iff there exists a diagonal positive-definite matrix `D` such that
`-(Aᵀ * D + D * A)` is positive definite. -/
theorem isDiagonallyStable_iff_exists_isDiag (A : Matrix ι ι ℝ) :
    A.IsDiagonallyStable ↔
      ∃ D : Matrix ι ι ℝ, D.IsDiag ∧ D.PosDef ∧ (-(Aᵀ * D + D * A)).PosDef := by
  constructor
  · rintro ⟨d, hd, hpos⟩
    exact ⟨diagonal d, isDiag_diagonal d, posDef_diagonal_iff.mpr hd, hpos⟩
  · rintro ⟨D, hdiag, hDpos, hlyap⟩
    refine ⟨D.diag, fun i ↦ hDpos.diag_pos, ?_⟩
    simpa only [hdiag.diagonal_diag] using hlyap

/-- Bridge between vector weights and diagonal matrix certificates in entrywise form:
`A` is diagonally stable iff there exists `D` with `∀ i j, i ≠ j → D i j = 0`, `D.PosDef`,
and `(-(Aᵀ * D + D * A)).PosDef`. -/
theorem isDiagonallyStable_iff_exists_matrix (A : Matrix ι ι ℝ) :
    A.IsDiagonallyStable ↔
      ∃ D : Matrix ι ι ℝ, (∀ i j, i ≠ j → D i j = 0) ∧ D.PosDef ∧ (-(Aᵀ * D + D * A)).PosDef := by
  rw [isDiagonallyStable_iff_exists_isDiag]
  refine exists_congr fun D ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h i j hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- **Quadratic-form characterization of `Matrix.IsDiagonallyStableWith`**:
`A.IsDiagonallyStableWith d` iff `∀ i, 0 < d i` and
`v ⬝ᵥ ((Aᵀ * diagonal d + diagonal d * A) *ᵥ v) < 0` for all `v ≠ 0`. -/
theorem isDiagonallyStableWith_iff_dotProduct (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    A.IsDiagonallyStableWith d ↔
      (∀ i, 0 < d i) ∧
        ∀ v : ι → ℝ, v ≠ 0 → v ⬝ᵥ ((Aᵀ * diagonal d + diagonal d * A) *ᵥ v) < 0 := by
  rw [isDiagonallyStableWith_iff, posDef_iff_dotProduct_mulVec]
  simp only [isHermitian_neg_transpose_mul_diagonal_add, true_and, star_trivial, neg_mulVec,
    dotProduct_neg, neg_pos]

/-- **One-sided quadratic-form characterization**: `A.IsDiagonallyStableWith d` iff
`∀ i, 0 < d i` and `v ⬝ᵥ ((diagonal d * A) *ᵥ v) < 0` for all `v ≠ 0`. -/
theorem isDiagonallyStableWith_iff_dotProduct_diagonal_mul (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    A.IsDiagonallyStableWith d ↔
      (∀ i, 0 < d i) ∧ ∀ v : ι → ℝ, v ≠ 0 → v ⬝ᵥ ((diagonal d * A) *ᵥ v) < 0 := by
  rw [isDiagonallyStableWith_iff_dotProduct]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [dotProduct_transpose_mul_diagonal_add_mulVec]
  constructor <;> intro hv <;> linarith

end CoreDefs

/-! ### 2. Scaling, Transpose, Congruence, Reindexing, and Submatrix Invariance -/

section Invariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive scalar rescaling of the weight vector preserves `Matrix.IsDiagonallyStableWith`. -/
theorem IsDiagonallyStableWith.smul {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) {c : ℝ} (hc : 0 < c) :
    A.IsDiagonallyStableWith (fun i ↦ c * d i) := by
  refine ⟨fun i ↦ mul_pos hc (h.pos i), ?_⟩
  have hmat :
      -(Aᵀ * diagonal (fun i ↦ c * d i) + diagonal (fun i ↦ c * d i) * A) =
        c • -(Aᵀ * diagonal d + diagonal d * A) := by
    change -(Aᵀ * diagonal (c • d) + diagonal (c • d) * A) =
      c • -(Aᵀ * diagonal d + diagonal d * A)
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_neg]
  rw [hmat]
  exact h.neg_posDef.smul hc

/-- Rescaling the weight vector by a positive constant `c > 0` preserves
`Matrix.IsDiagonallyStableWith`. -/
theorem isDiagonallyStableWith_smul_iff {A : Matrix ι ι ℝ} {d : ι → ℝ} {c : ℝ} (hc : 0 < c) :
    A.IsDiagonallyStableWith (fun i ↦ c * d i) ↔ A.IsDiagonallyStableWith d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  have hinv : (fun i ↦ c⁻¹ * (c * d i)) = d := funext fun i ↦ inv_mul_cancel_left₀ hc.ne' (d i)
  simpa only [hinv] using h.smul (inv_pos.mpr hc)

/-- **Transpose invariance (weight form)**: `A` is diagonally stable with weight `d` iff `Aᵀ` is
diagonally stable with weight `fun i ↦ (d i)⁻¹`. -/
theorem isDiagonallyStableWith_transpose_iff (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    A.IsDiagonallyStableWith d ↔ Aᵀ.IsDiagonallyStableWith (fun i ↦ (d i)⁻¹) := by
  have hd_iff : (∀ i, 0 < d i) ↔ ∀ i, 0 < (d i)⁻¹ :=
    forall_congr' fun i ↦ inv_pos.symm
  rw [isDiagonallyStableWith_iff, isDiagonallyStableWith_iff]
  constructor
  · rintro ⟨hd, hpos⟩
    have hd_inv : ∀ i, 0 < (d i)⁻¹ := hd_iff.mp hd
    let Dinv : Matrix ι ι ℝ := diagonal (fun i ↦ (d i)⁻¹)
    have hDinv_unit : IsUnit Dinv :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hd_inv i).ne')
    have hmul : Dinv * diagonal d = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'
    have hmul' : diagonal d * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
    have hid :
        -(Aᵀᵀ * Dinv + Dinv * Aᵀ) = star Dinv * (-(Aᵀ * diagonal d + diagonal d * A)) * Dinv := by
      have hstar : star Dinv = Dinv := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
      rw [hstar, transpose_transpose]
      calc
        -(A * Dinv + Dinv * Aᵀ)
            = -(Dinv * (diagonal d * A) * Dinv + Dinv * (Aᵀ * diagonal d) * Dinv) := by
          simp only [Matrix.mul_assoc, hmul, Matrix.mul_one, ← Matrix.mul_assoc Dinv (diagonal d),
            hmul', Matrix.one_mul]
        _ = Dinv * (-(Aᵀ * diagonal d + diagonal d * A)) * Dinv := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, add_comm]
    exact ⟨hd_inv, hid ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff hDinv_unit).mpr hpos⟩
  · rintro ⟨hd_inv, hpos⟩
    have hd : ∀ i, 0 < d i := hd_iff.mpr hd_inv
    let D : Matrix ι ι ℝ := diagonal d
    have hD_unit : IsUnit D :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hd i).ne')
    have hmul : D * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
    have hmul' : diagonal (fun i ↦ (d i)⁻¹) * D = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'
    have hid :
        -(Aᵀ * D + D * A) = star D * (-(Aᵀᵀ * diagonal (fun i ↦ (d i)⁻¹) +
          diagonal (fun i ↦ (d i)⁻¹) * Aᵀ)) * D := by
      have hstar : star D = D := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
      rw [hstar, transpose_transpose]
      calc
        -(Aᵀ * D + D * A)
            = -(D * (diagonal (fun i ↦ (d i)⁻¹) * Aᵀ) * D +
                D * (A * diagonal (fun i ↦ (d i)⁻¹)) * D) := by
          simp only [Matrix.mul_assoc, hmul, Matrix.mul_one,
            ← Matrix.mul_assoc D (diagonal (fun i ↦ (d i)⁻¹)), hmul', Matrix.one_mul]
        _ = D * (-(A * diagonal (fun i ↦ (d i)⁻¹) + diagonal (fun i ↦ (d i)⁻¹) * Aᵀ)) * D := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, add_comm]
    exact ⟨hd, hid ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff hD_unit).mpr hpos⟩

/-- **Transpose invariance**: `Aᵀ` is diagonally stable if and only if `A` is diagonally stable. -/
@[grind =]
theorem isDiagonallyStable_transpose_iff (A : Matrix ι ι ℝ) :
    Aᵀ.IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨fun i ↦ (d i)⁻¹, ?_⟩
    rw [isDiagonallyStableWith_transpose_iff]
    simpa only [inv_inv] using hd
  · rintro ⟨d, hd⟩
    exact ⟨fun i ↦ (d i)⁻¹, (isDiagonallyStableWith_transpose_iff A d).mp hd⟩

/-- **Two-sided positive diagonal scaling (weight form)**: for strictly positive scalings
`δ₁, δ₂ : ι → ℝ`, `A` is diagonally stable with weight `d` iff `diagonal δ₁ * A * diagonal δ₂` is
diagonally stable with weight `fun i ↦ δ₂ i * d i / δ₁ i`. -/
theorem isDiagonallyStableWith_diagonal_mul_diagonal_iff (A : Matrix ι ι ℝ) (d : ι → ℝ)
    {δ₁ δ₂ : ι → ℝ} (hδ₁ : ∀ i, 0 < δ₁ i) (hδ₂ : ∀ i, 0 < δ₂ i) :
    A.IsDiagonallyStableWith d ↔
      (diagonal δ₁ * A * diagonal δ₂).IsDiagonallyStableWith (fun i ↦ δ₂ i * d i / δ₁ i) := by
  have hpos_iff : (∀ i, 0 < d i) ↔ ∀ i, 0 < δ₂ i * d i / δ₁ i := by
    refine forall_congr' fun i ↦ ?_
    constructor
    · intro hd; exact div_pos (mul_pos (hδ₂ i) hd) (hδ₁ i)
    · intro hd'
      have h1 : 0 < δ₂ i * d i := (div_pos_iff_of_pos_right (hδ₁ i)).mp hd'
      exact (mul_pos_iff_of_pos_left (hδ₂ i)).mp h1
  let D₁ : Matrix ι ι ℝ := diagonal δ₁
  let D₂ : Matrix ι ι ℝ := diagonal δ₂
  let D : Matrix ι ι ℝ := diagonal d
  let D' : Matrix ι ι ℝ := diagonal (fun i ↦ δ₂ i * d i / δ₁ i)
  have hD₁D' : D₁ * D' = D₂ * D := by
    dsimp [D₁, D', D₂, D]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [mul_div_cancel₀ _ (hδ₁ i).ne']
  have hD'D₁ : D' * D₁ = D * D₂ := by
    dsimp [D', D₁, D, D₂]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [div_mul_cancel₀ _ (hδ₁ i).ne', mul_comm]
  have hD₂D : D₂ * D = D * D₂ := (commute_diagonal δ₂ d).eq
  have hcongr :
      -((D₁ * A * D₂)ᵀ * D' + D' * (D₁ * A * D₂)) =
        star D₂ * (-(Aᵀ * D + D * A)) * D₂ := by
    have hstar : star D₂ = D₂ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    rw [hstar]
    have hT : (D₁ * A * D₂)ᵀ = D₂ * Aᵀ * D₁ := by
      rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [hT]
    calc
      -((D₂ * Aᵀ * D₁) * D' + D' * (D₁ * A * D₂))
          = -(D₂ * Aᵀ * (D₁ * D') + (D' * D₁) * A * D₂) := by
        simp only [Matrix.mul_assoc]
      _ = -(D₂ * Aᵀ * (D * D₂) + (D₂ * D) * A * D₂) := by
        rw [hD₁D', hD'D₁, hD₂D]
      _ = D₂ * (-(Aᵀ * D + D * A)) * D₂ := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc, neg_add]
  have hD₂_unit : IsUnit D₂ :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hδ₂ i).ne')
  rw [isDiagonallyStableWith_iff, isDiagonallyStableWith_iff, hpos_iff]
  change (∀ i, 0 < δ₂ i * d i / δ₁ i) ∧ (-(Aᵀ * D + D * A)).PosDef ↔
    (∀ i, 0 < δ₂ i * d i / δ₁ i) ∧ (-((D₁ * A * D₂)ᵀ * D' + D' * (D₁ * A * D₂))).PosDef
  rw [hcongr, Matrix.IsUnit.posDef_star_left_conjugate_iff hD₂_unit]

/-- **Two-sided positive diagonal scaling**: for strictly positive scalings `δ₁, δ₂ : ι → ℝ`,
`diagonal δ₁ * A * diagonal δ₂` is diagonally stable if and only if `A` is diagonally stable. -/
@[grind =]
theorem isDiagonallyStable_diagonal_mul_diagonal_iff (A : Matrix ι ι ℝ)
    {δ₁ δ₂ : ι → ℝ} (hδ₁ : ∀ i, 0 < δ₁ i) (hδ₂ : ∀ i, 0 < δ₂ i) :
    (diagonal δ₁ * A * diagonal δ₂).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  constructor
  · rintro ⟨d', hd'⟩
    refine ⟨fun i ↦ δ₁ i * d' i / δ₂ i, ?_⟩
    rw [isDiagonallyStableWith_diagonal_mul_diagonal_iff A _ hδ₁ hδ₂]
    have heq : (fun i ↦ δ₂ i * (δ₁ i * d' i / δ₂ i) / δ₁ i) = d' := by
      funext i
      rw [mul_div_cancel₀ _ (hδ₂ i).ne', mul_div_cancel_left₀ _ (hδ₁ i).ne']
    rwa [heq]
  · rintro ⟨d, hd⟩
    exact ⟨_, (isDiagonallyStableWith_diagonal_mul_diagonal_iff A d hδ₁ hδ₂).mp hd⟩

/-- Left positive diagonal scaling preserves diagonal stability. -/
theorem isDiagonallyStable_diagonal_mul_iff (A : Matrix ι ι ℝ) {δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) : (diagonal δ * A).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  simpa only [diagonal_one, Matrix.mul_one] using
    isDiagonallyStable_diagonal_mul_diagonal_iff A hδ fun _ ↦ zero_lt_one

/-- Right positive diagonal scaling preserves diagonal stability. -/
theorem isDiagonallyStable_mul_diagonal_iff (A : Matrix ι ι ℝ) {δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) : (A * diagonal δ).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  simpa only [diagonal_one, Matrix.one_mul] using
    isDiagonallyStable_diagonal_mul_diagonal_iff A (fun _ ↦ zero_lt_one) hδ

/-- Positive scalar multiplication preserves diagonal stability. -/
theorem isDiagonallyStable_smul_iff (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    (c • A).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  rw [smul_eq_diagonal_mul]
  exact isDiagonallyStable_diagonal_mul_iff A fun _ ↦ hc

end Invariance

section SubmatrixAndPermutation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Principal submatrix inheritance (weight form)**: for any injective map `f : κ → ι`, if `A`
is diagonally stable with weight `d`, then `A.submatrix f f` is diagonally stable with weight
`d ∘ f`. -/
theorem IsDiagonallyStableWith.submatrix {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) {f : κ → ι} (hf : Function.Injective f) :
    (A.submatrix f f).IsDiagonallyStableWith (d ∘ f) := by
  refine ⟨fun k ↦ h.pos (f k), ?_⟩
  have hsub :
      -((A.submatrix f f)ᵀ * diagonal (d ∘ f) + diagonal (d ∘ f) * A.submatrix f f) =
        (-(Aᵀ * diagonal d + diagonal d * A)).submatrix f f := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hsub]
  exact h.neg_posDef.submatrix hf

/-- **Principal submatrix inheritance**: for any injective map `f : κ → ι`, every principal
submatrix `A.submatrix f f` of a diagonally stable matrix `A` is diagonally stable. -/
theorem IsDiagonallyStable.submatrix {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable)
    {f : κ → ι} (hf : Function.Injective f) : (A.submatrix f f).IsDiagonallyStable := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d ∘ f, hd.submatrix hf⟩

/-- Simultaneous reindexing along an equivalence `e : κ ≃ ι` preserves
`Matrix.IsDiagonallyStableWith`. -/
theorem isDiagonallyStableWith_submatrix_equiv_iff (A : Matrix ι ι ℝ) (d : ι → ℝ) (e : κ ≃ ι) :
    (A.submatrix e e).IsDiagonallyStableWith (d ∘ e) ↔ A.IsDiagonallyStableWith d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
  have hA : (A.submatrix e e).submatrix e.symm e.symm = A := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hd : (d ∘ e) ∘ e.symm = d := by
    funext i; simp
  simpa only [hA, hd] using h.submatrix e.symm.injective

/-- Simultaneous reindexing along `e : κ ≃ ι` preserves `Matrix.IsDiagonallyStable`. -/
theorem isDiagonallyStable_submatrix_equiv_iff (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (A.submatrix e e).IsDiagonallyStable ↔ A.IsDiagonallyStable :=
  ⟨fun h ↦ by
    have hA : (A.submatrix e e).submatrix e.symm e.symm = A := by
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    simpa only [hA] using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

/-- `Matrix.reindex` along `e : ι ≃ κ` preserves `Matrix.IsDiagonallyStable`. -/
theorem isDiagonallyStable_reindex_iff (A : Matrix ι ι ℝ) (e : ι ≃ κ) :
    (A.reindex e e).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  simpa only [reindex_apply] using isDiagonallyStable_submatrix_equiv_iff A e.symm

/-- Conjugation by a permutation matrix `σ.permMatrix ℝ` agrees with `A.submatrix σ σ`:
`σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ`. -/
theorem permMatrix_mul_mul_transpose (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
  rw [transpose_permMatrix, Matrix.mul_assoc, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_submatrix]
  rfl

/-- **Permutation conjugation invariance (weight form)**:
`(σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).IsDiagonallyStableWith (d ∘ σ)` iff
`A.IsDiagonallyStableWith d`. -/
theorem isDiagonallyStableWith_permMatrix_conj_iff (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (σ : Equiv.Perm ι) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).IsDiagonallyStableWith (d ∘ σ) ↔
      A.IsDiagonallyStableWith d := by
  rw [permMatrix_mul_mul_transpose]
  exact isDiagonallyStableWith_submatrix_equiv_iff A d σ

/-- **Permutation conjugation invariance**:
`σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ` is diagonally stable iff `A` is diagonally stable. -/
theorem isDiagonallyStable_permMatrix_conj_iff (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).IsDiagonallyStable ↔ A.IsDiagonallyStable := by
  rw [permMatrix_mul_mul_transpose]
  exact isDiagonallyStable_submatrix_equiv_iff A σ

end SubmatrixAndPermutation

/-! ### 3. Hurwitz Stability, Diagonal Entries, and Diagonal Matrices -/

section HurwitzAndDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma real_imag_eigen_split {M : Matrix ι ι ℝ} {z : ℂ} {w : ι → ℂ}
    (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

/-- **Diagonal stability implies Hurwitz stability (weight form)**: if
`A.IsDiagonallyStableWith d`, then every complex eigenvalue of `A` has strictly negative real part.
-/
theorem IsDiagonallyStableWith.isHurwitzStable {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) : A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hAw
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    ext i
    exact Complex.ext (by simpa [u] using congrFun hcon.1 i)
      (by simpa [v] using congrFun hcon.2 i)
  have hsplit : A *ᵥ u = z.re • u - z.im • v ∧ A *ᵥ v = z.im • u + z.re • v :=
    real_imag_eigen_split hAw
  let D : Matrix ι ι ℝ := diagonal d
  have hDpos : D.PosDef := h.diagonal_posDef
  have huD_nonneg : 0 ≤ u ⬝ᵥ (D *ᵥ u) := by
    simpa only [star_trivial] using hDpos.posSemidef.dotProduct_mulVec_nonneg u
  have hvD_nonneg : 0 ≤ v ⬝ᵥ (D *ᵥ v) := by
    simpa only [star_trivial] using hDpos.posSemidef.dotProduct_mulVec_nonneg v
  have hD_sum_pos : 0 < u ⬝ᵥ (D *ᵥ u) + v ⬝ᵥ (D *ᵥ v) := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg
        (by simpa only [star_trivial] using hDpos.dotProduct_mulVec_pos hu) hvD_nonneg
    · exact add_pos_of_nonneg_of_pos huD_nonneg
        (by simpa only [star_trivial] using hDpos.dotProduct_mulVec_pos hv)
  have hcross : u ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ (D *ᵥ u) := by
    calc
      u ⬝ᵥ (D *ᵥ v) = (u ᵥ* D) ⬝ᵥ v := dotProduct_mulVec u D v
      _ = (Dᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = (D *ᵥ u) ⬝ᵥ v := by rw [diagonal_transpose]
      _ = v ⬝ᵥ (D *ᵥ u) := dotProduct_comm _ _
  have hquad := (isDiagonallyStableWith_iff_dotProduct_diagonal_mul A d).mp h
  have hu_neg_nonpos : u ⬝ᵥ ((D * A) *ᵥ u) ≤ 0 := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hquad.2 u hu).le
  have hv_neg_nonpos : v ⬝ᵥ ((D * A) *ᵥ v) ≤ 0 := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hquad.2 v hv).le
  have hsum_lt : u ⬝ᵥ ((D * A) *ᵥ u) + v ⬝ᵥ ((D * A) *ᵥ v) < 0 := by
    rcases huv_ne with hu | hv
    · exact add_lt_of_lt_of_nonpos (hquad.2 u hu) hv_neg_nonpos
    · exact add_lt_of_nonpos_of_lt hu_neg_nonpos (hquad.2 v hv)
  have hrate :
      u ⬝ᵥ ((D * A) *ᵥ u) + v ⬝ᵥ ((D * A) *ᵥ v) =
        z.re * (u ⬝ᵥ (D *ᵥ u) + v ⬝ᵥ (D *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hsplit.1, hsplit.2, mulVec_sub, mulVec_add,
      mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcross]
    ring
  rw [hrate] at hsum_lt
  nlinarith

/-- **Diagonal stability implies Hurwitz stability**: every diagonally stable real square matrix
is Hurwitz stable. -/
theorem IsDiagonallyStable.isHurwitzStable {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) :
    A.IsHurwitzStable := by
  obtain ⟨d, hd⟩ := h
  exact hd.isHurwitzStable

/-- Every diagonally stable matrix has nonzero determinant. -/
theorem IsDiagonallyStable.det_ne_zero {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) :
    A.det ≠ 0 :=
  h.isHurwitzStable.det_ne_zero

/-- Every diagonally stable matrix is invertible (`IsUnit A`). -/
theorem IsDiagonallyStable.isUnit {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) : IsUnit A :=
  h.isHurwitzStable.isUnit

/-- The determinant of a diagonally stable matrix satisfies `0 < (-1) ^ Fintype.card ι * A.det`.
-/
theorem IsDiagonallyStable.neg_one_pow_mul_det_pos {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) :
    0 < (-1 : ℝ) ^ Fintype.card ι * A.det :=
  h.isHurwitzStable.neg_one_pow_mul_det_pos

/-- On a nonempty finite index type, every diagonally stable matrix has strictly negative trace. -/
theorem IsDiagonallyStable.trace_neg [Nonempty ι] {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) :
    A.trace < 0 :=
  h.isHurwitzStable.trace_neg

/-- Every diagonal entry of a diagonally stable matrix (with weight `d`) is strictly negative. -/
theorem IsDiagonallyStableWith.diag_neg {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : A.IsDiagonallyStableWith d) (i : ι) : A i i < 0 := by
  have hne : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨i, by simp⟩
  have hq := ((isDiagonallyStableWith_iff_dotProduct_diagonal_mul A d).mp h).2
    (Pi.single i (1 : ℝ)) hne
  have heval : Pi.single i (1 : ℝ) ⬝ᵥ ((diagonal d * A) *ᵥ Pi.single i (1 : ℝ)) = d i * A i i := by
    simp [mulVec_single]
  rw [heval] at hq
  exact neg_of_mul_neg_right hq (h.pos i).le

/-- Every diagonal entry of a diagonally stable matrix is strictly negative. -/
theorem IsDiagonallyStable.diag_neg {A : Matrix ι ι ℝ} (h : A.IsDiagonallyStable) (i : ι) :
    A i i < 0 := by
  obtain ⟨d, hd⟩ := h
  exact hd.diag_neg i

/-- Characterization of `IsDiagonallyStableWith` for diagonal matrices:
`(diagonal a).IsDiagonallyStableWith w` iff every `w i > 0` and every `a i < 0`. -/
theorem isDiagonallyStableWith_diagonal_iff (a w : ι → ℝ) :
    (diagonal a).IsDiagonallyStableWith w ↔ (∀ i, 0 < w i) ∧ ∀ i, a i < 0 := by
  have hmat :
      -((diagonal a)ᵀ * diagonal w + diagonal w * diagonal a) =
        diagonal (fun i ↦ -(2 * w i * a i)) := by
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add,
      diagonal_neg]
    congr 1; funext i; ring
  rw [isDiagonallyStableWith_iff, hmat, posDef_diagonal_iff]
  constructor
  · rintro ⟨hw, hneg⟩
    refine ⟨hw, fun i ↦ ?_⟩
    have hi := hneg i
    nlinarith [hw i]
  · rintro ⟨hw, ha⟩
    exact ⟨hw, fun i ↦ by nlinarith [hw i, ha i]⟩

/-- A real diagonal matrix `diagonal a` is diagonally stable iff every entry `a i < 0`. -/
@[grind =]
theorem isDiagonallyStable_diagonal_iff (a : ι → ℝ) :
    (diagonal a).IsDiagonallyStable ↔ ∀ i, a i < 0 := by
  constructor
  · intro h i
    simpa only [diagonal_apply_eq] using h.diag_neg i
  · intro ha
    exact ⟨fun _ ↦ 1, (isDiagonallyStableWith_diagonal_iff a fun _ ↦ 1).mpr
      ⟨fun _ ↦ zero_lt_one, ha⟩⟩

/-- **Negative diagonal matrices**: `diagonal (-δ)` is diagonally stable iff `∀ i, 0 < δ i`. -/
@[grind =]
theorem isDiagonallyStable_diagonal_neg_iff (δ : ι → ℝ) :
    (diagonal (-δ)).IsDiagonallyStable ↔ ∀ i, 0 < δ i := by
  rw [isDiagonallyStable_diagonal_iff]
  exact forall_congr' fun i ↦ neg_lt_zero

/-- The negative identity matrix `-1 : Matrix ι ι ℝ` is diagonally stable. -/
theorem isDiagonallyStable_neg_one : (-1 : Matrix ι ι ℝ).IsDiagonallyStable := by
  have hneg1 : (-1 : Matrix ι ι ℝ) = diagonal (-(fun _ : ι ↦ (1 : ℝ))) := by
    rw [← diagonal_one, diagonal_neg]; rfl
  rw [hneg1, isDiagonallyStable_diagonal_neg_iff]
  intro _; exact zero_lt_one

/-- On a nonempty finite index type, the zero matrix is not diagonally stable. -/
theorem not_isDiagonallyStable_zero [Nonempty ι] : ¬(0 : Matrix ι ι ℝ).IsDiagonallyStable :=
  fun h ↦ not_isHurwitzStable_zero h.isHurwitzStable

/-- On a nonempty finite index type, the identity matrix is not diagonally stable. -/
theorem not_isDiagonallyStable_one [Nonempty ι] : ¬(1 : Matrix ι ι ℝ).IsDiagonallyStable :=
  fun h ↦ not_isHurwitzStable_one h.isHurwitzStable

end HurwitzAndDiagonal

/-! ### 4. Block-Triangular Diagonal Stability -/

section BlockTriangular

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Every real positive-definite matrix `S : Matrix m m ℝ` satisfies a uniform quadratic
coercivity bound `c * (u ⬝ᵥ u) ≤ u ⬝ᵥ S *ᵥ u` for some `c > 0`. -/
theorem PosDef.exists_pos_mul_dotProduct_le {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : m → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (S *ᵥ u) := by
  classical
  obtain ⟨c, _, hc, _, hbound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ S) continuous_const fun _ ↦ hS
  refine ⟨c, hc, fun u ↦ ?_⟩
  have hu := (hbound () (WithLp.toLp 2 u)).1
  have hnorm : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [Matrix.toQuadraticForm'_apply] at hu
  simpa only [WithLp.ofLp_toLp, hnorm] using hu

private lemma euclideanSpace_norm_sq_toLp {m : Type*} [Fintype m] (u : m → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma abs_dotProduct_mulVec_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    |u ⬝ᵥ (B *ᵥ v)| ≤ ‖B‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let uE : EuclideanSpace ℝ m := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ n := WithLp.toLp 2 v
  let BvE : EuclideanSpace ℝ m := WithLp.toLp 2 (B *ᵥ v)
  have hinner : ⟪uE, BvE⟫ = u ⬝ᵥ (B *ᵥ v) := by
    simp only [uE, BvE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcs : |u ⬝ᵥ (B *ᵥ v)| ≤ ‖uE‖ * ‖BvE‖ := by
    simpa only [hinner, Real.norm_eq_abs] using abs_real_inner_le_norm uE BvE
  have hBv : ‖BvE‖ ≤ ‖B‖ * ‖vE‖ := B.l2_opNorm_mulVec vE
  calc
    |u ⬝ᵥ (B *ᵥ v)| ≤ ‖uE‖ * ‖BvE‖ := hcs
    _ ≤ ‖uE‖ * (‖B‖ * ‖vE‖) := mul_le_mul_of_nonneg_left hBv (norm_nonneg uE)
    _ = ‖B‖ * ‖uE‖ * ‖vE‖ := by ring

/-- **Upper block-triangular diagonal stability**: `fromBlocks A₁₁ A₁₂ 0 A₂₂` is diagonally
stable if and only if both diagonal blocks `A₁₁` and `A₂₂` are diagonally stable. -/
theorem isDiagonallyStable_fromBlocks_zero₂₁_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A₁₁ : Matrix m m ℝ) (A₁₂ : Matrix m n ℝ)
    (A₂₂ : Matrix n n ℝ) :
    (fromBlocks A₁₁ A₁₂ 0 A₂₂).IsDiagonallyStable ↔
      A₁₁.IsDiagonallyStable ∧ A₂₂.IsDiagonallyStable := by
  constructor
  · intro h
    have h₁ : (fromBlocks A₁₁ A₁₂ 0 A₂₂).submatrix Sum.inl Sum.inl = A₁₁ := by
      ext i j; exact fromBlocks_apply₁₁ A₁₁ A₁₂ 0 A₂₂ i j
    have h₂ : (fromBlocks A₁₁ A₁₂ 0 A₂₂).submatrix Sum.inr Sum.inr = A₂₂ := by
      ext i j; exact fromBlocks_apply₂₂ A₁₁ A₁₂ 0 A₂₂ i j
    exact ⟨h₁ ▸ h.submatrix Sum.inl_injective, h₂ ▸ h.submatrix Sum.inr_injective⟩
  · rintro ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    let S₁ : Matrix m m ℝ := -(A₁₁ᵀ * diagonal d₁ + diagonal d₁ * A₁₁)
    let S₂ : Matrix n n ℝ := -(A₂₂ᵀ * diagonal d₂ + diagonal d₂ * A₂₂)
    obtain ⟨c₁, hc₁, hS₁⟩ := hd₁.neg_posDef.exists_pos_mul_dotProduct_le
    obtain ⟨c₂, hc₂, hS₂⟩ := hd₂.neg_posDef.exists_pos_mul_dotProduct_le
    let B : Matrix m n ℝ := diagonal d₁ * A₁₂
    let K : ℝ := ‖B‖
    let ε : ℝ := c₁ * c₂ / (4 * K ^ 2 + 1)
    have hden : 0 < 4 * K ^ 2 + 1 := by positivity
    have hε : 0 < ε := div_pos (mul_pos hc₁ hc₂) hden
    let d : m ⊕ n → ℝ := Sum.elim (ε • d₁) d₂
    refine ⟨d, fun x ↦ ?_, ?_⟩
    · cases x with
      | inl i => exact mul_pos hε (hd₁.pos i)
      | inr j => exact hd₂.pos j
    · let M : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks A₁₁ A₁₂ 0 A₂₂
      let Q : Matrix (m ⊕ n) (m ⊕ n) ℝ := -(Mᵀ * diagonal d + diagonal d * M)
      have hQ_symm : Q.IsHermitian := isHermitian_neg_transpose_mul_diagonal_add M d
      refine PosDef.of_dotProduct_mulVec_pos hQ_symm fun x hx ↦ ?_
      rw [star_trivial]
      let u : m → ℝ := x ∘ Sum.inl
      let v : n → ℝ := x ∘ Sum.inr
      have hx_elim : x = Sum.elim u v := (Sum.elim_comp_inl_inr x).symm
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hx
        rw [hx_elim, hcon.1, hcon.2]
        ext i; cases i <;> rfl
      have hD : diagonal d = fromBlocks (ε • diagonal d₁) 0 0 (diagonal d₂) := by
        dsimp only [d]
        rw [← diagonal_smul, fromBlocks_diagonal]
      have hQ_eq : Q = fromBlocks (ε • S₁) (-(ε • B)) (-(ε • Bᵀ)) S₂ := by
        have hMT : Mᵀ = fromBlocks A₁₁ᵀ 0 A₁₂ᵀ A₂₂ᵀ := by
          simp only [M, fromBlocks_transpose, transpose_zero]
        have hB_T : Bᵀ = A₁₂ᵀ * diagonal d₁ := by
          simp only [B, transpose_mul, diagonal_transpose]
        dsimp only [Q]
        rw [hMT, hD, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, fromBlocks_neg]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
          Matrix.smul_mul, ← smul_add, smul_neg, S₁, S₂, B, hB_T]
      have hquad_id :
          x ⬝ᵥ (Q *ᵥ x) = ε * (u ⬝ᵥ (S₁ *ᵥ u)) + v ⬝ᵥ (S₂ *ᵥ v) - 2 * ε * (u ⬝ᵥ (B *ᵥ v)) := by
        have hcross : v ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ v) := by
          calc
            v ⬝ᵥ (Bᵀ *ᵥ u) = (v ᵥ* Bᵀ) ⬝ᵥ u := dotProduct_mulVec v Bᵀ u
            _ = (B *ᵥ v) ⬝ᵥ u := by rw [vecMul_transpose]
            _ = u ⬝ᵥ (B *ᵥ v) := dotProduct_comm _ _
        have h1 : (Q *ᵥ x) ∘ Sum.inl = ε • (S₁ *ᵥ u) - ε • (B *ᵥ v) := by
          ext i
          rw [hQ_eq, fromBlocks_mulVec]
          simp [u, v, sub_eq_add_neg, neg_mulVec, smul_mulVec]
        have h2 : (Q *ᵥ x) ∘ Sum.inr = -(ε • (Bᵀ *ᵥ u)) + S₂ *ᵥ v := by
          ext j
          rw [hQ_eq, fromBlocks_mulVec]
          simp [u, v, neg_mulVec, smul_mulVec]
        rw [dotProduct_block, h1, h2]
        change u ⬝ᵥ (ε • (S₁ *ᵥ u) - ε • (B *ᵥ v)) + v ⬝ᵥ (-(ε • (Bᵀ *ᵥ u)) + S₂ *ᵥ v) = _
        rw [dotProduct_sub, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
        ring
      have hU : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := euclideanSpace_norm_sq_toLp u
      have hV : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := euclideanSpace_norm_sq_toLp v
      have hB_abs : |u ⬝ᵥ (B *ᵥ v)| ≤ K * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ :=
        abs_dotProduct_mulVec_le_l2_opNorm B u v
      have hsq_amgm :
          0 ≤ ε * (c₁ * ‖WithLp.toLp 2 u‖ - 2 * K * ‖WithLp.toLp 2 v‖) ^ 2 := by
        positivity
      have hcross_bound :
          2 * ε * (u ⬝ᵥ (B *ᵥ v)) ≤
            (ε * c₁ / 2) * (u ⬝ᵥ u) + (2 * ε * K ^ 2 / c₁) * (v ⬝ᵥ v) := by
        have h1 : u ⬝ᵥ (B *ᵥ v) ≤ K * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ :=
          (le_abs_self _).trans hB_abs
        have h2 :
            2 * ε * (K * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) ≤
              (ε * c₁ / 2) * ‖WithLp.toLp 2 u‖ ^ 2 +
                (2 * ε * K ^ 2 / c₁) * ‖WithLp.toLp 2 v‖ ^ 2 := by
          have hmul :
              2 * c₁ * (2 * ε * (K * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) ≤
                2 * c₁ * ((ε * c₁ / 2) * ‖WithLp.toLp 2 u‖ ^ 2 +
                  (2 * ε * K ^ 2 / c₁) * ‖WithLp.toLp 2 v‖ ^ 2) := by
            have hc1_ne : c₁ ≠ 0 := hc₁.ne'
            have hpoly :
                2 * c₁ * ((ε * c₁ / 2) * ‖WithLp.toLp 2 u‖ ^ 2 +
                    (2 * ε * K ^ 2 / c₁) * ‖WithLp.toLp 2 v‖ ^ 2) -
                  2 * c₁ * (2 * ε * (K * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) =
                ε * (c₁ * ‖WithLp.toLp 2 u‖ - 2 * K * ‖WithLp.toLp 2 v‖) ^ 2 := by
              field_simp [hc1_ne]
              ring
            linarith [hsq_amgm, hpoly]
          exact le_of_mul_le_mul_left hmul (by linarith)
        rw [hU, hV] at h2
        linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * ε)]
      have hc2_bound : 2 * ε * K ^ 2 / c₁ ≤ c₂ / 2 := by
        have h1 : 2 * ε * K ^ 2 / c₁ = c₂ * (2 * K ^ 2 / (4 * K ^ 2 + 1)) := by
          dsimp [ε]
          field_simp [hc₁.ne', hden.ne']
        have h2 : 2 * K ^ 2 / (4 * K ^ 2 + 1) ≤ (1 / 2 : ℝ) := by
          rw [div_le_div_iff₀ hden zero_lt_two]
          linarith
        rw [h1]
        nlinarith
      have hS1_u : (ε * c₁) * (u ⬝ᵥ u) ≤ ε * (u ⬝ᵥ (S₁ *ᵥ u)) := by
        calc
          (ε * c₁) * (u ⬝ᵥ u) = ε * (c₁ * (u ⬝ᵥ u)) := by ring
          _ ≤ ε * (u ⬝ᵥ (S₁ *ᵥ u)) := mul_le_mul_of_nonneg_left (hS₁ u) hε.le
      have hS2_v : c₂ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S₂ *ᵥ v) := hS₂ v
      have hvv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have huu_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hlower :
          (ε * c₁ / 2) * (u ⬝ᵥ u) + (c₂ / 2) * (v ⬝ᵥ v) ≤ x ⬝ᵥ (Q *ᵥ x) := by
        have hvv_coef : (c₂ / 2) * (v ⬝ᵥ v) ≤ (c₂ - 2 * ε * K ^ 2 / c₁) * (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_right (by linarith) hvv_nonneg
        linarith [hquad_id, hS1_u, hS2_v, hcross_bound, hvv_coef]
      have hstrict : 0 < (ε * c₁ / 2) * (u ⬝ᵥ u) + (c₂ / 2) * (v ⬝ᵥ v) := by
        rcases huv_ne with hu | hv
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
          have huu_pos : 0 < u ⬝ᵥ u :=
            Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (u k))
              ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
          exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) huu_pos)
            (mul_nonneg (by positivity) hvv_nonneg)
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
          have hvv_pos : 0 < v ⬝ᵥ v :=
            Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k))
              ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) huu_nonneg)
            (mul_pos (by positivity) hvv_pos)
      exact hstrict.trans_le hlower

/-- **Lower block-triangular diagonal stability**: `fromBlocks A₁₁ 0 A₂₁ A₂₂` is diagonally
stable if and only if both diagonal blocks `A₁₁` and `A₂₂` are diagonally stable. -/
theorem isDiagonallyStable_fromBlocks_zero₁₂_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A₁₁ : Matrix m m ℝ) (A₂₁ : Matrix n m ℝ)
    (A₂₂ : Matrix n n ℝ) :
    (fromBlocks A₁₁ 0 A₂₁ A₂₂).IsDiagonallyStable ↔
      A₁₁.IsDiagonallyStable ∧ A₂₂.IsDiagonallyStable := by
  rw [← isDiagonallyStable_transpose_iff, fromBlocks_transpose, transpose_zero,
    isDiagonallyStable_fromBlocks_zero₂₁_iff, isDiagonallyStable_transpose_iff,
    isDiagonallyStable_transpose_iff]

/-- **Block-diagonal diagonal stability**: `fromBlocks A₁₁ 0 0 A₂₂` is diagonally stable if and
only if both diagonal blocks `A₁₁` and `A₂₂` are diagonally stable. -/
theorem isDiagonallyStable_fromBlocks_zero_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A₁₁ : Matrix m m ℝ) (A₂₂ : Matrix n n ℝ) :
    (fromBlocks A₁₁ 0 0 A₂₂).IsDiagonallyStable ↔
      A₁₁.IsDiagonallyStable ∧ A₂₂.IsDiagonallyStable :=
  isDiagonallyStable_fromBlocks_zero₂₁_iff A₁₁ 0 A₂₂

end BlockTriangular

/-! ### 5. Nontrivial `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- **Nontrivial positive witness**: the non-symmetric, non-triangular `2 × 2` real matrix
`A = Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![-1 / 2, -3 / 2]]` is diagonally stable with weight
`fun _ ↦ 1`, hence Hurwitz stable. -/
theorem isDiagonallyStable_fin_two_nonSymm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![-1 / 2, -3 / 2]]
    ¬A.IsSymm ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A.IsDiagonallyStableWith (fun _ ↦ 1) ∧
      A.IsDiagonallyStable ∧ A.IsHurwitzStable := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![-1 / 2, -3 / 2]]
  have hnsymm : ¬A.IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    norm_num [A] at h01
  have h01 : A 0 1 ≠ 0 := by norm_num [A]
  have h10 : A 1 0 ≠ 0 := by norm_num [A]
  have hmat :
      -(Aᵀ * diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) + diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * A) =
        diagonal ![1, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, diagonal_apply, vecHead, vecTail, Function.swap]
  have hw : A.IsDiagonallyStableWith (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ zero_lt_one, ?_⟩
    rw [hmat, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  exact ⟨hnsymm, h01, h10, hw, hw.isDiagonallyStable, hw.isDiagonallyStable.isHurwitzStable⟩

/-- **Nontrivial negative witness**: the `2 × 2` real matrix
`B = Matrix.of ![![(0 : ℝ), 1], ![-1, -2]]` is Hurwitz stable (with eigenvalues `-1, -1`),
yet is not diagonally stable (since `B 0 0 = 0`). -/
theorem isHurwitzStable_and_not_isDiagonallyStable_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, -2]]
    B.IsHurwitzStable ∧ ¬B.IsDiagonallyStable := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, -2]]
  have hhur : B.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, trace_fin_two, det_fin_two]
    norm_num [B]
  have hnot : ¬B.IsDiagonallyStable := by
    intro h
    have h00 := h.diag_neg 0
    norm_num [B] at h00
  exact ⟨hhur, hnot⟩

end Witnesses

end Matrix

end

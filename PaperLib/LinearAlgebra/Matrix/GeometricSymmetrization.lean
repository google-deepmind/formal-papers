/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PaperLib.Combinatorics.Digraph.Components
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Geometric Symmetrization, Diagonal Similarity, and Kolotilina's Perron Root Bounds

This module develops geometric symmetrization and diagonal similarity for square matrices and
establishes Kolotilina's spectral radius comparison and equality rigidity theorems for nonnegative
and irreducible real matrices under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Geometric symmetrization**: `Matrix.geometricSymmetrization` ($S(A)_{ij} = \sqrt{A_{ij}
   A_{ji}}$), symmetry, nonnegativity, transpose/submatrix compatibility, and symmetry fixed-point
   characterization.
2. **Diagonal similarity**: `Matrix.IsDiagSimilar` over commutative rings, equivalence laws,
   diagonal matrix conjugation, characteristic polynomial and Perron root invariance, and symmetry
   rigidity for `(0, 1)`-matrices diagonally similar to a symmetric matrix.
3. **Kolotilina's Perron root bound and equality characterization**:
   `Matrix.perronRoot_geometricSymmetrization_le` ($\rho(S(A)) \le \rho(A)$ for every finite
   nonnegative matrix) and
   `Matrix.IsIrreducible.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar` (for irreducible
   `A`, $\rho(S(A)) = \rho(A)$ iff `A` is diagonally similar to $S(A)$).
4. **Concrete witnesses**: positive asymmetric diagonal-similarity witness
   `Matrix.finTwoAsymDiagSimilar`, reducible sharpness witness `Matrix.finTwoUpperUnit`, and
   irreducible strict-inequality witness `Matrix.finThreeCycleMatrix`.

## Main definitions

* `Matrix.geometricSymmetrization`: entrywise geometric symmetrization
  $S(A)_{ij} = \sqrt{A_{ij} A_{ji}}$ of a real square matrix.
* `Matrix.IsDiagSimilar`: diagonal similarity $A_{ij} = d_i^{-1} B_{ij} d_j$ for unit scalars
  `d : ι → Rˣ` over a commutative ring `R`.
* `Matrix.finTwoAsymDiagSimilar`, `Matrix.finTwoUpperUnit`, `Matrix.finThreeCycleMatrix`:
  low-dimensional matrices illustrating equality, irreducibility sharpness, and strict inequality.

## Main results

* `Matrix.isSymm_geometricSymmetrization`, `Matrix.geometricSymmetrization_nonneg`,
  `Matrix.geometricSymmetrization_eq_self_iff_isSymm`: basic symmetry, nonnegativity, and
  fixed-point properties of `Matrix.geometricSymmetrization`.
* `Matrix.isDiagSimilar_iff_exists_diagonal`, `Matrix.IsDiagSimilar.charpoly_eq`,
  `Matrix.perronRoot_eq_of_charpoly_eq`, `Matrix.IsDiagSimilar.perronRoot_eq`,
  `Matrix.IsDiagSimilar.isSymm_of_zero_one`: diagonal conjugation, spectral invariance, and
  `(0, 1)`-symmetry rigidity.
* `Matrix.perronRoot_geometricSymmetrization_le`: Kolotilina's Perron root lower bound
  `perronRoot A.geometricSymmetrization ≤ perronRoot A` for every finite nonnegative matrix `A`.
* `Matrix.IsIrreducible.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar`: characterization
  of equality `perronRoot A.geometricSymmetrization = perronRoot A` via diagonal similarity for
  irreducible matrices.
* `Matrix.isDiagSimilar_finTwoAsymDiagSimilar`, `Matrix.perronRoot_finTwoAsymDiagSimilar`,
  `Matrix.not_isDiagSimilar_finTwoUpperUnit`,
  `Matrix.perronRoot_geometricSymmetrization_lt_finThreeCycleMatrix`: concrete `Fin 2` and `Fin 3`
  regime witnesses.

## References

* L. Yu. Kolotilina, *Lower bounds for the Perron root of a nonnegative matrix*, Linear Algebra
  and its Applications **180** (1993), 133–151, `doi:10.1016/0024-3795(93)90528-v`.
* L. Elsner, C. R. Johnson, and J. A. Dias da Silva, *The Perron root of a weighted geometric mean
  of nonnegative matrices*, Linear and Multilinear Algebra (1988),
  `doi:10.1080/03081088808817892`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `ISBN 978-0-89871-321-3`, `doi:10.1137/1.9781611971262`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `ISBN 978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
* Kevin Fung, Johnny Lim, *On the spectrum and energy of digraphs with self-loops*,
  arXiv:2508.07004 (2025) (source licensed under CC BY 4.0).

## Tags

geometric symmetrization, diagonal similarity, Perron root, spectral radius, irreducible matrix
-/

public section

open scoped Matrix
open Polynomial Relation

namespace Matrix

/-! ### 1. Geometric symmetrization of real square matrices -/

section GeometricSymmetrization

variable {ι κ : Type*}

/-- The geometric symmetrization $S(A)$ of a real square matrix `A`, with entries
$S(A)_{ij} = \sqrt{A_{ij} A_{ji}}$. -/
@[expose] noncomputable def geometricSymmetrization (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (A i j * A j i)

/-- Definitional expansion of `Matrix.geometricSymmetrization`. -/
theorem geometricSymmetrization_def (A : Matrix ι ι ℝ) :
    A.geometricSymmetrization = Matrix.of fun i j ↦ Real.sqrt (A i j * A j i) := rfl

/-- Entrywise formula for `Matrix.geometricSymmetrization`. -/
@[simp, grind =]
theorem geometricSymmetrization_apply (A : Matrix ι ι ℝ) (i j : ι) :
    A.geometricSymmetrization i j = Real.sqrt (A i j * A j i) := rfl

/-- The geometric symmetrization of any real square matrix is symmetric. -/
theorem isSymm_geometricSymmetrization (A : Matrix ι ι ℝ) : A.geometricSymmetrization.IsSymm := by
  ext i j; simp [mul_comm]

/-- Every entry of `A.geometricSymmetrization` is nonnegative. -/
theorem geometricSymmetrization_nonneg (A : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ A.geometricSymmetrization i j := Real.sqrt_nonneg _

/-- The geometric symmetrization of the zero matrix is zero. -/
@[simp]
theorem geometricSymmetrization_zero : (0 : Matrix ι ι ℝ).geometricSymmetrization = 0 := by
  ext i j; simp

/-- Geometric symmetrization is invariant under matrix transpose. -/
@[simp]
theorem geometricSymmetrization_transpose (A : Matrix ι ι ℝ) :
    Aᵀ.geometricSymmetrization = A.geometricSymmetrization := by
  ext i j; simp [mul_comm]

/-- Geometric symmetrization commutes with symmetric submatrix restriction. -/
@[simp]
theorem geometricSymmetrization_submatrix (A : Matrix ι ι ℝ) (f : κ → ι) :
    (A.submatrix f f).geometricSymmetrization = A.geometricSymmetrization.submatrix f f := by
  ext i j; simp

/-- Geometric symmetrization commutes with principal submatrix restriction `submatrixClass`. -/
@[simp]
theorem geometricSymmetrization_submatrixClass (A : Matrix ι ι ℝ) (J : Set ι) :
    (submatrixClass A J).geometricSymmetrization =
      submatrixClass A.geometricSymmetrization J := by
  ext i j; simp [submatrixClass_apply]

/-- An entrywise nonnegative symmetric real matrix equals its own geometric symmetrization. -/
theorem geometricSymmetrization_eq_self_of_isSymm {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hsymm : A.IsSymm) : A.geometricSymmetrization = A := by
  ext i j
  rw [geometricSymmetrization_apply, hsymm.apply i j, ← sq, Real.sqrt_sq (hA i j)]

/-- An entrywise nonnegative real matrix equals its geometric symmetrization iff it is
symmetric. -/
theorem geometricSymmetrization_eq_self_iff_isSymm {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.geometricSymmetrization = A ↔ A.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_geometricSymmetrization A, geometricSymmetrization_eq_self_of_isSymm hA⟩

end GeometricSymmetrization

/-! ### 2. Diagonal similarity and spectral invariance -/

section DiagonalSimilarity

variable {ι R : Type*}

section CommRing

variable [CommRing R]

/-- Two square matrices `A` and `B` over a commutative ring `R` are diagonally similar if there
exist unit scalars `d : ι → Rˣ` such that $A_{ij} = d_i^{-1} B_{ij} d_j$ for all `i, j`. -/
@[expose] def IsDiagSimilar (A B : Matrix ι ι R) : Prop :=
  ∃ d : ι → Rˣ, ∀ i j, A i j = ↑(d i)⁻¹ * B i j * ↑(d j)

/-- Definitional expansion of `Matrix.IsDiagSimilar`. -/
theorem isDiagSimilar_def (A B : Matrix ι ι R) :
    A.IsDiagSimilar B = ∃ d : ι → Rˣ, ∀ i j, A i j = ↑(d i)⁻¹ * B i j * ↑(d j) := rfl

/-- Entrywise scaling characterization of `Matrix.IsDiagSimilar`. -/
@[grind =]
theorem isDiagSimilar_iff {A B : Matrix ι ι R} :
    A.IsDiagSimilar B ↔ ∃ d : ι → Rˣ, ∀ i j, A i j = ↑(d i)⁻¹ * B i j * ↑(d j) := Iff.rfl

/-- Every square matrix is diagonally similar to itself. -/
@[simp]
theorem isDiagSimilar_refl (A : Matrix ι ι R) : A.IsDiagSimilar A :=
  ⟨fun _ ↦ 1, fun i j ↦ by simp⟩

private theorem eq_diag_conj_symm {A B : Matrix ι ι R} {d : ι → Rˣ}
    (hd : ∀ i j, A i j = ↑(d i)⁻¹ * B i j * ↑(d j)) (i j : ι) :
    B i j = ↑(d i) * A i j * ↑(d j)⁻¹ := by
  rw [hd i j]
  calc B i j = (↑(d i) * ↑(d i)⁻¹) * B i j * (↑(d j) * ↑(d j)⁻¹) := by
          simp only [Units.mul_inv, one_mul, mul_one]
    _ = ↑(d i) * (↑(d i)⁻¹ * B i j * ↑(d j)) * ↑(d j)⁻¹ := by ring

/-- Diagonal similarity is symmetric. -/
theorem IsDiagSimilar.symm {A B : Matrix ι ι R} (h : A.IsDiagSimilar B) : B.IsDiagSimilar A := by
  obtain ⟨d, hd⟩ := h
  refine ⟨fun i ↦ (d i)⁻¹, fun i j ↦ ?_⟩
  rw [inv_inv]
  exact eq_diag_conj_symm hd i j

/-- Diagonal similarity is transitive. -/
theorem IsDiagSimilar.trans {A B C : Matrix ι ι R} (hAB : A.IsDiagSimilar B)
    (hBC : B.IsDiagSimilar C) : A.IsDiagSimilar C := by
  obtain ⟨d₁, hd₁⟩ := hAB
  obtain ⟨d₂, hd₂⟩ := hBC
  refine ⟨fun i ↦ d₂ i * d₁ i, fun i j ↦ ?_⟩
  have hinv : (((d₂ i * d₁ i)⁻¹ : Rˣ) : R) = (↑(d₁ i)⁻¹ : R) * ↑(d₂ i)⁻¹ := by
    rw [_root_.mul_inv_rev, Units.val_mul]
  have hval : (↑(d₂ j * d₁ j) : R) = ↑(d₂ j) * ↑(d₁ j) := Units.val_mul _ _
  rw [hd₁ i j, hd₂ i j, hinv, hval]
  ring

/-- Matrix-product characterization of `IsDiagSimilar` via invertible diagonal matrices. -/
theorem isDiagSimilar_iff_exists_diagonal [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R} :
    A.IsDiagSimilar B ↔
      ∃ d : ι → Rˣ,
        A = diagonal (fun i ↦ (↑(d i)⁻¹ : R)) * B * diagonal (fun i ↦ (↑(d i) : R)) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, ?_⟩, fun ⟨d, hd⟩ ↦ ⟨d, fun i j ↦ ?_⟩⟩
  · ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hd i j]
  · rw [hd]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Diagonally similar matrices over a commutative ring have identical characteristic
polynomials. -/
theorem IsDiagSimilar.charpoly_eq [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}
    (h : A.IsDiagSimilar B) : A.charpoly = B.charpoly := by
  obtain ⟨d, rfl⟩ := isDiagSimilar_iff_exists_diagonal.mp h
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hunit : (fun i : ι ↦ (↑(d i) : R) * ↑(d i)⁻¹) = fun _ ↦ (1 : R) :=
    funext fun i ↦ Units.mul_inv (d i)
  rw [hunit, Matrix.diagonal_one, Matrix.one_mul]

/-- Any `(0, 1)`-matrix diagonally similar to a symmetric matrix over a commutative ring is
itself symmetric. -/
theorem IsDiagSimilar.isSymm_of_zero_one {A B : Matrix ι ι R}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hB : B.IsSymm) (hsim : A.IsDiagSimilar B) :
    A.IsSymm := by
  obtain ⟨d, hd⟩ := hsim
  have hB_eq : ∀ i j, B i j = ↑(d i) * A i j * ↑(d j)⁻¹ := eq_diag_conj_symm hd
  ext i j
  rw [Matrix.transpose_apply]
  rcases h01 i j with hij0 | hij1 <;> rcases h01 j i with hji0 | hji1
  · rw [hji0, hij0]
  · have hBij : B i j = 0 := by rw [hB_eq i j, hij0, mul_zero, zero_mul]
    have hBji : B j i = 0 := (hB.apply i j).trans hBij
    rw [hd j i, hBji, mul_zero, zero_mul, hij0]
  · have hBji : B j i = 0 := by rw [hB_eq j i, hji0, mul_zero, zero_mul]
    have hBij : B i j = 0 := (hB.apply j i).trans hBji
    rw [hji0, hd i j, hBij, mul_zero, zero_mul]
  · rw [hji1, hij1]

end CommRing

/-- Real square matrices with equal characteristic polynomials have equal Perron roots. -/
theorem perronRoot_eq_of_charpoly_eq [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A.charpoly = B.charpoly) : perronRoot A = perronRoot B := by
  have hC : (A.map Complex.ofReal).charpoly = (B.map Complex.ofReal).charpoly := by
    change (A.map (algebraMap ℝ ℂ)).charpoly = (B.map (algebraMap ℝ ℂ)).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, h]
  have hspec : spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hC]
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    hspec]

/-- Diagonally similar real matrices have equal Perron roots. -/
theorem IsDiagSimilar.perronRoot_eq [Fintype ι] {A B : Matrix ι ι ℝ} (h : A.IsDiagSimilar B) :
    perronRoot A = perronRoot B := by
  classical exact perronRoot_eq_of_charpoly_eq h.charpoly_eq

end DiagonalSimilarity

/-! ### 3. Kolotilina's Perron root bound and equality characterization -/

section Kolotilina

variable {ι : Type*} [Fintype ι]

private theorem exists_transpose_mulVec_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ}
    (hIrr : A.IsIrreducible) :
    ∃ (x y : ι → ℝ), (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      A *ᵥ x = perronRoot A • x ∧ Aᵀ *ᵥ y = perronRoot A • y := by
  obtain ⟨r, x, y, hr, hx, hy, hAx, hyA, -⟩ := exists_left_right_perron_eigenvectors hIrr
  have hr_eq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hIrr hr.le hx hAx
  rw [← mulVec_transpose] at hyA
  exact ⟨x, y, hx, hy, hr_eq ▸ hAx, hr_eq ▸ hyA⟩

private theorem sum_sq_geometricSymmetrization_identity {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hAx : A *ᵥ x = r • x) (hAy : Aᵀ *ᵥ y = r • y) (i : ι) :
    ∑ j : ι, (Real.sqrt (A j i * y j) - Real.sqrt (y i / x i) * Real.sqrt (A i j * x j)) ^ 2 =
      2 * Real.sqrt (y i / x i) *
        (r * Real.sqrt (x i * y i) -
          (A.geometricSymmetrization *ᵥ fun k ↦ Real.sqrt (x k * y k)) i) := by
  set c := Real.sqrt (y i / x i)
  set z : ι → ℝ := fun k ↦ Real.sqrt (x k * y k)
  have hc_sq : c ^ 2 = y i / x i := Real.sq_sqrt (div_nonneg (hy i).le (hx i).le)
  have hterm (j : ι) :
      (Real.sqrt (A j i * y j) - c * Real.sqrt (A i j * x j)) ^ 2 =
        A j i * y j + (y i / x i) * (A i j * x j) -
          2 * c * (A.geometricSymmetrization i j * z j) := by
    have hu_sq : Real.sqrt (A j i * y j) ^ 2 = A j i * y j :=
      Real.sq_sqrt (mul_nonneg (hA j i) (hy j).le)
    have hv_sq : Real.sqrt (A i j * x j) ^ 2 = A i j * x j :=
      Real.sq_sqrt (mul_nonneg (hA i j) (hx j).le)
    have huv : Real.sqrt (A j i * y j) * Real.sqrt (A i j * x j) =
        A.geometricSymmetrization i j * z j := by
      rw [geometricSymmetrization_apply, ← Real.sqrt_mul (mul_nonneg (hA j i) (hy j).le),
        ← Real.sqrt_mul (mul_nonneg (hA i j) (hA j i))]
      congr 1; ring
    calc (Real.sqrt (A j i * y j) - c * Real.sqrt (A i j * x j)) ^ 2
        = Real.sqrt (A j i * y j) ^ 2 + c ^ 2 * Real.sqrt (A i j * x j) ^ 2 -
            2 * c * (Real.sqrt (A j i * y j) * Real.sqrt (A i j * x j)) := by ring
      _ = A j i * y j + (y i / x i) * (A i j * x j) -
            2 * c * (A.geometricSymmetrization i j * z j) := by rw [hu_sq, hc_sq, hv_sq, huv]
  change ∑ j : ι, (Real.sqrt (A j i * y j) - c * Real.sqrt (A i j * x j)) ^ 2 =
    2 * c * (r * z i - (A.geometricSymmetrization *ᵥ z) i)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_x : ∑ j : ι, A i j * x j = r * x i := by
    simpa [mulVec, dotProduct] using congrFun hAx i
  have hsum_y : ∑ j : ι, A j i * y j = r * y i := by
    simpa [mulVec, dotProduct] using congrFun hAy i
  have hsum_z : ∑ j : ι, A.geometricSymmetrization i j * z j =
      (A.geometricSymmetrization *ᵥ z) i := rfl
  have hy_eq : y i = c * z i := by
    symm; dsimp [c, z]
    rw [← Real.sqrt_mul (div_nonneg (hy i).le (hx i).le)]
    have hxy : y i / x i * (x i * y i) = y i ^ 2 := by field_simp [(hx i).ne']
    rw [hxy, Real.sqrt_sq (hy i).le]
  have hdiv : y i / x i * (r * x i) = r * y i := by field_simp [(hx i).ne']
  rw [hsum_x, hsum_y, hsum_z, hdiv, hy_eq]
  ring

private theorem geometricSymmetrization_mulVec_sqrt_le {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hAx : A *ᵥ x = r • x) (hAy : Aᵀ *ᵥ y = r • y) :
    A.geometricSymmetrization *ᵥ (fun k ↦ Real.sqrt (x k * y k)) ≤
      r • (fun k ↦ Real.sqrt (x k * y k)) := fun i ↦ by
  have hid := sum_sq_geometricSymmetrization_identity hA hx hy hAx hAy i
  have hnn : 0 ≤ 2 * Real.sqrt (y i / x i) *
      (r * Real.sqrt (x i * y i) -
        (A.geometricSymmetrization *ᵥ fun k ↦ Real.sqrt (x k * y k)) i) :=
    hid ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_pos : 0 < 2 * Real.sqrt (y i / x i) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (hy i) (hx i)))
  simpa [Pi.smul_apply, smul_eq_mul] using sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hc_pos)

private theorem perronRoot_geometricSymmetrization_le_of_isIrreducible [Nonempty ι]
    {A : Matrix ι ι ℝ} (hIrr : A.IsIrreducible) :
    perronRoot A.geometricSymmetrization ≤ perronRoot A := by
  obtain ⟨x, y, hx, hy, hAx, hAy⟩ := exists_transpose_mulVec_perronRoot hIrr
  set z : ι → ℝ := fun k ↦ Real.sqrt (x k * y k)
  have hz : ∀ k, 0 < z k := fun k ↦ Real.sqrt_pos.mpr (mul_pos (hx k) (hy k))
  have hSz : A.geometricSymmetrization *ᵥ z ≤ perronRoot A • z :=
    geometricSymmetrization_mulVec_sqrt_le hIrr.nonneg hx hy hAx hAy
  obtain ⟨ρS, hρS_nn, hρS_eq, w, hw_nn, hw0, hSw⟩ :=
    exists_mulVec_eq_smul_of_nonneg (geometricSymmetrization_nonneg A)
  have hroot : perronRoot A.geometricSymmetrization = ρS := by
    rw [perronRoot_def, hρS_eq, ENNReal.toReal_ofReal hρS_nn]
  rw [hroot]
  exact le_of_smul_le_mulVec (geometricSymmetrization_nonneg A) hz hSz hw_nn hw0 hSw.ge

end Kolotilina

section KolotilinaSCC

private theorem hasAccess_submatrixClass_of_reflTransGen {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {C : (⟨fun i j ↦ 0 < A i j⟩ : Digraph ι).SCC} [Fintype C.carrier] {u v : C.carrier}
    (hwalk : ReflTransGen ((⟨fun i j ↦ 0 < A i j⟩ : Digraph ι).induce C.carrier).Adj u v)
    (hne : u ≠ v) : HasAccess (submatrixClass A C.carrier) u v := by
  induction hwalk with
  | refl => exact absurd rfl hne
  | @tail x y _ hxy ih =>
    have hpos_xy : 0 < submatrixClass A C.carrier x y := Digraph.induce_adj.mp hxy
    have hacc_xy : HasAccess (submatrixClass A C.carrier) x y := hasAccess_of_pos hpos_xy
    by_cases hux_eq : u = x
    · exact hux_eq ▸ hacc_xy
    · exact (ih hux_eq).trans (fun a b : C.carrier ↦ hA a.val b.val) hacc_xy

private theorem isIrreducible_submatrixClass_of_nontrivial_scc {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {C : (⟨fun i j ↦ 0 < A i j⟩ : Digraph ι).SCC} [Finite C.carrier] [Nontrivial C.carrier] :
    (submatrixClass A C.carrier).IsIrreducible := by
  classical
  let _ : Fintype C.carrier := Fintype.ofFinite C.carrier
  have hsc := Digraph.isStronglyConnected_induce_scc (D := (⟨fun i j ↦ 0 < A i j⟩ : Digraph ι)) C
  rw [isIrreducible_iff_forall_hasAccess (A := submatrixClass A C.carrier)
    (fun a b : C.carrier ↦ hA a.val b.val)]
  intro u v
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hwu⟩ := exists_ne u
    exact (hasAccess_submatrixClass_of_reflTransGen hA (hsc u w) hwu.symm).trans
      (fun a b : C.carrier ↦ hA a.val b.val)
      (hasAccess_submatrixClass_of_reflTransGen hA (hsc w u) hwu)
  · exact hasAccess_submatrixClass_of_reflTransGen hA (hsc u v) huv

variable {ι : Type*} [Fintype ι]

private theorem le_perronRoot_of_isRoot_charpoly [DecidableEq ι] {M : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hroot : M.charpoly.IsRoot r) : r ≤ perronRoot M := by
  have hrootC : (M.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
    change (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (algebraMap ℝ ℂ r)
    rw [Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
    simp [Polynomial.IsRoot.def.mp hroot]
  have hmem : (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootC
  have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg M)).mp hle

private theorem charpoly_geometricSymmetrization_eq_prod_scc [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {D : Digraph ι}
    (hD : ∀ i j, D.Adj i j ↔ 0 < A i j) [Fintype D.SCC] [∀ C : D.SCC, Fintype C.carrier] :
    A.geometricSymmetrization.charpoly =
      ∏ C : D.SCC, (submatrixClass A.geometricSymmetrization C.carrier).charpoly := by
  set S := A.geometricSymmetrization
  have hS_zero : ∀ {i j : ι}, D.toSCC i ≠ D.toSCC j → S i j = 0 := fun {i j} hne ↦ by
    have hnot : ¬ (0 < A i j ∧ 0 < A j i) := fun ⟨hij, hji⟩ ↦
      hne (Digraph.toSCC_eq_iff.mpr ⟨.single ((hD i j).mpr hij), .single ((hD j i).mpr hji)⟩)
    have hmul0 : A i j * A j i = 0 := by
      by_cases hij : 0 < A i j
      · rw [le_antisymm (not_lt.mp fun hji ↦ hnot ⟨hij, hji⟩) (hA j i), mul_zero]
      · rw [le_antisymm (not_lt.mp hij) (hA i j), zero_mul]
    simp [S, hmul0]
  obtain ⟨e, -, -, -⟩ := D.exists_scc_equiv_fin_anti_fintype
  let b : ι → OrderDual (Fin (Fintype.card D.SCC)) := fun v ↦ OrderDual.toDual (e (D.toSCC v))
  have hBT : S.charmatrix.BlockTriangular b := by
    intro u v huv
    have hne_uv : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ huv
    have hne_scc : D.toSCC u ≠ D.toSCC v := fun h ↦ by simp [b, h] at huv
    rw [Matrix.charmatrix_apply_ne _ _ _ hne_uv, hS_zero hne_scc, map_zero, neg_zero]
  rw [Matrix.charpoly, hBT.det_fintype]
  have hprod :
      (∏ k : OrderDual (Fin (Fintype.card D.SCC)),
        (S.charmatrix.toSquareBlock b k).det) =
      ∏ C : D.SCC,
        (S.charmatrix.toSquareBlock b (OrderDual.toDual (e C))).det := by
    let e' : D.SCC ≃ OrderDual (Fin (Fintype.card D.SCC)) := e.trans OrderDual.toDual
    exact (Fintype.prod_equiv e' _ _ fun _ ↦ rfl).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  let φ : {v : ι // b v = OrderDual.toDual (e C)} ≃ C.carrier :=
    { toFun := fun v ↦ ⟨v.val, e.injective (OrderDual.ofDual_inj.mp v.property)⟩
      invFun := fun v ↦ ⟨v.val, by
        have hv : D.toSCC v.val = C := v.property
        simp [b, hv]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Matrix.det_reindex_self φ]
  change ((S.charmatrix.toSquareBlock b (OrderDual.toDual (e C))).reindex φ φ).det =
    (submatrixClass S C.carrier).charpoly
  rw [Matrix.charpoly]; congr 1; refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.submatrix_apply]
  change S.charmatrix u.val v.val = (submatrixClass S C.carrier).charmatrix u v
  by_cases huv : u = v
  · subst huv; simp [Matrix.charmatrix_apply_eq, submatrixClass_apply]
  · have hne : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    simp [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ huv,
      submatrixClass_apply]

/-- **Kolotilina's Perron root bound**: for every finite entrywise nonnegative real square matrix
`A`, `perronRoot A.geometricSymmetrization ≤ perronRoot A`. -/
theorem perronRoot_geometricSymmetrization_le {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot A.geometricSymmetrization ≤ perronRoot A := by
  classical
  -- Step 1: Discharge empty `ι`; otherwise factor `S.charpoly` across SCCs of `{0 < A i j}`.
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim A.geometricSymmetrization A]
  · set S := A.geometricSymmetrization
    set D : Digraph ι := ⟨fun i j ↦ 0 < A i j⟩
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    let _ : ∀ C : D.SCC, Fintype C.carrier := fun C ↦ Fintype.ofFinite C.carrier
    have hchar : S.charpoly = ∏ C : D.SCC, (submatrixClass S C.carrier).charpoly :=
      charpoly_geometricSymmetrization_eq_prod_scc hA (D := D) fun _ _ ↦ Iff.rfl
    -- Step 2: Pick an SCC `C` whose principal submatrix shares the Perron root `ρ(S)`.
    obtain ⟨ρS, hρS_nn, hρS_eq, w, -, hw0, hSw⟩ :=
      exists_mulVec_eq_smul_of_nonneg (geometricSymmetrization_nonneg A)
    have hρS_root : perronRoot S = ρS := by
      rw [perronRoot_def, hρS_eq, ENNReal.toReal_ofReal hρS_nn]
    have hrootS : S.charpoly.IsRoot ρS :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hSw⟩)
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hrootS
    obtain ⟨C, -, hrootC⟩ := hrootS
    have _ : Nonempty C.carrier := C.carrier_nonempty.to_subtype
    have hleC : ρS ≤ perronRoot (submatrixClass A C.carrier).geometricSymmetrization := by
      rw [geometricSymmetrization_submatrixClass]
      exact le_perronRoot_of_isRoot_charpoly hρS_nn (Polynomial.IsRoot.def.mpr hrootC)
    -- Step 3: Bound `ρ(S_C) ≤ ρ(A_C) ≤ ρ(A)` via symmetry (`|C| = 1`) or irreducibility.
    have hC_bound : perronRoot (submatrixClass A C.carrier).geometricSymmetrization ≤
        perronRoot (submatrixClass A C.carrier) := by
      rcases subsingleton_or_nontrivial C.carrier with _ | _
      · have hsymm : (submatrixClass A C.carrier).IsSymm := by
          ext x y; rw [Matrix.transpose_apply, Subsingleton.elim x y]
        rw [geometricSymmetrization_eq_self_of_isSymm (A := submatrixClass A C.carrier)
          (fun x y : C.carrier ↦ hA x.val y.val) hsymm]
      · exact perronRoot_geometricSymmetrization_le_of_isIrreducible
          (isIrreducible_submatrixClass_of_nontrivial_scc hA)
    exact hρS_root.le.trans (hleC.trans (hC_bound.trans
      (perronRoot_submatrixClass_le hA C.carrier)))

private theorem exists_pos_step_of_pow_pos [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {J : Set ι} {m : ℕ} (hm : 1 ≤ m) {a b : ι} (ha : a ∈ J) (hb : b ∉ J)
    (hpos : 0 < (A ^ m) a b) : ∃ i ∈ J, ∃ k ∉ J, 0 < A i k := by
  induction m generalizing b with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨a, ha, b, hb, by simpa using hpos⟩
    · rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨l, -, hl_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hpos1 : 0 < (A ^ n) a l :=
        lt_of_le_of_ne (pow_apply_nonneg hA n a l) fun h0 ↦ hl_ne (by rw [← h0, zero_mul])
      have hpos2 : 0 < A l b :=
        lt_of_le_of_ne (hA l b) fun h0 ↦ hl_ne (by rw [← h0, mul_zero])
      by_cases hlJ : l ∈ J
      · exact ⟨l, hlJ, b, hb, hpos2⟩
      · exact ih hn hlJ hpos1

private theorem sqrt_eq_mul_sqrt_of_geometricSymmetrization_mulVec_eq {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {x y w : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hAx : A *ᵥ x = r • x) (hAy : Aᵀ *ᵥ y = r • y) (hw_nn : ∀ i, 0 ≤ w i)
    (hSw : A.geometricSymmetrization *ᵥ w = r • w)
    (hSz_le : A.geometricSymmetrization *ᵥ (fun k ↦ Real.sqrt (x k * y k)) ≤
      r • (fun k ↦ Real.sqrt (x k * y k)))
    {i : ι} (hwi : 0 < w i) (j : ι) :
    Real.sqrt (A j i * y j) = Real.sqrt (y i / x i) * Real.sqrt (A i j * x j) := by
  set S := A.geometricSymmetrization
  set z : ι → ℝ := fun k ↦ Real.sqrt (x k * y k)
  have hwS : w ᵥ* S = r • w := by
    have hsymm : Sᵀ = S := isSymm_geometricSymmetrization A
    rw [← Matrix.mulVec_transpose, hsymm, hSw]
  have horth : w ⬝ᵥ (r • z - S *ᵥ z) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hwS, smul_dotProduct, sub_self]
  have hterm_zero : w i * (r * z i - (S *ᵥ z) i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw_nn k) (sub_nonneg.mpr (hSz_le k))).mp horth i (Finset.mem_univ i)
  have hdiff0 : r * z i - (S *ᵥ z) i = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hwi.ne'
  have hid := sum_sq_geometricSymmetrization_identity hA hx hy hAx hAy i
  rw [hdiff0, mul_zero] at hid
  have hsq0 : (Real.sqrt (A j i * y j) -
      Real.sqrt (y i / x i) * Real.sqrt (A i j * x j)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hid j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private theorem geometricSymmetrization_perronVec_pos {A : Matrix ι ι ℝ}
    (hIrr : A.IsIrreducible) {r : ℝ} {x y w : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hw_nn : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    (hSw : A.geometricSymmetrization *ᵥ w = r • w)
    (hprop : ∀ {i : ι}, 0 < w i → ∀ j : ι,
      Real.sqrt (A j i * y j) = Real.sqrt (y i / x i) * Real.sqrt (A i j * x j)) :
    ∀ k : ι, 0 < w k := by
  classical
  intro k₀
  by_contra hk₀_not
  set J : Set ι := {i : ι | 0 < w i}
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hw0
  have hj₀ : j₀ ∈ J := lt_of_le_of_ne (hw_nn j₀) (Ne.symm hj₀_ne)
  obtain ⟨m, hm1, hm_pos⟩ :=
    (isIrreducible_iff_forall_hasAccess hIrr.nonneg).mp hIrr j₀ k₀
  obtain ⟨i, hiJ, k, hkJ, hAik⟩ := exists_pos_step_of_pow_pos hIrr.nonneg hm1 hj₀ hk₀_not hm_pos
  have hwk0 : w k = 0 := le_antisymm (not_lt.mp hkJ) (hw_nn k)
  have hrhs_pos : 0 < Real.sqrt (y i / x i) * Real.sqrt (A i k * x k) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (hy i) (hx i)))
      (Real.sqrt_pos.mpr (mul_pos hAik (hx k)))
  have hAki_pos : 0 < A k i := by
    rw [← hprop hiJ k, Real.sqrt_pos] at hrhs_pos
    exact pos_of_mul_pos_left hrhs_pos (hy k).le
  have hSki_pos : 0 < A.geometricSymmetrization k i :=
    Real.sqrt_pos.mpr (mul_pos hAki_pos hAik)
  have hrowk : ∑ j : ι, A.geometricSymmetrization k j * w j = 0 := by
    have hk := congrFun hSw k
    rw [mulVec, dotProduct, Pi.smul_apply, hwk0, smul_zero] at hk
    exact hk
  have hterm_ik : A.geometricSymmetrization k i * w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (geometricSymmetrization_nonneg A k j) (hw_nn j)).mp
      hrowk i (Finset.mem_univ i)
  exact (mul_pos hSki_pos hiJ).ne' hterm_ik

/-- **Kolotilina's Perron root equality characterization**: for an irreducible nonnegative real
square matrix `A` on a nonempty finite index type, `perronRoot A.geometricSymmetrization` equals
`perronRoot A` if and only if `A` is diagonally similar to `A.geometricSymmetrization`. -/
theorem IsIrreducible.perronRoot_geometricSymmetrization_eq_iff_isDiagSimilar [Nonempty ι]
    {A : Matrix ι ι ℝ} (hIrr : A.IsIrreducible) :
    perronRoot A.geometricSymmetrization = perronRoot A ↔
      A.IsDiagSimilar A.geometricSymmetrization := by
  classical
  refine ⟨fun heq ↦ ?_, fun hsim ↦ hsim.symm.perronRoot_eq⟩
  -- Step 1: Obtain positive Perron eigenvectors `x, y` of `A, Aᵀ` and subinvariant `z = √(x y)`.
  obtain ⟨x, y, hx, hy, hAx, hAy⟩ := exists_transpose_mulVec_perronRoot hIrr
  set r := perronRoot A
  set S := A.geometricSymmetrization
  have hSz_le := geometricSymmetrization_mulVec_sqrt_le hIrr.nonneg hx hy hAx hAy
  -- Step 2: Use `ρ(S) = ρ(A)` and symmetry of `S` to derive proportionality on `{i | 0 < w i}`.
  obtain ⟨ρS, hρS_nn, hρS_eq, w, hw_nn, hw0, hSw⟩ :=
    exists_mulVec_eq_smul_of_nonneg (geometricSymmetrization_nonneg A)
  have hρS_r : ρS = r := by
    have hroot : perronRoot S = ρS := by
      rw [perronRoot_def, hρS_eq, ENNReal.toReal_ofReal hρS_nn]
    exact hroot.symm.trans heq
  rw [hρS_r] at hSw
  have hprop_on_pos : ∀ {i : ι}, 0 < w i → ∀ j : ι,
      Real.sqrt (A j i * y j) = Real.sqrt (y i / x i) * Real.sqrt (A i j * x j) :=
    fun hwi j ↦ sqrt_eq_mul_sqrt_of_geometricSymmetrization_mulVec_eq hIrr.nonneg hx hy hAx hAy
      hw_nn hSw hSz_le hwi j
  -- Step 3: Propagate positivity of `w` across all indices by irreducibility of `A`.
  have hw_pos : ∀ k : ι, 0 < w k :=
    geometricSymmetrization_perronVec_pos hIrr hx hy hw_nn hw0 hSw hprop_on_pos
  -- Step 4: Recover diagonal similarity `A = D⁻¹ S D` with `d_i = √(y_i) / √(x_i)`.
  let d : ι → ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt (y i) / Real.sqrt (x i))
      (div_pos (Real.sqrt_pos.mpr (hy i)) (Real.sqrt_pos.mpr (hx i))).ne'
  refine ⟨d, fun i j ↦ ?_⟩
  have hrel := hprop_on_pos (hw_pos i) j
  rw [Real.sqrt_mul (hIrr.nonneg j i), Real.sqrt_div (hy i).le,
    Real.sqrt_mul (hIrr.nonneg i j)] at hrel
  have hmul := congrArg (Real.sqrt (A i j) * ·) hrel
  have hSij : Real.sqrt (A i j) * (Real.sqrt (A j i) * Real.sqrt (y j)) =
      S i j * Real.sqrt (y j) := by
    rw [← mul_assoc, ← Real.sqrt_mul (hIrr.nonneg i j)]; rfl
  have hAij_sq : Real.sqrt (A i j) *
      (Real.sqrt (y i) / Real.sqrt (x i) * (Real.sqrt (A i j) * Real.sqrt (x j))) =
      Real.sqrt (y i) / Real.sqrt (x i) * (A i j * Real.sqrt (x j)) := by
    calc Real.sqrt (A i j) *
          (Real.sqrt (y i) / Real.sqrt (x i) * (Real.sqrt (A i j) * Real.sqrt (x j)))
        = Real.sqrt (y i) / Real.sqrt (x i) *
            ((Real.sqrt (A i j) * Real.sqrt (A i j)) * Real.sqrt (x j)) := by ring
      _ = Real.sqrt (y i) / Real.sqrt (x i) * (A i j * Real.sqrt (x j)) := by
          rw [Real.mul_self_sqrt (hIrr.nonneg i j)]
  rw [hSij, hAij_sq] at hmul
  have hxi := (Real.sqrt_pos.mpr (hx i)).ne'
  have hyi := (Real.sqrt_pos.mpr (hy i)).ne'
  have hxj := (Real.sqrt_pos.mpr (hx j)).ne'
  have hyj := (Real.sqrt_pos.mpr (hy j)).ne'
  have hd_inv : (↑(d i)⁻¹ : ℝ) = (Real.sqrt (y i) / Real.sqrt (x i))⁻¹ :=
    Units.val_inv_eq_inv_val (d i)
  have hd_val : (↑(d j) : ℝ) = Real.sqrt (y j) / Real.sqrt (x j) := rfl
  rw [hd_inv, hd_val, inv_div]
  field_simp [hxi, hyi, hxj, hyj] at hmul ⊢
  linarith

end KolotilinaSCC

/-! ### 4. Concrete witnesses for equality, irreducibility sharpness, and strict inequality -/

section Witnesses

/-- Positive asymmetric `2 × 2` matrix $\begin{pmatrix} 1 & 4 \\ 1 & 1 \end{pmatrix}$, diagonally
similar to its geometric symmetrization $\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$. -/
@[expose] def finTwoAsymDiagSimilar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 4], ![1, 1]]

/-- `finTwoAsymDiagSimilar` is asymmetric yet diagonally similar to its geometric
symmetrization. -/
theorem isDiagSimilar_finTwoAsymDiagSimilar :
    ¬ finTwoAsymDiagSimilar.IsSymm ∧
      finTwoAsymDiagSimilar.IsDiagSimilar finTwoAsymDiagSimilar.geometricSymmetrization := by
  refine ⟨fun h ↦ ?_, ⟨![1, Units.mk0 2 two_ne_zero], fun i j ↦ ?_⟩⟩
  · have h01 : finTwoAsymDiagSimilar 1 0 = finTwoAsymDiagSimilar 0 1 := h.apply 0 1
    norm_num [finTwoAsymDiagSimilar] at h01
  · have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoAsymDiagSimilar, geometricSymmetrization_apply, h4]

/-- Both `finTwoAsymDiagSimilar` and its geometric symmetrization have Perron root `3`. -/
theorem perronRoot_finTwoAsymDiagSimilar :
    perronRoot finTwoAsymDiagSimilar = 3 ∧
      perronRoot finTwoAsymDiagSimilar.geometricSymmetrization = 3 := by
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoAsymDiagSimilar i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoAsymDiagSimilar]
  have hv : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have heig : finTwoAsymDiagSimilar *ᵥ (![2, 1] : Fin 2 → ℝ) = (3 : ℝ) • ![2, 1] := by
    ext i; fin_cases i <;> norm_num [finTwoAsymDiagSimilar, mulVec, dotProduct, Fin.sum_univ_two]
  have hρ : perronRoot finTwoAsymDiagSimilar = 3 := by
    rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul hnn hv heig]; norm_num
  exact ⟨hρ, isDiagSimilar_finTwoAsymDiagSimilar.2.symm.perronRoot_eq.trans hρ⟩

/-- Reducible nonnegative `2 × 2` matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ showing
irreducibility cannot be omitted in the diagonal-similarity characterization. -/
@[expose] def finTwoUpperUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- `finTwoUpperUnit` has the same Perron root `1` as its geometric symmetrization (the identity
matrix), yet is not diagonally similar to its geometric symmetrization. -/
theorem not_isDiagSimilar_finTwoUpperUnit :
    (∀ i j, 0 ≤ finTwoUpperUnit i j) ∧
      perronRoot finTwoUpperUnit.geometricSymmetrization = perronRoot finTwoUpperUnit ∧
      ¬ finTwoUpperUnit.IsDiagSimilar finTwoUpperUnit.geometricSymmetrization := by
  have hS : finTwoUpperUnit.geometricSymmetrization = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [finTwoUpperUnit, geometricSymmetrization_apply]
  have hnn : ∀ i j, 0 ≤ finTwoUpperUnit i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoUpperUnit]
  have hcp : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = finTwoUpperUnit.charpoly := by
    rw [Matrix.charpoly_one, Fintype.card_fin, Matrix.charpoly, Matrix.det_fin_two]
    simp only [finTwoUpperUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
      Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, map_one, map_zero, neg_zero]
    ring
  refine ⟨hnn, hS ▸ perronRoot_eq_of_charpoly_eq hcp, ?_⟩
  rw [hS]
  rintro ⟨d, hd⟩
  have h01 := hd 0 1
  norm_num [finTwoUpperUnit] at h01

/-- Irreducible `3 × 3` cyclic permutation matrix of the directed 3-cycle. -/
@[expose] def finThreeCycleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- `finThreeCycleMatrix` is irreducible with Perron root `1`, while its geometric symmetrization
is `0` with Perron root `0 < 1`. -/
theorem perronRoot_geometricSymmetrization_lt_finThreeCycleMatrix :
    finThreeCycleMatrix.IsIrreducible ∧
      perronRoot finThreeCycleMatrix.geometricSymmetrization = 0 ∧
      perronRoot finThreeCycleMatrix = 1 := by
  have hnn : ∀ i j, 0 ≤ finThreeCycleMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finThreeCycleMatrix]
  have hIrr : finThreeCycleMatrix.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    by_cases h1 : j = i + 1
    · refine ⟨1, le_rfl, ?_⟩
      subst h1; fin_cases i <;> norm_num [finThreeCycleMatrix]
    · by_cases h2 : j = i + 2
      · refine ⟨2, by omega, ?_⟩
        subst h2; fin_cases i <;>
          norm_num [finThreeCycleMatrix, sq, Matrix.mul_apply, Fin.sum_univ_three]
      · have hij : j = i := by fin_cases i <;> fin_cases j <;> simp_all
        refine ⟨3, by omega, ?_⟩
        subst hij; fin_cases j <;>
          norm_num [finThreeCycleMatrix, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]
  have hS : finThreeCycleMatrix.geometricSymmetrization = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [finThreeCycleMatrix, geometricSymmetrization_apply]
  have hρ0 : perronRoot (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [perronRoot_def, Matrix.map_zero Complex.ofReal Complex.ofReal_zero,
      spectralRadius_zero, ENNReal.toReal_zero]
  have hv : ∀ i : Fin 3, 0 < (fun _ ↦ (1 : ℝ)) i := fun _ ↦ one_pos
  have heig : finThreeCycleMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (1 : ℝ) • fun _ ↦ 1 := by
    ext i; fin_cases i <;> norm_num [finThreeCycleMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  have hρ1 : perronRoot finThreeCycleMatrix = 1 := by
    rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul hnn hv heig]; norm_num
  exact ⟨hIrr, hS ▸ hρ0, hρ1⟩

end Witnesses

end Matrix

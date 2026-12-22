/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substructured 2-by-2 Block Schwarz Iterations, Nataf–Nier Norm Bounds, and Block LU Equivalence

Domain-agnostic algebraic and normed-algebra foundations for substructured $2 \times 2$ block
Schwarz methods (parallel, double-sweep, and cross-sweep), submultiplicative algebra-norm
convergence estimates in the style of Nataf–Nier (1997), and block LU factorization equivalence.

## Main declarations

* `Matrix.substructuredSystem`, `Matrix.parallelSchwarzMatrix`, `Matrix.doubleSweepSchwarzOp`,
  `Matrix.doubleSweepSchwarzMatrix`, `Matrix.crossSweepSchwarzOp`, `Matrix.crossSweepSchwarzMatrix`.
* `Matrix.doubleSweepSchwarzOp_error_step`, `Matrix.parallelSchwarzMatrix_error_step`,
  `Matrix.crossSweepSchwarzOp_sq`, `Matrix.charpoly_crossSweepSchwarzOp_sq`,
  `Matrix.spectrum_crossSweepSchwarzOp_sq`, `Matrix.charpoly_crossSweepSchwarzMatrix_sq`,
  `Matrix.spectrum_crossSweepSchwarzMatrix_sq`.
* `Matrix.one_sub_mul_geom_sum_eq_one_of_pow_eq_zero`,
  `Matrix.geom_sum_mul_one_sub_eq_one_of_pow_eq_zero`, `Matrix.isUnit_one_sub_of_nilpotent_pow`,
  `Matrix.inv_one_sub_eq_geom_sum_of_pow_eq_zero`, `Matrix.doubleSweepSchwarzOp_eq_zero_of_zero`,
  `Matrix.parallelSchwarzMatrix_pow_two_mul_eq_zero`, `Matrix.parallelSchwarzMatrix_pow_eq_zero`,
  `Matrix.doubleSweepSchwarzOp_twoSubdomain`, `Matrix.parallelSchwarzMatrix_twoSubdomain_sq`.
* `Matrix.IsBlockSchwarzQuadruple`, `Matrix.schwarzBlockA`, `Matrix.schwarzBlockB`,
  `Matrix.schwarzBlockC`, `Matrix.schwarzBlockD`, `Matrix.isBlockSchwarzQuadruple_fromBlocks`,
  `Matrix.schwarzBlock_sum_eq_parallelSchwarzMatrix`.
* `Matrix.nn97GeomSum`, `Matrix.nn97Rho`, `Matrix.nn97Const`, `Matrix.nn97Const_eq_div`,
  `Matrix.norm_doubleSweep_le_nn97Rho`, `Matrix.norm_doubleSweep_pow_le_nn97Rho_pow`,
  `Matrix.norm_doubleSweep_pow_le_nn97`, `Matrix.norm_parallelSchwarz_pow_le_nat`,
  `Matrix.norm_parallelSchwarz_pow_le_zpow`,
  `Matrix.parallelSchwarz_pow_eq_zero_of_nn97Rho_eq_zero`.
* `Matrix.IsProdBlockLowerTriangular`, `Matrix.IsProdBlockUpperTriangular`,
  `Matrix.IsUnitProdBlockUpperTriangular`, `Matrix.IsBlockLU`, `Matrix.IsBlockLU.solve_eq`,
  `Matrix.IsBlockLU.unique_of_isUnit_left`, `Matrix.IsBlockLU.unique_of_isUnit`,
  `Matrix.IsBlockLU.perm_solve_eq`.
* `Matrix.exists_substructuredSchwarz_witness_fin_two`,
  `Matrix.exists_unique_isBlockLU_witness_fin_two`,
  `Matrix.exists_not_nilpotent_parallelSchwarz_fin_two`,
  `Matrix.exists_nn97Rho_ge_one_not_contractive_fin_two`,
  `Matrix.exists_nonunique_isBlockLU_without_unit_fin_two`.

## References

* Martin J. Gander, Hui Zhang, *Schwarz methods by domain truncation*, arXiv:2207.09791 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Matrix

/-! ### 1. Substructured 2-by-2 Block Schwarz Operators -/

section SubstructuredOperators

variable {I R : Type*}

/-- Substructured $2 \times 2$ block system matrix $\begin{pmatrix} I - A & -B \\ -D & I - C
\end{pmatrix}$ on `I ⊕ I`. -/
def substructuredSystem [DecidableEq I] [Ring R] (A B C D : Matrix I I R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks (1 - A) (-B) (-D) (1 - C)

theorem substructuredSystem_def [DecidableEq I] [Ring R] (A B C D : Matrix I I R) :
    substructuredSystem A B C D = fromBlocks (1 - A) (-B) (-D) (1 - C) := rfl

@[simp, grind =] theorem substructuredSystem_toBlocks₁₁ [DecidableEq I] [Ring R]
    (A B C D : Matrix I I R) : (substructuredSystem A B C D).toBlocks₁₁ = 1 - A := rfl

@[simp, grind =] theorem substructuredSystem_toBlocks₁₂ [DecidableEq I] [Ring R]
    (A B C D : Matrix I I R) : (substructuredSystem A B C D).toBlocks₁₂ = -B := rfl

@[simp, grind =] theorem substructuredSystem_toBlocks₂₁ [DecidableEq I] [Ring R]
    (A B C D : Matrix I I R) : (substructuredSystem A B C D).toBlocks₂₁ = -D := rfl

@[simp, grind =] theorem substructuredSystem_toBlocks₂₂ [DecidableEq I] [Ring R]
    (A B C D : Matrix I I R) : (substructuredSystem A B C D).toBlocks₂₂ = 1 - C := rfl

/-- Parallel optimized Schwarz iteration matrix
$T_{\mathrm{POSM}} = \begin{pmatrix} A & B \\ D & C \end{pmatrix}$ on `I ⊕ I`. -/
def parallelSchwarzMatrix (A B C D : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks A B D C

theorem parallelSchwarzMatrix_def (A B C D : Matrix I I R) :
    parallelSchwarzMatrix A B C D = fromBlocks A B D C := rfl

@[simp, grind =] theorem parallelSchwarzMatrix_toBlocks₁₁ (A B C D : Matrix I I R) :
    (parallelSchwarzMatrix A B C D).toBlocks₁₁ = A := rfl

@[simp, grind =] theorem parallelSchwarzMatrix_toBlocks₁₂ (A B C D : Matrix I I R) :
    (parallelSchwarzMatrix A B C D).toBlocks₁₂ = B := rfl

@[simp, grind =] theorem parallelSchwarzMatrix_toBlocks₂₁ (A B C D : Matrix I I R) :
    (parallelSchwarzMatrix A B C D).toBlocks₂₁ = D := rfl

@[simp, grind =] theorem parallelSchwarzMatrix_toBlocks₂₂ (A B C D : Matrix I I R) :
    (parallelSchwarzMatrix A B C D).toBlocks₂₂ = C := rfl

/-- The substructured system matrix equals $I - T_{\mathrm{POSM}}$. -/
theorem substructuredSystem_eq_one_sub_parallelSchwarzMatrix [DecidableEq I] [Ring R]
    (A B C D : Matrix I I R) :
    substructuredSystem A B C D = 1 - parallelSchwarzMatrix A B C D := by
  ext (i | i) (j | j) <;>
    simp [substructuredSystem_def, parallelSchwarzMatrix_def, Matrix.one_apply]

/-- Double-sweep Schwarz operator $T_{\mathrm{DOSM}} = \mathrm{invC}\, D\, \mathrm{invA}\, B$
using explicit inverses `invA` of $I - A$ and `invC` of $I - C$. -/
def doubleSweepSchwarzOp [Fintype I] [Semiring R] (invA invC B D : Matrix I I R) : Matrix I I R :=
  invC * D * invA * B

theorem doubleSweepSchwarzOp_def [Fintype I] [Semiring R] (invA invC B D : Matrix I I R) :
    doubleSweepSchwarzOp invA invC B D = invC * D * invA * B := rfl

/-- Double-sweep Schwarz matrix $T_{\mathrm{DOSM}} = (I - C)^{-1} D (I - A)^{-1} B$. -/
noncomputable def doubleSweepSchwarzMatrix [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) : Matrix I I R :=
  doubleSweepSchwarzOp (1 - A)⁻¹ (1 - C)⁻¹ B D

theorem doubleSweepSchwarzMatrix_def [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) :
    doubleSweepSchwarzMatrix A B C D = (1 - C)⁻¹ * D * (1 - A)⁻¹ * B := rfl

/-- Cross-sweep Schwarz block operator
$T_{\mathrm{COSM}} = \begin{pmatrix} 0 & \mathrm{invA}\, B \\ \mathrm{invC}\, D & 0 \end{pmatrix}$.
-/
def crossSweepSchwarzOp [Fintype I] [Semiring R] (invA invC B D : Matrix I I R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 0 (invA * B) (invC * D) 0

theorem crossSweepSchwarzOp_def [Fintype I] [Semiring R] (invA invC B D : Matrix I I R) :
    crossSweepSchwarzOp invA invC B D = fromBlocks 0 (invA * B) (invC * D) 0 := rfl

@[simp, grind =] theorem crossSweepSchwarzOp_toBlocks₁₁ [Fintype I] [Semiring R]
    (invA invC B D : Matrix I I R) : (crossSweepSchwarzOp invA invC B D).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem crossSweepSchwarzOp_toBlocks₁₂ [Fintype I] [Semiring R]
    (invA invC B D : Matrix I I R) :
    (crossSweepSchwarzOp invA invC B D).toBlocks₁₂ = invA * B := rfl

@[simp, grind =] theorem crossSweepSchwarzOp_toBlocks₂₁ [Fintype I] [Semiring R]
    (invA invC B D : Matrix I I R) :
    (crossSweepSchwarzOp invA invC B D).toBlocks₂₁ = invC * D := rfl

@[simp, grind =] theorem crossSweepSchwarzOp_toBlocks₂₂ [Fintype I] [Semiring R]
    (invA invC B D : Matrix I I R) : (crossSweepSchwarzOp invA invC B D).toBlocks₂₂ = 0 := rfl

/-- Cross-sweep Schwarz matrix
$\begin{pmatrix} 0 & (I - A)^{-1} B \\ (I - C)^{-1} D & 0 \end{pmatrix}$. -/
noncomputable def crossSweepSchwarzMatrix [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  crossSweepSchwarzOp (1 - A)⁻¹ (1 - C)⁻¹ B D

theorem crossSweepSchwarzMatrix_def [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) :
    crossSweepSchwarzMatrix A B C D = fromBlocks 0 ((1 - A)⁻¹ * B) ((1 - C)⁻¹ * D) 0 := rfl

@[simp, grind =] theorem crossSweepSchwarzMatrix_toBlocks₁₁ [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) : (crossSweepSchwarzMatrix A B C D).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem crossSweepSchwarzMatrix_toBlocks₁₂ [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) :
    (crossSweepSchwarzMatrix A B C D).toBlocks₁₂ = (1 - A)⁻¹ * B := rfl

@[simp, grind =] theorem crossSweepSchwarzMatrix_toBlocks₂₁ [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) :
    (crossSweepSchwarzMatrix A B C D).toBlocks₂₁ = (1 - C)⁻¹ * D := rfl

@[simp, grind =] theorem crossSweepSchwarzMatrix_toBlocks₂₂ [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) : (crossSweepSchwarzMatrix A B C D).toBlocks₂₂ = 0 := rfl

/-- Exact error recurrence for one double-sweep (block Gauss–Seidel) Schwarz step. -/
theorem doubleSweepSchwarzOp_error_step [Fintype I] [DecidableEq I] [Ring R]
    {A B C D invA invC : Matrix I I R}
    (hinvA : invA * (1 - A) = 1) (hinvC : invC * (1 - C) = 1)
    {gₗ gᵣ τₗ τᵣ gᵣCurr : I → R}
    (hsol : substructuredSystem A B C D *ᵥ Sum.elim gₗ gᵣ = Sum.elim τₗ τᵣ) :
    gᵣ - invC *ᵥ (τᵣ + D *ᵥ (invA *ᵥ (τₗ + B *ᵥ gᵣCurr))) =
      doubleSweepSchwarzOp invA invC B D *ᵥ (gᵣ - gᵣCurr) := by
  have h1 : (1 - A) *ᵥ gₗ - B *ᵥ gᵣ = τₗ := by
    ext i; simpa [substructuredSystem_def, fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg,
      neg_mulVec] using congr_fun hsol (Sum.inl i)
  have h2 : -D *ᵥ gₗ + (1 - C) *ᵥ gᵣ = τᵣ := by
    ext i; simpa [substructuredSystem_def, fromBlocks_mulVec, Function.comp_def] using
      congr_fun hsol (Sum.inr i)
  have hgₗ : gₗ = invA *ᵥ (τₗ + B *ᵥ gᵣ) := by
    rw [show τₗ + B *ᵥ gᵣ = (1 - A) *ᵥ gₗ by rw [← h1, sub_add_cancel], mulVec_mulVec, hinvA,
      one_mulVec]
  have hgᵣ : gᵣ = invC *ᵥ (τᵣ + D *ᵥ gₗ) := by
    rw [show τᵣ + D *ᵥ gₗ = (1 - C) *ᵥ gᵣ by
      rw [← h2, neg_mulVec, neg_add_eq_sub, sub_add_cancel], mulVec_mulVec, hinvC, one_mulVec]
  calc
    gᵣ - invC *ᵥ (τᵣ + D *ᵥ (invA *ᵥ (τₗ + B *ᵥ gᵣCurr)))
        = invC *ᵥ (τᵣ + D *ᵥ (invA *ᵥ (τₗ + B *ᵥ gᵣ))) -
            invC *ᵥ (τᵣ + D *ᵥ (invA *ᵥ (τₗ + B *ᵥ gᵣCurr))) := by rw [← hgₗ, ← hgᵣ]
    _ = invC *ᵥ (D *ᵥ (invA *ᵥ (B *ᵥ (gᵣ - gᵣCurr)))) := by
          simp only [← mulVec_sub, add_sub_add_left_eq_sub]
    _ = doubleSweepSchwarzOp invA invC B D *ᵥ (gᵣ - gᵣCurr) := by
          simp [doubleSweepSchwarzOp_def, mulVec_mulVec, Matrix.mul_assoc]

/-- Exact error recurrence for one parallel (block Jacobi) Schwarz step. -/
theorem parallelSchwarzMatrix_error_step [Fintype I] [DecidableEq I] [Ring R]
    {A B C D : Matrix I I R} {g τ gCurr : I ⊕ I → R}
    (hsol : substructuredSystem A B C D *ᵥ g = τ) :
    g - (τ + parallelSchwarzMatrix A B C D *ᵥ gCurr) =
      parallelSchwarzMatrix A B C D *ᵥ (g - gCurr) := by
  have hg : g = τ + parallelSchwarzMatrix A B C D *ᵥ g := by
    rw [substructuredSystem_eq_one_sub_parallelSchwarzMatrix, sub_mulVec, one_mulVec] at hsol
    rw [← hsol, sub_add_cancel]
  conv_lhs => rw [hg]
  rw [add_sub_add_left_eq_sub, ← mulVec_sub]

/-- The square of the cross-sweep Schwarz operator is block diagonal with blocks
$\mathrm{invA}\, B\, \mathrm{invC}\, D$ and $\mathrm{invC}\, D\, \mathrm{invA}\, B$. -/
theorem crossSweepSchwarzOp_sq [Fintype I] [DecidableEq I] [Semiring R]
    (invA invC B D : Matrix I I R) :
    crossSweepSchwarzOp invA invC B D ^ 2 =
      fromBlocks (invA * B * invC * D) 0 0 (invC * D * invA * B) := by
  rw [sq, crossSweepSchwarzOp_def, fromBlocks_multiply]; simp [Matrix.mul_assoc]

/-- Over any commutative ring, $\chi(T_{\mathrm{COSM}}^2) = \chi(T_{\mathrm{DOSM}})^2$. -/
theorem charpoly_crossSweepSchwarzOp_sq [Fintype I] [DecidableEq I] [CommRing R]
    (invA invC B D : Matrix I I R) :
    (crossSweepSchwarzOp invA invC B D ^ 2).charpoly =
      (doubleSweepSchwarzOp invA invC B D).charpoly ^ 2 := by
  rw [crossSweepSchwarzOp_sq, charpoly_fromBlocks_zero₁₂, sq]
  have hcomm : (invA * B * invC * D).charpoly = (invC * D * invA * B).charpoly := by
    simpa [Matrix.mul_assoc] using charpoly_mul_comm (invA * B) (invC * D)
  rw [hcomm, doubleSweepSchwarzOp_def]

/-- Over any field, $T_{\mathrm{COSM}}^2$ and $T_{\mathrm{DOSM}}$ have identical spectra. -/
theorem spectrum_crossSweepSchwarzOp_sq {K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (invA invC B D : Matrix I I K) :
    spectrum K (crossSweepSchwarzOp invA invC B D ^ 2) =
      spectrum K (doubleSweepSchwarzOp invA invC B D) := by
  ext mu
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    charpoly_crossSweepSchwarzOp_sq, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    Polynomial.eval_pow, sq_eq_zero_iff]

/-- Characteristic-polynomial identity for `crossSweepSchwarzMatrix` and
`doubleSweepSchwarzMatrix`. -/
theorem charpoly_crossSweepSchwarzMatrix_sq [Fintype I] [DecidableEq I] [CommRing R]
    (A B C D : Matrix I I R) :
    (crossSweepSchwarzMatrix A B C D ^ 2).charpoly =
      (doubleSweepSchwarzMatrix A B C D).charpoly ^ 2 :=
  charpoly_crossSweepSchwarzOp_sq (1 - A)⁻¹ (1 - C)⁻¹ B D

/-- Exact spectral equality between `crossSweepSchwarzMatrix A B C D ^ 2` and
`doubleSweepSchwarzMatrix A B C D` over any field. -/
theorem spectrum_crossSweepSchwarzMatrix_sq {K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A B C D : Matrix I I K) :
    spectrum K (crossSweepSchwarzMatrix A B C D ^ 2) =
      spectrum K (doubleSweepSchwarzMatrix A B C D) :=
  spectrum_crossSweepSchwarzOp_sq (1 - A)⁻¹ (1 - C)⁻¹ B D

/-- Right Neumann inverse identity for a nilpotent element:
$(1 - A) \sum_{j=0}^{k-1} A^j = 1$. -/
theorem one_sub_mul_geom_sum_eq_one_of_pow_eq_zero [Ring R] {A : R} {k : ℕ} (hk : A ^ k = 0) :
    (1 - A) * (∑ j ∈ Finset.range k, A ^ j) = 1 := by
  have h := (Commute.one_left A).mul_geom_sum₂ k
  simp only [one_pow, one_mul] at h
  rw [hk, sub_zero, Finset.sum_range_reflect (fun j ↦ A ^ j) k] at h; exact h

/-- Left Neumann inverse identity for a nilpotent element:
$\bigl(\sum_{j=0}^{k-1} A^j\bigr)(1 - A) = 1$. -/
theorem geom_sum_mul_one_sub_eq_one_of_pow_eq_zero [Ring R] {A : R} {k : ℕ} (hk : A ^ k = 0) :
    (∑ j ∈ Finset.range k, A ^ j) * (1 - A) = 1 := by
  have h := (Commute.one_left A).geom_sum₂_mul k
  simp only [one_pow, one_mul] at h
  rw [hk, sub_zero, Finset.sum_range_reflect (fun j ↦ A ^ j) k] at h; exact h

/-- If $A^k = 0$ in a ring, then $1 - A$ is a unit. -/
theorem isUnit_one_sub_of_nilpotent_pow [Ring R] {A : R} {k : ℕ} (hk : A ^ k = 0) :
    IsUnit (1 - A) :=
  ⟨⟨1 - A, ∑ j ∈ Finset.range k, A ^ j,
    one_sub_mul_geom_sum_eq_one_of_pow_eq_zero hk,
    geom_sum_mul_one_sub_eq_one_of_pow_eq_zero hk⟩, rfl⟩

/-- Over a commutative ring, $(I - A)^{-1} = \sum_{j=0}^{k-1} A^j$ whenever $A^k = 0$. -/
theorem inv_one_sub_eq_geom_sum_of_pow_eq_zero [Fintype I] [DecidableEq I] [CommRing R]
    {A : Matrix I I R} {k : ℕ} (hk : A ^ k = 0) :
    (1 - A)⁻¹ = ∑ j ∈ Finset.range k, A ^ j := by
  have hdet := (isUnit_iff_isUnit_det (1 - A)).mp (isUnit_one_sub_of_nilpotent_pow hk)
  calc
    (1 - A)⁻¹ = (1 - A)⁻¹ * ((1 - A) * ∑ j ∈ Finset.range k, A ^ j) := by
      rw [one_sub_mul_geom_sum_eq_one_of_pow_eq_zero hk, Matrix.mul_one]
    _ = ∑ j ∈ Finset.range k, A ^ j := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul (1 - A) hdet, Matrix.one_mul]

/-- Optimal nilpotency of the double-sweep operator: if $B = 0$ or $D = 0$, then
$T_{\mathrm{DOSM}} = 0$. -/
theorem doubleSweepSchwarzOp_eq_zero_of_zero [Fintype I] [Semiring R]
    (invA invC B D : Matrix I I R) (h : B = 0 ∨ D = 0) :
    doubleSweepSchwarzOp invA invC B D = 0 := by
  rcases h with rfl | rfl <;> simp [doubleSweepSchwarzOp_def]

private lemma fromBlocks_upper_pow [Fintype I] [DecidableEq I] [Semiring R]
    (A B C : Matrix I I R) (n : ℕ) :
    ∃ X : Matrix I I R, fromBlocks A B 0 C ^ n = fromBlocks (A ^ n) X 0 (C ^ n) := by
  induction n with
  | zero => exact ⟨0, by ext (i | i) (j | j) <;> simp [Matrix.one_apply]⟩
  | succ n ih =>
      rcases ih with ⟨X, hX⟩
      exact ⟨A ^ n * B + X * C, by rw [pow_succ, hX, fromBlocks_multiply]; simp [pow_succ]⟩

private lemma fromBlocks_lower_pow [Fintype I] [DecidableEq I] [Semiring R]
    (A C D : Matrix I I R) (n : ℕ) :
    ∃ Y : Matrix I I R, fromBlocks A 0 D C ^ n = fromBlocks (A ^ n) 0 Y (C ^ n) := by
  induction n with
  | zero => exact ⟨0, by ext (i | i) (j | j) <;> simp [Matrix.one_apply]⟩
  | succ n ih =>
      rcases ih with ⟨Y, hY⟩
      exact ⟨Y * A + C ^ n * D, by rw [pow_succ, hY, fromBlocks_multiply]; simp [pow_succ]⟩

/-- Optimal nilpotency of the parallel Schwarz matrix: if $A^k = 0$, $C^k = 0$, and
$B = 0 \lor D = 0$, then $T_{\mathrm{POSM}}^{2k} = 0$. -/
theorem parallelSchwarzMatrix_pow_two_mul_eq_zero [Fintype I] [DecidableEq I] [Semiring R]
    {A B C D : Matrix I I R} {k : ℕ} (hA : A ^ k = 0) (hC : C ^ k = 0) (hBD : B = 0 ∨ D = 0) :
    parallelSchwarzMatrix A B C D ^ (2 * k) = 0 := by
  rw [two_mul, pow_add, parallelSchwarzMatrix_def]
  rcases hBD with rfl | rfl
  · obtain ⟨Y, hY⟩ := fromBlocks_lower_pow A C D k
    rw [hY, hA, hC, fromBlocks_multiply]; simp
  · obtain ⟨X, hX⟩ := fromBlocks_upper_pow A B C k
    rw [hX, hA, hC, fromBlocks_multiply]; simp

/-- Decoupled parallel Schwarz nilpotency: if $A^k = 0$, $C^k = 0$, and $B = D = 0$, then
$T_{\mathrm{POSM}}^k = 0$. -/
theorem parallelSchwarzMatrix_pow_eq_zero [Fintype I] [DecidableEq I] [Semiring R]
    {A B C D : Matrix I I R} {k : ℕ} (hA : A ^ k = 0) (hC : C ^ k = 0) (hB : B = 0) (hD : D = 0) :
    parallelSchwarzMatrix A B C D ^ k = 0 := by
  rw [parallelSchwarzMatrix_def, hB, hD, fromBlocks_diagonal_pow, hA, hC, fromBlocks_zero]

/-- Two-subdomain specialization of the double-sweep operator: $T_{\mathrm{DOSM}}(I, I, B, D) =
D B$. -/
@[simp] theorem doubleSweepSchwarzOp_twoSubdomain [Fintype I] [DecidableEq I] [Semiring R]
    (B D : Matrix I I R) : doubleSweepSchwarzOp (1 : Matrix I I R) 1 B D = D * B := by
  simp [doubleSweepSchwarzOp_def]

/-- Two-subdomain specialization of the parallel Schwarz matrix ($A = C = 0$):
$\begin{pmatrix} 0 & B \\ D & 0 \end{pmatrix}^2 = \begin{pmatrix} B D & 0 \\ 0 & D B \end{pmatrix}$.
-/
theorem parallelSchwarzMatrix_twoSubdomain_sq [Fintype I] [DecidableEq I] [Semiring R]
    (B D : Matrix I I R) :
    parallelSchwarzMatrix (0 : Matrix I I R) B 0 D ^ 2 = fromBlocks (B * D) 0 0 (D * B) := by
  rw [sq, parallelSchwarzMatrix_def, fromBlocks_multiply]; simp

end SubstructuredOperators

/-! ### 2. Nataf–Nier (1997) Submultiplicative Algebra-Norm Convergence Theory -/

section NatafNier

/-- Block-orthogonality quadruple predicate modeling the multiplication table of the four
$2 \times 2$ block embeddings. -/
def IsBlockSchwarzQuadruple {E : Type*} [Mul E] [Zero E] (a b c d : E) : Prop :=
  a * c = 0 ∧ a * d = 0 ∧ b * a = 0 ∧ b * b = 0 ∧
    c * a = 0 ∧ c * b = 0 ∧ d * c = 0 ∧ d * d = 0

theorem isBlockSchwarzQuadruple_def {E : Type*} [Mul E] [Zero E] (a b c d : E) :
    IsBlockSchwarzQuadruple a b c d ↔
      a * c = 0 ∧ a * d = 0 ∧ b * a = 0 ∧ b * b = 0 ∧
        c * a = 0 ∧ c * b = 0 ∧ d * c = 0 ∧ d * d = 0 := Iff.rfl

theorem isBlockSchwarzQuadruple_iff {E : Type*} [Mul E] [Zero E] (a b c d : E) :
    IsBlockSchwarzQuadruple a b c d ↔
      a * c = 0 ∧ a * d = 0 ∧ b * a = 0 ∧ b * b = 0 ∧
        c * a = 0 ∧ c * b = 0 ∧ d * c = 0 ∧ d * d = 0 := Iff.rfl

/-- Top-left $2 \times 2$ block embedding $\begin{pmatrix} A & 0 \\ 0 & 0 \end{pmatrix}$. -/
def schwarzBlockA {I R : Type*} [Zero R] (A : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks A 0 0 0

theorem schwarzBlockA_def {I R : Type*} [Zero R] (A : Matrix I I R) :
    schwarzBlockA A = fromBlocks A 0 0 0 := rfl

@[simp, grind =] theorem schwarzBlockA_toBlocks₁₁ {I R : Type*} [Zero R] (A : Matrix I I R) :
    (schwarzBlockA A).toBlocks₁₁ = A := rfl

@[simp, grind =] theorem schwarzBlockA_toBlocks₁₂ {I R : Type*} [Zero R] (A : Matrix I I R) :
    (schwarzBlockA A).toBlocks₁₂ = 0 := rfl

@[simp, grind =] theorem schwarzBlockA_toBlocks₂₁ {I R : Type*} [Zero R] (A : Matrix I I R) :
    (schwarzBlockA A).toBlocks₂₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockA_toBlocks₂₂ {I R : Type*} [Zero R] (A : Matrix I I R) :
    (schwarzBlockA A).toBlocks₂₂ = 0 := rfl

/-- Top-right $2 \times 2$ block embedding $\begin{pmatrix} 0 & B \\ 0 & 0 \end{pmatrix}$. -/
def schwarzBlockB {I R : Type*} [Zero R] (B : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 0 B 0 0

theorem schwarzBlockB_def {I R : Type*} [Zero R] (B : Matrix I I R) :
    schwarzBlockB B = fromBlocks 0 B 0 0 := rfl

@[simp, grind =] theorem schwarzBlockB_toBlocks₁₁ {I R : Type*} [Zero R] (B : Matrix I I R) :
    (schwarzBlockB B).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockB_toBlocks₁₂ {I R : Type*} [Zero R] (B : Matrix I I R) :
    (schwarzBlockB B).toBlocks₁₂ = B := rfl

@[simp, grind =] theorem schwarzBlockB_toBlocks₂₁ {I R : Type*} [Zero R] (B : Matrix I I R) :
    (schwarzBlockB B).toBlocks₂₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockB_toBlocks₂₂ {I R : Type*} [Zero R] (B : Matrix I I R) :
    (schwarzBlockB B).toBlocks₂₂ = 0 := rfl

/-- Bottom-right $2 \times 2$ block embedding $\begin{pmatrix} 0 & 0 \\ 0 & C \end{pmatrix}$. -/
def schwarzBlockC {I R : Type*} [Zero R] (C : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 0 0 0 C

theorem schwarzBlockC_def {I R : Type*} [Zero R] (C : Matrix I I R) :
    schwarzBlockC C = fromBlocks 0 0 0 C := rfl

@[simp, grind =] theorem schwarzBlockC_toBlocks₁₁ {I R : Type*} [Zero R] (C : Matrix I I R) :
    (schwarzBlockC C).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockC_toBlocks₁₂ {I R : Type*} [Zero R] (C : Matrix I I R) :
    (schwarzBlockC C).toBlocks₁₂ = 0 := rfl

@[simp, grind =] theorem schwarzBlockC_toBlocks₂₁ {I R : Type*} [Zero R] (C : Matrix I I R) :
    (schwarzBlockC C).toBlocks₂₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockC_toBlocks₂₂ {I R : Type*} [Zero R] (C : Matrix I I R) :
    (schwarzBlockC C).toBlocks₂₂ = C := rfl

/-- Bottom-left $2 \times 2$ block embedding $\begin{pmatrix} 0 & 0 \\ D & 0 \end{pmatrix}$. -/
def schwarzBlockD {I R : Type*} [Zero R] (D : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  fromBlocks 0 0 D 0

theorem schwarzBlockD_def {I R : Type*} [Zero R] (D : Matrix I I R) :
    schwarzBlockD D = fromBlocks 0 0 D 0 := rfl

@[simp, grind =] theorem schwarzBlockD_toBlocks₁₁ {I R : Type*} [Zero R] (D : Matrix I I R) :
    (schwarzBlockD D).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem schwarzBlockD_toBlocks₁₂ {I R : Type*} [Zero R] (D : Matrix I I R) :
    (schwarzBlockD D).toBlocks₁₂ = 0 := rfl

@[simp, grind =] theorem schwarzBlockD_toBlocks₂₁ {I R : Type*} [Zero R] (D : Matrix I I R) :
    (schwarzBlockD D).toBlocks₂₁ = D := rfl

@[simp, grind =] theorem schwarzBlockD_toBlocks₂₂ {I R : Type*} [Zero R] (D : Matrix I I R) :
    (schwarzBlockD D).toBlocks₂₂ = 0 := rfl

/-- The four $2 \times 2$ block embeddings unconditionally satisfy `IsBlockSchwarzQuadruple`. -/
theorem isBlockSchwarzQuadruple_fromBlocks {I R : Type*} [Fintype I] [NonUnitalNonAssocSemiring R]
    (A B C D : Matrix I I R) :
    IsBlockSchwarzQuadruple (schwarzBlockA A) (schwarzBlockB B)
      (schwarzBlockC C) (schwarzBlockD D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [schwarzBlockA_def, schwarzBlockB_def, schwarzBlockC_def, schwarzBlockD_def,
      fromBlocks_multiply]

/-- The sum of the four $2 \times 2$ block embeddings equals `parallelSchwarzMatrix A B C D`. -/
theorem schwarzBlock_sum_eq_parallelSchwarzMatrix {I R : Type*} [AddZeroClass R]
    (A B C D : Matrix I I R) :
    schwarzBlockA A + schwarzBlockB B + schwarzBlockC C + schwarzBlockD D =
      parallelSchwarzMatrix A B C D := by
  simp [schwarzBlockA_def, schwarzBlockB_def, schwarzBlockC_def, schwarzBlockD_def,
    parallelSchwarzMatrix_def, fromBlocks_add]

section NormedRing

variable {E : Type*} [NormedRing E]

/-- Truncated geometric norm sum $\sum_{k=0}^{N-2} \|x\|^k$ in the Nataf–Nier analysis. -/
def nn97GeomSum (N : ℕ) (x : E) : ℝ := ∑ k ∈ Finset.range (N - 1), ‖x‖ ^ k

theorem nn97GeomSum_def (N : ℕ) (x : E) :
    nn97GeomSum N x = ∑ k ∈ Finset.range (N - 1), ‖x‖ ^ k := rfl

/-- The Nataf–Nier geometric norm sum is nonnegative. -/
theorem nn97GeomSum_nonneg (N : ℕ) (x : E) : 0 ≤ nn97GeomSum N x :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg x) _

/-- For $N \ge 2$, the Nataf–Nier geometric norm sum is at least $1$. -/
theorem one_le_nn97GeomSum {N : ℕ} (hN : 2 ≤ N) (x : E) : 1 ≤ nn97GeomSum N x := by
  rw [nn97GeomSum_def]
  have hmem : (0 : ℕ) ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
  simpa using Finset.single_le_sum (f := fun k ↦ ‖x‖ ^ k)
    (fun k _ ↦ pow_nonneg (norm_nonneg x) k) hmem

/-- Nataf–Nier contraction parameter $\rho = \|b\|\,\|d\|\,S_N(a)\,S_N(c)$. -/
def nn97Rho (N : ℕ) (a b c d : E) : ℝ := ‖b‖ * ‖d‖ * nn97GeomSum N a * nn97GeomSum N c

theorem nn97Rho_def (N : ℕ) (a b c d : E) :
    nn97Rho N a b c d = ‖b‖ * ‖d‖ * nn97GeomSum N a * nn97GeomSum N c := rfl

/-- The Nataf–Nier contraction parameter is nonnegative. -/
theorem nn97Rho_nonneg (N : ℕ) (a b c d : E) : 0 ≤ nn97Rho N a b c d := by
  rw [nn97Rho_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg d))
    (nn97GeomSum_nonneg N a)) (nn97GeomSum_nonneg N c)

/-- Division-free Nataf–Nier prefactor constant
$C = (1 + \|d\| S_A S_C)(1 + \|b\| S_A S_C + S_A S_C)$. -/
def nn97Const (N : ℕ) (a b c d : E) : ℝ :=
  (1 + ‖d‖ * nn97GeomSum N a * nn97GeomSum N c) *
    (1 + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c + nn97GeomSum N a * nn97GeomSum N c)

theorem nn97Const_def (N : ℕ) (a b c d : E) :
    nn97Const N a b c d =
      (1 + ‖d‖ * nn97GeomSum N a * nn97GeomSum N c) *
        (1 + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c + nn97GeomSum N a * nn97GeomSum N c) := rfl

/-- The Nataf–Nier prefactor constant is at least $1$. -/
theorem one_le_nn97Const (N : ℕ) (a b c d : E) : 1 ≤ nn97Const N a b c d := by
  have hSA := nn97GeomSum_nonneg N a; have hSC := nn97GeomSum_nonneg N c
  have h1 : 0 ≤ ‖d‖ * nn97GeomSum N a * nn97GeomSum N c := by positivity
  have h2 : 0 ≤ ‖b‖ * nn97GeomSum N a * nn97GeomSum N c + nn97GeomSum N a * nn97GeomSum N c := by
    positivity
  rw [nn97Const_def]; nlinarith

/-- When $\|b\| \neq 0$ and $\|d\| \neq 0$, `nn97Const` equals the classical Nataf–Nier quotient
expression $(1 + \rho / \|b\|)(1 + \rho / \|d\| + \rho / (\|b\|\|d\|))$. -/
theorem nn97Const_eq_div {N : ℕ} {a b c d : E} (hb : ‖b‖ ≠ 0) (hd : ‖d‖ ≠ 0) :
    nn97Const N a b c d =
      (1 + nn97Rho N a b c d / ‖b‖) *
        (1 + nn97Rho N a b c d / ‖d‖ + nn97Rho N a b c d / (‖b‖ * ‖d‖)) := by
  rw [nn97Const_def, nn97Rho_def]; field_simp [hb, hd]

private def nn97Split (a b c d : E) : ℕ → E × E
  | 0 => (1, 1)
  | n + 1 => let p := nn97Split a b c d n; (a * p.1 + b * p.2, c * p.2 + d * p.1)

private lemma nn97Split_swap (a b c d : E) :
    ∀ n : ℕ, (nn97Split a b c d n).2 = (nn97Split c d a b n).1 ∧
      (nn97Split a b c d n).1 = (nn97Split c d a b n).2
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      obtain ⟨h2, h1⟩ := nn97Split_swap a b c d n
      exact ⟨by simp [nn97Split, h1, h2], by simp [nn97Split, h1, h2]⟩

private lemma nn97Split_annihilate {a b c d : E} (hq : IsBlockSchwarzQuadruple a b c d) :
    ∀ n : ℕ, 1 ≤ n →
      c * (nn97Split a b c d n).1 = 0 ∧ b * (nn97Split a b c d n).1 = 0 ∧
      a * (nn97Split a b c d n).2 = 0 ∧ d * (nn97Split a b c d n).2 = 0
  | 0, h => by omega
  | n + 1, _ => by
      rcases hq with ⟨hac, had, hba, hbb, hca, hcb, hdc, hdd⟩
      simp only [nn97Split, mul_add, ← mul_assoc, hca, hcb, hba, hbb, hac, had, hdc, hdd,
        zero_mul, add_zero, and_self]

private lemma nn97Split_sum_eq_pow {a b c d : E} (hq : IsBlockSchwarzQuadruple a b c d) :
    ∀ n : ℕ, 1 ≤ n →
      (nn97Split a b c d n).1 + (nn97Split a b c d n).2 = (a + b + c + d) ^ n
  | 0, h => by omega
  | 1, _ => by simp only [nn97Split, mul_one, pow_one]; abel
  | n + 2, _ => by
      have ih := nn97Split_sum_eq_pow hq (n + 1) (by omega)
      obtain ⟨hcL, hbL, haR, hdR⟩ := nn97Split_annihilate hq (n + 1) (by omega)
      set L := (nn97Split a b c d (n + 1)).1; set R := (nn97Split a b c d (n + 1)).2
      rw [pow_succ', ← ih]
      calc
        (nn97Split a b c d (n + 2)).1 + (nn97Split a b c d (n + 2)).2
            = (a * L + b * R) + (c * R + d * L) := rfl
        _ = (a * L + a * R) + (b * L + b * R) + (c * L + c * R) + (d * L + d * R) := by
              rw [hcL, hbL, haR, hdR]; abel
        _ = (a + b + c + d) * (L + R) := by simp only [add_mul, mul_add]; abel

private lemma nn97Split_fst_unroll (a b c d : E) {m : ℕ} (ha : a ^ m = 0) :
    ∀ n : ℕ, (nn97Split a b c d n).1 =
      (if n < m then a ^ n else 0) +
        ∑ i ∈ Finset.range (min n m), a ^ i * b * (nn97Split a b c d (n - 1 - i)).2
  | 0 => by
      by_cases hm : 0 < m
      · simp [nn97Split, hm]
      · have hm0 : m = 0 := by omega
        subst hm0; simp only [pow_zero] at ha; simp [nn97Split, ha]
  | n + 1 => by
      have ih := nn97Split_fst_unroll a b c d ha n
      simp only [nn97Split]; rw [ih, mul_add]
      have hterm : a * (if n < m then a ^ n else 0) = if n + 1 < m then a ^ (n + 1) else 0 := by
        split_ifs with h1 h2 h2
        · rw [← pow_succ']
        · rw [← pow_succ', show n + 1 = m by omega, ha]
        · omega
        · rw [mul_zero]
      rw [hterm, Finset.mul_sum]
      by_cases hnm : n < m
      · rw [min_eq_left hnm.le, min_eq_left hnm, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hsum : ∑ i ∈ Finset.range n, a * (a ^ i * b * (nn97Split a b c d (n - 1 - i)).2) =
            ∑ i ∈ Finset.range n, a ^ (i + 1) * b * (nn97Split a b c d (n - (i + 1))).2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 1 - i = n - (i + 1) by omega]
        rw [hsum]; abel
      · rw [min_eq_right (by omega : m ≤ n), min_eq_right (by omega : m ≤ n + 1)]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [pow_zero] at ha; simp [show b = 0 by rw [← one_mul b, ha, zero_mul]]
        · have hsplit : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
            have := Finset.range_add_one (n := m - 1); rwa [Nat.sub_add_cancel hmpos] at this
          have hsum_drop :
              ∑ i ∈ Finset.range m, a * (a ^ i * b * (nn97Split a b c d (n - 1 - i)).2) =
                ∑ i ∈ Finset.range (m - 1),
                  a ^ (i + 1) * b * (nn97Split a b c d (n - (i + 1))).2 := by
            rw [hsplit, Finset.sum_insert (by simp)]
            have hlast : a * (a ^ (m - 1) * b * (nn97Split a b c d (n - 1 - (m - 1))).2) = 0 := by
              rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hmpos, ha,
                zero_mul, zero_mul]
            rw [hlast, zero_add]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← mul_assoc, ← mul_assoc, ← pow_succ', show n - 1 - i = n - (i + 1) by omega]
          have hrhs : ∑ i ∈ Finset.range m, a ^ i * b * (nn97Split a b c d (n + 1 - 1 - i)).2 =
              (∑ i ∈ Finset.range (m - 1),
                a ^ (i + 1) * b * (nn97Split a b c d (n - (i + 1))).2) +
                b * (nn97Split a b c d n).2 := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
            simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
          rw [hsum_drop, hrhs]; abel

private lemma nn97Split_snd_unroll (a b c d : E) {m : ℕ} (hc : c ^ m = 0) (n : ℕ) :
    (nn97Split a b c d n).2 =
      (if n < m then c ^ n else 0) +
        ∑ i ∈ Finset.range (min n m), c ^ i * d * (nn97Split a b c d (n - 1 - i)).1 := by
  rw [(nn97Split_swap a b c d n).1, nn97Split_fst_unroll c d a b hc n]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [(nn97Split_swap a b c d (n - 1 - i)).2])

variable [NormOneClass E]

private lemma norm_geom_sum_le (m : ℕ) (x : E) :
    ‖∑ k ∈ Finset.range m, x ^ k‖ ≤ ∑ k ∈ Finset.range m, ‖x‖ ^ k :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ norm_pow_le x k

/-- Norm bound for the double-sweep operator: $\|T_{\mathrm{DOSM}}\| \le \rho$. -/
theorem norm_doubleSweep_le_nn97Rho (N : ℕ) (a b c d : E) :
    ‖(∑ k ∈ Finset.range (N - 1), c ^ k) * d * (∑ k ∈ Finset.range (N - 1), a ^ k) * b‖ ≤
      nn97Rho N a b c d := by
  have h1 : ‖(∑ k ∈ Finset.range (N - 1), c ^ k) * d * (∑ k ∈ Finset.range (N - 1), a ^ k) * b‖ ≤
      ‖∑ k ∈ Finset.range (N - 1), c ^ k‖ * ‖d‖ * ‖∑ k ∈ Finset.range (N - 1), a ^ k‖ * ‖b‖ :=
    (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      (norm_nonneg _)
  have hprod : ‖∑ k ∈ Finset.range (N - 1), c ^ k‖ * ‖d‖ *
      ‖∑ k ∈ Finset.range (N - 1), a ^ k‖ * ‖b‖ ≤
      nn97GeomSum N c * ‖d‖ * nn97GeomSum N a * ‖b‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (norm_geom_sum_le (N - 1) c) (norm_nonneg d))
        (norm_geom_sum_le (N - 1) a) (norm_nonneg _)
        (mul_nonneg (nn97GeomSum_nonneg N c) (norm_nonneg d)))
      (norm_nonneg b)
  exact (h1.trans hprod).trans_eq (by rw [nn97Rho_def]; ring)

/-- Sharp power norm bound for the double-sweep operator: $\|T_{\mathrm{DOSM}}^n\| \le \rho^n$. -/
theorem norm_doubleSweep_pow_le_nn97Rho_pow (N : ℕ) (a b c d : E) (n : ℕ) :
    ‖((∑ k ∈ Finset.range (N - 1), c ^ k) * d * (∑ k ∈ Finset.range (N - 1), a ^ k) * b) ^ n‖ ≤
      nn97Rho N a b c d ^ n :=
  (norm_pow_le _ n).trans <|
    pow_le_pow_left₀ (norm_nonneg _) (norm_doubleSweep_le_nn97Rho N a b c d) n

/-- Nataf–Nier (1997) bound for the double-sweep operator: for $n \ge 1$,
$\|T_{\mathrm{DOSM}}^n\| \le C (1 + \rho) \rho^{n-1}$. -/
theorem norm_doubleSweep_pow_le_nn97 {N n : ℕ} (hn : 1 ≤ n) (a b c d : E) :
    ‖((∑ k ∈ Finset.range (N - 1), c ^ k) * d * (∑ k ∈ Finset.range (N - 1), a ^ k) * b) ^ n‖ ≤
      nn97Const N a b c d * (1 + nn97Rho N a b c d) * nn97Rho N a b c d ^ (n - 1) := by
  set ρ := nn97Rho N a b c d
  have hρ0 := nn97Rho_nonneg N a b c d; have hC1 := one_le_nn97Const N a b c d
  have hpow : ρ ^ n = ρ * ρ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  exact (norm_doubleSweep_pow_le_nn97Rho_pow N a b c d n).trans <|
    hpow.symm ▸ mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hρ0 _)

private lemma norm_pow_mul_mul_le (x y z : E) (k : ℕ) {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖x ^ k * y * z‖ ≤ ‖x‖ ^ k * (‖y‖ * M) := by
  calc
    ‖x ^ k * y * z‖ ≤ ‖x ^ k * y‖ * ‖z‖ := norm_mul_le _ _
    _ ≤ (‖x‖ ^ k * ‖y‖) * M := mul_le_mul
          ((norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_pow_le x k) (norm_nonneg y))
          hz (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ k * (‖y‖ * M) := by ring

private lemma norm_nn97Split_step {N n : ℕ} (hN : 2 ≤ N) {a b c d : E}
    (ha : a ^ (N - 1) = 0) (hc : c ^ (N - 1) = 0) (hρ : nn97Rho N a b c d < 1)
    (ih : ∀ k < n,
      ‖(nn97Split a b c d k).1‖ ≤
        (nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) /
          (1 - nn97Rho N a b c d) * nn97Rho N a b c d ^ (k / (2 * (N - 1))) ∧
      ‖(nn97Split a b c d k).2‖ ≤
        (nn97GeomSum N c + ‖d‖ * nn97GeomSum N c * nn97GeomSum N a) /
          (1 - nn97Rho N a b c d) * nn97Rho N a b c d ^ (k / (2 * (N - 1)))) :
    ‖(nn97Split a b c d n).1‖ ≤
      (nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) /
        (1 - nn97Rho N a b c d) * nn97Rho N a b c d ^ (n / (2 * (N - 1))) := by
  set m := N - 1; have hm : 1 ≤ m := by omega
  set SA := nn97GeomSum N a; set SC := nn97GeomSum N c; set ρ := nn97Rho N a b c d
  have hSA0 : 0 ≤ SA := nn97GeomSum_nonneg N a; have hSC0 : 0 ≤ SC := nn97GeomSum_nonneg N c
  have hρ0 : 0 ≤ ρ := nn97Rho_nonneg N a b c d; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  set KL := (SA + ‖b‖ * SA * SC) / (1 - ρ); set KR := (SC + ‖d‖ * SC * SA) / (1 - ρ)
  have hKL0 : 0 ≤ KL := div_nonneg (add_nonneg hSA0 (by positivity)) h1ρ.le
  have hKR0 : 0 ≤ KR := div_nonneg (add_nonneg hSC0 (by positivity)) h1ρ.le
  have hρ_eq : ρ = ‖b‖ * ‖d‖ * SA * SC := rfl
  rw [nn97Split_fst_unroll a b c d ha n]
  by_cases hn2m : n < 2 * m
  · rw [Nat.div_eq_of_lt hn2m, pow_zero, mul_one]
    have hfst : ‖if n < m then a ^ n else 0‖ ≤ SA := by
      split_ifs with hnm
      · exact (norm_pow_le a n).trans <| Finset.single_le_sum (f := fun k ↦ ‖a‖ ^ k)
          (fun k _ ↦ pow_nonneg (norm_nonneg a) k) (Finset.mem_range.mpr hnm)
      · simpa using hSA0
    have hsum : ‖∑ i ∈ Finset.range (min n m),
        a ^ i * b * (nn97Split a b c d (n - 1 - i)).2‖ ≤ SA * ‖b‖ * KR := by
      calc
        ‖∑ i ∈ Finset.range (min n m), a ^ i * b * (nn97Split a b c d (n - 1 - i)).2‖
            ≤ ∑ i ∈ Finset.range (min n m), ‖a‖ ^ i * (‖b‖ * KR) :=
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i hi ↦ by
                have hi_lt : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
                have hR := (ih (n - 1 - i) (by omega)).2
                rw [Nat.div_eq_of_lt (by omega : n - 1 - i < 2 * m), pow_zero, mul_one] at hR
                exact norm_pow_mul_mul_le a b _ i hR
        _ = (∑ i ∈ Finset.range (min n m), ‖a‖ ^ i) * (‖b‖ * KR) := (Finset.sum_mul ..).symm
        _ ≤ SA * (‖b‖ * KR) := mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
                fun _ _ _ ↦ pow_nonneg (norm_nonneg a) _) (by positivity)
        _ = SA * ‖b‖ * KR := by ring
    have hKL_alg : SA + SA * ‖b‖ * KR = KL := eq_div_of_mul_eq h1ρ.ne' <| by
      simp only [KR]; rw [add_mul, mul_assoc (SA * ‖b‖), div_mul_cancel₀ _ h1ρ.ne', hρ_eq]; ring
    exact (norm_add_le _ _).trans ((add_le_add hfst hsum).trans hKL_alg.le)
  · push Not at hn2m
    simp only [show ¬ n < m by omega, ↓reduceIte, zero_add, min_eq_right (by omega : m ≤ n)]
    have hqpos : 1 ≤ n / (2 * m) := Nat.div_pos hn2m (by omega)
    have hpow_split : ρ ^ (n / (2 * m)) = ρ * ρ ^ (n / (2 * m) - 1) := by
      conv_lhs => rw [show n / (2 * m) = (n / (2 * m) - 1) + 1 by omega, pow_succ']
    have hdiv_step : ∀ i j : ℕ, i < m → j < m →
        n / (2 * m) - 1 ≤ (n - 1 - i - 1 - j) / (2 * m) := fun i j hi hj ↦ by
      have hdiv := Nat.mul_div_le n (2 * m)
      have hmul : 2 * m * (n / (2 * m) - 1) + 2 * m = 2 * m * (n / (2 * m)) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right (2 * m) hqpos
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)).mpr (by rw [mul_comm]; omega)
    have hR_le : ∀ i ∈ Finset.range m, ‖(nn97Split a b c d (n - 1 - i)).2‖ ≤
        SC * (‖d‖ * (KL * ρ ^ (n / (2 * m) - 1))) := fun i hi ↦ by
      have him : i < m := Finset.mem_range.mp hi
      have hRu := nn97Split_snd_unroll a b c d hc (n - 1 - i)
      simp only [show ¬ n - 1 - i < m by omega, ↓reduceIte, zero_add,
        min_eq_right (by omega : m ≤ n - 1 - i)] at hRu
      rw [hRu]
      calc
        ‖∑ j ∈ Finset.range m, c ^ j * d * (nn97Split a b c d (n - 1 - i - 1 - j)).1‖
            ≤ ∑ j ∈ Finset.range m, ‖c‖ ^ j * (‖d‖ * (KL * ρ ^ (n / (2 * m) - 1))) :=
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j hj ↦
                norm_pow_mul_mul_le c d _ j <| (ih (n - 1 - i - 1 - j) (by omega)).1.trans <|
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ.le
                    (hdiv_step i j him (Finset.mem_range.mp hj))) hKL0
        _ = SC * (‖d‖ * (KL * ρ ^ (n / (2 * m) - 1))) := by rw [← Finset.sum_mul]; rfl
    calc
      ‖∑ i ∈ Finset.range m, a ^ i * b * (nn97Split a b c d (n - 1 - i)).2‖
          ≤ ∑ i ∈ Finset.range m, ‖a‖ ^ i * (‖b‖ * (SC * (‖d‖ * (KL * ρ ^ (n / (2 * m) - 1))))) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i hi ↦
              norm_pow_mul_mul_le a b _ i (hR_le i hi)
      _ = SA * (‖b‖ * (SC * (‖d‖ * (KL * ρ ^ (n / (2 * m) - 1))))) := by rw [← Finset.sum_mul]; rfl
      _ = KL * ρ ^ (n / (2 * m)) := by rw [hpow_split, hρ_eq]; ring

private lemma norm_nn97Split_le {N : ℕ} (hN : 2 ≤ N) {a b c d : E}
    (ha : a ^ (N - 1) = 0) (hc : c ^ (N - 1) = 0) (hρ : nn97Rho N a b c d < 1) :
    ∀ n : ℕ,
      ‖(nn97Split a b c d n).1‖ ≤
        (nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) /
          (1 - nn97Rho N a b c d) * nn97Rho N a b c d ^ (n / (2 * (N - 1))) ∧
      ‖(nn97Split a b c d n).2‖ ≤
        (nn97GeomSum N c + ‖d‖ * nn97GeomSum N c * nn97GeomSum N a) /
          (1 - nn97Rho N a b c d) * nn97Rho N a b c d ^ (n / (2 * (N - 1))) := by
  have hρ_symm : nn97Rho N c d a b = nn97Rho N a b c d := by simp only [nn97Rho_def]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨norm_nn97Split_step hN ha hc hρ ih, ?_⟩
    rw [(nn97Split_swap a b c d n).1, ← hρ_symm]
    refine norm_nn97Split_step hN hc ha (hρ_symm.symm ▸ hρ) fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := ih k hk
    rw [← (nn97Split_swap a b c d k).1, ← (nn97Split_swap a b c d k).2, hρ_symm]
    exact ⟨h2, h1⟩

/-- Sharp natural-power Nataf–Nier (1997) convergence bound for the parallel Schwarz operator:
$\|(a + b + c + d)^n\| \le C (1 - \rho)^{-1} \rho^{\lfloor n / (2N - 2) \rfloor}$ for $n \ge 1$.
-/
theorem norm_parallelSchwarz_pow_le_nat {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {a b c d : E} (hq : IsBlockSchwarzQuadruple a b c d)
    (ha : a ^ (N - 1) = 0) (hc : c ^ (N - 1) = 0) (hρ : nn97Rho N a b c d < 1) :
    ‖(a + b + c + d) ^ n‖ ≤
      nn97Const N a b c d * (1 - nn97Rho N a b c d)⁻¹ *
        nn97Rho N a b c d ^ (n / (2 * N - 2)) := by
  have h1SA := one_le_nn97GeomSum hN a; have h1SC := one_le_nn97GeomSum hN c
  have hρ0 := nn97Rho_nonneg N a b c d; have h1ρ : 0 < 1 - nn97Rho N a b c d := sub_pos.mpr hρ
  obtain ⟨hL, hR⟩ := norm_nn97Split_le hN ha hc hρ n
  rw [← nn97Split_sum_eq_pow hq n hn]
  have hsum_const :
      (nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) +
        (nn97GeomSum N c + ‖d‖ * nn97GeomSum N c * nn97GeomSum N a) ≤
        nn97Const N a b c d := by
    rw [nn97Const_def]
    have hb0 := norm_nonneg b; have hd0 := norm_nonneg d
    have hSA_SC : nn97GeomSum N a + nn97GeomSum N c ≤
        1 + nn97GeomSum N a * nn97GeomSum N c := by nlinarith
    have hcross : 0 ≤ ‖d‖ * nn97GeomSum N a * nn97GeomSum N c *
        (‖b‖ * nn97GeomSum N a * nn97GeomSum N c + nn97GeomSum N a * nn97GeomSum N c) := by
      positivity
    nlinarith
  have hcoeff :
      (nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) / (1 - nn97Rho N a b c d) +
        (nn97GeomSum N c + ‖d‖ * nn97GeomSum N c * nn97GeomSum N a) / (1 - nn97Rho N a b c d) ≤
        nn97Const N a b c d * (1 - nn97Rho N a b c d)⁻¹ := by
    rw [← add_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsum_const (inv_nonneg.mpr h1ρ.le)
  calc
    ‖(nn97Split a b c d n).1 + (nn97Split a b c d n).2‖
        ≤ ‖(nn97Split a b c d n).1‖ + ‖(nn97Split a b c d n).2‖ := norm_add_le _ _
    _ ≤ ((nn97GeomSum N a + ‖b‖ * nn97GeomSum N a * nn97GeomSum N c) / (1 - nn97Rho N a b c d) +
          (nn97GeomSum N c + ‖d‖ * nn97GeomSum N c * nn97GeomSum N a) / (1 - nn97Rho N a b c d)) *
          nn97Rho N a b c d ^ (n / (2 * (N - 1))) := by
        rw [add_mul]; exact add_le_add hL hR
    _ ≤ nn97Const N a b c d * (1 - nn97Rho N a b c d)⁻¹ *
          nn97Rho N a b c d ^ (n / (2 * N - 2)) := by
        rw [show 2 * (N - 1) = 2 * N - 2 by omega]
        exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ0 _)

/-- Verbatim Nataf–Nier (1997) integer-floor bound for the parallel Schwarz operator:
for $N \ge 2$, $n \ge 2N$, and $0 < \rho < 1$,
$\|T_{\mathrm{POSM}}^n\| \le C (1 - \rho)^{-1} \rho^{\lfloor n/(2N-2) - 3/2 \rfloor}$. -/
theorem norm_parallelSchwarz_pow_le_zpow {N n : ℕ} (hN : 2 ≤ N) (hn : 2 * N ≤ n)
    {a b c d : E} (hq : IsBlockSchwarzQuadruple a b c d)
    (ha : a ^ (N - 1) = 0) (hc : c ^ (N - 1) = 0)
    (hρpos : 0 < nn97Rho N a b c d) (hρ : nn97Rho N a b c d < 1) :
    ‖(a + b + c + d) ^ n‖ ≤
      nn97Const N a b c d * (1 - nn97Rho N a b c d)⁻¹ *
        nn97Rho N a b c d ^ ⌊(n : ℝ) / (2 * N - 2) - 3 / 2⌋ := by
  have hbase := norm_parallelSchwarz_pow_le_nat hN (by omega : 1 ≤ n) hq ha hc hρ
  have hden_pos : (0 : ℝ) < (2 * (N : ℝ) - 2) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_cast : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; ring
  have hfloor_le : ⌊(n : ℝ) / (2 * (N : ℝ) - 2) - 3 / 2⌋ ≤ ((n / (2 * N - 2) : ℕ) : ℤ) := by
    set q : ℕ := n / (2 * N - 2)
    have hdiv_gt : (n : ℝ) / (2 * (N : ℝ) - 2) < (q : ℝ) + 1 := by
      rw [div_lt_iff₀ hden_pos, ← hden_cast]
      have hlt_nat : n < (q + 1) * (2 * N - 2) := by
        have hdm : (2 * N - 2) * q + n % (2 * N - 2) = n := Nat.div_add_mod n (2 * N - 2)
        have hmod := Nat.mod_lt n (by omega : 0 < 2 * N - 2)
        rw [Nat.add_mul, Nat.one_mul, mul_comm q (2 * N - 2)]; omega
      exact_mod_cast hlt_nat
    have hlt_real : (⌊(n : ℝ) / (2 * (N : ℝ) - 2) - 3 / 2⌋ : ℝ) < ((q : ℤ) + 1 : ℤ) := by
      have hf := Int.floor_le ((n : ℝ) / (2 * (N : ℝ) - 2) - 3 / 2); push_cast; linarith
    exact Int.le_of_lt_add_one (by exact_mod_cast hlt_real)
  have hpow_le : nn97Rho N a b c d ^ (n / (2 * N - 2)) ≤
      nn97Rho N a b c d ^ ⌊(n : ℝ) / (2 * N - 2) - 3 / 2⌋ := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right_of_le_one₀ hρpos hρ.le hfloor_le
  have hpref : 0 ≤ nn97Const N a b c d * (1 - nn97Rho N a b c d)⁻¹ :=
    mul_nonneg (by linarith [one_le_nn97Const N a b c d]) (inv_nonneg.mpr (sub_pos.mpr hρ).le)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow_le hpref)

/-- Exact finite-step termination when $\rho = 0$: for $N \ge 2$ and $n \ge 2N$,
$(a + b + c + d)^n = 0$. -/
theorem parallelSchwarz_pow_eq_zero_of_nn97Rho_eq_zero {N n : ℕ} (hN : 2 ≤ N) (hn : 2 * N ≤ n)
    {a b c d : E} (hq : IsBlockSchwarzQuadruple a b c d)
    (ha : a ^ (N - 1) = 0) (hc : c ^ (N - 1) = 0) (hρ0 : nn97Rho N a b c d = 0) :
    (a + b + c + d) ^ n = 0 := by
  have hbound := norm_parallelSchwarz_pow_le_nat hN (by omega : 1 ≤ n) hq ha hc (by linarith)
  have hq_pos : 0 < n / (2 * N - 2) := Nat.div_pos (by omega) (by omega)
  rw [hρ0, zero_pow hq_pos.ne', mul_zero] at hbound
  exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))

end NormedRing

end NatafNier

/-! ### 3. Product-Indexed Block LU Factorization and 1-Double-Sweep Exactness -/

section BlockLU

variable {ι κ R : Type*}

/-- Block lower triangularity on `ι × κ`: `i < j → L (i, a) (j, b) = 0`. -/
def IsProdBlockLowerTriangular [LT ι] [Zero R] (L : Matrix (ι × κ) (ι × κ) R) : Prop :=
  ∀ i j a b, i < j → L (i, a) (j, b) = 0

theorem isProdBlockLowerTriangular_def [LT ι] [Zero R] (L : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockLowerTriangular L ↔ ∀ i j a b, i < j → L (i, a) (j, b) = 0 := Iff.rfl

theorem isProdBlockLowerTriangular_iff [LT ι] [Zero R]
    (L : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockLowerTriangular L ↔ ∀ i j a b, i < j → L (i, a) (j, b) = 0 := Iff.rfl

/-- Bridge between `IsProdBlockLowerTriangular` and Mathlib's `Matrix.BlockTriangular`. -/
theorem isProdBlockLowerTriangular_iff_blockTriangular [LT ι] [Zero R]
    (L : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockLowerTriangular L ↔ L.BlockTriangular (OrderDual.toDual ∘ Prod.fst) :=
  ⟨fun h ⟨i, a⟩ ⟨j, b⟩ hij ↦ h i j a b (OrderDual.toDual_lt_toDual.mp hij),
   fun h _ _ _ _ hij ↦ h (OrderDual.toDual_lt_toDual.mpr hij)⟩

/-- Block upper triangularity on `ι × κ`: `j < i → U (i, a) (j, b) = 0`. -/
def IsProdBlockUpperTriangular [LT ι] [Zero R] (U : Matrix (ι × κ) (ι × κ) R) : Prop :=
  ∀ i j a b, j < i → U (i, a) (j, b) = 0

theorem isProdBlockUpperTriangular_def [LT ι] [Zero R] (U : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockUpperTriangular U ↔ ∀ i j a b, j < i → U (i, a) (j, b) = 0 := Iff.rfl

theorem isProdBlockUpperTriangular_iff [LT ι] [Zero R]
    (U : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockUpperTriangular U ↔ ∀ i j a b, j < i → U (i, a) (j, b) = 0 := Iff.rfl

/-- Bridge between `IsProdBlockUpperTriangular` and Mathlib's `Matrix.BlockTriangular`. -/
theorem isProdBlockUpperTriangular_iff_blockTriangular [LT ι] [Zero R]
    (U : Matrix (ι × κ) (ι × κ) R) :
    IsProdBlockUpperTriangular U ↔ U.BlockTriangular Prod.fst :=
  ⟨fun h ⟨i, a⟩ ⟨j, b⟩ hij ↦ h i j a b hij, fun h _ _ _ _ hij ↦ h hij⟩

/-- Unit block upper triangularity on `ι × κ`: block upper triangular with identity diagonal blocks.
-/
def IsUnitProdBlockUpperTriangular [LT ι] [DecidableEq κ] [Zero R] [One R]
    (U : Matrix (ι × κ) (ι × κ) R) : Prop :=
  IsProdBlockUpperTriangular U ∧ ∀ i a b, U (i, a) (i, b) = if a = b then 1 else 0

theorem isUnitProdBlockUpperTriangular_def [LT ι] [DecidableEq κ] [Zero R] [One R]
    (U : Matrix (ι × κ) (ι × κ) R) :
    IsUnitProdBlockUpperTriangular U ↔
      IsProdBlockUpperTriangular U ∧ ∀ i a b, U (i, a) (i, b) = if a = b then 1 else 0 := Iff.rfl

theorem isUnitProdBlockUpperTriangular_iff [LT ι] [DecidableEq κ] [Zero R] [One R]
    (U : Matrix (ι × κ) (ι × κ) R) :
    IsUnitProdBlockUpperTriangular U ↔
      IsProdBlockUpperTriangular U ∧ ∀ i a b, U (i, a) (i, b) = if a = b then 1 else 0 := Iff.rfl

/-- Block LU factorization `A = L * U` on `ι × κ`. -/
def IsBlockLU [Fintype ι] [Fintype κ] [LT ι] [NonUnitalNonAssocSemiring R]
    (A L U : Matrix (ι × κ) (ι × κ) R) : Prop :=
  A = L * U ∧ IsProdBlockLowerTriangular L ∧ IsProdBlockUpperTriangular U

theorem isBlockLU_def [Fintype ι] [Fintype κ] [LT ι] [NonUnitalNonAssocSemiring R]
    (A L U : Matrix (ι × κ) (ι × κ) R) :
    IsBlockLU A L U ↔ A = L * U ∧ IsProdBlockLowerTriangular L ∧ IsProdBlockUpperTriangular U :=
  Iff.rfl

theorem isBlockLU_iff [Fintype ι] [Fintype κ] [LT ι] [NonUnitalNonAssocSemiring R]
    (A L U : Matrix (ι × κ) (ι × κ) R) :
    IsBlockLU A L U ↔ A = L * U ∧ IsProdBlockLowerTriangular L ∧ IsProdBlockUpperTriangular U :=
  Iff.rfl

/-- The identity matrix is block lower triangular. -/
theorem isProdBlockLowerTriangular_one [Preorder ι] [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] :
    IsProdBlockLowerTriangular (1 : Matrix (ι × κ) (ι × κ) R) := fun _ _ _ _ hij ↦
  Matrix.one_apply_ne fun h ↦ ne_of_lt hij (congr_arg Prod.fst h)

/-- The identity matrix is block upper triangular. -/
theorem isProdBlockUpperTriangular_one [Preorder ι] [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] :
    IsProdBlockUpperTriangular (1 : Matrix (ι × κ) (ι × κ) R) := fun _ _ _ _ hij ↦
  Matrix.one_apply_ne fun h ↦ ne_of_gt hij (congr_arg Prod.fst h)

/-- The identity matrix is unit block upper triangular. -/
theorem isUnitProdBlockUpperTriangular_one [Preorder ι] [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] :
    IsUnitProdBlockUpperTriangular (1 : Matrix (ι × κ) (ι × κ) R) :=
  ⟨isProdBlockUpperTriangular_one, fun _ a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.one_apply_ne]⟩

/-- Product of two block lower triangular matrices is block lower triangular. -/
theorem IsProdBlockLowerTriangular.mul [Fintype ι] [Fintype κ] [LinearOrder ι]
    [NonUnitalNonAssocSemiring R] {L₁ L₂ : Matrix (ι × κ) (ι × κ) R}
    (h₁ : IsProdBlockLowerTriangular L₁) (h₂ : IsProdBlockLowerTriangular L₂) :
    IsProdBlockLowerTriangular (L₁ * L₂) :=
  (isProdBlockLowerTriangular_iff_blockTriangular _).mpr <|
    ((isProdBlockLowerTriangular_iff_blockTriangular L₁).mp h₁).mul
      ((isProdBlockLowerTriangular_iff_blockTriangular L₂).mp h₂)

/-- Product of two block upper triangular matrices is block upper triangular. -/
theorem IsProdBlockUpperTriangular.mul [Fintype ι] [Fintype κ] [LinearOrder ι]
    [NonUnitalNonAssocSemiring R] {U₁ U₂ : Matrix (ι × κ) (ι × κ) R}
    (h₁ : IsProdBlockUpperTriangular U₁) (h₂ : IsProdBlockUpperTriangular U₂) :
    IsProdBlockUpperTriangular (U₁ * U₂) :=
  (isProdBlockUpperTriangular_iff_blockTriangular _).mpr <|
    ((isProdBlockUpperTriangular_iff_blockTriangular U₁).mp h₁).mul
      ((isProdBlockUpperTriangular_iff_blockTriangular U₂).mp h₂)

/-- Product of two unit block upper triangular matrices is unit block upper triangular. -/
theorem IsUnitProdBlockUpperTriangular.mul [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] [Semiring R] {U₁ U₂ : Matrix (ι × κ) (ι × κ) R}
    (h₁ : IsUnitProdBlockUpperTriangular U₁) (h₂ : IsUnitProdBlockUpperTriangular U₂) :
    IsUnitProdBlockUpperTriangular (U₁ * U₂) := by
  refine ⟨h₁.1.mul h₂.1, fun i a b ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp_rw [h₁.2, h₂.2]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [Ne.symm hca]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro k _ hki
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [h₁.1 i k a c hlt, zero_mul]
    · rw [h₂.1 k i c b hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- A matrix that is both block lower triangular and unit block upper triangular equals `1`. -/
theorem eq_one_of_isProdBlockLowerTriangular_of_isUnitProdBlockUpperTriangular
    [LinearOrder ι] [DecidableEq κ] [Zero R] [One R]
    {M : Matrix (ι × κ) (ι × κ) R}
    (hL : IsProdBlockLowerTriangular M) (hU : IsUnitProdBlockUpperTriangular M) :
    M = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hL i j a b hij, Matrix.one_apply_ne (fun h ↦ ne_of_lt hij (congr_arg Prod.fst h))]
  · rw [hU.2 i a b]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.one_apply_ne]
  · rw [hU.1 i j a b hij, Matrix.one_apply_ne (fun h ↦ ne_of_gt hij (congr_arg Prod.fst h))]

/-- For any unit block upper triangular matrix `U`, `(U - 1) ^ Fintype.card ι = 0`. -/
theorem IsUnitProdBlockUpperTriangular.sub_one_pow_card_eq_zero [Fintype ι] [Fintype κ]
    [LinearOrder ι] [DecidableEq κ] [Ring R] {U : Matrix (ι × κ) (ι × κ) R}
    (hU : IsUnitProdBlockUpperTriangular U) :
    (U - 1) ^ Fintype.card ι = 0 := by
  let N : Matrix (ι × κ) (ι × κ) R := U - 1
  have hN : ∀ i j a b, j ≤ i → N (i, a) (j, b) = 0 := fun i j a b hji ↦ by
    rcases lt_or_eq_of_le hji with hlt | rfl
    · simp [N, hU.1 i j a b hlt,
        Matrix.one_apply_ne (show (i, a) ≠ (j, b) from fun h ↦ ne_of_gt hlt (congr_arg Prod.fst h))]
    · simp only [N, Matrix.sub_apply, hU.2 j a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Matrix.one_apply_ne]
  have hpow : ∀ m : ℕ, ∀ i j : ι, ∀ a b : κ, (N ^ m) (i, a) (j, b) ≠ 0 →
      ∃ f : Fin (m + 1) → ι, f 0 = i ∧ f (Fin.last m) = j ∧ StrictMono f := by
    intro m; induction m with
    | zero =>
        intro i j a b hne
        have hij : i = j := by
          by_contra h
          exact hne (by simp [pow_zero,
            Matrix.one_apply_ne (show (i, a) ≠ (j, b) from fun heq ↦ h (congr_arg Prod.fst heq))])
        subst hij; exact ⟨fun _ ↦ i, rfl, rfl, fun x y hxy ↦ by omega⟩
    | succ m ih =>
        intro i j a b hne
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type] at hne
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨c, _, hkc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        have hkj : k < j := by
          by_contra h; exact right_ne_zero_of_mul hkc (hN k j c b (not_lt.mp h))
        obtain ⟨f, hf0, hflast, hfmono⟩ := ih i k a c (left_ne_zero_of_mul hkc)
        refine ⟨Fin.snoc f j, by simp [Fin.snoc, hf0], by simp [Fin.snoc], fun x y hxy ↦ ?_⟩
        revert hxy
        refine Fin.lastCases (fun hxy ↦ ?_) (fun y' hxy ↦ ?_) y
        · obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hxy)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hfmono.monotone (Fin.le_last x')) (hflast ▸ hkj)
        · obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (ne_of_lt (lt_trans hxy (Fin.castSucc_lt_last y')))
          simp only [Fin.snoc_castSucc]; exact hfmono (Fin.castSucc_lt_castSucc_iff.mp hxy)
  ext ⟨i, a⟩ ⟨j, b⟩
  by_contra hne
  obtain ⟨f, -, -, hfmono⟩ := hpow (Fintype.card ι) i j a b hne
  have hle := Fintype.card_le_of_injective f hfmono.injective
  simp only [Fintype.card_fin] at hle; omega

/-- Every unit block upper triangular matrix over a ring is invertible with a unit block upper
triangular inverse (given by the finite Neumann series of `1 - U`). -/
theorem IsUnitProdBlockUpperTriangular.exists_inv_isUnitProdBlockUpperTriangular
    [Fintype ι] [Fintype κ] [LinearOrder ι] [DecidableEq κ] [Ring R]
    {U : Matrix (ι × κ) (ι × κ) R} (hU : IsUnitProdBlockUpperTriangular U) :
    ∃ V : Matrix (ι × κ) (ι × κ) R,
      U * V = 1 ∧ V * U = 1 ∧ IsUnitProdBlockUpperTriangular V := by
  let S : Matrix (ι × κ) (ι × κ) R := 1 - U
  have hS_eq : S = -(U - 1) := by simp [S]
  have hS_nilp : S ^ Fintype.card ι = 0 := by
    rw [hS_eq, neg_pow, hU.sub_one_pow_card_eq_zero, mul_zero]
  have hS_strict : ∀ i j a b, j ≤ i → S (i, a) (j, b) = 0 := fun i j a b hji ↦ by
    rw [hS_eq, Matrix.neg_apply, neg_eq_zero]
    rcases lt_or_eq_of_le hji with hlt | rfl
    · simp [hU.1 i j a b hlt,
        Matrix.one_apply_ne (show (i, a) ≠ (j, b) from fun h ↦ ne_of_gt hlt (congr_arg Prod.fst h))]
    · simp only [Matrix.sub_apply, hU.2 j a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Matrix.one_apply_ne]
  have hS_pow_strict : ∀ m : ℕ, 1 ≤ m → ∀ i j a b, j ≤ i → (S ^ m) (i, a) (j, b) = 0 := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
        intro i j a b hji
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa [pow_one] using hS_strict i j a b hji
        · rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hki : k ≤ i
          · rw [ih (Nat.pos_of_ne_zero hm0) i k a c hki, zero_mul]
          · rw [hS_strict k j c b (hji.trans (le_of_not_ge hki)), mul_zero]
  let V : Matrix (ι × κ) (ι × κ) R := ∑ m ∈ Finset.range (Fintype.card ι), S ^ m
  have hU_eq : U = 1 - S := by simp [S]
  refine ⟨V, hU_eq ▸ one_sub_mul_geom_sum_eq_one_of_pow_eq_zero hS_nilp,
    hU_eq ▸ geom_sum_mul_one_sub_eq_one_of_pow_eq_zero hS_nilp, ?_, ?_⟩
  · intro i j a b hij
    dsimp only [V]; rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [pow_zero,
        Matrix.one_apply_ne (show (i, a) ≠ (j, b) from fun h ↦ ne_of_gt hij (congr_arg Prod.fst h))]
    · exact hS_pow_strict m (Nat.pos_of_ne_zero hm0) i j a b hij.le
  · intro i a b
    dsimp only [V]; rw [Matrix.sum_apply]
    rcases eq_or_ne (Fintype.card ι) 0 with hcard | hcard
    · exact (Fintype.card_eq_zero_iff.mp hcard).elim i
    · rw [Finset.sum_eq_single 0]
      · simp only [pow_zero]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Matrix.one_apply_ne]
      · intro m _ hm0; exact hS_pow_strict m (Nat.pos_of_ne_zero hm0) i i a b le_rfl
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hcard)) h

/-- Every unit block upper triangular matrix over a ring is a unit. -/
theorem IsUnitProdBlockUpperTriangular.isUnit [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] [Ring R] {U : Matrix (ι × κ) (ι × κ) R}
    (hU : IsUnitProdBlockUpperTriangular U) : IsUnit U := by
  obtain ⟨V, hUV, hVU, -⟩ := hU.exists_inv_isUnitProdBlockUpperTriangular
  exact ⟨⟨U, V, hUV, hVU⟩, rfl⟩

/-- 1-double-sweep exactness of block LU factorization: if `A = L * U`, `L *ᵥ v = b`, and
`U *ᵥ u = v`, then `A *ᵥ u = b`. -/
theorem IsBlockLU.solve_eq [Fintype ι] [Fintype κ] [LT ι] [Semiring R]
    {A L U : Matrix (ι × κ) (ι × κ) R} (hLU : IsBlockLU A L U)
    {u v b : ι × κ → R} (hL : L *ᵥ v = b) (hU : U *ᵥ u = v) :
    A *ᵥ u = b := by
  rw [hLU.1, ← mulVec_mulVec, hU, hL]

/-- Over a commutative ring, the inverse of any invertible block lower triangular matrix is
block lower triangular. -/
theorem isProdBlockLowerTriangular_of_mul_eq_one_comm [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] [CommRing R] {L M : Matrix (ι × κ) (ι × κ) R}
    (hL : IsProdBlockLowerTriangular L) (hLM : L * M = 1) :
    IsProdBlockLowerTriangular M := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let Lii : Matrix κ κ R := of fun a c ↦ L (i, a) (i, c)
    let Mii : Matrix κ κ R := of fun a c ↦ M (i, a) (i, c)
    have hLiiMii : Lii * Mii = 1 := by
      ext a b
      have h1 : (L * M) (i, a) (i, b) = (1 : Matrix (ι × κ) (ι × κ) R) (i, a) (i, b) := by
        rw [hLM]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i] at h1
      · simp only [Matrix.mul_apply, Lii, Mii, of_apply]; rw [h1]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Matrix.one_apply_ne]
      · intro k _ hki
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [ih k hlt i c b hlt, mul_zero]
        · rw [hL i k a c hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hMiiLii : Mii * Lii = 1 := mul_eq_one_comm.mp hLiiMii
    intro j a b hij
    let Mij : Matrix κ κ R := of fun c d ↦ M (i, c) (j, d)
    have hLiiMij : Lii * Mij = 0 := by
      ext c d
      have h0 : (L * M) (i, c) (j, d) = 0 := by
        rw [hLM, Matrix.one_apply_ne (fun h ↦ ne_of_lt hij (congr_arg Prod.fst h))]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i] at h0
      · simpa [Matrix.mul_apply, Lii, Mij] using h0
      · intro k _ hki
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [ih k hlt j e d (hlt.trans hij), mul_zero]
        · rw [hL i k c e hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hMij0 : Mij = 0 := by
      rw [← Matrix.one_mul Mij, ← hMiiLii, Matrix.mul_assoc, hLiiMij, Matrix.mul_zero]
    simpa [Mij] using congr_fun (congr_fun hMij0 a) b

/-- Uniqueness of unit-upper block LU factorization over a commutative ring when `L₁` is a unit. -/
theorem IsBlockLU.unique_of_isUnit_left [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] [CommRing R]
    {A L₁ U₁ L₂ U₂ : Matrix (ι × κ) (ι × κ) R}
    (h1 : IsBlockLU A L₁ U₁) (h2 : IsBlockLU A L₂ U₂)
    (hU₁ : IsUnitProdBlockUpperTriangular U₁) (hU₂ : IsUnitProdBlockUpperTriangular U₂)
    (hL₁ : IsUnit L₁) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨V₂, hU₂V₂, hV₂U₂, hV₂⟩ := hU₂.exists_inv_isUnitProdBlockUpperTriangular
  obtain ⟨W₁, hW₁⟩ := hL₁
  let L₁inv : Matrix (ι × κ) (ι × κ) R := ↑W₁⁻¹
  have hL₁_mul : L₁ * L₁inv = 1 := by
    simpa [hW₁, L₁inv] using (show (W₁ : Matrix (ι × κ) (ι × κ) R) * ↑W₁⁻¹ = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hmul_L₁ : L₁inv * L₁ = 1 := by
    simpa [hW₁, L₁inv] using (show (↑W₁⁻¹ : Matrix (ι × κ) (ι × κ) R) * W₁ = 1 by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have hL₁inv_lower : IsProdBlockLowerTriangular L₁inv :=
    isProdBlockLowerTriangular_of_mul_eq_one_comm h1.2.1 hL₁_mul
  have hM_eq : L₁inv * L₂ = U₁ * V₂ := by
    calc
      L₁inv * L₂ = L₁inv * ((L₂ * U₂) * V₂) := by rw [Matrix.mul_assoc, hU₂V₂, Matrix.mul_one]
      _ = L₁inv * ((L₁ * U₁) * V₂) := by rw [← h2.1, h1.1]
      _ = (L₁inv * L₁) * (U₁ * V₂) := by simp [Matrix.mul_assoc]
      _ = U₁ * V₂ := by rw [hmul_L₁, Matrix.one_mul]
  have hM_one : U₁ * V₂ = 1 :=
    eq_one_of_isProdBlockLowerTriangular_of_isUnitProdBlockUpperTriangular
      (hM_eq ▸ hL₁inv_lower.mul h2.2.1) (hU₁.mul hV₂)
  exact ⟨by rw [← Matrix.mul_one L₁, ← hM_one, ← hM_eq, ← Matrix.mul_assoc, hL₁_mul,
      Matrix.one_mul],
    by rw [← Matrix.mul_one U₁, ← hV₂U₂, ← Matrix.mul_assoc, hM_one, Matrix.one_mul]⟩

/-- Uniqueness of unit-upper block LU factorization over a commutative ring when `A` is a unit. -/
theorem IsBlockLU.unique_of_isUnit [Fintype ι] [Fintype κ] [LinearOrder ι]
    [DecidableEq κ] [CommRing R]
    {A L₁ U₁ L₂ U₂ : Matrix (ι × κ) (ι × κ) R}
    (h1 : IsBlockLU A L₁ U₁) (h2 : IsBlockLU A L₂ U₂)
    (hU₁ : IsUnitProdBlockUpperTriangular U₁) (hU₂ : IsUnitProdBlockUpperTriangular U₂)
    (hA : IsUnit A) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨V₁, hU₁V₁, hV₁U₁, -⟩ := hU₁.exists_inv_isUnitProdBlockUpperTriangular
  have hL₁_eq : L₁ = A * V₁ := by rw [h1.1, Matrix.mul_assoc, hU₁V₁, Matrix.mul_one]
  exact h1.unique_of_isUnit_left h2 hU₁ hU₂ (hL₁_eq ▸ hA.mul ⟨⟨V₁, U₁, hV₁U₁, hU₁V₁⟩, rfl⟩)

/-- Block-permutation invariance of block LU solves: for `P = permMatrix R (σ × id)`, if
`IsBlockLU (P * A * Pᵀ) L U`, `L *ᵥ v = P *ᵥ b`, and `U *ᵥ uPerm = v`, then
`A *ᵥ (Pᵀ *ᵥ uPerm) = b`. -/
theorem IsBlockLU.perm_solve_eq [Fintype ι] [Fintype κ] [LT ι]
    [DecidableEq ι] [DecidableEq κ] [Semiring R]
    (σ : Equiv.Perm ι) {A L U : Matrix (ι × κ) (ι × κ) R}
    (hLU : IsBlockLU
      (Equiv.Perm.permMatrix R (σ.prodCongr (Equiv.refl κ)) * A *
        (Equiv.Perm.permMatrix R (σ.prodCongr (Equiv.refl κ)))ᵀ) L U)
    {uPerm v b : ι × κ → R}
    (hL : L *ᵥ v = Equiv.Perm.permMatrix R (σ.prodCongr (Equiv.refl κ)) *ᵥ b)
    (hU : U *ᵥ uPerm = v) :
    A *ᵥ ((Equiv.Perm.permMatrix R (σ.prodCongr (Equiv.refl κ)))ᵀ *ᵥ uPerm) = b := by
  let P : Matrix (ι × κ) (ι × κ) R := Equiv.Perm.permMatrix R (σ.prodCongr (Equiv.refl κ))
  have hPtP : Pᵀ * P = 1 := by
    simp only [P, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hsolve : (P * A * Pᵀ) *ᵥ uPerm = P *ᵥ b := hLU.solve_eq hL hU
  have hmul : Pᵀ *ᵥ ((P * A * Pᵀ) *ᵥ uPerm) = Pᵀ *ᵥ (P *ᵥ b) := congr_arg (Pᵀ *ᵥ ·) hsolve
  simpa only [P, mulVec_mulVec, ← Matrix.mul_assoc, hPtP, Matrix.one_mul, one_mulVec] using hmul

end BlockLU

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_le_of_rows {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖M i j‖ ≤ c) : ‖M‖ ≤ c := by
  rw [linfty_opNorm_def]
  have hnn : ((Finset.univ : Finset m).sup fun i : m ↦ ∑ j : n, ‖M i j‖₊) ≤ Real.toNNReal c :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp <| by
      rw [NNReal.coe_sum, Real.coe_toNNReal c hc]
      simpa [coe_nnNorm] using h i
  calc
    (((Finset.univ : Finset m).sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : NNReal) : ℝ)
        ≤ (Real.toNNReal c : ℝ) := by exact_mod_cast hnn
    _ = c := Real.coe_toNNReal c hc

/-- Positive `[Nontrivial]` witness on `Fin 2` over `ℝ` verifying block orthogonality, strict
Nataf–Nier contraction `nn97Rho 3 < 1`, and exact spectral equality between `T_COSM ^ 2` and
`T_DOSM` (containing the nonzero eigenvalue `1 / 16`). -/
theorem exists_substructuredSchwarz_witness_fin_two :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      A ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B ≠ 0 ∧ D ≠ 0 ∧
      IsBlockSchwarzQuadruple (schwarzBlockA A) (schwarzBlockB B)
        (schwarzBlockC C) (schwarzBlockD D) ∧
      nn97Rho 3 (schwarzBlockA A) (schwarzBlockB B)
        (schwarzBlockC C) (schwarzBlockD D) < 1 ∧
      spectrum ℝ (crossSweepSchwarzMatrix A B C D ^ 2) =
        spectrum ℝ (doubleSweepSchwarzMatrix A B C D) ∧
      (1 / 16 : ℝ) ∈ spectrum ℝ (doubleSweepSchwarzMatrix A B C D) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then (1 / 4 : ℝ) else 0
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, A]
  have hBne : B ≠ 0 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [B] at h00
  have hnormA : ‖schwarzBlockA A‖ ≤ 1 / 2 := linfty_opNorm_le_of_rows _ (by norm_num) fun i ↦ by
    rcases i with i | i
    · fin_cases i <;> simp [schwarzBlockA_def, A, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [schwarzBlockA_def, Fintype.sum_sum_type]
  have hnormC : ‖schwarzBlockC A‖ ≤ 1 / 2 := linfty_opNorm_le_of_rows _ (by norm_num) fun i ↦ by
    rcases i with i | i
    · simp [schwarzBlockC_def, Fintype.sum_sum_type]
    · fin_cases i <;> simp [schwarzBlockC_def, A, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hnormB : ‖schwarzBlockB B‖ ≤ 1 / 4 := linfty_opNorm_le_of_rows _ (by norm_num) fun i ↦ by
    rcases i with i | i
    · fin_cases i <;> simp [schwarzBlockB_def, B, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [schwarzBlockB_def, Fintype.sum_sum_type]
  have hnormD : ‖schwarzBlockD B‖ ≤ 1 / 4 := linfty_opNorm_le_of_rows _ (by norm_num) fun i ↦ by
    rcases i with i | i
    · simp [schwarzBlockD_def, Fintype.sum_sum_type]
    · fin_cases i <;> simp [schwarzBlockD_def, B, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hrho : nn97Rho 3 (schwarzBlockA A) (schwarzBlockB B)
      (schwarzBlockC A) (schwarzBlockD B) < 1 := by
    rw [nn97Rho_def, nn97GeomSum_def, nn97GeomSum_def]
    have hSA : ∑ k ∈ Finset.range (3 - 1), ‖schwarzBlockA A‖ ^ k ≤ 3 / 2 := by
      simp only [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one, zero_add]; linarith
    have hSC : ∑ k ∈ Finset.range (3 - 1), ‖schwarzBlockC A‖ ^ k ≤ 3 / 2 := by
      simp only [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one, zero_add]; linarith
    have hSA0 := nn97GeomSum_nonneg 3 (schwarzBlockA A)
    have hSC0 := nn97GeomSum_nonneg 3 (schwarzBlockC A)
    have htot : ‖schwarzBlockB B‖ * ‖schwarzBlockD B‖ *
        (∑ k ∈ Finset.range (3 - 1), ‖schwarzBlockA A‖ ^ k) *
        (∑ k ∈ Finset.range (3 - 1), ‖schwarzBlockC A‖ ^ k) ≤
        ((1 / 4 : ℝ) * (1 / 4)) * ((3 / 2 : ℝ) * (3 / 2)) := by
      rw [mul_assoc (‖schwarzBlockB B‖ * ‖schwarzBlockD B‖)]
      exact mul_le_mul (mul_le_mul hnormB hnormD (norm_nonneg _) (by norm_num))
        (mul_le_mul hSA hSC hSC0 (by norm_num)) (mul_nonneg hSA0 hSC0) (by norm_num)
    linarith
  have hinvA : (1 - A)⁻¹ = 1 + A := by
    simpa [Finset.sum_range_succ] using inv_one_sub_eq_geom_sum_of_pow_eq_zero hA2
  have hmem : (1 / 16 : ℝ) ∈ spectrum ℝ (doubleSweepSchwarzMatrix A B A B) := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, eval_charpoly,
      doubleSweepSchwarzMatrix_def, hinvA, det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B]; norm_num
  exact ⟨A, B, A, B, hA2, hA2, hBne, hBne, isBlockSchwarzQuadruple_fromBlocks A B A B, hrho,
    spectrum_crossSweepSchwarzMatrix_sq A B A B, hmem⟩

/-- Positive `[Nontrivial]` witness on `Fin 2 × Fin 2` over `ℤ` exhibiting an invertible matrix
with a nontrivial unique unit-upper block LU factorization `A = L * U`. -/
theorem exists_unique_isBlockLU_witness_fin_two :
    ∃ A L U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      IsUnit A ∧ IsBlockLU A L U ∧ IsUnitProdBlockUpperTriangular U ∧ L ≠ 1 ∧ U ≠ 1 ∧
      ∀ L' U', IsBlockLU A L' U' → IsUnitProdBlockUpperTriangular U' → L' = L ∧ U' = U := by
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    of fun p q ↦ if p = q then 1 else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then 1 else 0
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
    of fun p q ↦ if p = q then 1 else if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then 1 else 0
  have hL_tri : IsProdBlockLowerTriangular L := fun i j a b hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hU_tri : IsProdBlockUpperTriangular U := fun i j a b hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [U]
  have hU_unit : IsUnitProdBlockUpperTriangular U :=
    ⟨hU_tri, fun i a b ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [U]⟩
  have hL_inv : L * (of fun p q ↦
      if p = q then 1 else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then (-1 : ℤ) else 0) = 1 ∧
      (of fun p q ↦
        if p = q then 1 else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then (-1 : ℤ) else 0) * L = 1 := by
    constructor <;>
    · ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hL_isUnit : IsUnit L := ⟨⟨L, _, hL_inv.1, hL_inv.2⟩, rfl⟩
  have hA_isUnit : IsUnit (L * U) := hL_isUnit.mul hU_unit.isUnit
  have hL_ne : L ≠ 1 := fun h ↦ by
    have h10 := congr_fun (congr_fun h (1, 0)) (0, 0); simp [L] at h10
  have hU_ne : U ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h (0, 0)) (1, 0); simp [U] at h01
  have hLU : IsBlockLU (L * U) L U := ⟨rfl, hL_tri, hU_tri⟩
  refine ⟨L * U, L, U, hA_isUnit, hLU, hU_unit, hL_ne, hU_ne, fun L' U' hLU' hU' ↦ ?_⟩
  exact (hLU.unique_of_isUnit hLU' hU_unit hU' hA_isUnit).imp Eq.symm Eq.symm

/-- Negative `[Nontrivial]` witness on `Fin 2`: nilpotency of `parallelSchwarzMatrix A B C D`
fails when both off-diagonal coupling blocks `B` and `D` are nonzero (even when `A = C = 0`). -/
theorem exists_not_nilpotent_parallelSchwarz_fin_two :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      A = 0 ∧ C = 0 ∧ B ≠ 0 ∧ D ≠ 0 ∧
      ∀ n : ℕ, parallelSchwarzMatrix A B C D ^ n ≠ 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hsq : parallelSchwarzMatrix (0 : Matrix (Fin 2) (Fin 2) ℤ) B 0 B ^ 2 = 1 := by
    rw [parallelSchwarzMatrix_twoSubdomain_sq]
    ext (i | i) (j | j) <;> simp [B, Matrix.one_apply]
  refine ⟨0, B, 0, B, rfl, rfl, one_ne_zero, one_ne_zero, fun n hpow ↦ ?_⟩
  have hmul : parallelSchwarzMatrix (0 : Matrix (Fin 2) (Fin 2) ℤ) B 0 B ^ (2 * n) = 0 := by
    rw [two_mul, pow_add, hpow, Matrix.zero_mul]
  rw [pow_mul, hsq, one_pow] at hmul
  have h00 := congr_fun (congr_fun hmul (Sum.inl 0)) (Sum.inl 0); simp at h00

/-- Negative `[Nontrivial]` witness on `Fin 2`: when `nn97Rho ≥ 1`, powers of
`parallelSchwarzMatrix` need not contract (`‖(a + b + c + d) ^ n‖ ≥ 1` for all `n`). -/
theorem exists_nn97Rho_ge_one_not_contractive_fin_two :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      A ^ 2 = 0 ∧ C ^ 2 = 0 ∧
      IsBlockSchwarzQuadruple (schwarzBlockA A) (schwarzBlockB B)
        (schwarzBlockC C) (schwarzBlockD D) ∧
      1 ≤ nn97Rho 3 (schwarzBlockA A) (schwarzBlockB B)
        (schwarzBlockC C) (schwarzBlockD D) ∧
      ∀ n : ℕ, 1 ≤ ‖(schwarzBlockA A + schwarzBlockB B +
        schwarzBlockC C + schwarzBlockD D) ^ n‖ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hnormB : 1 ≤ ‖schwarzBlockB B‖ := by
    simpa [schwarzBlockB_def, B] using
      norm_apply_le_linfty_opNorm (schwarzBlockB B) (Sum.inl 0) (Sum.inr 0)
  have hnormD : 1 ≤ ‖schwarzBlockD B‖ := by
    simpa [schwarzBlockD_def, B] using
      norm_apply_le_linfty_opNorm (schwarzBlockD B) (Sum.inr 0) (Sum.inl 0)
  have hrho : 1 ≤ nn97Rho 3 (schwarzBlockA (0 : Matrix (Fin 2) (Fin 2) ℝ)) (schwarzBlockB B)
      (schwarzBlockC 0) (schwarzBlockD B) := by
    rw [nn97Rho_def]
    have hSA := one_le_nn97GeomSum (by omega : 2 ≤ 3) (schwarzBlockA (0 : Matrix (Fin 2) (Fin 2) ℝ))
    have hSC := one_le_nn97GeomSum (by omega : 2 ≤ 3) (schwarzBlockC (0 : Matrix (Fin 2) (Fin 2) ℝ))
    have hbd : 1 ≤ ‖schwarzBlockB B‖ * ‖schwarzBlockD B‖ := by nlinarith
    have hbdA : 1 ≤ ‖schwarzBlockB B‖ * ‖schwarzBlockD B‖ *
        nn97GeomSum 3 (schwarzBlockA (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by nlinarith
    nlinarith
  have hsq : parallelSchwarzMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) B 0 B ^ 2 = 1 := by
    rw [parallelSchwarzMatrix_twoSubdomain_sq]
    ext (i | i) (j | j) <;> simp [B, Matrix.one_apply]
  refine ⟨0, B, 0, B, by simp, by simp, isBlockSchwarzQuadruple_fromBlocks 0 B 0 B, hrho, ?_⟩
  intro n
  rw [schwarzBlock_sum_eq_parallelSchwarzMatrix]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, hsq, one_pow, norm_one]
  · rw [pow_succ, pow_mul, hsq, one_pow, Matrix.one_mul]
    simpa [parallelSchwarzMatrix_def, B] using
      norm_apply_le_linfty_opNorm (parallelSchwarzMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) B 0 B)
        (Sum.inl 0) (Sum.inr 0)

/-- Negative `[Nontrivial]` witness on `Fin 2 × Fin 2` over `ℤ`: without unit-diagonal
normalization on `U`, block LU factorizations of an invertible matrix are not unique. -/
theorem exists_nonunique_isBlockLU_without_unit_fin_two :
    ∃ A L₁ U₁ L₂ U₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      IsUnit A ∧ IsBlockLU A L₁ U₁ ∧ IsBlockLU A L₂ U₂ ∧ L₁ ≠ L₂ ∧ U₁ ≠ U₂ := by
  have hL₂ : IsProdBlockLowerTriangular (-1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :=
    fun i j a b hij ↦ by simp [isProdBlockLowerTriangular_one i j a b hij]
  have hU₂ : IsProdBlockUpperTriangular (-1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :=
    fun i j a b hij ↦ by simp [isProdBlockUpperTriangular_one i j a b hij]
  have hne : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) ≠ -1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h (0, 0)) (0, 0); simp at h00
  exact ⟨1, 1, 1, -1, -1, isUnit_one,
    ⟨by simp, isProdBlockLowerTriangular_one, isProdBlockUpperTriangular_one⟩,
    ⟨by simp, hL₂, hU₂⟩, hne, hne⟩

end Witnesses

end Matrix

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.SymplecticGroup

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Williamson Normal Form and Symplectic Eigenvalues of Positive Definite Matrices

For `2n × 2n` real positive definite matrices indexed by `Fin n ⊕ Fin n`, this module develops the
matrix theory of Williamson's symplectic normal form and symplectic eigenvalues:

1. **Standard block symplectic form and doubled diagonal matrices**: `Matrix.symplecticJ`
   ($J_n = \begin{bmatrix} 0 & I_n \\ -I_n & 0 \end{bmatrix} = -J$) and `Matrix.williamsonDiag`
   ($D(d) = \begin{bmatrix} \mathrm{diag}(d) & 0 \\ 0 & \mathrm{diag}(d) \end{bmatrix}$), symplectic
   group characterizations via transpose congruence and the Euclidean inner product on
   `EuclideanSpace ℝ (Fin n ⊕ Fin n)`, orthosymplectic two-out-of-three characterizations, and
   algebraic/positivity/real-power APIs on `williamsonDiag`.
2. **Matrix Williamson's theorem and uniqueness**: existence of a symplectic congruence reducing
   any positive definite `A` to `williamsonDiag d` with positive nondecreasing `d` (bridged from
   `TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_sum_smul_elliptic_of_posDef`), uniqueness of
   `d` via characteristic-polynomial invariance of $-((-J_n A)^2)$, and the canonical extractors
   `Matrix.PosDef.symplecticEigenvalues` and `Matrix.PosDef.williamsonMatrix`.
3. **Invariance, spectral identities, Hermitian spectrum, orthosymplectic diagonalization, and
   symplectic trace bound**: invariance under symplectic congruence, closed forms on
   `williamsonDiag`, `1`, scalar multiples, inverses, and block-diagonal matrices
   `fromBlocks X 0 0 Y`, determinant and quadratic Hamiltonian trace identities, the Hermitian
   matrix `Matrix.symplecticHermitian` ($\imath A^{1/2} J_n A^{1/2}$) and its characteristic
   polynomial $\prod_i (X - d_i)(X + d_i)$, orthosymplectic diagonalizability iff
   `Commute A (symplecticJ n)`, and the Ky Fan symplectic trace lower bound
   $2 \sum_i d_i(A) \le \mathrm{tr}(M^{\mathsf{T}} A M)$.
4. **Non-vacuity witnesses**: an explicit non-diagonal `4 × 4` positive definite matrix not
   commuting with `symplecticJ 2` with distinct symplectic eigenvalues `1 < 2` and strict trace gap.

## Main declarations

- `Matrix.symplecticJ`, `Matrix.symplecticJ_def`, `Matrix.symplecticJ_eq_neg_J`,
  `Matrix.symplecticJ_eq_J_transpose`, `Matrix.symplecticJ_transpose`,
  `Matrix.symplecticJ_mul_symplecticJ`, `Matrix.det_symplecticJ`,
  `Matrix.symplecticJ_mem_orthogonalGroup`, `Matrix.symplecticJ_mem_symplecticGroup`,
  `Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul`,
  `Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose`,
  `Matrix.mem_symplecticGroup_iff_inner_symplecticJ`,
  `Matrix.mem_symplecticGroup_iff_mem_orthogonalGroup_of_commute_symplecticJ`,
  `Matrix.commute_symplecticJ_of_mem_symplecticGroup_of_mem_orthogonalGroup`.
- `Matrix.williamsonDiag`, `Matrix.williamsonDiag_def`,
  `Matrix.williamsonDiag_eq_diagonal_sumElim`, `Matrix.williamsonDiag_inv`,
  `Matrix.det_williamsonDiag`, `Matrix.trace_williamsonDiag`,
  `Matrix.commute_williamsonDiag_symplecticJ`, `Matrix.posDef_williamsonDiag_iff`,
  `Matrix.rpow_williamsonDiag`.
- `Matrix.PosDef.exists_williamsonDiag`, `Matrix.williamsonDiag_unique`,
  `Matrix.PosDef.symplecticEigenvalues`, `Matrix.PosDef.williamsonMatrix`,
  `Matrix.PosDef.williamsonMatrix_mem_symplecticGroup`,
  `Matrix.PosDef.transpose_williamsonMatrix_mul_mul`, `Matrix.PosDef.symplecticEigenvalues_pos`,
  `Matrix.PosDef.symplecticEigenvalues_mono`,
  `Matrix.PosDef.symplecticEigenvalues_eq_of_williamson`.
- `Matrix.PosDef.symplecticEigenvalues_transpose_mul_mul`,
  `Matrix.PosDef.symplecticEigenvalues_mul_mul_transpose`,
  `Matrix.PosDef.symplecticEigenvalues_williamsonDiag`,
  `Matrix.PosDef.symplecticEigenvalues_one`, `Matrix.PosDef.symplecticEigenvalues_smul`,
  `Matrix.PosDef.det_eq_prod_symplecticEigenvalues_sq`,
  `Matrix.PosDef.trace_neg_mul_symplecticJ_sq_eq`, `Matrix.PosDef.fromBlocks_zero`,
  `Matrix.PosDef.rpow_half_fromBlocks_zero`,
  `Matrix.PosDef.sum_symplecticEigenvalues_sq_fromBlocks_zero`,
  `Matrix.PosDef.prod_symplecticEigenvalues_sq_fromBlocks_zero`,
  `Matrix.PosDef.symplecticEigenvalues_inv`.
- `Matrix.symplecticHermitian`, `Matrix.PosDef.isHermitian_symplecticHermitian`,
  `Matrix.PosDef.charpoly_symplecticHermitian`,
  `Matrix.PosDef.commute_symplecticJ_iff_exists_orthosymplectic`,
  `Matrix.PosDef.two_mul_sum_symplecticEigenvalues_le_trace`,
  `Matrix.PosDef.two_mul_sum_symplecticEigenvalues_le_trace_transpose_mul_mul`,
  `Matrix.exists_nondiag_not_commute_symplecticJ_fin_two`.

## References

* Tanvi Jain, *Sums and products of symplectic eigenvalues*, arXiv:2108.10741 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Module Polynomial
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Standard Block Symplectic Form and Williamson Diagonal Matrices -/

section SymplecticJAndWilliamsonDiag

variable {n : ℕ}

/-- The standard `2n × 2n` real block symplectic matrix
$\begin{bmatrix} 0 & I_n \\ -I_n & 0 \end{bmatrix}$ indexed by `Fin n ⊕ Fin n`. Note that
Mathlib's `Matrix.J (Fin n) ℝ` equals `Matrix.fromBlocks 0 (-1) 1 0 = -symplecticJ n`. -/
def symplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Definitional block representation of `Matrix.symplecticJ`. -/
theorem symplecticJ_def (n : ℕ) :
    symplecticJ n = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
  rw [symplecticJ]

/-- `Matrix.symplecticJ n` is the negation of `Matrix.J (Fin n) ℝ`. -/
theorem symplecticJ_eq_neg_J (n : ℕ) : symplecticJ n = -Matrix.J (Fin n) ℝ := by
  simp [symplecticJ_def, Matrix.J, Matrix.fromBlocks_neg]

/-- `Matrix.symplecticJ n` is the transpose of `Matrix.J (Fin n) ℝ`. -/
theorem symplecticJ_eq_J_transpose (n : ℕ) : symplecticJ n = (Matrix.J (Fin n) ℝ)ᵀ := by
  rw [Matrix.J_transpose, symplecticJ_eq_neg_J]

/-- Skew-symmetry of `Matrix.symplecticJ`: `(symplecticJ n)ᵀ = -symplecticJ n`. -/
@[simp, grind =]
theorem symplecticJ_transpose (n : ℕ) : (symplecticJ n)ᵀ = -symplecticJ n := by
  rw [symplecticJ_eq_neg_J, transpose_neg, Matrix.J_transpose, neg_neg]

@[grind =]
theorem symplecticJ_conjTranspose (n : ℕ) : (symplecticJ n)ᴴ = -symplecticJ n := by
  rw [conjTranspose_eq_transpose_of_trivial, symplecticJ_transpose]

/-- Complex-valued map of `Matrix.symplecticJ` has skew-Hermitian conjugate transpose. -/
private lemma conjTranspose_map_ofReal_symplecticJ (n : ℕ) :
    ((symplecticJ n).map Complex.ofReal)ᴴ = -((symplecticJ n).map Complex.ofReal) := by
  ext i j
  have ht : symplecticJ n j i = -symplecticJ n i j := by
    calc symplecticJ n j i = (symplecticJ n)ᵀ i j := rfl
      _ = -symplecticJ n i j := by rw [symplecticJ_transpose]; rfl
  simp [conjTranspose_apply, RCLike.star_def, ht]

/-- Square of `Matrix.symplecticJ`: `symplecticJ n * symplecticJ n = -1`. -/
@[simp, grind =]
theorem symplecticJ_mul_symplecticJ (n : ℕ) : symplecticJ n * symplecticJ n = -1 := by
  rw [symplecticJ_eq_neg_J, neg_mul_neg, Matrix.J_squared]

@[simp, grind =]
theorem symplecticJ_inv (n : ℕ) : (symplecticJ n)⁻¹ = -symplecticJ n :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, symplecticJ_mul_symplecticJ, neg_neg])

/-- `Matrix.symplecticJ n` is an invertible matrix unit. -/
theorem isUnit_symplecticJ (n : ℕ) : IsUnit (symplecticJ n) := by
  rw [symplecticJ_eq_neg_J]
  exact (Matrix.isUnit_J (Fin n) ℝ).neg

/-- Determinant of `Matrix.symplecticJ`: `(symplecticJ n).det = 1`. -/
@[simp, grind =]
theorem det_symplecticJ (n : ℕ) : (symplecticJ n).det = 1 := by
  rw [symplecticJ_eq_J_transpose, det_transpose, Matrix.det_J]

/-- `Matrix.symplecticJ n` belongs to the `2n × 2n` real orthogonal group. -/
theorem symplecticJ_mem_orthogonalGroup (n : ℕ) :
    symplecticJ n ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, symplecticJ_transpose, Matrix.mul_neg,
    symplecticJ_mul_symplecticJ, neg_neg]

/-- `Matrix.symplecticJ n` belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem symplecticJ_mem_symplecticGroup (n : ℕ) :
    symplecticJ n ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [symplecticJ_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ)

/-- Symplectic group membership via `Mᵀ * symplecticJ n * M = symplecticJ n`. -/
theorem mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ Mᵀ * symplecticJ n * M = symplecticJ n := by
  rw [SymplecticGroup.mem_iff', symplecticJ_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Symplectic group membership via `M * symplecticJ n * Mᵀ = symplecticJ n`. -/
theorem mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ M * symplecticJ n * Mᵀ = symplecticJ n := by
  rw [SymplecticGroup.mem_iff, symplecticJ_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

private lemma inv_mem_symplecticGroup {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    M⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [← SymplecticGroup.coe_inv' ⟨M, hM⟩]
  exact (⟨M, hM⟩⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).property

private lemma isUnit_det_of_mem_symplecticGroup {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) : IsUnit M.det :=
  SymplecticGroup.symplectic_det hM

private lemma isUnit_of_mem_symplecticGroup {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) : IsUnit M :=
  (isUnit_iff_isUnit_det M).2 (isUnit_det_of_mem_symplecticGroup hM)

private lemma inv_eq_neg_symplecticJ_mul_transpose_mul_symplecticJ
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    M⁻¹ = -symplecticJ n * Mᵀ * symplecticJ n := by
  rw [SymplecticGroup.inv_eq_symplectic_inv M hM, symplecticJ_eq_neg_J]
  simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- Characterization of `Matrix.symplecticGroup (Fin n) ℝ` by preservation of the Euclidean
skew-symmetric form `(x, y) ↦ ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ`. -/
theorem mem_symplecticGroup_iff_inner_symplecticJ
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∀ x y : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        ⟪M.toEuclideanLin x, (symplecticJ n).toEuclideanLin (M.toEuclideanLin y)⟫_ℝ =
          ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ := by
  rw [mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  have hadj : ∀ x y : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ⟪M.toEuclideanLin x, (symplecticJ n).toEuclideanLin (M.toEuclideanLin y)⟫_ℝ =
        ⟪x, (Mᵀ * symplecticJ n * M).toEuclideanLin y⟫_ℝ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  simp_rw [hadj]
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ toEuclideanLin.injective ?_⟩
  exact LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ h x y

private lemma commute_symplecticJ_iff_commute_J
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    Commute M (symplecticJ n) ↔ Commute (Matrix.J (Fin n) ℝ) M := by
  rw [Commute, SemiconjBy, Commute, SemiconjBy, symplecticJ_eq_neg_J, Matrix.mul_neg,
    Matrix.neg_mul, neg_inj, eq_comm]

/-- Among matrices commuting with `symplecticJ n`, symplectic and orthogonal coincide. -/
theorem mem_symplecticGroup_iff_mem_orthogonalGroup_of_commute_symplecticJ
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : Commute M (symplecticJ n)) :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      M ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
  SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute (commute_symplecticJ_iff_commute_J.mp h)

/-- Every orthogonal symplectic matrix commutes with `symplecticJ n`. -/
theorem commute_symplecticJ_of_mem_symplecticGroup_of_mem_orthogonalGroup
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : M ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hO : M ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    Commute M (symplecticJ n) :=
  commute_symplecticJ_iff_commute_J.mpr (SymplecticGroup.commute_J_of_mem_orthogonalGroup hS hO)

/-- The `2n × 2n` doubled diagonal Williamson matrix
$\begin{bmatrix} \mathrm{diag}(d) & 0 \\ 0 & \mathrm{diag}(d) \end{bmatrix}$ associated with
`d : Fin n → ℝ`. -/
def williamsonDiag (d : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)

/-- Definitional block representation of `Matrix.williamsonDiag`. -/
theorem williamsonDiag_def (d : Fin n → ℝ) :
    williamsonDiag d = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
  rw [williamsonDiag]

/-- `Matrix.williamsonDiag d` equals `Matrix.diagonal (Sum.elim d d)`. -/
theorem williamsonDiag_eq_diagonal_sumElim (d : Fin n → ℝ) :
    williamsonDiag d = Matrix.diagonal (Sum.elim d d) := by
  ext (i | i) (j | j) <;> simp [williamsonDiag_def, diagonal_apply]

@[simp, grind =]
theorem williamsonDiag_transpose (d : Fin n → ℝ) :
    (williamsonDiag d)ᵀ = williamsonDiag d := by
  rw [williamsonDiag_eq_diagonal_sumElim, diagonal_transpose]

@[grind =]
theorem williamsonDiag_conjTranspose (d : Fin n → ℝ) :
    (williamsonDiag d)ᴴ = williamsonDiag d := by
  rw [conjTranspose_eq_transpose_of_trivial, williamsonDiag_transpose]

/-- Every Williamson diagonal matrix is Hermitian. -/
theorem isHermitian_williamsonDiag (d : Fin n → ℝ) : (williamsonDiag d).IsHermitian :=
  williamsonDiag_conjTranspose d

@[simp, grind =]
theorem williamsonDiag_mul (d₁ d₂ : Fin n → ℝ) :
    williamsonDiag d₁ * williamsonDiag d₂ = williamsonDiag (fun i ↦ d₁ i * d₂ i) := by
  rw [williamsonDiag_def, williamsonDiag_def, williamsonDiag_def, fromBlocks_multiply]
  simp [diagonal_mul_diagonal]

@[simp, grind =]
theorem williamsonDiag_one : williamsonDiag (fun _ : Fin n ↦ (1 : ℝ)) = 1 := by
  rw [williamsonDiag_def]
  simp [diagonal_one, fromBlocks_one]

@[simp, grind =]
theorem williamsonDiag_smul (c : ℝ) (d : Fin n → ℝ) :
    c • williamsonDiag d = williamsonDiag (fun i ↦ c * d i) := by
  ext (i | i) (j | j) <;> simp [williamsonDiag_eq_diagonal_sumElim, diagonal_apply]

/-- Nonsingular inverse of `Matrix.williamsonDiag d` when all diagonal entries are nonzero. -/
theorem williamsonDiag_inv {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (williamsonDiag d)⁻¹ = williamsonDiag (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [williamsonDiag_mul]
  have h : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun i ↦ mul_inv_cancel₀ (hd i)
  rw [h, williamsonDiag_one]

/-- Determinant of `Matrix.williamsonDiag`: `(williamsonDiag d).det = ∏ i, d i ^ 2`. -/
@[simp, grind =]
theorem det_williamsonDiag (d : Fin n → ℝ) :
    (williamsonDiag d).det = ∏ i, d i ^ 2 := by
  rw [williamsonDiag_def, det_fromBlocks_zero₂₁, det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (sq (d i)).symm

/-- Trace of `Matrix.williamsonDiag`: `(williamsonDiag d).trace = 2 * ∑ i, d i`. -/
@[simp, grind =]
theorem trace_williamsonDiag (d : Fin n → ℝ) :
    (williamsonDiag d).trace = 2 * ∑ i, d i := by
  simp [williamsonDiag_eq_diagonal_sumElim, Fintype.sum_sum_type, two_mul]

/-- Every Williamson diagonal matrix commutes with `Matrix.symplecticJ n`. -/
theorem commute_williamsonDiag_symplecticJ (d : Fin n → ℝ) :
    Commute (williamsonDiag d) (symplecticJ n) := by
  rw [Commute, SemiconjBy, williamsonDiag_def, symplecticJ_def, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

/-- `Matrix.williamsonDiag d` is positive definite if and only if every `d i` is positive. -/
@[simp, grind =]
theorem posDef_williamsonDiag_iff {d : Fin n → ℝ} :
    (williamsonDiag d).PosDef ↔ ∀ i, 0 < d i := by
  rw [williamsonDiag_eq_diagonal_sumElim, posDef_diagonal_iff]
  exact ⟨fun h i ↦ h (Sum.inl i), fun h x ↦ Sum.casesOn x h h⟩

/-- Real matrix powers of `Matrix.williamsonDiag d` for nonnegative `d` act entrywise. -/
theorem rpow_williamsonDiag {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (williamsonDiag d) ^ t = williamsonDiag (fun i ↦ d i ^ t) := by
  have hsum : ∀ x : Fin n ⊕ Fin n, 0 ≤ Sum.elim d d x := fun x ↦ Sum.casesOn x hd hd
  have hr := rpow_diagonal_ofReal (𝕜 := ℝ) hsum t
  simpa only [RCLike.ofReal_real_eq_id, id_eq, ← williamsonDiag_eq_diagonal_sumElim,
    show (fun x : Fin n ⊕ Fin n ↦ Sum.elim d d x ^ t) = Sum.elim (fun i ↦ d i ^ t) (fun i ↦ d i ^ t)
      from funext fun x ↦ by cases x <;> rfl] using hr

end SymplecticJAndWilliamsonDiag

/-! ### 2. Matrix Williamson's Theorem and Uniqueness -/

section WilliamsonTheorem

variable {n : ℕ}

private lemma isSymm_toBilin_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Basis (Fin n ⊕ Fin n) ℝ V) {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) : (Matrix.toBilin s A).IsSymm :=
  { eq := fun u w ↦ by
      have hAsymm : Aᵀ = A := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
      rw [Matrix.toBilin_apply, Matrix.toBilin_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : A j i = A i j := by
        calc A j i = Aᵀ i j := rfl
          _ = A i j := by rw [hAsymm]
      rw [hij]; ring }

private lemma posDef_half_toBilin_toQuadraticMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Basis (Fin n ⊕ Fin n) ℝ V) {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) :
    (((1 / 2 : ℝ) • Matrix.toBilin s A).toQuadraticMap).PosDef := by
  have hBs := isSymm_toBilin_of_posDef s hA
  have hsmul : ((1 / 2 : ℝ) • Matrix.toBilin s A).IsSymm :=
    { eq := fun u w ↦ by simp [hBs.eq u w] }
  rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix s _ hsmul,
    map_smul, LinearMap.BilinForm.toMatrix_toBilin]
  exact hA.smul (by positivity)

private lemma polar_half_toBilin_toQuadraticMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Basis (Fin n ⊕ Fin n) ℝ V) {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) (u w : V) :
    QuadraticMap.polar (((1 / 2 : ℝ) • Matrix.toBilin s A).toQuadraticMap) u w =
      Matrix.toBilin s A u w := by
  have hBs := (isSymm_toBilin_of_posDef s hA).eq w u
  rw [QuadraticMap.polar]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hBs]
  ring

/-- Unified geometric-to-matrix bridge: given a positive definite `2n × 2n` real matrix `A` and an
`stdSymplecticForm`-compatible complex structure `J` on `ℝ^n × ℝ^n` commuting with the Hamiltonian
endomorphism of the quadratic form of `A`, produces a symplectic matrix `M` and positive monotone
tuple `d` with `Mᵀ * A * M = williamsonDiag d`, coming from a `J`-adapted Darboux basis. -/
private lemma exists_williamsonDiag_of_compatible
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (J : TauCeti.AlmostComplexStructure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hJ : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).Compatible J)
    (hAJ : TauCeti.IsComplexLinearMap J J
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianEnd
        (((1 / 2 : ℝ) • Matrix.toBilin (TauCeti.stdSymplecticBasis (Fin n)) A).toQuadraticMap))) :
    ∃ (b : Basis (Fin n × Fin 2) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (d : Fin n → ℝ),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsDarbouxBasis b ∧
      (∀ k, b (k, 1) = J (b (k, 0))) ∧
      (∀ i, 0 < d i) ∧ Monotone d ∧
      (let c := b.reindex (TauCeti.SymplecticForm.darbouxIndexEquiv (Fin n))
       let M := (TauCeti.stdSymplecticBasis (Fin n)).toMatrix c
       M ∈ Matrix.symplecticGroup (Fin n) ℝ ∧ Mᵀ * A * M = williamsonDiag d) := by
  set V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  set ω : TauCeti.SymplecticForm V := TauCeti.stdSymplecticForm
  set s : Basis (Fin n ⊕ Fin n) ℝ V := TauCeti.stdSymplecticBasis (Fin n)
  set B : LinearMap.BilinForm ℝ V := Matrix.toBilin s A
  set Q : QuadraticForm ℝ V := ((1 / 2 : ℝ) • B).toQuadraticMap
  have hQ_pos : Q.PosDef := posDef_half_toBilin_toQuadraticMap s hA
  have hpolar_Q : ∀ u w : V, QuadraticMap.polar Q u w = B u w :=
    polar_half_toBilin_toQuadraticMap s hA
  obtain ⟨m, b₀, c₀, hb₀, hbJ₀, hc₀⟩ :=
    TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint hJ
      (fun _ : Unit ↦ ω.hamiltonianEnd Q) (fun _ _ h ↦ absurd rfl h)
      (fun _ ↦ ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra Q) (fun _ ↦ hAJ)
  obtain rfl : n = m := by
    have hcard : Fintype.card (Fin m × Fin 2) = Fintype.card (Fin n ⊕ Fin n) := by
      rw [← finrank_eq_card_basis b₀, ← finrank_eq_card_basis s]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hcard
    omega
  have hre : ∀ k : Fin n, (c₀ () k).re = 0 := fun k ↦ by
    have h₁ := ω.apply_hamiltonianEnd Q (b₀ (k, 0)) (b₀ (k, 1))
    have h₂ := ω.apply_hamiltonianEnd Q (b₀ (k, 1)) (b₀ (k, 0))
    rw [(hc₀ () k).1] at h₁
    rw [(hc₀ () k).2, QuadraticMap.polar_comm, ← h₁] at h₂
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb₀.apply_fst_snd, hb₀.apply_snd_snd, hb₀.apply_snd_fst, hb₀.apply_fst_fst] at h₂
    simp at h₂
    linarith
  set ν : Fin n → ℝ := fun k ↦ -(c₀ () k).im
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ by
    have h := ω.apply_hamiltonianEnd Q (b₀ (k, 0)) (b₀ (k, 0))
    rw [(hc₀ () k).1, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb₀.apply_fst_fst, hb₀.apply_snd_fst, ↓reduceIte, mul_zero, zero_add, mul_neg, mul_one] at h
    have him : ν k = 2 * Q (b₀ (k, 0)) := by simp only [ν]; linarith
    rw [him]
    exact mul_pos two_pos (hQ_pos _ (b₀.ne_zero _))
  have hQ_eq : Q = ∑ k, ν k • TauCeti.SymplecticForm.elliptic b₀ k := by
    refine ω.hamiltonianEnd_injective (b₀.ext fun ⟨j, a⟩ ↦ ?_)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [(hc₀ () j).1, hre j, zero_smul, zero_add, hb₀.hamiltonianEnd_sum_smul_elliptic_apply_fst]
      simp [ν]
    · rw [(hc₀ () j).2, hre j, zero_smul, add_zero, hb₀.hamiltonianEnd_sum_smul_elliptic_apply_snd]
  set σ : Equiv.Perm (Fin n) := Tuple.sort ν
  set d : Fin n → ℝ := TauCeti.incSort ν
  set eσ : Fin n × Fin 2 ≃ Fin n × Fin 2 := σ.symm.prodCongr (Equiv.refl (Fin 2))
  set b : Basis (Fin n × Fin 2) ℝ V := b₀.reindex eσ
  have hb_apply : ∀ (k : Fin n) (a : Fin 2), b (k, a) = b₀ (σ k, a) := fun k a ↦ by
    simp [b, eσ]
  have hb : ω.IsDarbouxBasis b :=
    { apply_fst_fst := fun i j ↦ by simp [hb_apply, hb₀.apply_fst_fst]
      apply_snd_snd := fun i j ↦ by simp [hb_apply, hb₀.apply_snd_snd]
      apply_fst_snd := fun i j ↦ by simp [hb_apply, hb₀.apply_fst_snd, σ.injective.eq_iff] }
  have hbJ : ∀ k, b (k, 1) = J (b (k, 0)) := fun k ↦ by simp [hb_apply, hbJ₀]
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    rw [show d i = ν (σ i) by simp [d, σ, TauCeti.incSort_def]]
    exact hν_pos (σ i)
  have hd_mono : Monotone d := TauCeti.incSort_monotone ν
  have hQ_b : Q = ∑ k, d k • TauCeti.SymplecticForm.elliptic b k := by
    rw [hQ_eq, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext x
    simp [d, σ, TauCeti.incSort_def, b, eσ, TauCeti.SymplecticForm.elliptic_apply]
  set c : Basis (Fin n ⊕ Fin n) ℝ V := b.reindex (TauCeti.SymplecticForm.darbouxIndexEquiv (Fin n))
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := s.toMatrix c
  have hB_change : ∀ (F : LinearMap.BilinForm ℝ V),
      LinearMap.BilinForm.toMatrix c F = Mᵀ * LinearMap.BilinForm.toMatrix s F * M := fun F ↦ by
    ext x y
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.mul_apply]
    conv_lhs => rw [← s.sum_repr (c x), ← s.sum_repr (c y)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [M, Basis.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    ring
  have hM_symp : M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [SymplecticGroup.mem_iff']
    have hω := hB_change ω.toBilinForm
    rw [TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex.mp hb,
      TauCeti.toMatrix_stdSymplecticBasis] at hω
    exact hω.symm
  have hM_A : Mᵀ * A * M = williamsonDiag d := by
    have hpolar_sum : ∀ u w : V, QuadraticMap.polar Q u w =
        ∑ k : Fin n, d k * (b.repr u (k, 0) * b.repr w (k, 0) +
          b.repr u (k, 1) * b.repr w (k, 1)) := fun u w ↦ by
      rw [hQ_b, QuadraticMap.polar]
      simp only [sum_apply, smul_apply, TauCeti.SymplecticForm.elliptic_apply, map_add,
        Fin.isValue, FunLike.coe_add, Pi.add_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hBA := hB_change B
    rw [LinearMap.BilinForm.toMatrix_toBilin] at hBA
    rw [← hBA]
    ext (i | i) (j | j) <;>
      (rcases eq_or_ne i j with rfl | hij
       · simp [LinearMap.BilinForm.toMatrix_apply, ← hpolar_Q, hpolar_sum, c,
           williamsonDiag_def, Finsupp.single_apply]
       · simp [LinearMap.BilinForm.toMatrix_apply, ← hpolar_Q, hpolar_sum, c,
           williamsonDiag_def, Finsupp.single_apply, hij, hij.symm])
  exact ⟨b, d, hb, hbJ, hd_pos, hd_mono, hM_symp, hM_A⟩

/-- **Williamson's Theorem (Existence)**: every `2n × 2n` real positive definite matrix `A` is
congruent via a symplectic matrix `M ∈ Matrix.symplecticGroup (Fin n) ℝ` to a Williamson diagonal
matrix `williamsonDiag d` with strictly positive nondecreasing entries `d : Fin n → ℝ`. -/
theorem PosDef.exists_williamsonDiag {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ M ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ d : Fin n → ℝ,
      (∀ i, 0 < d i) ∧ Monotone d ∧ Mᵀ * A * M = williamsonDiag d := by
  set V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  set ω : TauCeti.SymplecticForm V := TauCeti.stdSymplecticForm
  set s : Basis (Fin n ⊕ Fin n) ℝ V := TauCeti.stdSymplecticBasis (Fin n)
  have hQ_pos := posDef_half_toBilin_toQuadraticMap s hA
  obtain ⟨J, hJ, hAJ⟩ := ω.exists_compatible_isComplexLinearMap_hamiltonianEnd_of_posDef hQ_pos
  obtain ⟨_, d, _, _, hd_pos, hd_mono, hM_symp, hM_A⟩ :=
    exists_williamsonDiag_of_compatible hA J hJ hAJ
  exact ⟨_, hM_symp, d, hd_pos, hd_mono, hM_A⟩

/-- Similarity identity connecting `-((-symplecticJ n * A) ^ 2)` to `williamsonDiag (d ^ 2)`. -/
private lemma inv_mul_neg_symplecticJ_mul_sq_mul
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d : Fin n → ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) (hMAM : Mᵀ * A * M = williamsonDiag d) :
    M⁻¹ * (-((-symplecticJ n * A) * (-symplecticJ n * A))) * M =
      williamsonDiag (fun i ↦ d i ^ 2) := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_det_of_mem_symplecticGroup hM)
  have hconj1 : M⁻¹ * (-symplecticJ n * A) * M = -symplecticJ n * williamsonDiag d := by
    rw [inv_eq_neg_symplecticJ_mul_transpose_mul_symplecticJ hM]
    calc (-symplecticJ n * Mᵀ * symplecticJ n) * (-symplecticJ n * A) * M
        = -symplecticJ n * Mᵀ * (-(symplecticJ n * symplecticJ n)) * A * M := by noncomm_ring
      _ = -symplecticJ n * (Mᵀ * A * M) := by
          rw [symplecticJ_mul_symplecticJ, neg_neg, Matrix.mul_one]
          noncomm_ring
      _ = -symplecticJ n * williamsonDiag d := by rw [hMAM]
  have hcomm := (commute_williamsonDiag_symplecticJ d).eq
  calc M⁻¹ * (-((-symplecticJ n * A) * (-symplecticJ n * A))) * M
      = -((M⁻¹ * (-symplecticJ n * A) * M) * (M⁻¹ * (-symplecticJ n * A) * M)) := by
          calc M⁻¹ * (-((-symplecticJ n * A) * (-symplecticJ n * A))) * M
              = -(M⁻¹ * (-symplecticJ n * A) * (M * M⁻¹) * (-symplecticJ n * A) * M) := by
                  rw [hMM]; noncomm_ring
            _ = -((M⁻¹ * (-symplecticJ n * A) * M) * (M⁻¹ * (-symplecticJ n * A) * M)) := by
                  noncomm_ring
    _ = -((-symplecticJ n * williamsonDiag d) * (-symplecticJ n * williamsonDiag d)) := by
          rw [hconj1]
    _ = -(symplecticJ n * (williamsonDiag d * symplecticJ n) * williamsonDiag d) := by noncomm_ring
    _ = -((symplecticJ n * symplecticJ n) * (williamsonDiag d * williamsonDiag d)) := by
          rw [hcomm]; noncomm_ring
    _ = williamsonDiag (fun i ↦ d i ^ 2) := by
          rw [symplecticJ_mul_symplecticJ, williamsonDiag_mul]
          simp [sq]

private lemma charpoly_conj_of_mul_eq_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P Pinv B : Matrix ι ι R} (hP : P * Pinv = 1) :
    (Pinv * B * P).charpoly = B.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]

private lemma eq_of_monotone_of_charpoly_williamsonDiag_eq {f₁ f₂ : Fin n → ℝ}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hchar : (williamsonDiag f₁).charpoly = (williamsonDiag f₂).charpoly) :
    f₁ = f₂ := by
  have hroots_diag : ∀ f : Fin n → ℝ,
      (williamsonDiag f).charpoly.roots =
        Multiset.map f Finset.univ.val + Multiset.map f Finset.univ.val := fun f ↦ by
    rw [williamsonDiag_eq_diagonal_sumElim, Matrix.charpoly_diagonal]
    have hprod : (∏ x : Fin n ⊕ Fin n, (X - C (Sum.elim f f x))) =
        (∏ i : Fin n, (X - C (f i))) * (∏ i : Fin n, (X - C (f i))) := by
      rw [Fintype.prod_sum_type]; rfl
    have hne : (∏ i : Fin n, (X - C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
    have hrp : (∏ i : Fin n, (X - C (f i))).roots = Multiset.map f Finset.univ.val := by
      rw [Polynomial.roots_prod (fun i : Fin n ↦ X - C (f i)) Finset.univ hne]
      simp [Polynomial.roots_X_sub_C]
    rw [hprod, Polynomial.roots_mul (mul_ne_zero hne hne), hrp]
  have hdbl : Multiset.map f₁ Finset.univ.val + Multiset.map f₁ Finset.univ.val =
      Multiset.map f₂ Finset.univ.val + Multiset.map f₂ Finset.univ.val := by
    rw [← hroots_diag f₁, ← hroots_diag f₂, hchar]
  have hms : Multiset.map f₁ Finset.univ.val = Multiset.map f₂ Finset.univ.val := by
    ext x
    have hc := congrArg (Multiset.count x) hdbl
    simp only [Multiset.count_add] at hc
    omega
  have hle : ∀ {g₁ g₂ : Fin n → ℝ}, Monotone g₁ → Monotone g₂ →
      Multiset.map g₁ Finset.univ.val = Multiset.map g₂ Finset.univ.val → g₁ ≤ g₂ := by
    intro g₁ g₂ hg₁ hg₂ hm k
    by_contra! hlt
    have hcp := congrArg (Multiset.countP (· ≤ g₂ k)) hm
    have hcard_eq : ∀ g : Fin n → ℝ,
        Multiset.countP (· ≤ g₂ k) (Multiset.map g Finset.univ.val) =
          #{i : Fin n | g i ≤ g₂ k} := fun g ↦ by
      rw [Multiset.countP_map]
      rfl
    rw [hcard_eq, hcard_eq] at hcp
    have hlow : k.val + 1 ≤ #{i : Fin n | g₂ i ≤ g₂ k} := by
      calc k.val + 1 = #(Finset.Iic k) := by simp
        _ ≤ #{i : Fin n | g₂ i ≤ g₂ k} := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hg₂ hi
    have hhigh : #{i : Fin n | g₁ i ≤ g₂ k} ≤ k.val := by
      calc #{i : Fin n | g₁ i ≤ g₂ k} ≤ #(Finset.Iio k) := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hi ⊢
            by_contra! hki
            exact not_lt_of_ge ((hg₁ hki).trans hi) hlt
        _ = k.val := by simp
    omega
  exact le_antisymm (hle hf₁ hf₂ hms) (hle hf₂ hf₁ hms.symm)

/-- **Williamson's Theorem (Uniqueness)**: the positive nondecreasing tuple `d : Fin n → ℝ` in any
symplectic congruence `Mᵀ * A * M = williamsonDiag d` is uniquely determined by `A`. -/
theorem williamsonDiag_unique
    {A M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d₁ d₂ : Fin n → ℝ}
    (hM₁ : M₁ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hM₂ : M₂ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i)
    (hmono₁ : Monotone d₁) (hmono₂ : Monotone d₂)
    (heq₁ : M₁ᵀ * A * M₁ = williamsonDiag d₁)
    (heq₂ : M₂ᵀ * A * M₂ = williamsonDiag d₂) :
    d₁ = d₂ := by
  have h1 := inv_mul_neg_symplecticJ_mul_sq_mul hM₁ heq₁
  have h2 := inv_mul_neg_symplecticJ_mul_sq_mul hM₂ heq₂
  have hu₁ := Matrix.mul_nonsing_inv M₁ (isUnit_det_of_mem_symplecticGroup hM₁)
  have hu₂ := Matrix.mul_nonsing_inv M₂ (isUnit_det_of_mem_symplecticGroup hM₂)
  have hchar : (williamsonDiag (fun i ↦ d₁ i ^ 2)).charpoly =
      (williamsonDiag (fun i ↦ d₂ i ^ 2)).charpoly := by
    rw [← h1, ← h2, charpoly_conj_of_mul_eq_one hu₁, charpoly_conj_of_mul_eq_one hu₂]
  have hsq₁ : Monotone (fun i ↦ d₁ i ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (hd₁ i).le (hmono₁ hij) 2
  have hsq₂ : Monotone (fun i ↦ d₂ i ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (hd₂ i).le (hmono₂ hij) 2
  have hsq_eq := eq_of_monotone_of_charpoly_williamsonDiag_eq hsq₁ hsq₂ hchar
  ext i
  exact (sq_eq_sq₀ (hd₁ i).le (hd₂ i).le).mp (congrFun hsq_eq i)

/-- A canonical symplectic matrix `M ∈ Matrix.symplecticGroup (Fin n) ℝ` reducing a positive
definite matrix `A` to `Mᵀ * A * M = williamsonDiag hA.symplecticEigenvalues`. -/
def PosDef.williamsonMatrix {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  hA.exists_williamsonDiag.choose

/-- The `n` symplectic eigenvalues of a `2n × 2n` real positive definite matrix `A`, arranged in
nondecreasing order `0 < d₀(A) ≤ … ≤ d_{n-1}(A)`. -/
def PosDef.symplecticEigenvalues {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) : Fin n → ℝ :=
  hA.exists_williamsonDiag.choose_spec.2.choose

/-- `hA.williamsonMatrix` belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem PosDef.williamsonMatrix_mem_symplecticGroup
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    hA.williamsonMatrix ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  hA.exists_williamsonDiag.choose_spec.1

/-- `hA.williamsonMatrix` reduces `A` by congruence to `williamsonDiag hA.symplecticEigenvalues`. -/
theorem PosDef.transpose_williamsonMatrix_mul_mul
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    hA.williamsonMatrixᵀ * A * hA.williamsonMatrix = williamsonDiag hA.symplecticEigenvalues :=
  hA.exists_williamsonDiag.choose_spec.2.choose_spec.2.2

/-- Every symplectic eigenvalue of a positive definite matrix is strictly positive. -/
theorem PosDef.symplecticEigenvalues_pos
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    0 < hA.symplecticEigenvalues i :=
  hA.exists_williamsonDiag.choose_spec.2.choose_spec.1 i

/-- Every symplectic eigenvalue of a positive definite matrix is nonnegative. -/
theorem PosDef.symplecticEigenvalues_nonneg
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    0 ≤ hA.symplecticEigenvalues i :=
  (hA.symplecticEigenvalues_pos i).le

/-- Every symplectic eigenvalue of a positive definite matrix is nonzero. -/
theorem PosDef.symplecticEigenvalues_ne_zero
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    hA.symplecticEigenvalues i ≠ 0 :=
  (hA.symplecticEigenvalues_pos i).ne'

/-- The symplectic eigenvalues `hA.symplecticEigenvalues` are sorted in nondecreasing order. -/
theorem PosDef.symplecticEigenvalues_mono
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    Monotone hA.symplecticEigenvalues :=
  hA.exists_williamsonDiag.choose_spec.2.choose_spec.2.1

/-- `PosDef.symplecticEigenvalues` depends only on the matrix `A`, not on the proof `hA`. -/
theorem PosDef.symplecticEigenvalues_congr
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : A = B)
    (hA : A.PosDef) (hB : B.PosDef) :
    hA.symplecticEigenvalues = hB.symplecticEigenvalues := by
  subst h; rfl

/-- Uniqueness characterization of `PosDef.symplecticEigenvalues`: any symplectic matrix `M` and
positive monotone tuple `d` satisfying `Mᵀ * A * M = williamsonDiag d` satisfies
`hA.symplecticEigenvalues = d`. -/
theorem PosDef.symplecticEigenvalues_eq_of_williamson
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d : Fin n → ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) (hd : ∀ i, 0 < d i) (hmono : Monotone d)
    (heq : Mᵀ * A * M = williamsonDiag d) :
    hA.symplecticEigenvalues = d :=
  williamsonDiag_unique hA.williamsonMatrix_mem_symplecticGroup hM
    hA.symplecticEigenvalues_pos hd hA.symplecticEigenvalues_mono hmono
    hA.transpose_williamsonMatrix_mul_mul heq

end WilliamsonTheorem

/-! ### 3. Invariance, Spectral Identities, Hermitian Spectrum, and Orthosymplectic Bounds -/

section SpectralIdentities

variable {n : ℕ}

/-- Congruence of a positive definite matrix by `M ∈ Matrix.symplecticGroup (Fin n) ℝ` is positive
definite. -/
theorem PosDef.transpose_mul_mul_of_mem_symplecticGroup
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (Mᵀ * A * M).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (isUnit_of_mem_symplecticGroup hM))

/-- Outer congruence `M * A * Mᵀ` of a positive definite matrix by a symplectic matrix `M` is
positive definite. -/
theorem PosDef.mul_mul_transpose_of_mem_symplecticGroup
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    (M * A * Mᵀ).PosDef := by
  simpa only [transpose_transpose] using
    hA.transpose_mul_mul_of_mem_symplecticGroup (SymplecticGroup.transpose_mem hM)

/-- **Symplectic congruence invariance**: for `M ∈ Matrix.symplecticGroup (Fin n) ℝ`, `Mᵀ * A * M`
has the same symplectic eigenvalues as `A`. -/
@[simp]
theorem PosDef.symplecticEigenvalues_transpose_mul_mul
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) (hMAM : (Mᵀ * A * M).PosDef) :
    hMAM.symplecticEigenvalues = hA.symplecticEigenvalues := by
  have hMinv : M⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := inv_mem_symplecticGroup hM
  have hMW : M⁻¹ * hA.williamsonMatrix ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hMinv hA.williamsonMatrix_mem_symplecticGroup
  have hMM : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_det_of_mem_symplecticGroup hM)
  refine hMAM.symplecticEigenvalues_eq_of_williamson hMW
    hA.symplecticEigenvalues_pos hA.symplecticEigenvalues_mono ?_
  calc (M⁻¹ * hA.williamsonMatrix)ᵀ * (Mᵀ * A * M) * (M⁻¹ * hA.williamsonMatrix)
      = hA.williamsonMatrixᵀ * (M * M⁻¹)ᵀ * A * (M * M⁻¹) * hA.williamsonMatrix := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = hA.williamsonMatrixᵀ * A * hA.williamsonMatrix := by
          rw [hMM, transpose_one, Matrix.mul_one, Matrix.mul_one]
    _ = williamsonDiag hA.symplecticEigenvalues := hA.transpose_williamsonMatrix_mul_mul

/-- Symplectic congruence invariance for `M * A * Mᵀ` (`M ∈ Matrix.symplecticGroup (Fin n) ℝ`). -/
@[simp]
theorem PosDef.symplecticEigenvalues_mul_mul_transpose
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) (hMAM : (M * A * Mᵀ).PosDef) :
    hMAM.symplecticEigenvalues = hA.symplecticEigenvalues := by
  have hMT : Mᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ := SymplecticGroup.transpose_mem hM
  have hMAM' : ((Mᵀ)ᵀ * A * Mᵀ).PosDef := by simpa only [transpose_transpose] using hMAM
  exact (PosDef.symplecticEigenvalues_congr (by simp) hMAM hMAM').trans
    (hA.symplecticEigenvalues_transpose_mul_mul hMT hMAM')

private lemma permBlock_mem_symplecticGroup (σ : Equiv.Perm (Fin n)) :
    Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) 0 0
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  refine SymplecticGroup.fromBlocks_diagonal_mem_iff.mpr ?_
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    have hne : σ.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    simp [hne]
  · simp

private lemma permBlock_conj_williamsonDiag (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    (Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) 0 0
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id))ᵀ * williamsonDiag d *
    (Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) 0 0
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)) = williamsonDiag (d ∘ σ) := by
  have hdiag : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)ᵀ * diagonal d *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) = diagonal (d ∘ σ) := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      diagonal_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j <;> simp [hij, σ.injective.eq_iff]
      · intro k _ hk
        have hne : σ.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hne]
      · simp
    · intro l _ hl
      have hne : σ.symm l ≠ j := fun h ↦ hl (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · simp
  rw [williamsonDiag_def, williamsonDiag_def, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, hdiag]

/-- On `williamsonDiag d` (`∀ i, 0 < d i`), the symplectic eigenvalues equal `TauCeti.incSort d`. -/
@[simp]
theorem PosDef.symplecticEigenvalues_williamsonDiag {d : Fin n → ℝ}
    (hW : (williamsonDiag d).PosDef) :
    hW.symplecticEigenvalues = TauCeti.incSort d := by
  have hd : ∀ i, 0 < d i := posDef_williamsonDiag_iff.mp hW
  have hconj := permBlock_conj_williamsonDiag (Tuple.sort d) d
  rw [← TauCeti.incSort_def] at hconj
  exact hW.symplecticEigenvalues_eq_of_williamson (permBlock_mem_symplecticGroup (Tuple.sort d))
    (fun i ↦ by rw [TauCeti.incSort_def]; exact hd _)
    (TauCeti.incSort_monotone d) hconj

/-- On `williamsonDiag d` with `Monotone d`, the symplectic eigenvalues equal `d`. -/
theorem PosDef.symplecticEigenvalues_williamsonDiag_of_monotone {d : Fin n → ℝ}
    (hd_mono : Monotone d) (hW : (williamsonDiag d).PosDef) :
    hW.symplecticEigenvalues = d := by
  rw [hW.symplecticEigenvalues_williamsonDiag, TauCeti.incSort_eq_self_of_monotone hd_mono]

/-- The symplectic eigenvalues of the `2n × 2n` identity matrix are identically `1`. -/
@[simp]
theorem PosDef.symplecticEigenvalues_one
    (h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).PosDef) :
    h1.symplecticEigenvalues = fun _ ↦ 1 := by
  have hW : (williamsonDiag (fun _ : Fin n ↦ (1 : ℝ))).PosDef := by
    rw [williamsonDiag_one]; exact h1
  rw [PosDef.symplecticEigenvalues_congr williamsonDiag_one.symm h1 hW]
  exact hW.symplecticEigenvalues_williamsonDiag_of_monotone monotone_const

/-- Positive scalar homogeneity of symplectic eigenvalues: `d_i(c • A) = c * d_i(A)` for `0 < c`. -/
@[simp]
theorem PosDef.symplecticEigenvalues_smul
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {c : ℝ} (hA : A.PosDef) (hc : 0 < c)
    (hcA : (c • A).PosDef) :
    hcA.symplecticEigenvalues = fun i ↦ c * hA.symplecticEigenvalues i := by
  refine hcA.symplecticEigenvalues_eq_of_williamson hA.williamsonMatrix_mem_symplecticGroup
    (fun i ↦ mul_pos hc (hA.symplecticEigenvalues_pos i))
    (fun i j hij ↦ mul_le_mul_of_nonneg_left (hA.symplecticEigenvalues_mono hij) hc.le) ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hA.transpose_williamsonMatrix_mul_mul, williamsonDiag_smul]

/-- **Symplectic determinant identity**: `A.det = ∏ i, hA.symplecticEigenvalues i ^ 2`. -/
theorem PosDef.det_eq_prod_symplecticEigenvalues_sq
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    A.det = ∏ i, hA.symplecticEigenvalues i ^ 2 := by
  have hdetM : hA.williamsonMatrix.det = 1 :=
    SymplecticGroup.det_eq_one hA.williamsonMatrix_mem_symplecticGroup
  have h := congrArg Matrix.det hA.transpose_williamsonMatrix_mul_mul
  rwa [det_mul, det_mul, det_transpose, hdetM, one_mul, mul_one, det_williamsonDiag] at h

/-- **Quadratic Hamiltonian trace invariant**:
`(-(A * symplecticJ n * (A * symplecticJ n))).trace = 2 * ∑ i, hA.symplecticEigenvalues i ^ 2`. -/
theorem PosDef.trace_neg_mul_symplecticJ_sq_eq
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    (-(A * symplecticJ n * (A * symplecticJ n))).trace =
      2 * ∑ i, hA.symplecticEigenvalues i ^ 2 := by
  set M := hA.williamsonMatrix
  have hMM : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M
      (isUnit_det_of_mem_symplecticGroup hA.williamsonMatrix_mem_symplecticGroup)
  have hsim := inv_mul_neg_symplecticJ_mul_sq_mul hA.williamsonMatrix_mem_symplecticGroup
    hA.transpose_williamsonMatrix_mul_mul
  have htr_eq : (-(A * symplecticJ n * (A * symplecticJ n))).trace =
      (-((-symplecticJ n * A) * (-symplecticJ n * A))).trace := by
    rw [trace_neg, trace_neg, neg_inj]
    calc (A * symplecticJ n * (A * symplecticJ n)).trace
        = ((A * symplecticJ n * A) * symplecticJ n).trace := by simp only [Matrix.mul_assoc]
      _ = (symplecticJ n * (A * symplecticJ n * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((-symplecticJ n * A) * (-symplecticJ n * A)).trace := by noncomm_ring
  rw [htr_eq]
  have htr_conj : (-((-symplecticJ n * A) * (-symplecticJ n * A))).trace =
      (M⁻¹ * (-((-symplecticJ n * A) * (-symplecticJ n * A))) * M).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc M M⁻¹, hMM, Matrix.one_mul]
  rw [htr_conj, hsim, trace_williamsonDiag]

/-- A `2n × 2n` block-diagonal matrix `fromBlocks X 0 0 Y` with `X.PosDef` and `Y.PosDef` is
positive definite. -/
theorem PosDef.fromBlocks_zero {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (Matrix.fromBlocks X 0 0 Y).PosDef := by
  have hXh : Xᵀ = X := by simpa only [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have hYh : Yᵀ = Y := by simpa only [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, hXh, hYh]
    simp
  · set x : Fin n → ℝ := z ∘ Sum.inl
    set y : Fin n → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := by ext (i | i) <;> rfl
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h0
      exact hz (by rw [hz_eq, h0.1, h0.2]; ext (i | i) <;> rfl)
    have hquad : star z ⬝ᵥ (Matrix.fromBlocks X 0 0 Y) *ᵥ z =
        star x ⬝ᵥ X *ᵥ x + star y ⬝ᵥ Y *ᵥ y := by
      rw [hz_eq]
      simp [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hquad]
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (hX.dotProduct_mulVec_pos hx)
        (hY.posSemidef.dotProduct_mulVec_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hX.posSemidef.dotProduct_mulVec_nonneg x)
        (hY.dotProduct_mulVec_pos hy)

/-- Matrix square root `(·) ^ (1 / 2 : ℝ)` distributes across positive definite block-diagonal
matrices `Matrix.fromBlocks X 0 0 Y`. -/
theorem PosDef.rpow_half_fromBlocks_zero {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (Matrix.fromBlocks X 0 0 Y) ^ (1 / 2 : ℝ) =
      Matrix.fromBlocks (X ^ (1 / 2 : ℝ)) 0 0 (Y ^ (1 / 2 : ℝ)) := by
  have hZ : (Matrix.fromBlocks X 0 0 Y).PosDef := hX.fromBlocks_zero hY
  have hR : (Matrix.fromBlocks (X ^ (1 / 2 : ℝ)) 0 0 (Y ^ (1 / 2 : ℝ))).PosDef :=
    (hX.rpow_posDef (1 / 2)).fromBlocks_zero (hY.rpow_posDef (1 / 2))
  have hsq_half : ∀ {B : Matrix (Fin n) (Fin n) ℝ}, B.PosDef →
      B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) = B := fun {B} hB ↦ by
    rw [← CFC.rpow_add hB.isUnit, add_halves, CFC.rpow_one B hB.posSemidef.nonneg]
  have hmul : Matrix.fromBlocks (X ^ (1 / 2 : ℝ)) 0 0 (Y ^ (1 / 2 : ℝ)) *
      Matrix.fromBlocks (X ^ (1 / 2 : ℝ)) 0 0 (Y ^ (1 / 2 : ℝ)) = Matrix.fromBlocks X 0 0 Y := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hsq_half hX, hsq_half hY]
  rw [← CFC.sqrt_eq_rpow]
  exact (CFC.sqrt_eq_iff (Matrix.fromBlocks X 0 0 Y) _ hZ.posSemidef.nonneg
    hR.posSemidef.nonneg).mpr hmul

private lemma trace_fromBlocks_eq {R : Type*} [AddCommMonoid R]
    (A B C D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- For `Z = Matrix.fromBlocks X 0 0 Y` with `Z.PosDef`, the sum of squared symplectic eigenvalues
of `Z` equals `(X * Y).trace`. -/
theorem PosDef.sum_symplecticEigenvalues_sq_fromBlocks_zero
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hZ : (Matrix.fromBlocks X 0 0 Y).PosDef) :
    ∑ i, hZ.symplecticEigenvalues i ^ 2 = (X * Y).trace := by
  have htr := hZ.trace_neg_mul_symplecticJ_sq_eq
  have hblk : -(Matrix.fromBlocks X 0 0 Y * symplecticJ n *
      (Matrix.fromBlocks X 0 0 Y * symplecticJ n)) =
      Matrix.fromBlocks (X * Y) 0 0 (Y * X) := by
    simp [symplecticJ_def, fromBlocks_multiply, fromBlocks_neg]
  rw [hblk, trace_fromBlocks_eq, Matrix.trace_mul_comm Y X] at htr
  linarith

/-- Determinant product identity for `Z = Matrix.fromBlocks X 0 0 Y`:
`∏ i, d_i(Z)^2 = X.det * Y.det`. -/
theorem PosDef.prod_symplecticEigenvalues_sq_fromBlocks_zero
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hZ : (Matrix.fromBlocks X 0 0 Y).PosDef) :
    ∏ i, hZ.symplecticEigenvalues i ^ 2 = X.det * Y.det := by
  rw [← hZ.det_eq_prod_symplecticEigenvalues_sq, det_fromBlocks_zero₂₁]

/-- **Symplectic eigenvalues of the inverse**:
`d_i(A⁻¹) = (d_{n - 1 - i}(A))⁻¹ = (hA.symplecticEigenvalues i.rev)⁻¹`. -/
@[simp]
theorem PosDef.symplecticEigenvalues_inv
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) (hA_inv : A⁻¹.PosDef) :
    hA_inv.symplecticEigenvalues = fun i ↦ (hA.symplecticEigenvalues i.rev)⁻¹ := by
  set M := hA.williamsonMatrix
  set d := hA.symplecticEigenvalues
  have hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ := hA.williamsonMatrix_mem_symplecticGroup
  have hN₁ : (M⁻¹)ᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    SymplecticGroup.transpose_mem (inv_mem_symplecticGroup hM)
  have huM : IsUnit M.det := isUnit_det_of_mem_symplecticGroup hM
  have huA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A huA
  have hinv_eq : ((M⁻¹)ᵀ)ᵀ * A⁻¹ * (M⁻¹)ᵀ = williamsonDiag (fun i ↦ (d i)⁻¹) := by
    rw [transpose_transpose, ← williamsonDiag_inv hA.symplecticEigenvalues_ne_zero,
      ← hA.transpose_williamsonMatrix_mul_mul]
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc (Mᵀ * A * M) * (M⁻¹ * A⁻¹ * (M⁻¹)ᵀ)
        = Mᵀ * A * (M * M⁻¹) * A⁻¹ * (M⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (A * A⁻¹) * (M⁻¹)ᵀ := by rw [hMM, Matrix.mul_one, Matrix.mul_assoc Mᵀ A A⁻¹]
      _ = (M⁻¹ * M)ᵀ := by rw [hAA, Matrix.mul_one, ← transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul M huM, transpose_one]
  set P := Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm.symm id) 0 0
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm.symm id)
  have hNP : (M⁻¹)ᵀ * P ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hN₁ (permBlock_mem_symplecticGroup Fin.revPerm)
  refine hA_inv.symplecticEigenvalues_eq_of_williamson hNP
    (fun i ↦ inv_pos.mpr (hA.symplecticEigenvalues_pos i.rev))
    (fun i j hij ↦ inv_anti₀ (hA.symplecticEigenvalues_pos j.rev)
      (hA.symplecticEigenvalues_mono (Fin.rev_le_rev.mpr hij))) ?_
  calc ((M⁻¹)ᵀ * P)ᵀ * A⁻¹ * ((M⁻¹)ᵀ * P)
      = Pᵀ * (((M⁻¹)ᵀ)ᵀ * A⁻¹ * (M⁻¹)ᵀ) * P := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Pᵀ * williamsonDiag (fun i ↦ (d i)⁻¹) * P := by rw [hinv_eq]
    _ = williamsonDiag (fun i ↦ (d i.rev)⁻¹) :=
          permBlock_conj_williamsonDiag Fin.revPerm (fun i ↦ (d i)⁻¹)

/-- The complex `2n × 2n` matrix $\imath A^{1/2} J_n A^{1/2}$ whose eigenvalues are
$\pm d_0(A), \dots, \pm d_{n-1}(A)$. -/
def symplecticHermitian (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Complex.I • ((A ^ (1 / 2 : ℝ)).map Complex.ofReal * (symplecticJ n).map Complex.ofReal *
    (A ^ (1 / 2 : ℝ)).map Complex.ofReal)

/-- Definitional unfolding of `Matrix.symplecticHermitian`. -/
theorem symplecticHermitian_def (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    symplecticHermitian A =
      Complex.I • ((A ^ (1 / 2 : ℝ)).map Complex.ofReal * (symplecticJ n).map Complex.ofReal *
        (A ^ (1 / 2 : ℝ)).map Complex.ofReal) := by
  rw [symplecticHermitian]

private lemma conjTranspose_map_ofReal_of_posDef {ι : Type*}
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (B.map Complex.ofReal)ᴴ = B.map Complex.ofReal := by
  have hBs : Bᵀ = B := by simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  ext i j
  have ht : B j i = B i j := by
    calc B j i = Bᵀ i j := rfl
      _ = B i j := by rw [hBs]
  rw [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal, ht, map_apply]

private lemma map_ofReal_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- For positive definite `A`, `Matrix.symplecticHermitian A` is Hermitian over `ℂ`. -/
theorem PosDef.isHermitian_symplecticHermitian
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    (symplecticHermitian A).IsHermitian := by
  rw [IsHermitian, symplecticHermitian_def, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_map_ofReal_of_posDef (hA.rpow_posDef (1 / 2)),
    conjTranspose_map_ofReal_symplecticJ]
  simp [RCLike.star_def, Matrix.mul_assoc]

/-- **Characteristic polynomial of `symplecticHermitian A`**:
`(symplecticHermitian A).charpoly = ∏ i, (X - C (d_i(A))) * (X + C (d_i(A)))`. -/
theorem PosDef.charpoly_symplecticHermitian
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    (symplecticHermitian A).charpoly =
      ∏ i : Fin n, (X - C (hA.symplecticEigenvalues i : ℂ)) *
        (X + C (hA.symplecticEigenvalues i : ℂ)) := by
  set H := A ^ (1 / 2 : ℝ)
  set M := hA.williamsonMatrix
  set d := hA.symplecticEigenvalues
  set s : Fin n → ℝ := fun i ↦ Real.sqrt (d i)
  have hH : H.PosDef := hA.rpow_posDef (1 / 2)
  have hHH : H * H = A := by
    rw [← CFC.rpow_add hA.isUnit, add_halves, CFC.rpow_one A hA.posSemidef.nonneg]
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hA.symplecticEigenvalues_pos i)).ne'
  have hs_sq : ∀ i, s i * s i = d i :=
    fun i ↦ Real.mul_self_sqrt (hA.symplecticEigenvalues_nonneg i)
  have hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ := hA.williamsonMatrix_mem_symplecticGroup
  have hMinv : M⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := inv_mem_symplecticGroup hM
  have huH : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  have huM : IsUnit M.det := isUnit_det_of_mem_symplecticGroup hM
  set S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    H⁻¹ * (M⁻¹)ᵀ * williamsonDiag s
  set Sinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    williamsonDiag (fun i ↦ (s i)⁻¹) * Mᵀ * H
  have hSS : S * Sinv = 1 := by
    have hws : williamsonDiag s * williamsonDiag (fun i ↦ (s i)⁻¹) = 1 := by
      rw [williamsonDiag_mul]
      have h1 : (fun i ↦ s i * (s i)⁻¹) = fun _ ↦ (1 : ℝ) :=
        funext fun i ↦ mul_inv_cancel₀ (hs_ne i)
      rw [h1, williamsonDiag_one]
    have hMMt : (M⁻¹)ᵀ * Mᵀ = 1 := by
      rw [← transpose_mul, Matrix.mul_nonsing_inv M huM, transpose_one]
    calc H⁻¹ * (M⁻¹)ᵀ * williamsonDiag s * (williamsonDiag (fun i ↦ (s i)⁻¹) * Mᵀ * H)
        = H⁻¹ * (M⁻¹)ᵀ * (williamsonDiag s * williamsonDiag (fun i ↦ (s i)⁻¹)) * Mᵀ * H := by
            simp only [Matrix.mul_assoc]
      _ = H⁻¹ * ((M⁻¹)ᵀ * Mᵀ) * H := by rw [hws, Matrix.mul_one, Matrix.mul_assoc H⁻¹]
      _ = 1 := by rw [hMMt, Matrix.mul_one, Matrix.nonsing_inv_mul H huH]
  have hMA : Mᵀ * A = williamsonDiag d * M⁻¹ := by
    calc Mᵀ * A = (Mᵀ * A * M) * M⁻¹ := by
          rw [Matrix.mul_assoc (Mᵀ * A) M M⁻¹, Matrix.mul_nonsing_inv M huM, Matrix.mul_one]
      _ = williamsonDiag d * M⁻¹ := by rw [hA.transpose_williamsonMatrix_mul_mul]
  have hreal_sim : Sinv * (H * symplecticJ n * H) * S =
      Matrix.fromBlocks 0 (diagonal d) (-diagonal d) 0 := by
    have hHS : H * S = (M⁻¹)ᵀ * williamsonDiag s := by
      simp only [S, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv H huH, Matrix.one_mul]
    have hSH : Sinv * H = williamsonDiag (fun i ↦ (s i)⁻¹) * williamsonDiag d * M⁻¹ := by
      calc williamsonDiag (fun i ↦ (s i)⁻¹) * Mᵀ * H * H
          = williamsonDiag (fun i ↦ (s i)⁻¹) * (Mᵀ * (H * H)) := by simp only [Matrix.mul_assoc]
        _ = williamsonDiag (fun i ↦ (s i)⁻¹) * williamsonDiag d * M⁻¹ := by
              rw [hHH, hMA, Matrix.mul_assoc]
    have hsinvd : williamsonDiag (fun i ↦ (s i)⁻¹) * williamsonDiag d = williamsonDiag s := by
      rw [williamsonDiag_mul]
      congr 1; ext i
      rw [← hs_sq i, ← mul_assoc, inv_mul_cancel₀ (hs_ne i), one_mul]
    have hMinvJ : M⁻¹ * symplecticJ n * (M⁻¹)ᵀ = symplecticJ n :=
      mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hMinv
    calc Sinv * (H * symplecticJ n * H) * S
        = (Sinv * H) * symplecticJ n * (H * S) := by simp only [Matrix.mul_assoc]
      _ = williamsonDiag s * (M⁻¹ * symplecticJ n * (M⁻¹)ᵀ) * williamsonDiag s := by
            rw [hSH, hsinvd, hHS]; simp only [Matrix.mul_assoc]
      _ = williamsonDiag s * symplecticJ n * williamsonDiag s := by rw [hMinvJ]
      _ = Matrix.fromBlocks 0 (diagonal d) (-diagonal d) 0 := by
            simp only [williamsonDiag_def, symplecticJ_def, fromBlocks_multiply,
              Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg,
              Matrix.neg_mul, add_zero, zero_add, diagonal_mul_diagonal, neg_zero]
            have hss : (fun i ↦ s i * s i) = d := funext hs_sq
            rw [hss, diagonal_neg]
  set Dc : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (d i : ℂ))
  set B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 0 (Complex.I • Dc) ((-Complex.I) • Dc) 0
  have hSc_mul : S.map Complex.ofReal * Sinv.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hSS, map_ofReal_one]
  have hchar₁ : (symplecticHermitian A).charpoly = B₀.charpoly := by
    rw [← charpoly_conj_of_mul_eq_one hSc_mul]
    congr 1
    rw [symplecticHermitian_def, Matrix.mul_smul, Matrix.smul_mul]
    have hmap : Sinv.map Complex.ofReal *
        (H.map Complex.ofReal * (symplecticJ n).map Complex.ofReal * H.map Complex.ofReal) *
        S.map Complex.ofReal = (Sinv * (H * symplecticJ n * H) * S).map Complex.ofReal := by
      simp only [map_ofReal_mul]
    rw [hmap, hreal_sim]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [B₀, Dc, hij]
  set U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 1 (Complex.I • 1) ((-Complex.I) • 1)
  set Uinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (2 : ℂ)⁻¹ • Matrix.fromBlocks 1 ((-Complex.I) • 1) 1 (Complex.I • 1)
  have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) + 1 = (2 : ℂ) • 1 := by
    ext i j; simp [two_mul]
  have hUU : U * Uinv = 1 := by
    rw [Matrix.mul_smul]
    simp only [U, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_mul, mul_neg, neg_neg, one_smul]
    simp [add_neg_cancel, neg_add_cancel, h2, fromBlocks_smul, smul_smul, fromBlocks_one]
  have hUBU : Uinv * B₀ * U =
      Matrix.diagonal (Sum.elim (fun i ↦ -(d i : ℂ)) (fun i ↦ (d i : ℂ))) := by
    have hBU : B₀ * U = U * Matrix.fromBlocks (-Dc) 0 0 Dc := by
      simp [B₀, U, fromBlocks_multiply, smul_smul]
    have hUinvU : Uinv * U = 1 := by
      rw [Matrix.smul_mul]
      simp only [U, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_smul,
        smul_smul, Complex.I_mul_I, neg_mul, mul_neg, neg_neg, one_smul]
      simp [add_neg_cancel, h2, fromBlocks_smul, smul_smul, fromBlocks_one]
    calc Uinv * B₀ * U = Uinv * (B₀ * U) := by rw [Matrix.mul_assoc]
      _ = (Uinv * U) * Matrix.fromBlocks (-Dc) 0 0 Dc := by rw [hBU, ← Matrix.mul_assoc]
      _ = Matrix.diagonal (Sum.elim (fun i ↦ -(d i : ℂ)) (fun i ↦ (d i : ℂ))) := by
            rw [hUinvU, Matrix.one_mul]
            ext (i | i) (j | j) <;> simp [Dc, diagonal_apply]
  rw [hchar₁, ← charpoly_conj_of_mul_eq_one hUU, hUBU, Matrix.charpoly_diagonal,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, map_neg, sub_neg_eq_add]
  rw [mul_comm, ← Finset.prod_mul_distrib]

/-- **Orthosymplectic Williamson Diagonalization**: a `2n × 2n` real positive definite matrix `A`
commutes with `symplecticJ n` if and only if it is diagonalizable by an orthogonal symplectic
matrix `K ∈ Matrix.symplecticGroup (Fin n) ℝ ∩ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ` to
`williamsonDiag hA.symplecticEigenvalues`. -/
theorem PosDef.commute_symplecticJ_iff_exists_orthosymplectic
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    Commute A (symplecticJ n) ↔
      ∃ K ∈ Matrix.symplecticGroup (Fin n) ℝ,
        K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
          Kᵀ * A * K = williamsonDiag hA.symplecticEigenvalues := by
  constructor
  · intro hcomm
    set V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
    set ω : TauCeti.SymplecticForm V := TauCeti.stdSymplecticForm
    set J₀ : TauCeti.AlmostComplexStructure V :=
      TauCeti.AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n))
    set s : Basis (Fin n ⊕ Fin n) ℝ V := TauCeti.stdSymplecticBasis (Fin n)
    set B : LinearMap.BilinForm ℝ V := Matrix.toBilin s A
    set Q : QuadraticForm ℝ V := ((1 / 2 : ℝ) • B).toQuadraticMap
    have hpolar_Q : ∀ u w : V, QuadraticMap.polar Q u w = B u w :=
      polar_half_toBilin_toQuadraticMap s hA
    have hJ₀_s_inl : ∀ i : Fin n, J₀ (s (Sum.inl i)) = -s (Sum.inr i) := fun i ↦ by
      change TauCeti.AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n))
        (TauCeti.stdSymplecticBasis (Fin n) (Sum.inl i)) =
        -(TauCeti.stdSymplecticBasis (Fin n) (Sum.inr i))
      ext <;> simp
    have hJ₀_s_inr : ∀ i : Fin n, J₀ (s (Sum.inr i)) = s (Sum.inl i) := fun i ↦ by
      change TauCeti.AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n))
        (TauCeti.stdSymplecticBasis (Fin n) (Sum.inr i)) =
        TauCeti.stdSymplecticBasis (Fin n) (Sum.inl i)
      ext <;> simp
    have hω_J₀ : ∀ u w : V, ω (J₀ u) w = -ω u (J₀ w) :=
      J₀.bilinForm_apply_left_eq_neg_apply_right
        ((ω.invariant_iff J₀).mp TauCeti.stdSymplecticForm_invariant_product)
    have hB_J₀ : ∀ u w : V, B (J₀ u) w = -B u (J₀ w) := by
      have hmat : ∀ x y : Fin n ⊕ Fin n, B (J₀ (s x)) (s y) = -B (s x) (J₀ (s y)) := by
        have hAJ : A * symplecticJ n = symplecticJ n * A := hcomm.eq
        have hBs : ∀ x y, B (s x) (s y) = A x y := fun x y ↦ by
          rw [← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]
        have hAJ_inl : ∀ x (j : Fin n), (A * symplecticJ n) x (Sum.inl j) = -A x (Sum.inr j) :=
          fun x j ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, symplecticJ_def,
            Matrix.one_apply]
        have hAJ_inr : ∀ x (j : Fin n), (A * symplecticJ n) x (Sum.inr j) = A x (Sum.inl j) :=
          fun x j ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, symplecticJ_def,
            Matrix.one_apply]
        have hJA_inl : ∀ (i : Fin n) y, (symplecticJ n * A) (Sum.inl i) y = A (Sum.inr i) y :=
          fun i y ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, symplecticJ_def,
            Matrix.one_apply]
        have hJA_inr : ∀ (i : Fin n) y, (symplecticJ n * A) (Sum.inr i) y = -A (Sum.inl i) y :=
          fun i y ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, symplecticJ_def,
            Matrix.one_apply]
        intro x y
        have hentry := congrFun (congrFun hAJ x) y
        rcases x with i | i <;> rcases y with j | j
        · rw [hAJ_inl, hJA_inl] at hentry
          simp only [hJ₀_s_inl, map_neg, LinearMap.neg_apply, hBs]
          linarith
        · rw [hAJ_inr, hJA_inl] at hentry
          simp only [hJ₀_s_inl, hJ₀_s_inr, map_neg, LinearMap.neg_apply, hBs]
          linarith
        · rw [hAJ_inl, hJA_inr] at hentry
          simp only [hJ₀_s_inr, hJ₀_s_inl, map_neg, hBs]
          linarith
        · rw [hAJ_inr, hJA_inr] at hentry
          simp only [hJ₀_s_inr, hBs]
          linarith
      intro u w
      have hl : B.compl₁₂ J₀.toLinearMap LinearMap.id = -B.compl₁₂ LinearMap.id J₀.toLinearMap :=
        s.ext fun x ↦ s.ext fun y ↦ hmat x y
      exact LinearMap.congr_fun₂ hl u w
    have hAJ₀ : TauCeti.IsComplexLinearMap J₀ J₀ (ω.hamiltonianEnd Q) := by
      rw [TauCeti.isComplexLinearMap_iff_apply]
      intro v
      refine sub_eq_zero.mp (ω.nondegenerate.1 _ fun w ↦ ?_)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      change ω (ω.hamiltonianEnd Q (J₀ v)) w = ω (J₀ (ω.hamiltonianEnd Q v)) w
      rw [ω.apply_hamiltonianEnd, hpolar_Q, hB_J₀, ← hpolar_Q, ← ω.apply_hamiltonianEnd,
        ← hω_J₀]
    obtain ⟨b, d, hb, hbJ, hd_pos, hd_mono, hK_symp, hK_A⟩ :=
      exists_williamsonDiag_of_compatible hA J₀ TauCeti.stdSymplecticForm_compatible_product hAJ₀
    set c : Basis (Fin n ⊕ Fin n) ℝ V :=
      b.reindex (TauCeti.SymplecticForm.darbouxIndexEquiv (Fin n))
    set K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := s.toMatrix c
    have hd_eq : hA.symplecticEigenvalues = d :=
      hA.symplecticEigenvalues_eq_of_williamson hK_symp hd_pos hd_mono hK_A
    have hK_orth : K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      rw [mem_orthogonalGroup_iff']
      have hinner_s : ∀ u w : V,
          ⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ = ∑ k : Fin n ⊕ Fin n, s.repr u k * s.repr w k := by
        intro u w
        rw [Fintype.sum_sum_type, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct]
        have hl : ∀ k, s.repr u (Sum.inl k) = u.2 k ∧ s.repr w (Sum.inl k) = w.2 k :=
          fun k ↦ ⟨TauCeti.stdSymplecticBasis_repr_inl u k, TauCeti.stdSymplecticBasis_repr_inl w k⟩
        have hr : ∀ k, s.repr u (Sum.inr k) = u.1 k ∧ s.repr w (Sum.inr k) = w.1 k :=
          fun k ↦ ⟨TauCeti.stdSymplecticBasis_repr_inr u k, TauCeti.stdSymplecticBasis_repr_inr w k⟩
        simp only [dotProduct, star_trivial, fun k ↦ (hl k).1, fun k ↦ (hl k).2,
          fun k ↦ (hr k).1, fun k ↦ (hr k).2]
        rw [add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hmetric : ∀ u w : V,
          ⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ = TauCeti.stdSymplecticForm u (J₀ w) := fun u w ↦ by
        simp [J₀, TauCeti.AlmostComplexStructure.product, TauCeti.stdSymplecticForm_apply]
      ext x y
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hxy : (∑ k : Fin n ⊕ Fin n, Kᵀ x k * K k y) =
          ⟪(c x).1, (c y).1⟫_ℝ + ⟪(c x).2, (c y).2⟫_ℝ := by
        rw [hinner_s]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [K, Basis.toMatrix_apply]
      rw [hxy, hmetric]
      rcases x with i | i <;> rcases y with j | j <;>
        simp only [c, Basis.reindex_apply, TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl,
          TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr]
      · rw [hbJ j, J₀.apply_apply, map_neg]
        change -TauCeti.stdSymplecticForm (b (i, 1)) (b (j, 0)) = _
        rw [hb.apply_snd_fst, apply_ite Neg.neg, neg_neg, neg_zero]
        simp [Sum.inl.injEq]
      · rw [← hbJ j]
        change TauCeti.stdSymplecticForm (b (i, 1)) (b (j, 1)) = _
        rw [hb.apply_snd_snd]; simp
      · rw [hbJ j, J₀.apply_apply, map_neg]
        change -TauCeti.stdSymplecticForm (b (i, 0)) (b (j, 0)) = _
        rw [hb.apply_fst_fst, neg_zero]; simp
      · rw [← hbJ j]
        change TauCeti.stdSymplecticForm (b (i, 0)) (b (j, 1)) = _
        rw [hb.apply_fst_snd]
        simp [Sum.inr.injEq]
    exact ⟨K, hK_symp, hK_orth, hd_eq ▸ hK_A⟩
  · rintro ⟨K, hK_symp, hK_orth, hK_A⟩
    have hcommK : Commute K (symplecticJ n) :=
      commute_symplecticJ_of_mem_symplecticGroup_of_mem_orthogonalGroup hK_symp hK_orth
    have hKT_symp : Kᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ := SymplecticGroup.transpose_mem hK_symp
    have hKT_orth : Kᵀ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' (A := K)).mp hK_orth
    have hcommKT : Commute Kᵀ (symplecticJ n) :=
      commute_symplecticJ_of_mem_symplecticGroup_of_mem_orthogonalGroup hKT_symp hKT_orth
    have hKKt : K * Kᵀ = 1 := (mem_orthogonalGroup_iff (A := K)).mp hK_orth
    have hA_eq : A = K * williamsonDiag hA.symplecticEigenvalues * Kᵀ := by
      rw [← hK_A]
      calc A = (K * Kᵀ) * A * (K * Kᵀ) := by rw [hKKt, Matrix.one_mul, Matrix.mul_one]
        _ = K * (Kᵀ * A * K) * Kᵀ := by simp only [Matrix.mul_assoc]
    rw [hA_eq]
    exact (hcommK.mul_left (commute_williamsonDiag_symplecticJ _)).mul_left hcommKT

/-- **Symplectic trace lower bound**: for every `2n × 2n` real positive definite matrix `A`,
`2 * ∑ i, hA.symplecticEigenvalues i ≤ A.trace`. -/
theorem PosDef.two_mul_sum_symplecticEigenvalues_le_trace
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    2 * ∑ i, hA.symplecticEigenvalues i ≤ A.trace := by
  set W := hA.williamsonMatrix
  set d := hA.symplecticEigenvalues
  have hW : W ∈ Matrix.symplecticGroup (Fin n) ℝ := hA.williamsonMatrix_mem_symplecticGroup
  set S := (W⁻¹)ᵀ
  have hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    SymplecticGroup.transpose_mem (inv_mem_symplecticGroup hW)
  have huW : IsUnit W.det := isUnit_det_of_mem_symplecticGroup hW
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W huW
  have hA_eq : A = S * williamsonDiag d * Sᵀ := by
    simp only [S, transpose_transpose]
    calc A = (W * W⁻¹)ᵀ * A * (W * W⁻¹) := by
          rw [hWW, transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (W⁻¹)ᵀ * (Wᵀ * A * W) * W⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (W⁻¹)ᵀ * williamsonDiag d * W⁻¹ := by rw [hA.transpose_williamsonMatrix_mul_mul]
  have htr : A.trace = ∑ i : Fin n,
      d i * ((Sᵀ * S) (Sum.inl i) (Sum.inl i) + (Sᵀ * S) (Sum.inr i) (Sum.inr i)) := by
    have htr_diag : ∀ G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (G * diagonal (Sum.elim d d)).trace =
          ∑ i : Fin n, d i * (G (Sum.inl i) (Sum.inl i) + G (Sum.inr i) (Sum.inr i)) :=
      fun G ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hA_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, williamsonDiag_eq_diagonal_sumElim,
      htr_diag]
  have hS_symp : Sᵀ * symplecticJ n * S = symplecticJ n :=
    mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hS
  have hJS : (symplecticJ n * S)ᵀ * (symplecticJ n * S) = Sᵀ * S := by
    rw [transpose_mul, symplecticJ_transpose]
    calc Sᵀ * -symplecticJ n * (symplecticJ n * S)
        = Sᵀ * (-(symplecticJ n * symplecticJ n)) * S := by noncomm_ring
      _ = Sᵀ * S := by rw [symplecticJ_mul_symplecticJ, neg_neg, Matrix.mul_one]
  have hdiag_ge : ∀ i : Fin n,
      2 ≤ (Sᵀ * S) (Sum.inl i) (Sum.inl i) + (Sᵀ * S) (Sum.inr i) (Sum.inr i) := fun i ↦ by
    set u : Fin n ⊕ Fin n → ℝ := fun k ↦ S k (Sum.inl i)
    set v : Fin n ⊕ Fin n → ℝ := fun k ↦ (symplecticJ n * S) k (Sum.inr i)
    have hsq_nonneg : 0 ≤ ∑ k : Fin n ⊕ Fin n, (u k - v k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hu_sum : (∑ k, u k ^ 2) = (Sᵀ * S) (Sum.inl i) (Sum.inl i) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [u, sq]
    have hv_sum :
        (∑ k, v k ^ 2) = ((symplecticJ n * S)ᵀ * (symplecticJ n * S)) (Sum.inr i) (Sum.inr i) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [v, sq]
    have huv_sum : (∑ k, u k * v k) = (Sᵀ * (symplecticJ n * S)) (Sum.inl i) (Sum.inr i) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [u, v]
    have hexp : (∑ k : Fin n ⊕ Fin n, (u k - v k) ^ 2) =
        (∑ k, u k ^ 2) - 2 * (∑ k, u k * v k) + (∑ k, v k ^ 2) := by
      have hpt : ∀ k, (u k - v k) ^ 2 = u k ^ 2 - 2 * (u k * v k) + v k ^ 2 := fun k ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : (Sᵀ * (symplecticJ n * S)) (Sum.inl i) (Sum.inr i) = 1 := by
      rw [← Matrix.mul_assoc, hS_symp]
      simp [symplecticJ_def]
    rw [hexp, hu_sum, hv_sum, huv_sum, hcross, hJS] at hsq_nonneg
    linarith
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc 2 * d i = d i * 2 := mul_comm 2 (d i)
    _ ≤ d i * ((Sᵀ * S) (Sum.inl i) (Sum.inl i) + (Sᵀ * S) (Sum.inr i) (Sum.inr i)) :=
        mul_le_mul_of_nonneg_left (hdiag_ge i) (hA.symplecticEigenvalues_nonneg i)

/-- **Ky Fan symplectic trace lower bound**: for every `2n × 2n` real positive definite matrix `A`
and every `M ∈ Matrix.symplecticGroup (Fin n) ℝ`,
`2 * ∑ i, hA.symplecticEigenvalues i ≤ (Mᵀ * A * M).trace`. -/
theorem PosDef.two_mul_sum_symplecticEigenvalues_le_trace_transpose_mul_mul
    {A M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    2 * ∑ i, hA.symplecticEigenvalues i ≤ (Mᵀ * A * M).trace := by
  have hMAM := hA.transpose_mul_mul_of_mem_symplecticGroup hM
  rw [← hA.symplecticEigenvalues_transpose_mul_mul hM hMAM]
  exact hMAM.two_mul_sum_symplecticEigenvalues_le_trace

end SpectralIdentities

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Explicit `4 × 4` (`Fin 2 ⊕ Fin 2`) non-diagonal positive definite real matrix `A` that does
not commute with `symplecticJ 2`, has distinct symplectic eigenvalues `1` and `2`, and satisfies
the strict symplectic trace inequality `2 * ∑ i, d_i(A) = 6 < 9 = A.trace`. -/
theorem exists_nondiag_not_commute_symplecticJ_fin_two :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hA : A.PosDef),
      ¬ A.IsDiag ∧ ¬ Commute A (symplecticJ 2) ∧
        hA.symplecticEigenvalues 0 = 1 ∧ hA.symplecticEigenvalues 1 = 2 ∧
        2 * ∑ i, hA.symplecticEigenvalues i < A.trace := by
  let d₀ : Fin 2 → ℝ := ![1, 2]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal d₀
  let M₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 1 0 1
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks D D D ((2 : ℝ) • D)
  have hM₀ : M₀ ∈ Matrix.symplecticGroup (Fin 2) ℝ :=
    SymplecticGroup.fromBlocks_upper_mem_iff.mpr transpose_one
  have hd₀_pos : ∀ i : Fin 2, 0 < d₀ i := by
    intro i; fin_cases i <;> simp [d₀]
  have hd₀_mono : Monotone d₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d₀]
  have hW : (williamsonDiag d₀).PosDef := posDef_williamsonDiag_iff.mpr hd₀_pos
  have hA_eq : A = M₀ᵀ * williamsonDiag d₀ * M₀ := by
    dsimp only [A, M₀]
    rw [williamsonDiag_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [D, two_smul, diagonal_add]
  have hA : A.PosDef := by
    rw [hA_eq]
    exact hW.transpose_mul_mul_of_mem_symplecticGroup hM₀
  have hA_eigs : hA.symplecticEigenvalues = d₀ := by
    have hMAM : (M₀ᵀ * williamsonDiag d₀ * M₀).PosDef :=
      hW.transpose_mul_mul_of_mem_symplecticGroup hM₀
    rw [PosDef.symplecticEigenvalues_congr hA_eq hA hMAM,
      hW.symplecticEigenvalues_transpose_mul_mul hM₀ hMAM,
      hW.symplecticEigenvalues_williamsonDiag_of_monotone hd₀_mono]
  refine ⟨A, hA, ?_, ?_, ?_, ?_, ?_⟩
  · intro hdiag
    have h0 := hdiag (show (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0 by simp)
    simp [A, D, d₀] at h0
  · intro hcomm
    have h00 := congrFun (congrFun hcomm.eq (Sum.inl 0)) (Sum.inl 0)
    dsimp only [A] at h00
    rw [symplecticJ_def, fromBlocks_multiply, fromBlocks_multiply] at h00
    simp [D, d₀] at h00
    norm_num at h00
  · rw [hA_eigs]; rfl
  · rw [hA_eigs]; rfl
  · rw [hA_eigs]
    have htr : A.trace = 9 := by
      simp [A, D, d₀, Fin.sum_univ_two]
      norm_num
    rw [htr, Fin.sum_univ_two]
    simp [d₀]
    norm_num

end Witnesses

end Matrix

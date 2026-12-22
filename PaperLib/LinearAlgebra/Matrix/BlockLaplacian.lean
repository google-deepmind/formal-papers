/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Block-Scalar Diagonal Matrices and Block-Weighted Graph Laplacians

This module develops scalar block-diagonal matrices `Matrix.blockDiagScalar`, blockwise summation
matrices `Matrix.blockRowOnes`, and matrix-weighted graph Laplacians
`Matrix.blockWeightedLaplacian` on product index types `ι × κ`:

1. `Matrix.blockDiagScalar`: $\mathrm{diag}(w_i I_\kappa)_{i \in \iota} = \mathrm{diag}(w)
   \otimes I_\kappa$, algebra, determinant $\prod_i w_i^{|\kappa|}$, invertibility, and positive
   (semi)definiteness; `Matrix.blockRowOnes` ($\mathbf{1}_\iota^{\mathsf{T}} \otimes I_\kappa$)
   characterizes vanishing blockwise row/column sums.
2. `Matrix.blockWeightedLaplacian K` for `K : Matrix ι ι (Matrix κ κ R)`: diagonal blocks
   $\sum_{k \neq i} K_{ik}$, off-diagonal blocks $-K_{ij}$ ($i \neq j$), Kronecker form
   $L(W) \otimes B$, reindexing, and symmetry / Hermitianness characterizations.
3. Unconditional row-sum vanishing, difference-form action $(L(K)x)_i = \sum_j K_{ij}(x_i - x_j)$,
   symmetry-induced column-sum vanishing, pairwise kernel membership, and weighted
   inverse-congruence conservation for $W^{-1} M W^{-1}$.
4. Unordered and ordered Dirichlet bilinear identities, positive semidefiniteness for arbitrary
   (possibly infinite) fibers `κ`, congruence stability, dissipation inequalities, and connected
   positive-definite kernel rigidity.
5. `EuclideanSpace` operator lifting (`LinearMap.IsPositive` and symmetry for
   `Matrix.toEuclideanLin`), plus concrete `Fin 2 × Fin 2` positive and sharpness witnesses.

## Main declarations

* `Matrix.blockDiagScalar`, `Matrix.blockRowOnes`, `Matrix.blockWeightedLaplacian`
* `Matrix.det_blockDiagScalar`, `Matrix.isUnit_blockDiagScalar_iff`, `Matrix.inv_blockDiagScalar`,
  `Matrix.posSemidef_blockDiagScalar_iff`, `Matrix.posDef_blockDiagScalar_iff`
* `Matrix.blockWeightedLaplacian_kronecker`, `Matrix.isSymm_blockWeightedLaplacian_iff`,
  `Matrix.isHermitian_blockWeightedLaplacian_iff`,
  `Matrix.blockWeightedLaplacian_mulVec_apply`,
  `Matrix.blockRowOnes_mul_blockWeightedLaplacian`,
  `Matrix.dotProduct_blockDiagScalar_mulVec_inv_conj_eq_zero`,
  `Matrix.sum_mul_inv_blockDiagScalar_conj_mulVec`
* `Matrix.star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt`,
  `Matrix.posSemidef_blockWeightedLaplacian`,
  `Matrix.posSemidef_inv_blockDiagScalar_conj_blockWeightedLaplacian`,
  `Matrix.posSemidef_blockWeightedLaplacian_smul`,
  `Matrix.blockWeightedLaplacian_mulVec_eq_zero_iff_const_of_connected`
* `Matrix.inner_toEuclideanLin_blockDiagScalar`,
  `Matrix.inner_toEuclideanLin_blockDiagScalar_real`,
  `Matrix.isPositive_toEuclideanLin_blockDiagScalar_iff`,
  `Matrix.isPositive_toEuclideanLin_blockWeightedLaplacian`,
  `Matrix.inner_toEuclideanLin_blockWeightedLaplacian_eq_sum_lt`,
  `Matrix.inner_toEuclideanLin_neg_inv_blockDiagScalar_conj_nonpos`,
  `Matrix.toEuclideanLin_blockWeightedLaplacian_eq_zero_iff_const_of_connected`

## References

* Jingwei Hu, Samuel Q. Van Fleet, Andy T. S. Wan, *Fully discrete energy-dissipative and
  conservative discrete gradient particle methods for a class of continuity equations*,
  arXiv:2407.00533 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Matrix

/-! ### 1. Scalar Block-Diagonal Matrices and Block-Row Sums -/

section BlockDiagScalar

variable {ι κ R : Type*}

/-- The block-diagonal scalar matrix `diag(w i • 1) : Matrix (ι × κ) (ι × κ) R`, placing the
scalar multiple `w i • 1` on each `κ × κ` diagonal block. -/
def blockDiagScalar (κ : Type*) [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R) :
    Matrix (ι × κ) (ι × κ) R :=
  diagonal fun p : ι × κ ↦ w p.1

/-- Definitional expansion of `Matrix.blockDiagScalar`. -/
theorem blockDiagScalar_def (κ : Type*) [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R) :
    blockDiagScalar κ w = diagonal fun p : ι × κ ↦ w p.1 := rfl

/-- Entrywise formula for `Matrix.blockDiagScalar`. -/
theorem blockDiagScalar_apply [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R)
    (p q : ι × κ) : blockDiagScalar κ w p q = if p = q then w p.1 else 0 := rfl

@[simp, grind =]
theorem blockDiagScalar_apply_self [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R)
    (p : ι × κ) : blockDiagScalar κ w p p = w p.1 := by simp [blockDiagScalar_def]

@[simp, grind =]
theorem blockDiagScalar_apply_ne [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R)
    {p q : ι × κ} (h : p ≠ q) : blockDiagScalar κ w p q = 0 := by simp [blockDiagScalar_def, h]

/-- Kronecker-product identification `Matrix.blockDiagScalar κ w = diagonal w ⊗ₖ 1`. -/
theorem blockDiagScalar_eq_diagonal_kronecker_one [DecidableEq ι] [DecidableEq κ]
    [MulZeroOneClass R] (w : ι → R) : blockDiagScalar κ w = diagonal w ⊗ₖ (1 : Matrix κ κ R) := by
  rw [blockDiagScalar_def, ← diagonal_one, diagonal_kronecker_diagonal]; simp

@[simp] theorem blockDiagScalar_zero [DecidableEq ι] [DecidableEq κ] [Zero R] :
    blockDiagScalar κ (0 : ι → R) = 0 := by simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_one [DecidableEq ι] [DecidableEq κ] [Zero R] [One R] :
    blockDiagScalar κ (1 : ι → R) = 1 := by simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_add [DecidableEq ι] [DecidableEq κ] [AddZeroClass R]
    (w₁ w₂ : ι → R) :
    blockDiagScalar κ (w₁ + w₂) = blockDiagScalar κ w₁ + blockDiagScalar κ w₂ := by
  simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_sub [DecidableEq ι] [DecidableEq κ] [SubNegZeroMonoid R]
    (w₁ w₂ : ι → R) :
    blockDiagScalar κ (w₁ - w₂) = blockDiagScalar κ w₁ - blockDiagScalar κ w₂ := by
  simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_neg [DecidableEq ι] [DecidableEq κ] [NegZeroClass R] (w : ι → R) :
    blockDiagScalar κ (-w) = -blockDiagScalar κ w := by simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_smul {α : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    [SMulZeroClass α R] (c : α) (w : ι → R) :
    blockDiagScalar κ (c • w) = c • blockDiagScalar κ w := by
  ext p q; by_cases h : p = q <;> simp [blockDiagScalar_def, h]

@[simp] theorem blockDiagScalar_transpose [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R) :
    (blockDiagScalar κ w)ᵀ = blockDiagScalar κ w := by simp [blockDiagScalar_def]

@[simp] theorem blockDiagScalar_conjTranspose [DecidableEq ι] [DecidableEq κ] [AddMonoid R]
    [StarAddMonoid R] (w : ι → R) : (blockDiagScalar κ w)ᴴ = blockDiagScalar κ (star w) := by
  simp [blockDiagScalar_def]

/-- Every scalar block-diagonal matrix is symmetric. -/
theorem isSymm_blockDiagScalar [DecidableEq ι] [DecidableEq κ] [Zero R] (w : ι → R) :
    (blockDiagScalar κ w).IsSymm := blockDiagScalar_transpose w

/-- A scalar block-diagonal matrix is Hermitian iff `κ` is empty or every `w i` is self-adjoint. -/
theorem isHermitian_blockDiagScalar_iff [DecidableEq ι] [DecidableEq κ] [AddMonoid R]
    [StarAddMonoid R] (w : ι → R) :
    (blockDiagScalar κ w).IsHermitian ↔ IsEmpty κ ∨ ∀ i : ι, IsSelfAdjoint (w i) := by
  rw [blockDiagScalar_def, isHermitian_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h p ↦ h.elim (fun _ ↦ isEmptyElim p.2) (fun hw ↦ hw p.1)⟩
  by_cases hκ : IsEmpty κ
  · exact Or.inl hκ
  · obtain ⟨a⟩ := not_isEmpty_iff.mp hκ; exact Or.inr fun i ↦ h (i, a)

/-- Over a trivial-star additive monoid, every scalar block-diagonal matrix is Hermitian. -/
theorem isHermitian_blockDiagScalar [DecidableEq ι] [DecidableEq κ] [AddMonoid R]
    [StarAddMonoid R] [TrivialStar R] (w : ι → R) : (blockDiagScalar κ w).IsHermitian :=
  (isHermitian_blockDiagScalar_iff w).mpr (Or.inr fun _ ↦ isSelfAdjoint_iff.mpr (star_trivial _))

@[simp] theorem blockDiagScalar_mul_blockDiagScalar [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (w₁ w₂ : ι → R) :
    blockDiagScalar κ w₁ * blockDiagScalar κ w₂ = blockDiagScalar κ (w₁ * w₂) := by
  simp [blockDiagScalar_def]

@[simp, grind =] theorem blockDiagScalar_mulVec_apply [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (w : ι → R) (x : ι × κ → R) (p : ι × κ) :
    (blockDiagScalar κ w *ᵥ x) p = w p.1 * x p := by rw [blockDiagScalar_def, mulVec_diagonal]

@[simp, grind =] theorem vecMul_blockDiagScalar_apply [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (x : ι × κ → R) (w : ι → R) (p : ι × κ) :
    (x ᵥ* blockDiagScalar κ w) p = x p * w p.1 := by rw [blockDiagScalar_def, vecMul_diagonal]

/-- Left multiplication by `Matrix.blockDiagScalar κ w` scales each row block `(i, a)` by `w i`.
-/
theorem blockDiagScalar_mul_apply {β : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (w : ι → R) (M : Matrix (ι × κ) β R)
    (p : ι × κ) (q : β) : (blockDiagScalar κ w * M) p q = w p.1 * M p q := by
  rw [blockDiagScalar_def, diagonal_mul]

/-- Right multiplication by `Matrix.blockDiagScalar κ w` scales each column block `(j, b)` by
`w j`. -/
theorem mul_blockDiagScalar_apply {α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] (M : Matrix α (ι × κ) R) (w : ι → R)
    (p : α) (q : ι × κ) : (M * blockDiagScalar κ w) p q = M p q * w q.1 := by
  rw [blockDiagScalar_def, mul_diagonal]

/-- Blockwise decomposition of the quadratic form of `Matrix.blockDiagScalar κ w`. -/
theorem star_dotProduct_blockDiagScalar_mulVec [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R] [Star R] (w : ι → R) (x : ι × κ → R) :
    star x ⬝ᵥ (blockDiagScalar κ w *ᵥ x) =
      ∑ i : ι, ∑ a : κ, star (x (i, a)) * (w i * x (i, a)) := by
  simp [dotProduct, Fintype.sum_prod_type]

/-- Determinant of `Matrix.blockDiagScalar κ w`: `∏ i : ι, w i ^ Fintype.card κ`. -/
theorem det_blockDiagScalar [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]
    (w : ι → R) : (blockDiagScalar κ w).det = ∏ i : ι, w i ^ Fintype.card κ := by
  rw [blockDiagScalar_def, det_diagonal, Fintype.prod_prod_type]; simp [Finset.prod_const]

/-- Invertibility criterion for `Matrix.blockDiagScalar κ w`. -/
theorem isUnit_blockDiagScalar_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing R] (w : ι → R) :
    IsUnit (blockDiagScalar κ w) ↔ IsEmpty κ ∨ ∀ i : ι, IsUnit (w i) := by
  rw [isUnit_iff_isUnit_det, det_blockDiagScalar, IsUnit.prod_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hκ : IsEmpty κ
    · exact Or.inl hκ
    · exact Or.inr fun i ↦ (isUnit_pow_iff (Fintype.card_pos_iff.mpr
        (not_isEmpty_iff.mp hκ)).ne').mp (h i (Finset.mem_univ i))
  · rintro (hκ | hw) i _; · simp [Fintype.card_eq_zero]
    · exact (hw i).pow _

/-- Explicit inverse of `Matrix.blockDiagScalar κ w` over a commutative ring when every block
weight `w i` is a unit. -/
theorem inv_blockDiagScalar_of_forall_isUnit [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [CommRing R] {w : ι → R} (hw : ∀ i : ι, IsUnit (w i)) :
    (blockDiagScalar κ w)⁻¹ = blockDiagScalar κ fun i ↦ (((hw i).unit⁻¹ : Rˣ) : R) := by
  apply inv_eq_right_inv; rw [blockDiagScalar_mul_blockDiagScalar]
  convert blockDiagScalar_one (ι := ι) (κ := κ) (R := R) using 2
  ext i; rw [Pi.mul_apply, Pi.one_apply, (hw i).mul_val_inv]

/-- Explicit inverse of `Matrix.blockDiagScalar κ w` over a field when every block weight `w i` is
nonzero. -/
theorem inv_blockDiagScalar {K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Field K] {w : ι → K} (hw : ∀ i : ι, w i ≠ 0) :
    (blockDiagScalar κ w)⁻¹ = blockDiagScalar κ w⁻¹ := by
  apply inv_eq_right_inv; rw [blockDiagScalar_mul_blockDiagScalar]
  convert blockDiagScalar_one (ι := ι) (κ := κ) (R := K) using 2
  ext i; exact mul_inv_cancel₀ (hw i)

/-- Positive semidefiniteness criterion for `Matrix.blockDiagScalar κ w`. -/
theorem posSemidef_blockDiagScalar_iff [DecidableEq ι] [DecidableEq κ] [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (w : ι → R) :
    (blockDiagScalar κ w).PosSemidef ↔ IsEmpty κ ∨ ∀ i : ι, 0 ≤ w i := by
  rw [blockDiagScalar_def, posSemidef_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h p ↦ h.elim (fun _ ↦ isEmptyElim p.2) (fun hw ↦ hw p.1)⟩
  by_cases hκ : IsEmpty κ
  · exact Or.inl hκ
  · obtain ⟨a⟩ := not_isEmpty_iff.mp hκ; exact Or.inr fun i ↦ h (i, a)

/-- Positive definiteness criterion for `Matrix.blockDiagScalar κ w`. -/
theorem posDef_blockDiagScalar_iff [DecidableEq ι] [DecidableEq κ] [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [NoZeroDivisors R] [Nontrivial R] (w : ι → R) :
    (blockDiagScalar κ w).PosDef ↔ IsEmpty κ ∨ ∀ i : ι, 0 < w i := by
  rw [blockDiagScalar_def, posDef_diagonal_iff]
  refine ⟨fun h ↦ ?_, fun h p ↦ h.elim (fun _ ↦ isEmptyElim p.2) (fun hw ↦ hw p.1)⟩
  by_cases hκ : IsEmpty κ
  · exact Or.inl hκ
  · obtain ⟨a⟩ := not_isEmpty_iff.mp hκ; exact Or.inr fun i ↦ h (i, a)

/-- The block-row summation matrix `𝟏_ιᵀ ⊗ I_κ : Matrix κ (ι × κ) R`, sending a block vector
`x : ι × κ → R` to its fiberwise sum `fun a ↦ ∑ i : ι, x (i, a)`. -/
def blockRowOnes (ι κ R : Type*) [DecidableEq κ] [Zero R] [One R] : Matrix κ (ι × κ) R :=
  of fun a p ↦ if a = p.2 then 1 else 0

/-- Definitional expansion of `Matrix.blockRowOnes`. -/
theorem blockRowOnes_def (ι κ R : Type*) [DecidableEq κ] [Zero R] [One R] :
    blockRowOnes ι κ R = of fun a p ↦ if a = p.2 then 1 else 0 := rfl

@[simp, grind =] theorem blockRowOnes_apply [DecidableEq κ] [Zero R] [One R] (a : κ) (p : ι × κ) :
    blockRowOnes ι κ R a p = if a = p.2 then 1 else 0 := rfl

@[simp, grind =] theorem blockRowOnes_mulVec_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (x : ι × κ → R) (a : κ) :
    (blockRowOnes ι κ R *ᵥ x) a = ∑ i : ι, x (i, a) := by
  simp only [mulVec, dotProduct, blockRowOnes_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

@[simp, grind =] theorem blockRowOnes_transpose_mulVec_apply [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (c : κ → R) (p : ι × κ) :
    ((blockRowOnes ι κ R)ᵀ *ᵥ c) p = c p.2 := by simp [mulVec, dotProduct]

/-- Multiplying `Matrix.blockRowOnes` on the right by `Matrix.blockDiagScalar κ w` yields the
weighted blockwise sum `fun a ↦ ∑ i : ι, w i * x (i, a)`. -/
theorem blockRowOnes_mul_blockDiagScalar_mulVec_apply [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Semiring R] (w : ι → R) (x : ι × κ → R) (a : κ) :
    ((blockRowOnes ι κ R * blockDiagScalar κ w) *ᵥ x) a = ∑ i : ι, w i * x (i, a) := by
  rw [← mulVec_mulVec, blockRowOnes_mulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ blockDiagScalar_mulVec_apply w x (i, a)

/-- `blockRowOnes ι κ R * M = 0` characterizes vanishing of all blockwise column sums of `M`. -/
theorem blockRowOnes_mul_eq_zero_iff {β : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (M : Matrix (ι × κ) β R) :
    blockRowOnes ι κ R * M = 0 ↔ ∀ (q : β) (a : κ), ∑ i : ι, M (i, a) q = 0 := by
  rw [← Matrix.ext_iff]
  exact ⟨fun h q a ↦ by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using h a q,
    fun h a q ↦ by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using h q a⟩

/-- `M * (blockRowOnes ι κ R)ᵀ = 0` characterizes vanishing of all blockwise row sums of `M`. -/
theorem mul_blockRowOnes_transpose_eq_zero_iff {α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NonAssocSemiring R] (M : Matrix α (ι × κ) R) :
    M * (blockRowOnes ι κ R)ᵀ = 0 ↔ ∀ (p : α) (b : κ), ∑ j : ι, M p (j, b) = 0 := by
  rw [← Matrix.ext_iff]
  exact ⟨fun h p b ↦ by simpa [Matrix.mul_apply, Fintype.sum_prod_type, eq_comm] using h p b,
    fun h p b ↦ by simpa [Matrix.mul_apply, Fintype.sum_prod_type, eq_comm] using h p b⟩

end BlockDiagScalar

/-! ### 2. Block-Weighted Graph Laplacians -/

section BlockWeightedLaplacianDef

variable {ι κ R : Type*}

/-- The block-weighted graph Laplacian associated to an edge-block kernel
`K : Matrix ι ι (Matrix κ κ R)`, having `(i, i)`-th diagonal block `∑ k ∈ univ.erase i, K i k`
and `(i, j)`-th off-diagonal block `-K i j` (`i ≠ j`). -/
def blockWeightedLaplacian [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) : Matrix (ι × κ) (ι × κ) R :=
  comp ι ι κ κ R <| of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, K i k else -K i j

/-- Definitional expansion of `Matrix.blockWeightedLaplacian`. -/
theorem blockWeightedLaplacian_def [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) :
    K.blockWeightedLaplacian =
      comp ι ι κ κ R (of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, K i k else -K i j) :=
  rfl

/-- Entrywise formula for `Matrix.blockWeightedLaplacian`. -/
theorem blockWeightedLaplacian_apply [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) (p q : ι × κ) :
    K.blockWeightedLaplacian p q =
      (if p.1 = q.1 then ∑ k ∈ Finset.univ.erase p.1, K p.1 k else -K p.1 q.1) p.2 q.2 := rfl

@[simp, grind =] theorem blockWeightedLaplacian_apply_diag [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] (K : Matrix ι ι (Matrix κ κ R)) (i : ι) (a b : κ) :
    K.blockWeightedLaplacian (i, a) (i, b) = ∑ k ∈ Finset.univ.erase i, K i k a b := by
  simp [blockWeightedLaplacian_apply, Matrix.sum_apply]

@[simp, grind =] theorem blockWeightedLaplacian_apply_offDiag [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] (K : Matrix ι ι (Matrix κ κ R)) {i j : ι} (hij : i ≠ j) (a b : κ) :
    K.blockWeightedLaplacian (i, a) (j, b) = -(K i j a b) := by
  simp [blockWeightedLaplacian_apply, hij]

/-- Diagonal block expression `(∑ k, K i k a b) - K i i a b` for
`Matrix.blockWeightedLaplacian`. -/
theorem blockWeightedLaplacian_apply_diag_sub [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) (i : ι) (a b : κ) :
    K.blockWeightedLaplacian (i, a) (i, b) = (∑ k : ι, K i k a b) - K i i a b := by
  rw [blockWeightedLaplacian_apply_diag, ← Finset.add_sum_erase Finset.univ (fun k ↦ K i k a b)
    (Finset.mem_univ i), add_sub_cancel_left]

/-- `Matrix.blockWeightedLaplacian K` depends only on the off-diagonal blocks `K i j` (`i ≠ j`). -/
theorem blockWeightedLaplacian_eq_of_offDiag [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    {K₁ K₂ : Matrix ι ι (Matrix κ κ R)} (h : ∀ i j : ι, i ≠ j → K₁ i j = K₂ i j) :
    K₁.blockWeightedLaplacian = K₂.blockWeightedLaplacian := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp only [blockWeightedLaplacian_apply_diag]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [h i k (Finset.ne_of_mem_erase hk).symm]
  · simp [hij, h i j hij]

@[simp] theorem blockWeightedLaplacian_zero [Fintype ι] [DecidableEq ι] [AddCommGroup R] :
    (0 : Matrix ι ι (Matrix κ κ R)).blockWeightedLaplacian = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]

@[simp] theorem blockWeightedLaplacian_add [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K₁ K₂ : Matrix ι ι (Matrix κ κ R)) :
    (K₁ + K₂).blockWeightedLaplacian = K₁.blockWeightedLaplacian + K₂.blockWeightedLaplacian := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij, Finset.sum_add_distrib, add_comm]

@[simp] theorem blockWeightedLaplacian_neg [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) : (-K).blockWeightedLaplacian = -K.blockWeightedLaplacian := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij, Finset.sum_neg_distrib]

@[simp] theorem blockWeightedLaplacian_sub [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K₁ K₂ : Matrix ι ι (Matrix κ κ R)) :
    (K₁ - K₂).blockWeightedLaplacian = K₁.blockWeightedLaplacian - K₂.blockWeightedLaplacian := by
  rw [sub_eq_add_neg, blockWeightedLaplacian_add, blockWeightedLaplacian_neg, ← sub_eq_add_neg]

@[simp] theorem blockWeightedLaplacian_smul {α : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] [DistribSMul α R] (c : α) (K : Matrix ι ι (Matrix κ κ R)) :
    (c • K).blockWeightedLaplacian = c • K.blockWeightedLaplacian := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij
    rw [blockWeightedLaplacian_apply_diag, Matrix.smul_apply, blockWeightedLaplacian_apply_diag,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · simp [hij]

/-- Kronecker-product specialization: when each edge kernel is `W i j • B`, the block-weighted
Laplacian factors as the scalar out-Laplacian of `W` Kronecker-multiplied by `B`. -/
theorem blockWeightedLaplacian_kronecker [Fintype ι] [DecidableEq ι] [Ring R]
    (W : Matrix ι ι R) (B : Matrix κ κ R) :
    (of fun i j ↦ W i j • B).blockWeightedLaplacian =
      (of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, W i k else -W i j) ⊗ₖ B := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; rw [blockWeightedLaplacian_apply_diag, kronecker_apply, of_apply]
    simp only [↓reduceIte, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · simp [hij]

/-- Principal reindexing equivalence for `Matrix.blockWeightedLaplacian`. -/
theorem blockWeightedLaplacian_submatrix_equiv {ι' κ' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] [AddCommGroup R] (K : Matrix ι ι (Matrix κ κ R))
    (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (of fun i j ↦ (K (e i) (e j)).submatrix f f).blockWeightedLaplacian =
      K.blockWeightedLaplacian.submatrix (e.prodCongr f) (e.prodCongr f) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; simp only [blockWeightedLaplacian_apply_diag, of_apply, submatrix_apply,
      Equiv.prodCongr_apply, Prod.map_apply]
    exact Finset.sum_bij (fun k _ ↦ e k)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hk) (e.injective h),
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hk) (by simpa using congrArg e h),
          Finset.mem_univ _⟩, e.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  · simp [hij, e.injective.ne hij]

/-- Exact characterization of symmetry of `Matrix.blockWeightedLaplacian`. -/
theorem isSymm_blockWeightedLaplacian_iff [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (K : Matrix ι ι (Matrix κ κ R)) :
    K.blockWeightedLaplacian.IsSymm ↔
      (∀ i : ι, (∑ k ∈ Finset.univ.erase i, K i k).IsSymm) ∧
        ∀ i j : ι, i ≠ j → (K j i)ᵀ = K i j := by
  refine ⟨fun h ↦ ⟨fun i ↦ IsSymm.ext fun a b ↦ ?_, fun i j hij ↦ ext fun a b ↦ ?_⟩,
    fun ⟨hdiag, hoff⟩ ↦ IsSymm.ext fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_⟩
  · simpa [Matrix.sum_apply, blockWeightedLaplacian_apply_diag] using h.apply (i, a) (i, b)
  · have h' := h.apply (i, a) (j, b)
    rw [blockWeightedLaplacian_apply_offDiag K hij.symm,
      blockWeightedLaplacian_apply_offDiag K hij] at h'
    exact neg_inj.mp h'
  · by_cases hij : i = j
    · subst hij
      simpa [blockWeightedLaplacian_apply_diag, Matrix.sum_apply] using (hdiag i).apply a b
    · rw [blockWeightedLaplacian_apply_offDiag K (Ne.symm hij),
        blockWeightedLaplacian_apply_offDiag K hij]
      exact congrArg (fun M : Matrix κ κ R ↦ -M a b) (hoff i j hij)

/-- Sufficient condition for symmetry of `Matrix.blockWeightedLaplacian`. -/
theorem isSymm_blockWeightedLaplacian [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hsym : ∀ i j : ι, i ≠ j → (K i j).IsSymm) : K.blockWeightedLaplacian.IsSymm := by
  refine IsSymm.ext fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [blockWeightedLaplacian_apply_diag]
    exact Finset.sum_congr rfl fun k hk ↦ (hsym i k (Finset.ne_of_mem_erase hk).symm).apply a b
  · rw [blockWeightedLaplacian_apply_offDiag K (Ne.symm hij),
      blockWeightedLaplacian_apply_offDiag K hij, hswap i j hij, (hsym i j hij).apply b a]

/-- Exact characterization of Hermitianness of `Matrix.blockWeightedLaplacian`. -/
theorem isHermitian_blockWeightedLaplacian_iff [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    [StarAddMonoid R] (K : Matrix ι ι (Matrix κ κ R)) :
    K.blockWeightedLaplacian.IsHermitian ↔
      (∀ i : ι, (∑ k ∈ Finset.univ.erase i, K i k).IsHermitian) ∧
        ∀ i j : ι, i ≠ j → (K j i)ᴴ = K i j := by
  refine ⟨fun h ↦ ⟨fun i ↦ IsHermitian.ext fun a b ↦ ?_, fun i j hij ↦ ext fun a b ↦ ?_⟩,
    fun ⟨hdiag, hoff⟩ ↦ IsHermitian.ext fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_⟩
  · simpa [Matrix.sum_apply, blockWeightedLaplacian_apply_diag] using h.apply (i, a) (i, b)
  · have h' := h.apply (i, a) (j, b)
    rw [blockWeightedLaplacian_apply_offDiag K hij.symm,
      blockWeightedLaplacian_apply_offDiag K hij, star_neg] at h'
    exact neg_inj.mp h'
  · by_cases hij : i = j
    · subst hij
      simpa [blockWeightedLaplacian_apply_diag, Matrix.sum_apply] using (hdiag i).apply a b
    · rw [blockWeightedLaplacian_apply_offDiag K (Ne.symm hij),
        blockWeightedLaplacian_apply_offDiag K hij, star_neg]
      exact congrArg (fun M : Matrix κ κ R ↦ -M a b) (hoff i j hij)

/-- Sufficient condition for Hermitianness of `Matrix.blockWeightedLaplacian`. -/
theorem isHermitian_blockWeightedLaplacian [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    [StarAddMonoid R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hherm : ∀ i j : ι, i ≠ j → (K i j).IsHermitian) : K.blockWeightedLaplacian.IsHermitian := by
  refine IsHermitian.ext fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [blockWeightedLaplacian_apply_diag, star_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (hherm i k (Finset.ne_of_mem_erase hk).symm).apply a b
  · rw [blockWeightedLaplacian_apply_offDiag K (Ne.symm hij),
      blockWeightedLaplacian_apply_offDiag K hij, star_neg, hswap i j hij,
      (hherm i j hij).apply a b]

end BlockWeightedLaplacianDef

/-! ### 3. Block Row/Column Sums, Kernel Rigidity, and Scaled Orthogonality -/

section ActionAndKernel

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]

/-- Every blockwise row sum of `Matrix.blockWeightedLaplacian K` vanishes unconditionally. -/
theorem sum_blockWeightedLaplacian_row [AddCommGroup R] (K : Matrix ι ι (Matrix κ κ R))
    (i : ι) (a b : κ) : ∑ j : ι, K.blockWeightedLaplacian (i, a) (j, b) = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), blockWeightedLaplacian_apply_diag]
  have hsum : ∑ j ∈ Finset.univ.erase i, K.blockWeightedLaplacian (i, a) (j, b) =
      -∑ j ∈ Finset.univ.erase i, K i j a b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      blockWeightedLaplacian_apply_offDiag K (Finset.ne_of_mem_erase hj).symm a b
  rw [hsum, add_neg_cancel]

/-- Right-multiplication of `Matrix.blockWeightedLaplacian K` by `(blockRowOnes ι κ R)ᵀ` is zero. -/
theorem blockWeightedLaplacian_mul_blockRowOnes_transpose [Fintype κ] [DecidableEq κ] [Ring R]
    (K : Matrix ι ι (Matrix κ κ R)) : K.blockWeightedLaplacian * (blockRowOnes ι κ R)ᵀ = 0 :=
  (mul_blockRowOnes_transpose_eq_zero_iff _).mpr fun p b ↦
    sum_blockWeightedLaplacian_row K p.1 p.2 b

/-- Difference-form blockwise action of `Matrix.blockWeightedLaplacian K` on `x : ι × κ → R`:
`(K.blockWeightedLaplacian *ᵥ x) (i, a) = ∑ j, (K i j *ᵥ (fun b ↦ x (i, b) - x (j, b))) a`. -/
theorem blockWeightedLaplacian_mulVec_apply [Fintype κ] [NonUnitalRing R]
    (K : Matrix ι ι (Matrix κ κ R)) (x : ι × κ → R) (i : ι) (a : κ) :
    (K.blockWeightedLaplacian *ᵥ x) (i, a) =
      ∑ j : ι, (K i j *ᵥ (fun b ↦ x (i, b) - x (j, b))) a := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : ∑ b : κ, K.blockWeightedLaplacian (i, a) (i, b) * x (i, b) =
      ∑ k ∈ Finset.univ.erase i, ∑ b : κ, K i k a b * x (i, b) := by
    simp_rw [blockWeightedLaplacian_apply_diag, Finset.sum_mul]; exact Finset.sum_comm
  have hoff :
      ∑ j ∈ Finset.univ.erase i, ∑ b : κ, K.blockWeightedLaplacian (i, a) (j, b) * x (j, b) =
        -∑ j ∈ Finset.univ.erase i, ∑ b : κ, K i j a b * x (j, b) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [blockWeightedLaplacian_apply_offDiag K (Finset.ne_of_mem_erase hj).symm, neg_mul]
  rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (K i j *ᵥ (fun b ↦ x (i, b) - x (j, b))) a)
      (Finset.mem_univ i)]
  have h0 : (K i i *ᵥ (fun b ↦ x (i, b) - x (i, b))) a = 0 := by simp [mulVec, dotProduct]
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]

/-- Every vector constant across blocks (`fun p ↦ c p.2`) lies in the right kernel of
`Matrix.blockWeightedLaplacian K`. -/
theorem blockWeightedLaplacian_mulVec_const_block [Fintype κ] [NonUnitalRing R]
    (K : Matrix ι ι (Matrix κ κ R)) (c : κ → R) :
    K.blockWeightedLaplacian *ᵥ (fun p : ι × κ ↦ c p.2) = 0 := by
  ext ⟨i, a⟩; rw [blockWeightedLaplacian_mulVec_apply, Pi.zero_apply]
  have hzero : (fun b : κ ↦ c b - c b) = 0 := funext fun _ ↦ sub_self _
  simp_rw [hzero, mulVec_zero, Pi.zero_apply, Finset.sum_const_zero]

/-- Pairwise difference-kernel membership implies `K.blockWeightedLaplacian *ᵥ x = 0`. -/
theorem blockWeightedLaplacian_mulVec_eq_zero_of_mulVec_sub_eq_zero [Fintype κ] [NonUnitalRing R]
    (K : Matrix ι ι (Matrix κ κ R)) {x : ι × κ → R}
    (hker : ∀ i j : ι, i ≠ j → K i j *ᵥ (fun b ↦ x (i, b) - x (j, b)) = 0) :
    K.blockWeightedLaplacian *ᵥ x = 0 := by
  ext ⟨i, a⟩; rw [blockWeightedLaplacian_mulVec_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [mulVec, dotProduct]
  · simp [hker i j hij]

/-- Under edge-pair symmetry `K j i = K i j`, every blockwise column sum of
`Matrix.blockWeightedLaplacian K` vanishes. -/
theorem sum_blockWeightedLaplacian_col [AddCommGroup R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) (j : ι) (a b : κ) :
    ∑ i : ι, K.blockWeightedLaplacian (i, a) (j, b) = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), blockWeightedLaplacian_apply_diag]
  have hsum : ∑ i ∈ Finset.univ.erase j, K.blockWeightedLaplacian (i, a) (j, b) =
      -∑ i ∈ Finset.univ.erase j, K j i a b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij := Finset.ne_of_mem_erase hi
    rw [blockWeightedLaplacian_apply_offDiag K hij, hswap i j hij]
  rw [hsum, add_neg_cancel]

/-- Under edge-pair symmetry `K j i = K i j`, `blockRowOnes ι κ R * K.blockWeightedLaplacian = 0`.
-/
theorem blockRowOnes_mul_blockWeightedLaplacian [Fintype κ] [DecidableEq κ] [Ring R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) :
    blockRowOnes ι κ R * K.blockWeightedLaplacian = 0 :=
  (blockRowOnes_mul_eq_zero_iff _).mpr fun q a ↦ sum_blockWeightedLaplacian_col hswap q.1 a q.2

/-- Under edge-pair symmetry `K j i = K i j`, every vector constant across blocks lies in the left
kernel of `Matrix.blockWeightedLaplacian K`. -/
theorem vecMul_blockWeightedLaplacian_const_block [Fintype κ] [NonUnitalRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) (c : κ → R) :
    (fun p : ι × κ ↦ c p.2) ᵥ* K.blockWeightedLaplacian = 0 := by
  ext ⟨j, b⟩; rw [vecMul, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
  have hsum : ∑ i : ι, ∑ a : κ, c a * K.blockWeightedLaplacian (i, a) (j, b) =
      ∑ a : κ, c a * ∑ i : ι, K.blockWeightedLaplacian (i, a) (j, b) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [sum_blockWeightedLaplacian_col hswap j a b, mul_zero]

/-- Under edge-pair symmetry `K j i = K i j`, the fiberwise sum of `K.blockWeightedLaplacian *ᵥ x`
vanishes for every vector `x : ι × κ → R`. -/
theorem sum_blockWeightedLaplacian_mulVec [Fintype κ] [NonUnitalRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (x : ι × κ → R) (a : κ) : ∑ i : ι, (K.blockWeightedLaplacian *ᵥ x) (i, a) = 0 := by
  simp_rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [← Finset.sum_mul, sum_blockWeightedLaplacian_col hswap j a b, zero_mul]

/-- Under edge-pair symmetry `K j i = K i j`, the left action `(x ᵥ* K.blockWeightedLaplacian)`
equals `∑ i, ((fun a ↦ x (j, a) - x (i, a)) ᵥ* K j i) b`. -/
theorem vecMul_blockWeightedLaplacian_apply [Fintype κ] [NonUnitalRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (x : ι × κ → R) (j : ι) (b : κ) :
    (x ᵥ* K.blockWeightedLaplacian) (j, b) =
      ∑ i : ι, ((fun a ↦ x (j, a) - x (i, a)) ᵥ* K j i) b := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : ∑ a : κ, x (j, a) * K.blockWeightedLaplacian (j, a) (j, b) =
      ∑ k ∈ Finset.univ.erase j, ∑ a : κ, x (j, a) * K j k a b := by
    simp_rw [blockWeightedLaplacian_apply_diag, Finset.mul_sum]; exact Finset.sum_comm
  have hoff :
      ∑ i ∈ Finset.univ.erase j, ∑ a : κ, x (i, a) * K.blockWeightedLaplacian (i, a) (j, b) =
        -∑ i ∈ Finset.univ.erase j, ∑ a : κ, x (i, a) * K j i a b := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by
      have hij := Finset.ne_of_mem_erase hi
      rw [blockWeightedLaplacian_apply_offDiag K hij, hswap i j hij, mul_neg]
  rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ ((fun a ↦ x (j, a) - x (i, a)) ᵥ* K j i) b)
      (Finset.mem_univ j)]
  have h0 : ((fun a ↦ x (j, a) - x (j, a)) ᵥ* K j j) b = 0 := by simp [vecMul, dotProduct]
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [vecMul, dotProduct, Finset.sum_sub_distrib, sub_mul]

/-- Under edge-pair symmetry `K j i = K i j`, if `(x_i - x_j) ᵥ* K i j = 0` for all `i ≠ j`,
then `x ᵥ* K.blockWeightedLaplacian = 0`. -/
theorem vecMul_blockWeightedLaplacian_eq_zero_of_vecMul_sub_eq_zero [Fintype κ] [NonUnitalRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    {x : ι × κ → R}
    (hker : ∀ i j : ι, i ≠ j → (fun a ↦ x (i, a) - x (j, a)) ᵥ* K i j = 0) :
    x ᵥ* K.blockWeightedLaplacian = 0 := by
  ext ⟨j, b⟩; rw [vecMul_blockWeightedLaplacian_apply hswap, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : j = i
  · subst hij; simp [vecMul, dotProduct]
  · simp [hker j i hij]

/-- Weighted inverse-congruence orthogonality: for `W = blockDiagScalar κ w` with
`∀ i, IsUnit (w i)`, if `v ᵥ* M = 0`, then `(W *ᵥ v) ⬝ᵥ ((W⁻¹ * M * W⁻¹) *ᵥ y) = 0`. -/
theorem dotProduct_blockDiagScalar_mulVec_inv_conj_eq_zero [Fintype κ] [DecidableEq κ] [CommRing R]
    {w : ι → R} (hw : ∀ i : ι, IsUnit (w i)) (M : Matrix (ι × κ) (ι × κ) R) {v : ι × κ → R}
    (hv : v ᵥ* M = 0) (y : ι × κ → R) :
    (blockDiagScalar κ w *ᵥ v) ⬝ᵥ
      (((blockDiagScalar κ w)⁻¹ * M * (blockDiagScalar κ w)⁻¹) *ᵥ y) = 0 := by
  have hW_mul : blockDiagScalar κ w * (blockDiagScalar κ w)⁻¹ = 1 :=
    mul_nonsing_inv _
      (isUnit_iff_isUnit_det _ |>.mp ((isUnit_blockDiagScalar_iff w).mpr (Or.inr hw)))
  rw [dotProduct_mulVec, vecMul_mulVec, blockDiagScalar_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hW_mul, Matrix.one_mul, ← vecMul_vecMul, hv, zero_vecMul, zero_dotProduct]

/-- Matrix conservation for weighted inverse congruences: if `blockRowOnes ι κ R * M = 0` and
`∀ i, IsUnit (w i)`, then `blockRowOnes ι κ R * W * (W⁻¹ * M * W⁻¹) = 0`. -/
theorem blockRowOnes_mul_blockDiagScalar_mul_inv_conj_eq_zero [Fintype κ] [DecidableEq κ]
    [CommRing R] {w : ι → R} (hw : ∀ i : ι, IsUnit (w i)) (M : Matrix (ι × κ) (ι × κ) R)
    (hM : blockRowOnes ι κ R * M = 0) :
    blockRowOnes ι κ R * blockDiagScalar κ w *
      ((blockDiagScalar κ w)⁻¹ * M * (blockDiagScalar κ w)⁻¹) = 0 := by
  have hW_mul : blockDiagScalar κ w * (blockDiagScalar κ w)⁻¹ = 1 :=
    mul_nonsing_inv _
      (isUnit_iff_isUnit_det _ |>.mp ((isUnit_blockDiagScalar_iff w).mpr (Or.inr hw)))
  rw [Matrix.mul_assoc (blockRowOnes ι κ R), ← Matrix.mul_assoc (blockDiagScalar κ w),
    ← Matrix.mul_assoc (blockDiagScalar κ w), hW_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (blockRowOnes ι κ R), hM, Matrix.zero_mul]

/-- Fiberwise weighted conservation for inverse-congruent block Laplacians: under edge-pair
symmetry `K j i = K i j` and `∀ i, IsUnit (w i)`, `∑ i, w i * ((W⁻¹ * L * W⁻¹) *ᵥ y) (i, a) = 0`
for every `y : ι × κ → R`. -/
theorem sum_mul_inv_blockDiagScalar_conj_mulVec [Fintype κ] [DecidableEq κ] [CommRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) {w : ι → R}
    (hw : ∀ i : ι, IsUnit (w i)) (y : ι × κ → R) (a : κ) :
    ∑ i : ι, w i * (((blockDiagScalar κ w)⁻¹ * K.blockWeightedLaplacian *
      (blockDiagScalar κ w)⁻¹) *ᵥ y) (i, a) = 0 := by
  have h1 := blockRowOnes_mul_blockDiagScalar_mul_inv_conj_eq_zero hw K.blockWeightedLaplacian
    (blockRowOnes_mul_blockWeightedLaplacian hswap)
  have h2 := congrFun (congrArg (· *ᵥ y) h1) a
  rwa [← mulVec_mulVec, blockRowOnes_mul_blockDiagScalar_mulVec_apply, zero_mulVec,
    Pi.zero_apply] at h2

end ActionAndKernel

/-! ### 4. Dirichlet Forms, Positive Semidefiniteness, and Connected Kernel Rigidity -/

section DirichletAndPosSemidef

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]

private lemma star_dotProduct_blockWeightedLaplacian_submatrix {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [NonUnitalRing R] [Star R] (K : Matrix ι ι (Matrix κ κ R))
    (e : ι' ≃ ι) (x : ι × κ → R) :
    star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ x) =
      star (fun p : ι' × κ ↦ x (e p.1, p.2)) ⬝ᵥ
        ((of fun a b ↦ K (e a) (e b)).blockWeightedLaplacian *ᵥ
          (fun p : ι' × κ ↦ x (e p.1, p.2))) := by
  let x' : ι' × κ → R := fun p ↦ x (e p.1, p.2)
  have hsub : (of fun a b ↦ K (e a) (e b)).blockWeightedLaplacian =
      K.blockWeightedLaplacian.submatrix (e.prodCongr (Equiv.refl κ))
        (e.prodCongr (Equiv.refl κ)) := by
    simpa using blockWeightedLaplacian_submatrix_equiv K e (Equiv.refl κ)
  have h1 := submatrix_mulVec_equiv K.blockWeightedLaplacian x'
    (e.prodCongr (Equiv.refl κ)) (e.prodCongr (Equiv.refl κ))
  have hcomp : x' ∘ (e.prodCongr (Equiv.refl κ)).symm = x := by ext ⟨u, c⟩; simp [x']
  rw [hsub, h1, hcomp]
  exact (Equiv.sum_comp (e.prodCongr (Equiv.refl κ))
    (fun p ↦ star (x p) * (K.blockWeightedLaplacian *ᵥ x) p)).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Unordered bilinear Dirichlet identity for `Matrix.blockWeightedLaplacian K` under edge-pair
symmetry `K j i = K i j`, without assuming `2` is invertible or `ι` is linearly ordered. -/
theorem two_mul_star_dotProduct_blockWeightedLaplacian_mulVec [Fintype κ] [Ring R] [StarRing R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (x y : ι × κ → R) :
    (2 : R) * (star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y)) =
      ∑ i : ι, ∑ j : ι,
        star (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b) - y (j, b))) := by
  have hL : star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) =
      ∑ i : ι, ∑ j : ι, (fun a ↦ star (x (i, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b) - y (j, b))) := by
    rw [dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [blockWeightedLaplacian_mulVec_apply, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hswapSum : star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) =
      -∑ i : ι, ∑ j : ι,
        (fun a ↦ star (x (j, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b) - y (j, b))) := by
    rw [hL, Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hz : (fun b : κ ↦ y (i, b) - y (i, b)) = 0 := funext fun _ ↦ sub_self _
      simp only [hz, mulVec_zero, dotProduct_zero, neg_zero]
    · have hsub : (fun b ↦ y (j, b) - y (i, b)) = -(fun b ↦ y (i, b) - y (j, b)) := by
        ext b; simp
      rw [hswap j i (Ne.symm hij), hsub, mulVec_neg, dotProduct_neg]
  rw [two_mul]; nth_rw 1 [hL]; nth_rw 1 [hswapSum]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar : (fun a ↦ star (x (i, a))) - (fun a ↦ star (x (j, a))) =
      star (fun a ↦ x (i, a) - x (j, a)) := by ext a; simp
  rw [← sub_dotProduct, hstar]

/-- Half-sum Dirichlet bilinear identity over any characteristic-zero division star ring. -/
theorem star_dotProduct_blockWeightedLaplacian_mulVec_eq_half_sum [Fintype κ] [DivisionRing R]
    [CharZero R] [StarRing R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) (x y : ι × κ → R) :
    star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) =
      (2 : R)⁻¹ * ∑ i : ι, ∑ j : ι,
        star (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b) - y (j, b))) := by
  rw [← two_mul_star_dotProduct_blockWeightedLaplacian_mulVec hswap x y,
    inv_mul_cancel_left₀ (by norm_num : (2 : R) ≠ 0)]

/-- Ordered half-sum Dirichlet bilinear identity for `Matrix.blockWeightedLaplacian K` over any
linearly ordered index type `ι` and arbitrary star ring `R`. -/
theorem star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt [LinearOrder ι] [Fintype κ]
    [Ring R] [StarRing R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j) (x y : ι × κ → R) :
    star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        star (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b) - y (j, b))) := by
  let f : ι → ι → R := fun i j ↦ (fun a ↦ star (x (i, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b)))
  let g : ι → ι → R := fun i j ↦ (fun a ↦ star (x (i, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (j, b)))
  have hsplit (h : ι → ι → R) :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, h i j) =
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), h i j) +
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i), h i j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
      Finset.disjoint_filter.mpr fun j _ hlt hgt ↦ lt_asymm hlt hgt
    have hu : Finset.univ.erase i = Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_union,
        Finset.mem_filter, ne_iff_lt_or_gt, or_comm]
    rw [hu, Finset.sum_union hd]
  have hswapLt (h : ι → ι → R) : (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i), h i j) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), h j i := by
    simp only [Finset.sum_filter]; exact Finset.sum_comm
  have hLHS : star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j) -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j := by
    have hL : star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ y) = ∑ i : ι, ∑ j : ι, (f i j - g i j) := by
      rw [dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [blockWeightedLaplacian_mulVec_apply, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (fun a ↦ star (x (i, a))) ⬝ᵥ (K i j *ᵥ ((fun b ↦ y (i, b)) - (fun b ↦ y (j, b)))) =
        f i j - g i j
      rw [mulVec_sub, dotProduct_sub]
    rw [hL]; simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ i : ι, ∑ j : ι, f i j) =
        (∑ i : ι, f i i) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ (f i) (Finset.mem_univ i)).symm
    have h2 : (∑ i : ι, ∑ j : ι, g i j) =
        (∑ i : ι, f i i) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ (g i) (Finset.mem_univ i)).symm
    rw [h1, h2, add_sub_add_left_eq_sub]
  rw [hLHS, hsplit f, hsplit g, hswapLt f, hswapLt g]
  have hf_swap : (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), f j i) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        (fun a ↦ star (x (j, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (j, b))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp only [f, hswap j i (Finset.mem_filter.mp hj).2.ne']
  have hg_swap : (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), g j i) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        (fun a ↦ star (x (j, a))) ⬝ᵥ (K i j *ᵥ (fun b ↦ y (i, b))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp only [g, hswap j i (Finset.mem_filter.mp hj).2.ne']
  rw [hf_swap, hg_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : star (fun a ↦ x (i, a) - x (j, a)) =
      (fun a ↦ star (x (i, a))) - (fun a ↦ star (x (j, a))) := by ext a; simp
  have hy : (fun b ↦ y (i, b) - y (j, b)) = (fun b ↦ y (i, b)) - (fun b ↦ y (j, b)) := rfl
  rw [hx, hy, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; simp only [f, g]; abel

/-- Positive semidefiniteness of `Matrix.blockWeightedLaplacian K` for arbitrary (possibly
infinite) fiber types `κ` over any ordered additive star ring. -/
theorem posSemidef_blockWeightedLaplacian [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) : K.blockWeightedLaplacian.PosSemidef := by
  classical
  refine ⟨isHermitian_blockWeightedLaplacian hswap fun i j hij ↦ (hpsd i j hij).isHermitian,
    fun x ↦ ?_⟩
  let s : Finset κ := x.support.image Prod.snd
  let K_s : Matrix ι ι (Matrix s s R) := of fun i j ↦ (K i j).submatrix Subtype.val Subtype.val
  let y : ι × s → R := fun p ↦ x (p.1, p.2.val)
  have hKs_psd : K_s.blockWeightedLaplacian.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blockWeightedLaplacian
        (fun i j hij ↦ by simp only [K_s, of_apply, hswap i j hij])
        (fun i j hij ↦ ((hpsd i j hij).submatrix Subtype.val).isHermitian)) fun z ↦ ?_
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    rw [star_dotProduct_blockWeightedLaplacian_submatrix K_s e z,
      star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt
        (fun a b hab ↦ by simp [K_s, hswap (e a) (e b) (e.injective.ne hab)])]
    exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b hb ↦
      ((hpsd (e a) (e b) (e.injective.ne (Finset.mem_filter.mp hb).2.ne)).submatrix
        Subtype.val).dotProduct_mulVec_nonneg _
  have hsum_eq :
      (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * K.blockWeightedLaplacian p q * xq) =
        star y ⬝ᵥ (K_s.blockWeightedLaplacian *ᵥ y) := by
    have hx_sub : ∀ p ∈ x.support, p ∈ (Finset.univ : Finset ι) ×ˢ s := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    rw [Finsupp.sum_of_support_subset x hx_sub _ (fun _ _ ↦ by simp)]
    have hinner : ∀ p ∈ (Finset.univ : Finset ι) ×ˢ s,
        (x.sum fun q xq ↦ star (x p) * K.blockWeightedLaplacian p q * xq) =
          ∑ q ∈ (Finset.univ : Finset ι) ×ˢ s, star (x p) * K.blockWeightedLaplacian p q * x q :=
      fun p _ ↦ Finsupp.sum_of_support_subset x hx_sub _ (fun _ _ ↦ by simp)
    have hK_entry : ∀ p q : ι × s,
        K_s.blockWeightedLaplacian p q =
          K.blockWeightedLaplacian (p.1, p.2.val) (q.1, q.2.val) := by
      intro ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [K_s, hij]
    rw [Finset.sum_congr rfl hinner]; symm
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2.val))
      (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, p.2.property⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
      (fun p hp ↦ ⟨(p.1, ⟨p.2, (Finset.mem_product.mp hp).2⟩), Finset.mem_univ _, rfl⟩)
      fun p _ ↦ Finset.sum_bij (fun q _ ↦ (q.1, q.2.val))
        (fun q _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, q.2.property⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
        (fun q hq ↦ ⟨(q.1, ⟨q.2, (Finset.mem_product.mp hq).2⟩), Finset.mem_univ _, rfl⟩)
        fun q _ ↦ by rw [hK_entry p q]; simp only [y, mul_assoc]
  rw [hsum_eq]; exact hKs_psd.dotProduct_mulVec_nonneg y

/-- Congruence of a PSD block-weighted Laplacian by `blockDiagScalar κ u` is PSD. -/
theorem posSemidef_blockDiagScalar_conj_blockWeightedLaplacian [Fintype κ] [DecidableEq κ] [Ring R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) {u : ι → R}
    (hu : ∀ i : ι, IsSelfAdjoint (u i)) :
    (blockDiagScalar κ u * K.blockWeightedLaplacian * blockDiagScalar κ u).PosSemidef := by
  have hU : (blockDiagScalar κ u)ᴴ = blockDiagScalar κ u := by
    rw [blockDiagScalar_conjTranspose]; congr 1; exact funext fun i ↦ (hu i).star_eq
  simpa only [hU] using
    (posSemidef_blockWeightedLaplacian hswap hpsd).conjTranspose_mul_mul_same (blockDiagScalar κ u)

/-- Inverse-congruence `W⁻¹ * K.blockWeightedLaplacian * W⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_blockDiagScalar_conj_blockWeightedLaplacian {F : Type*} [Fintype κ]
    [DecidableEq κ] [Field F] [PartialOrder F] [StarRing F] [IsOrderedAddMonoid F]
    {K : Matrix ι ι (Matrix κ κ F)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) {w : ι → F} (hw : ∀ i : ι, w i ≠ 0)
    (hsa : ∀ i : ι, IsSelfAdjoint (w i)) :
    ((blockDiagScalar κ w)⁻¹ * K.blockWeightedLaplacian * (blockDiagScalar κ w)⁻¹).PosSemidef := by
  rw [inv_blockDiagScalar hw]
  refine posSemidef_blockDiagScalar_conj_blockWeightedLaplacian hswap hpsd fun i ↦ ?_
  change IsSelfAdjoint (w i)⁻¹; rw [IsSelfAdjoint, star_inv₀, (hsa i).star_eq]

/-- Weighted edge-block specialization: `(of fun i j ↦ (w i * w j) • A i j).blockWeightedLaplacian`
is positive semidefinite for `0 ≤ w i`. -/
theorem posSemidef_blockWeightedLaplacian_smul {α : Type*} [CommSemiring α] [PartialOrder α]
    [StarRing α] [StarOrderedRing α] [PosMulMono α] [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [Algebra α R] [StarModule α R] [PosSMulMono α R] {w : ι → α}
    (hw : ∀ i : ι, 0 ≤ w i) {A : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → A j i = A i j)
    (hpsd : ∀ i j : ι, i ≠ j → (A i j).PosSemidef) :
    (of fun i j ↦ (w i * w j) • A i j).blockWeightedLaplacian.PosSemidef :=
  posSemidef_blockWeightedLaplacian
    (fun i j hij ↦ by simp only [of_apply, mul_comm (w j) (w i), hswap i j hij])
    (fun i j hij ↦ (hpsd i j hij).smul (mul_nonneg (hw i) (hw j)))

/-- Quadratic-form nonpositivity (dissipation) of `-K.blockWeightedLaplacian`. -/
theorem dotProduct_neg_blockWeightedLaplacian_mulVec_nonpos [Fintype κ] [Ring R] [PartialOrder R]
    [StarRing R] [IsOrderedAddMonoid R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) (x : ι × κ → R) :
    star x ⬝ᵥ ((-K.blockWeightedLaplacian) *ᵥ x) ≤ 0 := by
  rw [neg_mulVec, dotProduct_neg, neg_nonpos]
  exact (posSemidef_blockWeightedLaplacian hswap hpsd).dotProduct_mulVec_nonneg x

/-- Quadratic-form nonpositivity of `-((blockDiagScalar κ w)⁻¹ * L * (blockDiagScalar κ w)⁻¹)`.
-/
theorem dotProduct_neg_inv_blockDiagScalar_conj_mulVec_nonpos {F : Type*} [Fintype κ]
    [DecidableEq κ] [Field F] [PartialOrder F] [StarRing F] [IsOrderedAddMonoid F]
    {K : Matrix ι ι (Matrix κ κ F)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) {w : ι → F} (hw : ∀ i : ι, w i ≠ 0)
    (hsa : ∀ i : ι, IsSelfAdjoint (w i)) (x : ι × κ → F) :
    star x ⬝ᵥ ((-((blockDiagScalar κ w)⁻¹ * K.blockWeightedLaplacian *
      (blockDiagScalar κ w)⁻¹)) *ᵥ x) ≤ 0 := by
  rw [neg_mulVec, dotProduct_neg, neg_nonpos]
  exact (posSemidef_inv_blockDiagScalar_conj_blockWeightedLaplacian hswap hpsd hw
    hsa).dotProduct_mulVec_nonneg x

/-- Characterization of isotropic vectors of `Matrix.blockWeightedLaplacian K`. -/
theorem star_dotProduct_blockWeightedLaplacian_mulVec_eq_zero_iff [Fintype κ] [Ring R]
    [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] {K : Matrix ι ι (Matrix κ κ R)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) (x : ι × κ → R) :
    star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ x) = 0 ↔
      ∀ i j : ι, i ≠ j →
        star (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (K i j *ᵥ (fun b ↦ x (i, b) - x (j, b))) = 0 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let K' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (Matrix κ κ R) :=
    of fun a b ↦ K (e a) (e b)
  let x' : Fin (Fintype.card ι) × κ → R := fun p ↦ x (e p.1, p.2)
  have hswap' : ∀ a b, a ≠ b → K' b a = K' a b :=
    fun a b hab ↦ hswap (e a) (e b) (e.injective.ne hab)
  rw [star_dotProduct_blockWeightedLaplacian_submatrix K e x,
    star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt hswap' x' x']
  constructor
  · intro hx i j hij
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b hb ↦
      (hpsd (e a) (e b) (e.injective.ne (Finset.mem_filter.mp hb).2.ne)).dotProduct_mulVec_nonneg
        _).mp hx
    let a := e.symm i; let b := e.symm j
    have getTerm {u v} (huv : u < v) :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦ (hpsd (e u) (e c)
        (e.injective.ne (Finset.mem_filter.mp hc).2.ne)).dotProduct_mulVec_nonneg _).mp
        (hrow0 u (Finset.mem_univ u)) v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
    rcases lt_or_gt_of_ne (e.symm.injective.ne hij) with hlt | hgt
    · simpa [K', x', a, b] using getTerm hlt
    · have hterm' : star (fun c ↦ x (j, c) - x (i, c)) ⬝ᵥ
          (K j i *ᵥ (fun c ↦ x (j, c) - x (i, c))) = 0 := by simpa [K', x', a, b] using getTerm hgt
      have hneg : (fun c ↦ x (i, c) - x (j, c)) = -(fun c ↦ x (j, c) - x (i, c)) := by ext c; simp
      rwa [hneg, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← hswap i j hij]
  · exact fun h ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ by
      simpa [K', x'] using h (e a) (e b) (e.injective.ne (Finset.mem_filter.mp hb).2.ne)

/-- Connected kernel rigidity (quadratic form). -/
theorem star_dotProduct_blockWeightedLaplacian_mulVec_eq_zero_iff_const_of_connected [Fintype κ]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ (K u v).PosDef) i j)
    (x : ι × κ → R) :
    star x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ x) = 0 ↔ ∀ i j : ι, ∀ a : κ, x (i, a) = x (j, a) := by
  rw [star_dotProduct_blockWeightedLaplacian_mulVec_eq_zero_iff hswap hpsd]
  refine ⟨fun hzero i j a ↦ ?_, fun hconst i j _ ↦ ?_⟩
  · have hstep : ∀ u v : ι, u ≠ v ∧ (K u v).PosDef → ∀ c : κ, x (u, c) = x (v, c) := by
      rintro u v ⟨huv, hpd⟩ c; by_contra hne
      exact (hpd.dotProduct_mulVec_pos fun h ↦ hne (sub_eq_zero.mp (congrFun h c))).ne'
        (hzero u v huv)
    induction hconn i j with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc a)
  · have hzero : (fun a ↦ x (i, a) - x (j, a)) = 0 := by ext a; exact sub_eq_zero.mpr (hconst i j a)
    simp [hzero]

/-- Connected kernel rigidity (`mulVec` form). -/
theorem blockWeightedLaplacian_mulVec_eq_zero_iff_const_of_connected [Fintype κ] [CommRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [IsOrderedAddMonoid R]
    {K : Matrix ι ι (Matrix κ κ R)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ (K u v).PosDef) i j)
    (x : ι × κ → R) :
    K.blockWeightedLaplacian *ᵥ x = 0 ↔ ∀ i j : ι, ∀ a : κ, x (i, a) = x (j, a) := by
  have hL := posSemidef_blockWeightedLaplacian hswap hpsd
  rw [← hL.dotProduct_mulVec_zero_iff,
    star_dotProduct_blockWeightedLaplacian_mulVec_eq_zero_iff_const_of_connected hswap hpsd hconn]

end DirichletAndPosSemidef

/-! ### 5. `EuclideanSpace` Operator Lifting and Concrete `Fin 2` Witnesses -/

section EuclideanSpace

open scoped ComplexOrder InnerProductSpace

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]

/-- Euclidean quadratic form of `Matrix.blockDiagScalar κ w` on `EuclideanSpace 𝕜 (ι × κ)`. -/
theorem inner_toEuclideanLin_blockDiagScalar (w : ι → 𝕜) (x : EuclideanSpace 𝕜 (ι × κ)) :
    ⟪x, (blockDiagScalar κ w).toEuclideanLin x⟫_𝕜 =
      ∑ i : ι, w i * ∑ a : κ, star (x (i, a)) * x (i, a) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm, star_dotProduct_blockDiagScalar_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    change star (x (i, a)) * (w i * x (i, a)) = w i * (star (x (i, a)) * x (i, a))
    rw [mul_left_comm]

/-- Real Euclidean quadratic form of `Matrix.blockDiagScalar κ w` via fiber `ℓ²` norms. -/
theorem inner_toEuclideanLin_blockDiagScalar_real (w : ι → ℝ) (x : EuclideanSpace ℝ (ι × κ)) :
    ⟪x, (blockDiagScalar κ w).toEuclideanLin x⟫_ℝ =
      ∑ i : ι, w i * ‖WithLp.toLp 2 (fun a : κ ↦ x (i, a))‖ ^ 2 := by
  rw [inner_toEuclideanLin_blockDiagScalar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by simp [sq]

/-- Positivity of `(blockDiagScalar κ w).toEuclideanLin` on `EuclideanSpace 𝕜 (ι × κ)`. -/
theorem isPositive_toEuclideanLin_blockDiagScalar_iff (w : ι → 𝕜) :
    (blockDiagScalar κ w).toEuclideanLin.IsPositive ↔ IsEmpty κ ∨ ∀ i : ι, 0 ≤ w i :=
  isPositive_toEuclideanLin_iff.trans (posSemidef_blockDiagScalar_iff w)

/-- Symmetry of `K.blockWeightedLaplacian.toEuclideanLin` on `EuclideanSpace 𝕜 (ι × κ)`. -/
theorem isSymmetric_toEuclideanLin_blockWeightedLaplacian {K : Matrix ι ι (Matrix κ κ 𝕜)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hsym : ∀ i j : ι, i ≠ j → (K i j).toEuclideanLin.IsSymmetric) :
    K.blockWeightedLaplacian.toEuclideanLin.IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.mpr <| isHermitian_blockWeightedLaplacian hswap fun i j hij ↦
    isSymmetric_toEuclideanLin_iff.mp (hsym i j hij)

/-- Positivity of `K.blockWeightedLaplacian.toEuclideanLin` on `EuclideanSpace 𝕜 (ι × κ)`. -/
theorem isPositive_toEuclideanLin_blockWeightedLaplacian {K : Matrix ι ι (Matrix κ κ 𝕜)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpos : ∀ i j : ι, i ≠ j → (K i j).toEuclideanLin.IsPositive) :
    K.blockWeightedLaplacian.toEuclideanLin.IsPositive :=
  isPositive_toEuclideanLin_iff.mpr <| posSemidef_blockWeightedLaplacian hswap fun i j hij ↦
    isPositive_toEuclideanLin_iff.mp (hpos i j hij)

/-- Ordered Euclidean Dirichlet identity for `K.blockWeightedLaplacian.toEuclideanLin`. -/
theorem inner_toEuclideanLin_blockWeightedLaplacian_eq_sum_lt [LinearOrder ι]
    {K : Matrix ι ι (Matrix κ κ 𝕜)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (x y : EuclideanSpace 𝕜 (ι × κ)) :
    ⟪x, K.blockWeightedLaplacian.toEuclideanLin y⟫_𝕜 =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
        ⟪WithLp.toLp 2 (fun a : κ ↦ x (i, a) - x (j, a)),
          (K i j).toEuclideanLin (WithLp.toLp 2 (fun b : κ ↦ y (i, b) - y (j, b)))⟫_𝕜 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm, star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]

/-- Real negative semidefiniteness of `(-K.blockWeightedLaplacian).toEuclideanLin`. -/
theorem inner_toEuclideanLin_neg_blockWeightedLaplacian_nonpos {K : Matrix ι ι (Matrix κ κ ℝ)}
    (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) (x : EuclideanSpace ℝ (ι × κ)) :
    ⟪x, (-K.blockWeightedLaplacian).toEuclideanLin x⟫_ℝ ≤ 0 := by
  have hnonneg := (isPositive_toEuclideanLin_iff.mpr
    (posSemidef_blockWeightedLaplacian hswap hpsd)).re_inner_nonneg_right x
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, neg_nonpos]; exact hnonneg

/-- Real negative semidefiniteness of the scaled inverse congruence operator on `EuclideanSpace`. -/
theorem inner_toEuclideanLin_neg_inv_blockDiagScalar_conj_nonpos
    {K : Matrix ι ι (Matrix κ κ ℝ)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef) {w : ι → ℝ} (hw : ∀ i : ι, w i ≠ 0)
    (x : EuclideanSpace ℝ (ι × κ)) :
    ⟪x, (-((blockDiagScalar κ w)⁻¹ * K.blockWeightedLaplacian *
      (blockDiagScalar κ w)⁻¹)).toEuclideanLin x⟫_ℝ ≤ 0 := by
  have hB := posSemidef_inv_blockDiagScalar_conj_blockWeightedLaplacian hswap hpsd hw
    fun _ ↦ isSelfAdjoint_iff.mpr (star_trivial _)
  have hnonneg := (isPositive_toEuclideanLin_iff.mpr hB).re_inner_nonneg_right x
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, neg_nonpos]; exact hnonneg

/-- Connected Euclidean kernel rigidity on `EuclideanSpace 𝕜 (ι × κ)`. -/
theorem toEuclideanLin_blockWeightedLaplacian_eq_zero_iff_const_of_connected
    {K : Matrix ι ι (Matrix κ κ 𝕜)} (hswap : ∀ i j : ι, i ≠ j → K j i = K i j)
    (hpsd : ∀ i j : ι, i ≠ j → (K i j).PosSemidef)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ (K u v).PosDef) i j)
    (x : EuclideanSpace 𝕜 (ι × κ)) :
    K.blockWeightedLaplacian.toEuclideanLin x = 0 ↔ ∀ i j : ι, ∀ a : κ, x (i, a) = x (j, a) := by
  have hx : K.blockWeightedLaplacian.toEuclideanLin x = 0 ↔
      K.blockWeightedLaplacian *ᵥ WithLp.ofLp x = 0 := by
    rw [toLpLin_apply, ← WithLp.toLp_zero 2, (WithLp.toLp_injective 2).eq_iff]
  rw [hx, blockWeightedLaplacian_mulVec_eq_zero_iff_const_of_connected hswap hpsd hconn]

end EuclideanSpace

section Witnesses

/-- Positive `Fin 2 × Fin 2` witness over `ℝ` for `blockDiagScalar` and `blockWeightedLaplacian`. -/
theorem blockWeightedLaplacian_fin_two_pos_witness :
    let w : Fin 2 → ℝ := ![2, 3]
    let W := blockDiagScalar (Fin 2) w
    let K : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) :=
      of fun i j ↦ if i = j then (5 : ℝ) • 1 else 1
    let L := K.blockWeightedLaplacian
    let c : Fin 2 × Fin 2 → ℝ := fun p ↦ ![5, 7] p.2
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else 0
    W.PosDef ∧ W⁻¹ = blockDiagScalar (Fin 2) ![2⁻¹, 3⁻¹] ∧ L ≠ 0 ∧ L.PosSemidef ∧
      L *ᵥ c = 0 ∧ x ⬝ᵥ (L *ᵥ x) = 2 ∧ (W⁻¹ * L * W⁻¹).PosSemidef ∧
      ∀ y : Fin 2 × Fin 2 → ℝ, (W *ᵥ c) ⬝ᵥ ((W⁻¹ * L * W⁻¹) *ᵥ y) = 0 := by
  intro w W K L c x
  have hwpos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hwne : ∀ i : Fin 2, w i ≠ 0 := fun i ↦ (hwpos i).ne'
  have hWinv : W⁻¹ = blockDiagScalar (Fin 2) ![2⁻¹, 3⁻¹] := by
    rw [inv_blockDiagScalar hwne]; congr 1; ext i; fin_cases i <;> rfl
  have hswap : ∀ i j : Fin 2, i ≠ j → K j i = K i j := fun i j hij ↦ by simp [K, hij, hij.symm]
  have hpsd : ∀ i j : Fin 2, i ≠ j → (K i j).PosSemidef := fun i j hij ↦ by
    simpa [K, hij] using (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  have hLne : L ≠ 0 := fun h ↦ by
    have h00 : L (0, 0) (0, 0) = 0 := by simpa using congrFun (congrFun h (0, 0)) (0, 0)
    simp [L, K] at h00
  have hLx : x ⬝ᵥ (L *ᵥ x) = 2 := by
    simp [L, K, x, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  exact ⟨(posDef_blockDiagScalar_iff w).mpr (Or.inr hwpos), hWinv, hLne,
    posSemidef_blockWeightedLaplacian hswap hpsd,
    blockWeightedLaplacian_mulVec_const_block K _, hLx,
    posSemidef_inv_blockDiagScalar_conj_blockWeightedLaplacian hswap hpsd hwne
      fun _ ↦ isSelfAdjoint_iff.mpr (star_trivial _),
    fun y ↦ dotProduct_blockDiagScalar_mulVec_inv_conj_eq_zero (fun i ↦ Ne.isUnit (hwne i)) L
      (vecMul_blockWeightedLaplacian_const_block hswap _) y⟩

/-- Sharpness of edge-pair symmetry: `K 0 1 = 1`, `K 1 0 = 0` is neither symmetric nor PSD. -/
theorem not_isSymm_blockWeightedLaplacian_asymm_fin_two :
    let K : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) :=
      of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    ¬ K.blockWeightedLaplacian.IsSymm ∧ ¬ K.blockWeightedLaplacian.PosSemidef := by
  intro K
  have hnsym : ¬ K.blockWeightedLaplacian.IsSymm := fun h ↦ by
    have h01 := h.apply (0, 0) (1, 0); simp [K] at h01
  exact ⟨hnsym, fun hpsd ↦ hnsym hpsd.isHermitian.isSymm⟩

/-- Sharpness of block positivity: `K i j = -1` gives symmetric `L(K)` failing PSD. -/
theorem not_posSemidef_blockWeightedLaplacian_neg_fin_two :
    let K : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := of fun _ _ ↦ -1
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    K.blockWeightedLaplacian.IsSymm ∧ x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ x) = -1 ∧
      ¬ K.blockWeightedLaplacian.PosSemidef := by
  intro K x
  have hsym := isSymm_blockWeightedLaplacian (K := K) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ by
    simp only [K, of_apply]; exact Matrix.IsSymm.neg isSymm_one
  have hx : x ⬝ᵥ (K.blockWeightedLaplacian *ᵥ x) = -1 := by simp [K, x, dotProduct, mulVec]
  exact ⟨hsym, hx, fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg x; rw [star_trivial, hx] at hnn; linarith⟩

/-- Sharpness of positive-definite connectivity: rank-1 PSD kernel has nonconstant null vector. -/
theorem blockWeightedLaplacian_fin_two_nonconst_ker_of_not_posDef :
    let K : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) := of fun _ _ ↦ diagonal ![1, 0]
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
    K.blockWeightedLaplacian.PosSemidef ∧ K.blockWeightedLaplacian *ᵥ x = 0 ∧
      ¬ (∀ i j : Fin 2, ∀ a : Fin 2, x (i, a) = x (j, a)) := by
  intro K x
  refine ⟨posSemidef_blockWeightedLaplacian (fun _ _ _ ↦ rfl) fun _ _ _ ↦ ?_,
    ?_, fun h ↦ by have h01 := h 0 1 1; simp [x] at h01⟩
  · dsimp only [K]; rw [of_apply, posSemidef_diagonal_iff]; intro a; fin_cases a <;> norm_num
  · ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [K, x, mulVec, dotProduct]

end Witnesses

end Matrix

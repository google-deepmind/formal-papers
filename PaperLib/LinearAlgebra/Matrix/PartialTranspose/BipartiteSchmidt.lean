module

public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Partial Transposes, Bipartite Schmidt Rank, Block Rank Bounds, and PPT Marginal Rank

This module develops rectangular bipartite partial transposes, bipartite matrix realignment and
operator Schmidt rank, block-matrix rank inequalities, and the positive partial transpose (PPT)
marginal rank lower bound.

## Main definitions

* `PaperLib.Matrix.partialTransposeLeftRect`, `PaperLib.Matrix.partialTransposeRightRect`:
  rectangular bipartite partial transposes on `Matrix (m₁ × m₂) (n₁ × n₂) R`.
* `PaperLib.Matrix.bipartiteRealignment`, `PaperLib.Matrix.bipartiteSchmidtRank`: bipartite
  realignment (reshuffling) and operator Schmidt rank.

## Main results

* `PaperLib.Matrix.bipartiteSchmidtRank_eq_rank_realignment`,
  `PaperLib.Matrix.bipartiteSchmidtRank_partialTransposeRightRect`,
  `PaperLib.Matrix.bipartiteSchmidtRank_mul_kronecker_eq`: equality of operator Schmidt rank with
  the rank of the bipartite realignment, invariance under transposition, partial transposition, and
  invertible local Kronecker transformations, and characterization on Kronecker sums.
* `PaperLib.Matrix.rank_fromCols_left_le`, `PaperLib.Matrix.rank_fromCols_right_le`,
  `PaperLib.Matrix.rank_fromCols_le_add`, `PaperLib.Matrix.rank_of_blockCol_le`,
  `PaperLib.Matrix.rank_le_sum_blockCol`, `PaperLib.Matrix.rank_fromRows_top_le`,
  `PaperLib.Matrix.rank_fromRows_bot_le`, `PaperLib.Matrix.rank_fromRows_le_add`,
  `PaperLib.Matrix.rank_fromBlocks_lowerTriangular_le`,
  `PaperLib.Matrix.rank_fromBlocks_upperTriangular_le`: rank inequalities for column-, row-, and
  block-triangular partitioned matrices.
* `PaperLib.Matrix.IsPPT.rank_partialTraceRight_le`,
  `PaperLib.Matrix.IsPPT.rank_partialTraceLeft_le`: marginal rank lower bounds for positive partial
  transpose matrices over `ℝ` or `ℂ`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007.
  DOI: `10.1515/9781400827787`.
* D. P. DiVincenzo, P. W. Shor, J. A. Smolin, B. M. Terhal, and A. V. Thapliyal, *Evidence for
  bound entangled states with negative partial transpose*, Phys. Rev. A **61** (2000), 062312.
  DOI: `10.1103/physreva.61.062312`.
* K. Audenaert, M. B. Plenio, and J. Eisert, *Entanglement Cost under
  Positive-Partial-Transpose-Preserving Operations*, Phys. Rev. Lett. **90** (2003), 027901.
  DOI: `10.1103/physrevlett.90.027901`.
* Zhiwei Song, Lin Chen, Yize Sun, Mengyao Hu, *A complete picture of the four-party linear
  inequalities in terms of the 0-entropy*, arXiv:2105.07679 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. Rectangular partial transposes -/

section RectangularPartialTranspose

variable {R m₁ m₂ n₁ n₂ : Type*}

/-- The partial transpose over the first tensor factor of a rectangular bipartite matrix
`A : Matrix (m₁ × m₂) (n₁ × n₂) R`, mapping to `Matrix (n₁ × m₂) (m₁ × n₂) R` via
`partialTransposeLeftRect A p q = A (q.1, p.2) (p.1, q.2)`. -/
def partialTransposeLeftRect (A : Matrix (m₁ × m₂) (n₁ × n₂) R) : Matrix (n₁ × m₂) (m₁ × n₂) R :=
  _root_.Matrix.of fun p q ↦ A (q.1, p.2) (p.1, q.2)

/-- The partial transpose over the second tensor factor of a rectangular bipartite matrix
`A : Matrix (m₁ × m₂) (n₁ × n₂) R`, mapping to `Matrix (m₁ × n₂) (n₁ × m₂) R` via
`partialTransposeRightRect A p q = A (p.1, q.2) (q.1, p.2)`. -/
def partialTransposeRightRect (A : Matrix (m₁ × m₂) (n₁ × n₂) R) : Matrix (m₁ × n₂) (n₁ × m₂) R :=
  _root_.Matrix.of fun p q ↦ A (p.1, q.2) (q.1, p.2)

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeLeftRect`. -/
theorem partialTransposeLeftRect_def (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect A = _root_.Matrix.of fun p q ↦ A (q.1, p.2) (p.1, q.2) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeRightRect`. -/
theorem partialTransposeRightRect_def (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect A = _root_.Matrix.of fun p q ↦ A (p.1, q.2) (q.1, p.2) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.partialTransposeLeftRect`. -/
@[simp, grind =] theorem partialTransposeLeftRect_apply (A : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (p : n₁ × m₂) (q : m₁ × n₂) :
    partialTransposeLeftRect A p q = A (q.1, p.2) (p.1, q.2) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.partialTransposeRightRect`. -/
@[simp, grind =] theorem partialTransposeRightRect_apply (A : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (p : m₁ × n₂) (q : n₁ × m₂) :
    partialTransposeRightRect A p q = A (p.1, q.2) (q.1, p.2) := by rfl

/-- `PaperLib.Matrix.partialTransposeLeftRect` is an involution. -/
@[simp, grind =] theorem partialTransposeLeftRect_partialTransposeLeftRect
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (partialTransposeLeftRect A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- `PaperLib.Matrix.partialTransposeRightRect` is an involution. -/
@[simp, grind =] theorem partialTransposeRightRect_partialTransposeRightRect
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (partialTransposeRightRect A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- The rectangular left partial transpose of the zero matrix is zero. -/
@[simp, grind =] theorem partialTransposeLeftRect_zero [Zero R] :
    partialTransposeLeftRect (0 : Matrix (m₁ × m₂) (n₁ × n₂) R) = 0 := by rfl

/-- The rectangular right partial transpose of the zero matrix is zero. -/
@[simp, grind =] theorem partialTransposeRightRect_zero [Zero R] :
    partialTransposeRightRect (0 : Matrix (m₁ × m₂) (n₁ × n₂) R) = 0 := by rfl

/-- `PaperLib.Matrix.partialTransposeLeftRect` preserves matrix addition. -/
@[simp, grind =] theorem partialTransposeLeftRect_add [Add R]
    (A B : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (A + B) =
      partialTransposeLeftRect A + partialTransposeLeftRect B := by rfl

/-- `PaperLib.Matrix.partialTransposeRightRect` preserves matrix addition. -/
@[simp, grind =] theorem partialTransposeRightRect_add [Add R]
    (A B : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (A + B) =
      partialTransposeRightRect A + partialTransposeRightRect B := by rfl

/-- `PaperLib.Matrix.partialTransposeLeftRect` commutes with negation. -/
@[simp, grind =] theorem partialTransposeLeftRect_neg [Neg R] (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (-A) = -partialTransposeLeftRect A := by rfl

/-- `PaperLib.Matrix.partialTransposeRightRect` commutes with negation. -/
@[simp, grind =] theorem partialTransposeRightRect_neg [Neg R]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (-A) = -partialTransposeRightRect A := by rfl

/-- `PaperLib.Matrix.partialTransposeLeftRect` preserves matrix subtraction. -/
@[simp, grind =] theorem partialTransposeLeftRect_sub [Sub R]
    (A B : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (A - B) =
      partialTransposeLeftRect A - partialTransposeLeftRect B := by rfl

/-- `PaperLib.Matrix.partialTransposeRightRect` preserves matrix subtraction. -/
@[simp, grind =] theorem partialTransposeRightRect_sub [Sub R]
    (A B : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (A - B) =
      partialTransposeRightRect A - partialTransposeRightRect B := by rfl

/-- `PaperLib.Matrix.partialTransposeLeftRect` commutes with scalar multiplication. -/
@[simp, grind =] theorem partialTransposeLeftRect_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (c • A) = c • partialTransposeLeftRect A := by rfl

/-- `PaperLib.Matrix.partialTransposeRightRect` commutes with scalar multiplication. -/
@[simp, grind =] theorem partialTransposeRightRect_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (c • A) = c • partialTransposeRightRect A := by rfl

/-- Under `Matrix.comp`, `PaperLib.Matrix.partialTransposeLeftRect` transposes the outer block
matrix. -/
theorem partialTransposeLeftRect_comp (M : Matrix m₁ n₁ (Matrix m₂ n₂ R)) :
    partialTransposeLeftRect (comp m₁ n₁ m₂ n₂ R M) = comp n₁ m₁ m₂ n₂ R Mᵀ := by rfl

/-- Under `Matrix.comp`, `PaperLib.Matrix.partialTransposeRightRect` transposes each inner block. -/
theorem partialTransposeRightRect_comp (M : Matrix m₁ n₁ (Matrix m₂ n₂ R)) :
    partialTransposeRightRect (comp m₁ n₁ m₂ n₂ R M) =
      comp m₁ n₁ n₂ m₂ R (M.map transpose) := by rfl

/-- On square bipartite matrices, `PaperLib.Matrix.partialTransposeLeftRect` agrees with
`PaperLib.Matrix.partialTransposeLeft`. -/
theorem partialTransposeLeftRect_eq_partialTransposeLeft {m n : Type*}
    (A : Matrix (m × n) (m × n) R) : partialTransposeLeftRect A = partialTransposeLeft A := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp

/-- On square bipartite matrices, `PaperLib.Matrix.partialTransposeRightRect` agrees with
`PaperLib.Matrix.partialTransposeRight`. -/
theorem partialTransposeRightRect_eq_partialTransposeRight {m n : Type*}
    (A : Matrix (m × n) (m × n) R) : partialTransposeRightRect A = partialTransposeRight A := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp

/-- The rectangular left partial transpose of a Kronecker product transposes the first factor. -/
@[simp, grind =] theorem partialTransposeLeftRect_kronecker [Mul R]
    (X : Matrix m₁ n₁ R) (Y : Matrix m₂ n₂ R) :
    partialTransposeLeftRect (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y := by rfl

/-- Rectangular right partial transpose of a Kronecker product transposes the second factor. -/
@[simp, grind =] theorem partialTransposeRightRect_kronecker [Mul R]
    (X : Matrix m₁ n₁ R) (Y : Matrix m₂ n₂ R) :
    partialTransposeRightRect (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by rfl

/-- Composing rectangular right after rectangular left partial transpose yields `Aᵀ`. -/
@[simp, grind =] theorem partialTransposeRightRect_partialTransposeLeftRect
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect (partialTransposeLeftRect A) = Aᵀ := by rfl

/-- Composing rectangular left after rectangular right partial transpose yields `Aᵀ`. -/
@[simp, grind =] theorem partialTransposeLeftRect_partialTransposeRightRect
    (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect (partialTransposeRightRect A) = Aᵀ := by rfl

/-- The rectangular left partial transpose of `Aᵀ` is `partialTransposeRightRect A`. -/
@[simp, grind =] theorem partialTransposeLeftRect_transpose (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeLeftRect Aᵀ = partialTransposeRightRect A := by rfl

/-- The rectangular right partial transpose of `Aᵀ` is `partialTransposeLeftRect A`. -/
@[simp, grind =] theorem partialTransposeRightRect_transpose (A : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    partialTransposeRightRect Aᵀ = partialTransposeLeftRect A := by rfl

/-- Local Kronecker product compatibility for `PaperLib.Matrix.partialTransposeRightRect`. -/
theorem partialTransposeRightRect_mul_kronecker {k₁ k₂ l₁ l₂ : Type*}
    [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (U : Matrix k₁ m₁ R) (V : Matrix k₂ m₂ R) (A : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (W : Matrix n₁ l₁ R) (X : Matrix n₂ l₂ R) :
    partialTransposeRightRect ((U ⊗ₖ V) * A * (W ⊗ₖ X)) =
      (U ⊗ₖ Xᵀ) * partialTransposeRightRect A * (W ⊗ₖ Vᵀ) := by
  ext ⟨i₁, j₂⟩ ⟨j₁, i₂⟩
  simp only [partialTransposeRightRect_apply, _root_.Matrix.mul_apply, kronecker_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_comm]
  calc ∑ a₁ : m₁, ∑ b₂ : n₂, ∑ a₂ : m₂,
        U i₁ a₁ * V i₂ a₂ * A (a₁, a₂) (b₁, b₂) * (W b₁ j₁ * X b₂ j₂)
      = ∑ a₁ : m₁, ∑ a₂ : m₂, ∑ b₂ : n₂, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ a₁ : m₁, ∑ b₂ : n₂, _ := Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ a₁ : m₁, ∑ b₂ : n₂,
          U i₁ a₁ * X b₂ j₂ * A (a₁, a₂) (b₁, b₂) * (W b₁ j₁ * V i₂ a₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Local Kronecker product compatibility for `PaperLib.Matrix.partialTransposeLeftRect`. -/
theorem partialTransposeLeftRect_mul_kronecker {k₁ k₂ l₁ l₂ : Type*}
    [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (U : Matrix k₁ m₁ R) (V : Matrix k₂ m₂ R) (A : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (W : Matrix n₁ l₁ R) (X : Matrix n₂ l₂ R) :
    partialTransposeLeftRect ((U ⊗ₖ V) * A * (W ⊗ₖ X)) =
      (Wᵀ ⊗ₖ V) * partialTransposeLeftRect A * (Uᵀ ⊗ₖ X) := by
  have h := partialTransposeRightRect_mul_kronecker Wᵀ Xᵀ Aᵀ Uᵀ Vᵀ
  have h1 : (Wᵀ ⊗ₖ Xᵀ) * Aᵀ * (Uᵀ ⊗ₖ Vᵀ) = ((U ⊗ₖ V) * A * (W ⊗ₖ X))ᵀ := by
    simp [_root_.Matrix.transpose_mul, _root_.Matrix.transpose_kronecker, _root_.Matrix.mul_assoc]
  rwa [h1, partialTransposeRightRect_transpose, partialTransposeRightRect_transpose,
    transpose_transpose, transpose_transpose] at h

private lemma isUnit_transpose_of_isUnit {K m : Type*} [CommRing K] [Fintype m] [DecidableEq m]
    {P : Matrix m m K} (hP : IsUnit P) : IsUnit Pᵀ :=
  (isUnit_iff_isUnit_det _).mpr (by simpa [det_transpose] using (isUnit_iff_isUnit_det _).mp hP)

private lemma rank_mul_eq_of_isUnit {K m n : Type*} [CommRing K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Matrix m m K} {Q : Matrix n n K} (hP : IsUnit P) (hQ : IsUnit Q)
    (A : Matrix m n K) : (P * A * Q).rank = A.rank := by
  rw [rank_mul_eq_left_of_isUnit_det Q (P * A) ((isUnit_iff_isUnit_det Q).mp hQ),
    rank_mul_eq_right_of_isUnit_det P A ((isUnit_iff_isUnit_det P).mp hP)]

/-- Multiplying on the left and right by Kronecker products of invertible matrices preserves
rank. -/
theorem rank_mul_kronecker_eq {K : Type*} [CommRing K]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₁ K} {V : Matrix m₂ m₂ K} {W : Matrix n₁ n₁ K} {X : Matrix n₂ n₂ K}
    (hU : IsUnit U) (hV : IsUnit V) (hW : IsUnit W) (hX : IsUnit X)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) K) : ((U ⊗ₖ V) * A * (W ⊗ₖ X)).rank = A.rank :=
  rank_mul_eq_of_isUnit (_root_.Matrix.IsUnit.kronecker hU hV)
    (_root_.Matrix.IsUnit.kronecker hW hX) A

/-- Multiplying by Kronecker products of invertible matrices preserves the rank of
`PaperLib.Matrix.partialTransposeRightRect`. -/
theorem rank_partialTransposeRightRect_mul_kronecker_eq {K : Type*} [CommRing K]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₁ K} {V : Matrix m₂ m₂ K} {W : Matrix n₁ n₁ K} {X : Matrix n₂ n₂ K}
    (hU : IsUnit U) (hV : IsUnit V) (hW : IsUnit W) (hX : IsUnit X)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    (partialTransposeRightRect ((U ⊗ₖ V) * A * (W ⊗ₖ X))).rank =
      (partialTransposeRightRect A).rank := by
  rw [partialTransposeRightRect_mul_kronecker]
  exact rank_mul_eq_of_isUnit (_root_.Matrix.IsUnit.kronecker hU (isUnit_transpose_of_isUnit hX))
    (_root_.Matrix.IsUnit.kronecker hW (isUnit_transpose_of_isUnit hV))
    (partialTransposeRightRect A)

/-- Multiplying by Kronecker products of invertible matrices preserves the rank of
`PaperLib.Matrix.partialTransposeLeftRect`. -/
theorem rank_partialTransposeLeftRect_mul_kronecker_eq {K : Type*} [CommRing K]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₁ K} {V : Matrix m₂ m₂ K} {W : Matrix n₁ n₁ K} {X : Matrix n₂ n₂ K}
    (hU : IsUnit U) (hV : IsUnit V) (hW : IsUnit W) (hX : IsUnit X)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    (partialTransposeLeftRect ((U ⊗ₖ V) * A * (W ⊗ₖ X))).rank =
      (partialTransposeLeftRect A).rank := by
  rw [partialTransposeLeftRect_mul_kronecker]
  exact rank_mul_eq_of_isUnit (_root_.Matrix.IsUnit.kronecker (isUnit_transpose_of_isUnit hW) hV)
    (_root_.Matrix.IsUnit.kronecker (isUnit_transpose_of_isUnit hU) hX)
    (partialTransposeLeftRect A)

end RectangularPartialTranspose

/-! ### 2. Bipartite realignment and Schmidt rank -/

section BipartiteRealignment

variable {R m₁ m₂ n₁ n₂ : Type*}

/-- The bipartite realignment of `M : Matrix (m₁ × m₂) (n₁ × n₂) R` into
`Matrix (m₁ × n₁) (m₂ × n₂) R`, sending `(p, q)` to `M (p.1, q.1) (p.2, q.2)`. -/
def bipartiteRealignment (M : Matrix (m₁ × m₂) (n₁ × n₂) R) : Matrix (m₁ × n₁) (m₂ × n₂) R :=
  _root_.Matrix.of fun p q ↦ M (p.1, q.1) (p.2, q.2)

/-- Definitional expansion of `PaperLib.Matrix.bipartiteRealignment`. -/
theorem bipartiteRealignment_def (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment M = _root_.Matrix.of fun p q ↦ M (p.1, q.1) (p.2, q.2) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.bipartiteRealignment`. -/
@[simp, grind =] theorem bipartiteRealignment_apply (M : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (p : m₁ × n₁) (q : m₂ × n₂) :
    bipartiteRealignment M p q = M (p.1, q.1) (p.2, q.2) := by rfl

/-- The bipartite realignment of the zero matrix is zero. -/
@[simp, grind =] theorem bipartiteRealignment_zero [Zero R] :
    bipartiteRealignment (0 : Matrix (m₁ × m₂) (n₁ × n₂) R) = 0 := by rfl

/-- `PaperLib.Matrix.bipartiteRealignment` preserves matrix addition. -/
@[simp, grind =] theorem bipartiteRealignment_add [Add R] (M N : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (M + N) = bipartiteRealignment M + bipartiteRealignment N := by rfl

/-- `PaperLib.Matrix.bipartiteRealignment` commutes with negation. -/
@[simp, grind =] theorem bipartiteRealignment_neg [Neg R] (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (-M) = -bipartiteRealignment M := by rfl

/-- `PaperLib.Matrix.bipartiteRealignment` preserves matrix subtraction. -/
@[simp, grind =] theorem bipartiteRealignment_sub [Sub R] (M N : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (M - N) = bipartiteRealignment M - bipartiteRealignment N := by rfl

/-- `PaperLib.Matrix.bipartiteRealignment` commutes with scalar multiplication. -/
@[simp, grind =] theorem bipartiteRealignment_smul {α : Type*} [SMul α R] (c : α)
    (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (c • M) = c • bipartiteRealignment M := by rfl

/-- The bipartite realignment of `X ⊗ₖ Y` is the outer product of the flattened `X` and `Y`. -/
theorem bipartiteRealignment_kronecker [Mul R] (X : Matrix m₁ n₁ R) (Y : Matrix m₂ n₂ R) :
    bipartiteRealignment (X ⊗ₖ Y) =
      vecMulVec (fun p : m₁ × n₁ ↦ X p.1 p.2) (fun q : m₂ × n₂ ↦ Y q.1 q.2) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl

/-- Bipartite realignment turns full transposition into simultaneous row and column pair swap. -/
theorem bipartiteRealignment_transpose (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment Mᵀ = (bipartiteRealignment M).submatrix Prod.swap Prod.swap := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; rfl

/-- Bipartite realignment turns rectangular left partial transposition into a row pair swap. -/
theorem bipartiteRealignment_partialTransposeLeftRect (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (partialTransposeLeftRect M) =
      (bipartiteRealignment M).submatrix Prod.swap id := by ext ⟨j₁, i₁⟩ ⟨i₂, j₂⟩; rfl

/-- Bipartite realignment turns rectangular right partial transposition into column pair swap. -/
theorem bipartiteRealignment_partialTransposeRightRect (M : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    bipartiteRealignment (partialTransposeRightRect M) =
      (bipartiteRealignment M).submatrix id Prod.swap := by ext ⟨i₁, j₁⟩ ⟨j₂, i₂⟩; rfl

/-- Local Kronecker product compatibility for `PaperLib.Matrix.bipartiteRealignment`. -/
theorem bipartiteRealignment_mul_kronecker {k₁ k₂ l₁ l₂ : Type*}
    [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (U : Matrix k₁ m₁ R) (V : Matrix k₂ m₂ R) (M : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (W : Matrix n₁ l₁ R) (X : Matrix n₂ l₂ R) :
    bipartiteRealignment ((U ⊗ₖ V) * M * (W ⊗ₖ X)) =
      (U ⊗ₖ Wᵀ) * bipartiteRealignment M * (Vᵀ ⊗ₖ X) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [bipartiteRealignment_apply, _root_.Matrix.mul_apply, kronecker_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  calc ∑ b₁ : n₁, ∑ b₂ : n₂, ∑ a₁ : m₁, ∑ a₂ : m₂,
        U i₁ a₁ * V i₂ a₂ * M (a₁, a₂) (b₁, b₂) * (W b₁ j₁ * X b₂ j₂)
      = ∑ b₁ : n₁, ∑ a₁ : m₁, ∑ b₂ : n₂, ∑ a₂ : m₂, _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm
    _ = ∑ b₁ : n₁, ∑ a₁ : m₁, ∑ a₂ : m₂, ∑ b₂ : n₂, _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₁ : m₁, ∑ b₁ : n₁, ∑ a₂ : m₂, ∑ b₂ : n₂, _ := Finset.sum_comm
    _ = ∑ a₁ : m₁, ∑ a₂ : m₂, ∑ b₁ : n₁, ∑ b₂ : n₂, _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ a₁ : m₁, ∑ b₁ : n₁, ∑ b₂ : n₂, _ := Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ a₁ : m₁, ∑ b₂ : n₂, ∑ b₁ : n₁, _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ b₂ : n₂, ∑ a₁ : m₁, ∑ b₁ : n₁, _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm
    _ = ∑ a₂ : m₂, ∑ b₂ : n₂, ∑ a₁ : m₁, ∑ b₁ : n₁,
          U i₁ a₁ * W b₁ j₁ * M (a₁, a₂) (b₁, b₂) * (V i₂ a₂ * X b₂ j₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end BipartiteRealignment

private def flattenLinearEquiv (S m₂ n₂ : Type*) [Semiring S] :
    Matrix m₂ n₂ S ≃ₗ[S] (m₂ × n₂ → S) where
  toFun A q := A q.1 q.2
  invFun f := _root_.Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section BipartiteSchmidtRank

variable {K m₁ m₂ n₁ n₂ : Type*} [Field K]

/-- The **bipartite Schmidt rank** (operator Schmidt rank) of `M : Matrix (m₁ × m₂) (n₁ × n₂) K`,
defined as the dimension of the linear span of its `m₂ × n₂` blocks over `K`. -/
noncomputable def bipartiteSchmidtRank (M : Matrix (m₁ × m₂) (n₁ × n₂) K) : ℕ :=
  Module.finrank K
    (Submodule.span K (Set.range fun p : m₁ × n₁ ↦ (comp m₁ n₁ m₂ n₂ K).symm M p.1 p.2))

/-- Definitional expansion of `PaperLib.Matrix.bipartiteSchmidtRank`. -/
theorem bipartiteSchmidtRank_def (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank M = Module.finrank K
      (Submodule.span K (Set.range fun p : m₁ × n₁ ↦ (comp m₁ n₁ m₂ n₂ K).symm M p.1 p.2)) := by
  rfl

/-- The bipartite Schmidt rank of `M` equals the matrix rank of `bipartiteRealignment M`. -/
theorem bipartiteSchmidtRank_eq_rank_realignment [Finite m₁] [Finite n₁]
    [Finite m₂] [Finite n₂] (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank M = (bipartiteRealignment M).rank := by
  rw [bipartiteSchmidtRank_def, ← finrank_span_range_row]
  let e := flattenLinearEquiv K m₂ n₂
  have hfin := e.finrank_map_eq
    (Submodule.span K (Set.range fun p : m₁ × n₁ ↦ (comp m₁ n₁ m₂ n₂ K).symm M p.1 p.2))
  have hset : (e : Matrix m₂ n₂ K → (m₂ × n₂ → K)) ''
      (Set.range fun p : m₁ × n₁ ↦ (comp m₁ n₁ m₂ n₂ K).symm M p.1 p.2) =
      Set.range (bipartiteRealignment M).row := by
    ext v
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨(comp m₁ n₁ m₂ n₂ K).symm M p.1 p.2, ⟨p, rfl⟩, rfl⟩
  rw [← hfin, LinearMap.map_span]
  exact congrArg (fun s ↦ Module.finrank K (Submodule.span K s)) hset

/-- The bipartite Schmidt rank of the zero matrix is zero. -/
@[simp] theorem bipartiteSchmidtRank_zero [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] :
    bipartiteSchmidtRank (0 : Matrix (m₁ × m₂) (n₁ × n₂) K) = 0 := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteRealignment_zero, rank_zero]

/-- A bipartite matrix has Schmidt rank zero if and only if it is the zero matrix. -/
@[simp] theorem bipartiteSchmidtRank_eq_zero_iff [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) : bipartiteSchmidtRank M = 0 ↔ M = 0 := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, _root_.Matrix.rank_eq_zero_iff]
  exact ⟨fun h ↦ by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; exact congr_fun (congr_fun h (i₁, j₁)) (i₂, j₂),
    fun h ↦ by subst h; rfl⟩

/-- The bipartite Schmidt rank is bounded above by `Fintype.card (m₁ × n₁)`. -/
theorem bipartiteSchmidtRank_le_card_left [Fintype m₁] [Fintype n₁] [Finite m₂] [Finite n₂]
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) : bipartiteSchmidtRank M ≤ Fintype.card (m₁ × n₁) := by
  rw [bipartiteSchmidtRank_eq_rank_realignment]
  exact rank_le_card_height (bipartiteRealignment M)

/-- The bipartite Schmidt rank is bounded above by `Fintype.card (m₂ × n₂)`. -/
theorem bipartiteSchmidtRank_le_card_right [Finite m₁] [Finite n₁] [Fintype m₂] [Fintype n₂]
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) : bipartiteSchmidtRank M ≤ Fintype.card (m₂ × n₂) := by
  rw [bipartiteSchmidtRank_eq_rank_realignment]
  exact rank_le_card_width (bipartiteRealignment M)

/-- The bipartite Schmidt rank is bounded above by
`min (Fintype.card (m₁ × n₁)) (Fintype.card (m₂ × n₂))`. -/
theorem bipartiteSchmidtRank_le_card [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank M ≤ min (Fintype.card (m₁ × n₁)) (Fintype.card (m₂ × n₂)) :=
  le_min (bipartiteSchmidtRank_le_card_left M) (bipartiteSchmidtRank_le_card_right M)

/-- Every nonzero pure Kronecker product `X ⊗ₖ Y` has bipartite Schmidt rank `1`. -/
theorem bipartiteSchmidtRank_kronecker_of_ne_zero [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    {X : Matrix m₁ n₁ K} {Y : Matrix m₂ n₂ K} (hX : X ≠ 0) (hY : Y ≠ 0) :
    bipartiteSchmidtRank (X ⊗ₖ Y) = 1 := by
  have hXY : X ⊗ₖ Y ≠ 0 := by
    intro h0
    obtain ⟨i₁, j₁, hij₁⟩ : ∃ i₁ j₁, X i₁ j₁ ≠ 0 := by
      by_contra h; push Not at h; exact hX (by ext i₁ j₁; exact h i₁ j₁)
    obtain ⟨i₂, j₂, hij₂⟩ : ∃ i₂ j₂, Y i₂ j₂ ≠ 0 := by
      by_contra h; push Not at h; exact hY (by ext i₂ j₂; exact h i₂ j₂)
    exact mul_ne_zero hij₁ hij₂ (congr_fun (congr_fun h0 (i₁, i₂)) (j₁, j₂))
  have hpos : 0 < bipartiteSchmidtRank (X ⊗ₖ Y) :=
    Nat.pos_of_ne_zero (mt (bipartiteSchmidtRank_eq_zero_iff _).mp hXY)
  have hle : bipartiteSchmidtRank (X ⊗ₖ Y) ≤ 1 := by
    rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteRealignment_kronecker]
    let u : Matrix (m₁ × n₁) (Fin 1) K := _root_.Matrix.of fun p _ ↦ X p.1 p.2
    let v : Matrix (Fin 1) (m₂ × n₂) K := _root_.Matrix.of fun _ q ↦ Y q.1 q.2
    have hfac : vecMulVec (fun p : m₁ × n₁ ↦ X p.1 p.2)
        (fun q : m₂ × n₂ ↦ Y q.1 q.2) = u * v := by
      ext p q; simp [vecMulVec_apply, _root_.Matrix.mul_apply, u, v]
    rw [hfac]; exact (rank_mul_le_left u v).trans (by simpa using rank_le_card_width u)
  omega

/-- The bipartite Schmidt rank of `X ⊗ₖ Y` is `0` if `X = 0 ∨ Y = 0` and `1` otherwise. -/
theorem bipartiteSchmidtRank_kronecker [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    (X : Matrix m₁ n₁ K) (Y : Matrix m₂ n₂ K) [Decidable (X = 0 ∨ Y = 0)] :
    bipartiteSchmidtRank (X ⊗ₖ Y) = if X = 0 ∨ Y = 0 then 0 else 1 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; exact bipartiteSchmidtRank_kronecker_of_ne_zero h.1 h.2

/-- Full transposition preserves the bipartite Schmidt rank. -/
@[simp] theorem bipartiteSchmidtRank_transpose [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) : bipartiteSchmidtRank Mᵀ = bipartiteSchmidtRank M := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteSchmidtRank_eq_rank_realignment,
    bipartiteRealignment_transpose]
  exact rank_submatrix (bipartiteRealignment M) (Equiv.prodComm n₁ m₁) (Equiv.prodComm n₂ m₂)

/-- Rectangular left partial transposition preserves the bipartite Schmidt rank. -/
@[simp] theorem bipartiteSchmidtRank_partialTransposeLeftRect
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank (partialTransposeLeftRect M) = bipartiteSchmidtRank M := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteSchmidtRank_eq_rank_realignment,
    bipartiteRealignment_partialTransposeLeftRect]
  exact rank_submatrix (bipartiteRealignment M) (Equiv.prodComm n₁ m₁) (Equiv.refl (m₂ × n₂))

/-- Rectangular right partial transposition preserves the bipartite Schmidt rank. -/
@[simp] theorem bipartiteSchmidtRank_partialTransposeRightRect
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank (partialTransposeRightRect M) = bipartiteSchmidtRank M := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteSchmidtRank_eq_rank_realignment,
    bipartiteRealignment_partialTransposeRightRect]
  exact rank_submatrix (bipartiteRealignment M) (Equiv.refl (m₁ × n₁)) (Equiv.prodComm n₂ m₂)

/-- Multiplying on the left and right by Kronecker products of invertible matrices preserves
bipartite Schmidt rank. -/
theorem bipartiteSchmidtRank_mul_kronecker_eq
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {U : Matrix m₁ m₁ K} {V : Matrix m₂ m₂ K} {W : Matrix n₁ n₁ K} {X : Matrix n₂ n₂ K}
    (hU : IsUnit U) (hV : IsUnit V) (hW : IsUnit W) (hX : IsUnit X)
    (M : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    bipartiteSchmidtRank ((U ⊗ₖ V) * M * (W ⊗ₖ X)) = bipartiteSchmidtRank M := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, bipartiteSchmidtRank_eq_rank_realignment,
    bipartiteRealignment_mul_kronecker]
  exact rank_mul_eq_of_isUnit (_root_.Matrix.IsUnit.kronecker hU (isUnit_transpose_of_isUnit hW))
    (_root_.Matrix.IsUnit.kronecker (isUnit_transpose_of_isUnit hV) hX) (bipartiteRealignment M)

/-- If `M = ∑ i : Fin k, R i ⊗ₖ S i`, then its bipartite Schmidt rank is at most `k`. -/
theorem bipartiteSchmidtRank_le_of_eq_sum_kronecker
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] {k : ℕ}
    {M : Matrix (m₁ × m₂) (n₁ × n₂) K}
    {R : Fin k → Matrix m₁ n₁ K} {S : Fin k → Matrix m₂ n₂ K}
    (hM : M = ∑ i : Fin k, R i ⊗ₖ S i) : bipartiteSchmidtRank M ≤ k := by
  rw [bipartiteSchmidtRank_eq_rank_realignment, hM]
  let A : Matrix (m₁ × n₁) (Fin k) K := _root_.Matrix.of fun p i ↦ R i p.1 p.2
  let B : Matrix (Fin k) (m₂ × n₂) K := _root_.Matrix.of fun i q ↦ S i q.1 q.2
  have hfac : bipartiteRealignment (∑ i : Fin k, R i ⊗ₖ S i) = A * B := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [bipartiteRealignment_apply, _root_.Matrix.sum_apply, _root_.Matrix.mul_apply, A, B]
  rw [hfac]; exact (rank_mul_le_left A B).trans (by simpa using rank_le_card_width A)

/-- If both families `R` and `S` are linearly independent over `K`, then `∑ i, R i ⊗ₖ S i` has
bipartite Schmidt rank `k`. -/
theorem bipartiteSchmidtRank_eq_of_linearIndependent_kronecker
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] {k : ℕ}
    {R : Fin k → Matrix m₁ n₁ K} {S : Fin k → Matrix m₂ n₂ K}
    (hR : LinearIndependent K R) (hS : LinearIndependent K S) :
    bipartiteSchmidtRank (∑ i : Fin k, R i ⊗ₖ S i) = k := by
  rw [bipartiteSchmidtRank_eq_rank_realignment]
  let A : Matrix (m₁ × n₁) (Fin k) K := _root_.Matrix.of fun p i ↦ R i p.1 p.2
  let B : Matrix (Fin k) (m₂ × n₂) K := _root_.Matrix.of fun i q ↦ S i q.1 q.2
  have hfac : bipartiteRealignment (∑ i : Fin k, R i ⊗ₖ S i) = A * B := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [bipartiteRealignment_apply, _root_.Matrix.sum_apply, _root_.Matrix.mul_apply, A, B]
  have hA_inj : Function.Injective A.mulVec := by
    intro c₁ c₂ hc
    have hlin : ∑ i : Fin k, (c₁ i - c₂ i) • R i = 0 := by
      ext i₁ j₁
      have hval := congr_fun hc (i₁, j₁)
      simp only [mulVec, dotProduct, A, _root_.Matrix.of_apply] at hval
      simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, _root_.Matrix.zero_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]; simpa only [mul_comm] using hval
    ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hR (fun i ↦ c₁ i - c₂ i) hlin i)
  have hA_rank : A.rank = Fintype.card (Fin k) := (rank_eq_card_iff_mulVec_injective A).mpr hA_inj
  have hB_row : LinearIndependent K B.row := by
    have hcomp : B.row = (flattenLinearEquiv K m₂ n₂) ∘ S := by ext i ⟨i₂, j₂⟩; rfl
    rw [hcomp]; exact hS.map' (flattenLinearEquiv K m₂ n₂).toLinearMap (LinearEquiv.ker _)
  rw [hfac, rank_mul_eq_right_of_rank_eq_card A B hA_rank, hB_row.rank_matrix, Fintype.card_fin]

end BipartiteSchmidtRank

/-! ### 3. Block-matrix rank bounds -/

section BlockMatrixRankBounds

variable {K m m₁ m₂ n n₁ n₂ p q : Type*} [Field K]

/-- The rank of the left block of `Matrix.fromCols A₁ A₂` is at most `(fromCols A₁ A₂).rank`. -/
theorem rank_fromCols_left_le [Finite n₁] [Finite n₂]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) : A₁.rank ≤ (fromCols A₁ A₂).rank := by
  have h : A₁ = (fromCols A₁ A₂).submatrix id Sum.inl := by ext i j; rfl
  rw [h]; exact rank_submatrix_le (fromCols A₁ A₂) id Sum.inl

/-- The rank of the right block of `Matrix.fromCols A₁ A₂` is at most `(fromCols A₁ A₂).rank`. -/
theorem rank_fromCols_right_le [Finite n₁] [Finite n₂]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) : A₂.rank ≤ (fromCols A₁ A₂).rank := by
  have h : A₂ = (fromCols A₁ A₂).submatrix id Sum.inr := by ext i j; rfl
  rw [h]; exact rank_submatrix_le (fromCols A₁ A₂) id Sum.inr

/-- Subadditivity of matrix rank under horizontal block concatenation `Matrix.fromCols`. -/
theorem rank_fromCols_le_add [Finite n₁] [Finite n₂]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) : (fromCols A₁ A₂).rank ≤ A₁.rank + A₂.rank := by
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  have hrange : LinearMap.range (fromCols A₁ A₂).mulVecLin =
      LinearMap.range A₁.mulVecLin ⊔ LinearMap.range A₂.mulVecLin := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩; rw [mulVecLin_apply, fromCols_mulVec]
      exact Submodule.add_mem_sup ⟨v ∘ Sum.inl, rfl⟩ ⟨v ∘ Sum.inr, rfl⟩
    · refine sup_le (fun y ⟨v₁, hy⟩ ↦ ⟨Sum.elim v₁ 0, by simp [← hy]⟩)
        (fun y ⟨v₂, hy⟩ ↦ ⟨Sum.elim 0 v₂, by simp [← hy]⟩)
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hrange]
  linarith [Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A₁.mulVecLin) (LinearMap.range A₂.mulVecLin)]

/-- The rank of any single block `B j₀` is at most the rank of the indexed horizontal block matrix
`Matrix.of fun i (jk : ι × n) ↦ B jk.1 i jk.2`. -/
theorem rank_of_blockCol_le {ι : Type*} [Finite ι] [Finite n]
    (B : ι → Matrix m n K) (j₀ : ι) :
    (B j₀).rank ≤ (_root_.Matrix.of fun i (jk : ι × n) ↦ B jk.1 i jk.2).rank := by
  have h : B j₀ =
      (_root_.Matrix.of fun i (jk : ι × n) ↦ B jk.1 i jk.2).submatrix id (fun k ↦ (j₀, k)) := by
    ext i k; rfl
  rw [h]; exact rank_submatrix_le _ id (fun k ↦ (j₀, k))

private lemma finite_biSup_of_finite {V ι : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (S : ι → Submodule K V) (hfin : ∀ i ∈ s, Module.Finite K (S i)) :
    Module.Finite K (⨆ i ∈ s, S i : Submodule K V) := by
  classical
  induction s using Finset.induction_on with
  | empty => have hbot : (⨆ i ∈ (∅ : Finset ι), S i : Submodule K V) = ⊥ := by simp
             rw [hbot]; infer_instance
  | @insert a s _ ih =>
    have hfin_a := hfin a (Finset.mem_insert_self a s)
    have hfin_s := ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [Finset.iSup_insert]
    exact Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp hfin_a).sup (Module.Finite.iff_fg.mp hfin_s))

private lemma finrank_biSup_le_sum {V ι : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (S : ι → Submodule K V) (hfin : ∀ i ∈ s, Module.Finite K (S i)) :
    Module.finrank K (⨆ i ∈ s, S i : Submodule K V) ≤ ∑ i ∈ s, Module.finrank K (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => have hbot : (⨆ i ∈ (∅ : Finset ι), S i : Submodule K V) = ⊥ := by simp
             rw [hbot]; simp
  | @insert a s ha ih =>
    have hfin_a := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ i ∈ s, Module.Finite K (S i) :=
      fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hfin_sup := finite_biSup_of_finite s S hfin_s
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
    have hih := ih hfin_s
    omega

/-- The rank of an indexed horizontal block matrix `Matrix.of fun i (jk : ι × n) ↦ B jk.1 i jk.2`
is at most the sum of the ranks of its blocks `B j`. -/
theorem rank_le_sum_blockCol {ι : Type*} [Fintype ι] [Finite n] (B : ι → Matrix m n K) :
    (_root_.Matrix.of fun i (jk : ι × n) ↦ B jk.1 i jk.2).rank ≤ ∑ j : ι, (B j).rank := by
  have := Fintype.ofFinite n
  let M : Matrix m (ι × n) K := _root_.Matrix.of fun i jk ↦ B jk.1 i jk.2
  have hle : LinearMap.range M.mulVecLin ≤ ⨆ j ∈ (Finset.univ : Finset ι),
      LinearMap.range (B j).mulVecLin := by
    rintro y ⟨v, rfl⟩
    have hmv : M.mulVecLin v = ∑ j : ι, (B j).mulVecLin (fun k ↦ v (j, k)) := by
      ext i; simp [mulVec, dotProduct, M, Fintype.sum_prod_type]
    rw [hmv]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j) ⟨_, rfl⟩)
  have hfin : ∀ j ∈ (Finset.univ : Finset ι), Module.Finite K (LinearMap.range (B j).mulVecLin) :=
    fun j _ ↦ Module.Finite.range (B j).mulVecLin
  have hfin_sup := finite_biSup_of_finite Finset.univ _ hfin
  simpa only [finrank_range_mulVecLin] using
    (Submodule.finrank_mono hle).trans (finrank_biSup_le_sum Finset.univ _ hfin)

/-- The rank of the top block of `Matrix.fromRows A₁ A₂` is at most `(fromRows A₁ A₂).rank`. -/
theorem rank_fromRows_top_le [Finite n] (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    A₁.rank ≤ (fromRows A₁ A₂).rank := by
  have h : A₁ = (fromRows A₁ A₂).submatrix Sum.inl id := by ext i j; rfl
  rw [h]; exact rank_submatrix_le (fromRows A₁ A₂) Sum.inl id

/-- The rank of the bottom block of `Matrix.fromRows A₁ A₂` is at most `(fromRows A₁ A₂).rank`. -/
theorem rank_fromRows_bot_le [Finite n] (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    A₂.rank ≤ (fromRows A₁ A₂).rank := by
  have h : A₂ = (fromRows A₁ A₂).submatrix Sum.inr id := by ext i j; rfl
  rw [h]; exact rank_submatrix_le (fromRows A₁ A₂) Sum.inr id

/-- Subadditivity of matrix rank under vertical block concatenation `Matrix.fromRows`. -/
theorem rank_fromRows_le_add [Finite m₁] [Finite m₂] [Finite n]
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) : (fromRows A₁ A₂).rank ≤ A₁.rank + A₂.rank := by
  rw [← rank_transpose (fromRows A₁ A₂), transpose_fromRows, ← rank_transpose A₁,
    ← rank_transpose A₂]
  exact rank_fromCols_le_add A₁ᵀ A₂ᵀ

/-- The rank of a block lower-triangular matrix `fromBlocks A 0 B C` is at least
`A.rank + C.rank`. -/
theorem rank_fromBlocks_lowerTriangular_le [Finite n] [Finite q]
    (A : Matrix m n K) (B : Matrix p n K) (C : Matrix p q K) :
    A.rank + C.rank ≤ (fromBlocks A (0 : Matrix m q K) B C).rank := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite q
  let M : Matrix (m ⊕ p) (n ⊕ q) K := fromBlocks A 0 B C
  let S : Submodule K (m ⊕ p → K) := LinearMap.range M.mulVecLin
  have hS_fin : Module.Finite K S := Module.Finite.range M.mulVecLin
  let π₁ : (m ⊕ p → K) →ₗ[K] (m → K) :=
    { toFun := fun v ↦ v ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let f : S →ₗ[K] (m → K) := π₁.domRestrict S
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hA : A.rank ≤ Module.finrank K (LinearMap.range f) := by
    have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range f := by
      rintro y ⟨x, rfl⟩
      exact ⟨⟨M *ᵥ Sum.elim x 0, ⟨Sum.elim x 0, rfl⟩⟩,
        by ext i; simp [f, π₁, M, fromBlocks_mulVec]⟩
    have hfin_range : Module.Finite K (LinearMap.range f) := Module.Finite.range f
    rw [← finrank_range_mulVecLin]
    exact Submodule.finrank_mono hle
  have hC : C.rank ≤ Module.finrank K (LinearMap.ker f) := by
    let ι₂ : (p → K) →ₗ[K] (m ⊕ p → K) :=
      { toFun := fun w ↦ Sum.elim 0 w
        map_add' := fun _ _ ↦ by ext (i | j) <;> simp
        map_smul' := fun _ _ ↦ by ext (i | j) <;> simp }
    have hι₂_inj : Function.Injective ι₂ := fun _ _ hw ↦ by ext j; exact congr_fun hw (Sum.inr j)
    let g : LinearMap.range C.mulVecLin →ₗ[K] LinearMap.ker f :=
      { toFun := fun ⟨y, hy⟩ ↦
          ⟨⟨ι₂ y, by
            rcases hy with ⟨z, rfl⟩
            exact ⟨Sum.elim 0 z, by ext (i | j) <;> simp [M, ι₂, fromBlocks_mulVec]⟩⟩,
           by ext _; simp [f, π₁, ι₂]⟩
        map_add' := fun _ _ ↦ by ext (i | j) <;> simp [ι₂]
        map_smul' := fun _ _ ↦ by ext (i | j) <;> simp [ι₂] }
    rw [← finrank_range_mulVecLin]
    exact LinearMap.finrank_le_finrank_of_injective (f := g) fun ⟨y₁, _⟩ ⟨y₂, _⟩ h ↦
      Subtype.ext (hι₂_inj (congr_arg (fun x : LinearMap.ker f ↦ x.val.val) h))
  have hrank : (fromBlocks A (0 : Matrix m q K) B C).rank = Module.finrank K S :=
    (finrank_range_mulVecLin M).symm
  omega

/-- The rank of a block upper-triangular matrix `fromBlocks A B 0 C` is at least
`A.rank + C.rank`. -/
theorem rank_fromBlocks_upperTriangular_le [Finite m] [Finite n] [Finite p] [Finite q]
    (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p q K) :
    A.rank + C.rank ≤ (fromBlocks A B (0 : Matrix p n K) C).rank := by
  rw [← rank_transpose (fromBlocks A B 0 C), fromBlocks_transpose, transpose_zero,
    ← rank_transpose A, ← rank_transpose C]
  exact rank_fromBlocks_lowerTriangular_le Aᵀ Bᵀ Cᵀ

end BlockMatrixRankBounds

/-! ### 4. PPT marginal rank lower bound -/

section PPTMarginalRank

open scoped ComplexOrder MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma rank_eq_card_eigenvalues_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) :
    H.rank = Fintype.card {i : ι // hH.eigenvalues i ≠ 0} := by
  classical
  let U : Matrix ι ι 𝕜 := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rw [congrArg _root_.Matrix.rank hspec,
    rank_mul_eq_of_isUnit ⟨⟨U, Uᴴ, hU_mul, hU_mul'⟩, rfl⟩ ⟨⟨Uᴴ, U, hU_mul', hU_mul⟩, rfl⟩,
    rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)

private lemma partialTraceRight_kronecker_one_mul_mul_kronecker_one [Fintype m] [Fintype n]
    [DecidableEq n] {k : Type*}
    (X : Matrix k m 𝕜) (A : Matrix (m × n) (m × n) 𝕜) (Y : Matrix m k 𝕜) :
    ((X ⊗ₖ (1 : Matrix n n 𝕜)) * A * (Y ⊗ₖ (1 : Matrix n n 𝕜))).partialTraceRight =
      X * A.partialTraceRight * Y := by
  ext p q
  simp only [partialTraceRight_apply, _root_.Matrix.mul_apply, kronecker_apply,
    _root_.Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **PPT marginal rank lower bound (right partial trace)**: for any positive partial transpose
bipartite matrix `A : Matrix (m × n) (m × n) 𝕜` over `ℝ` or `ℂ`, the rank of its right partial
trace `A.partialTraceRight` is at most the rank of `A`. -/
theorem IsPPT.rank_partialTraceRight_le [Finite m] [Fintype n] {A : Matrix (m × n) (m × n) 𝕜}
    (hA : IsPPT A) : A.partialTraceRight.rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite m
  let P := A.partialTraceRight
  have hP : P.PosSemidef := hA.posSemidef.partialTraceRight
  let ev := hP.isHermitian.eigenvalues
  let U : Matrix m m 𝕜 := hP.isHermitian.eigenvectorUnitary
  let ι := {k : m // 0 < ev k}
  have hP_rank : P.rank = Fintype.card ι := by
    rw [rank_eq_card_eigenvalues_ne_zero hP.isHermitian]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦
      ⟨fun hne ↦ lt_of_le_of_ne (hP.eigenvalues_nonneg k) hne.symm, ne_of_gt⟩)
  let W : Matrix m ι 𝕜 :=
    _root_.Matrix.of fun i k ↦ U i k.val * (((Real.sqrt (ev k.val))⁻¹ : ℝ) : 𝕜)
  have hUH_W : Uᴴ * W = _root_.Matrix.of fun a (k : ι) ↦
      if a = k.val then (((Real.sqrt (ev k.val))⁻¹ : ℝ) : 𝕜) else 0 := by
    ext a k
    have hUU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
    have hunit : (Uᴴ * U) a k.val = (1 : Matrix m m 𝕜) a k.val := by rw [hUU]
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.one_apply] at hunit
    simp only [_root_.Matrix.mul_apply, W, _root_.Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul,
      hunit]
    split_ifs <;> simp
  have hWPW : Wᴴ * P * W = 1 := by
    have hspec : P = U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      conv_lhs => rw [hP.isHermitian.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    have hassoc : Wᴴ * P * W = (Uᴴ * W)ᴴ * diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * W) := by
      rw [hspec, _root_.Matrix.conjTranspose_mul, _root_.Matrix.conjTranspose_conjTranspose]
      simp only [_root_.Matrix.mul_assoc]
    rw [hassoc, hUH_W]
    ext k l
    simp only [_root_.Matrix.mul_apply, conjTranspose_apply, _root_.Matrix.of_apply,
      diagonal_apply, _root_.Matrix.one_apply, mul_ite, mul_zero, apply_ite star, star_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal]
      have hsq : Real.sqrt (ev k.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr k.property)
      have hreal : (Real.sqrt (ev k.val))⁻¹ * ev k.val * (Real.sqrt (ev k.val))⁻¹ = 1 := by
        calc (Real.sqrt (ev k.val))⁻¹ * ev k.val * (Real.sqrt (ev k.val))⁻¹
            = (Real.sqrt (ev k.val))⁻¹ * (Real.sqrt (ev k.val) * Real.sqrt (ev k.val)) *
                (Real.sqrt (ev k.val))⁻¹ := by rw [Real.mul_self_sqrt (le_of_lt k.property)]
          _ = 1 := by field_simp [hsq]
      exact_mod_cast hreal
    · exact by have hval : l.val ≠ k.val := fun h ↦ hkl (Subtype.ext h.symm); simp [hkl, hval]
  let B : Matrix (ι × n) (ι × n) 𝕜 := (Wᴴ ⊗ₖ (1 : Matrix n n 𝕜)) * A * (W ⊗ₖ (1 : Matrix n n 𝕜))
  have hB_psd : B.PosSemidef := by
    have hBeq : B = (W ⊗ₖ (1 : Matrix n n 𝕜))ᴴ * A * (W ⊗ₖ (1 : Matrix n n 𝕜)) := by
      rw [conjTranspose_kronecker, conjTranspose_one]
    rw [hBeq]; exact hA.posSemidef.conjTranspose_mul_mul_same (W ⊗ₖ (1 : Matrix n n 𝕜))
  have hB_pt : (PaperLib.Matrix.partialTransposeLeft B).PosSemidef := by
    let W' : Matrix m ι 𝕜 := W.map star
    have hW'_conj : W'ᴴ = Wᵀ := by ext k i; simp [W', conjTranspose_apply, transpose_apply]
    have hW'_eq : (Wᴴ)ᵀ = W' := by ext i k; simp [W', conjTranspose_apply, transpose_apply]
    have hpt : PaperLib.Matrix.partialTransposeLeft B =
        (W' ⊗ₖ (1 : Matrix n n 𝕜))ᴴ * PaperLib.Matrix.partialTransposeLeft A *
          (W' ⊗ₖ (1 : Matrix n n 𝕜)) := by
      rw [← partialTransposeLeftRect_eq_partialTransposeLeft,
        partialTransposeLeftRect_mul_kronecker, partialTransposeLeftRect_eq_partialTransposeLeft,
        conjTranspose_kronecker, conjTranspose_one, hW'_conj, hW'_eq]
    rw [hpt]
    exact hA.posSemidef_partialTransposeLeft.conjTranspose_mul_mul_same (W' ⊗ₖ (1 : Matrix n n 𝕜))
  have hB_trR : B.partialTraceRight = 1 := by
    rw [partialTraceRight_kronecker_one_mul_mul_kronecker_one, hWPW]
  have h1subB : ((1 : Matrix (ι × n) (ι × n) 𝕜) - B).PosSemidef := by
    have hchoi := (isPPT_iff.mpr ⟨hB_psd, hB_pt⟩).partialTraceRight_kronecker_one_sub
    rwa [hB_trR, one_kronecker_one] at hchoi
  let β := hB_psd.isHermitian.eigenvalues
  have hβ_le : ∀ p : ι × n, β p ≤ 1 := by
    intro p
    let V : Matrix (ι × n) (ι × n) 𝕜 := hB_psd.isHermitian.eigenvectorUnitary
    have hVV : Vᴴ * V = 1 := by
      simpa [V, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hB_psd.isHermitian.eigenvectorUnitary
    have hdiag_eq : Vᴴ * ((1 : Matrix (ι × n) (ι × n) 𝕜) - B) * V =
        diagonal (fun q : ι × n ↦ ((1 - β q : ℝ) : 𝕜)) := by
      have h1 : (1 : Matrix (ι × n) (ι × n) 𝕜) - B =
          V * diagonal (fun q : ι × n ↦ ((1 - β q : ℝ) : 𝕜)) * Vᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, one_smul, one_mul,
          RCLike.ofReal_sub, RCLike.ofReal_one] using
          hB_psd.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : 𝕜)
      rw [h1, ← _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc, hVV, _root_.Matrix.one_mul,
        _root_.Matrix.mul_assoc, hVV, _root_.Matrix.mul_one]
    have hdiag_psd : (diagonal (fun q : ι × n ↦ ((1 - β q : ℝ) : 𝕜))).PosSemidef := by
      rw [← hdiag_eq]; exact h1subB.conjTranspose_mul_mul_same V
    linarith [RCLike.ofReal_nonneg.mp (posSemidef_diagonal_iff.mp hdiag_psd p)]
  have hcard_eq_sum : (Fintype.card ι : ℝ) = ∑ p : ι × n, β p := by
    have h1 : B.trace = (Fintype.card ι : 𝕜) := by
      rw [← trace_partialTraceRight, hB_trR, trace_one]
    have h2 : B.trace = ∑ p : ι × n, (β p : 𝕜) := by
      simpa using hB_psd.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    have hre := congrArg RCLike.re (h1.symm.trans h2)
    simpa [map_sum] using hre
  have hsum_le : ∑ p : ι × n, β p ≤ (B.rank : ℝ) := by
    rw [rank_eq_card_eigenvalues_ne_zero hB_psd.isHermitian]
    calc ∑ p : ι × n, β p ≤ ∑ p : ι × n, (if β p ≠ 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun p _ ↦ by
            split_ifs with hp
            · exact hβ_le p
            · simp [not_ne_iff.mp hp]
      _ = (Fintype.card {p : ι × n // β p ≠ 0} : ℝ) := by
          rw [Finset.sum_boole, Fintype.card_subtype]
  have hP_le_B : P.rank ≤ B.rank := by
    exact_mod_cast (show (P.rank : ℝ) ≤ (B.rank : ℝ) by rw [hP_rank, hcard_eq_sum]; exact hsum_le)
  exact hP_le_B.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- **PPT marginal rank lower bound (left partial trace)**: for any positive partial transpose
bipartite matrix `A : Matrix (m × n) (m × n) 𝕜` over `ℝ` or `ℂ`, the rank of its left partial
trace `A.partialTraceLeft` is at most the rank of `A`. -/
theorem IsPPT.rank_partialTraceLeft_le [Fintype m] [Finite n] {A : Matrix (m × n) (m × n) 𝕜}
    (hA : IsPPT A) : A.partialTraceLeft.rank ≤ A.rank := by
  have h := hA.blockSwap.rank_partialTraceRight_le
  have hsub : PaperLib.Matrix.blockSwap A =
      A.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m) := by
    ext ⟨r, i⟩ ⟨s, j⟩; simp
  rwa [partialTraceRight_blockSwap, hsub, rank_submatrix] at h

end PPTMarginalRank

end PaperLib.Matrix

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Block-Triangular Rank Bounds and Binomial Vandermonde Matrices

This module develops determinants, invertibility criteria, full row/column rank criteria, and
rank superadditivity lower bounds for fibered and sigma-indexed block-triangular matrices over
finite linearly ordered posets, together with the falling-factorial Pochhammer factorization,
square determinant formula, and general/characteristic-`p` full-rank theorems for binomial
Vandermonde matrices `((s i).choose j)`.

## Main declarations

- `Matrix.IsUpperBlockTriangularBy`, `Matrix.IsLowerBlockTriangularBy`, `Matrix.diagFiberBlock`:
  rectangular fibered upper/lower block-triangularity and diagonal fiber blocks with respect to row
  and column grouping maps `rGroup : R → α` and `cGroup : C → α`, with transpose duality and
  submatrix permanence.
- `Matrix.ofSigmaBlocks`: flattening of a heterogeneous block family
  `B : ∀ a b : α, Matrix (ρ a) (κ b) R₀` onto `(Σ a, ρ a) × (Σ b, κ b)`, with `diagFiberBlock`
  identification via `Equiv.sigmaSubtype`.
- `Matrix.IsUpperBlockTriangularBy.det_eq_prod`, `Matrix.IsLowerBlockTriangularBy.det_eq_prod`,
  `Matrix.IsUpperBlockTriangularBy.isUnit_iff`, `Matrix.IsLowerBlockTriangularBy.isUnit_iff`,
  `Matrix.det_ofSigmaBlocks_of_upper`, `Matrix.det_ofSigmaBlocks_of_lower`,
  `Matrix.isUnit_ofSigmaBlocks_iff_of_upper`, `Matrix.isUnit_ofSigmaBlocks_iff_of_lower`:
  square determinant factorizations and invertibility equivalences over arbitrary commutative rings.
- `Matrix.IsUpperBlockTriangularBy.linearIndependent_rows`,
  `Matrix.IsUpperBlockTriangularBy.rank_eq_card_rows`,
  `Matrix.IsLowerBlockTriangularBy.linearIndependent_rows`,
  `Matrix.IsLowerBlockTriangularBy.rank_eq_card_rows`,
  `Matrix.IsUpperBlockTriangularBy.linearIndependent_cols`,
  `Matrix.IsUpperBlockTriangularBy.mulVecLin_injective`,
  `Matrix.IsUpperBlockTriangularBy.rank_eq_card_cols`,
  `Matrix.IsLowerBlockTriangularBy.linearIndependent_cols`,
  `Matrix.IsLowerBlockTriangularBy.mulVecLin_injective`,
  `Matrix.IsLowerBlockTriangularBy.rank_eq_card_cols`,
  `Matrix.IsUpperBlockTriangularBy.sum_rank_diagFiberBlock_le`,
  `Matrix.IsLowerBlockTriangularBy.sum_rank_diagFiberBlock_le` (and `ofSigmaBlocks` counterparts):
  full row rank, full column rank, and general rank superadditivity lower bounds over fields.
- `Matrix.binomialVandermonde`, `Matrix.binomialVandermonde_mul_diagonal_factorial`,
  `Matrix.binomialVandermonde_mul_diagonal_factorial_eq_mul_pochhammer`,
  `Matrix.det_binomialVandermonde_mul_prod_factorial`,
  `Matrix.linearIndependent_cols_binomialVandermonde`,
  `Matrix.mulVecLin_binomialVandermonde_injective`,
  `Matrix.rank_binomialVandermonde_eq`,
  `Matrix.linearIndependent_cols_binomialVandermonde_of_charP`,
  `Matrix.rank_binomialVandermonde_eq_of_charP`,
  `Matrix.rank_transpose_binomialVandermonde_eq_min_of_charP`:
  binomial Vandermonde matrices, Pochhammer factorizations, determinant formula, and full-rank
  theorems over arbitrary fields and fields of positive characteristic `p`.
- `Matrix.exists_upperBlockTriangularBy_rat_witness`,
  `Matrix.exists_not_upperBlockTriangularBy_rank_lt_witness`,
  `Matrix.binomialVandermonde_char_three_rank_lt_witness`:
  concrete non-vacuity and hypothesis-sharpness witnesses over `ℚ` and `ZMod 3`.

## References

* Victor G. Zakharov, *Matrix method of polynomial solutions to constant coefficient PDE's*,
  arXiv:2111.07316 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Polynomial

/-! ### 1. Fibered and sigma-indexed block-triangular definitions and basic API -/

section FiberedDefs

variable {α R C R₀ : Type*}

/-- A matrix `M : Matrix R C R₀` is upper block-triangular with respect to row grouping
`rGroup : R → α` and column grouping `cGroup : C → α` if `M i j = 0` whenever
`cGroup j < rGroup i`. -/
def IsUpperBlockTriangularBy [LT α] [Zero R₀] (rGroup : R → α) (cGroup : C → α)
    (M : Matrix R C R₀) : Prop :=
  ∀ i j, cGroup j < rGroup i → M i j = 0

/-- Definitional unfolding of `Matrix.IsUpperBlockTriangularBy`. -/
theorem isUpperBlockTriangularBy_def [LT α] [Zero R₀] (rGroup : R → α) (cGroup : C → α)
    (M : Matrix R C R₀) :
    M.IsUpperBlockTriangularBy rGroup cGroup = ∀ i j, cGroup j < rGroup i → M i j = 0 := rfl

@[simp, grind =]
theorem isUpperBlockTriangularBy_iff [LT α] [Zero R₀] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C R₀} :
    M.IsUpperBlockTriangularBy rGroup cGroup ↔ ∀ i j, cGroup j < rGroup i → M i j = 0 := Iff.rfl

/-- A matrix `M : Matrix R C R₀` is lower block-triangular with respect to row grouping
`rGroup : R → α` and column grouping `cGroup : C → α` if `M i j = 0` whenever
`rGroup i < cGroup j`. -/
def IsLowerBlockTriangularBy [LT α] [Zero R₀] (rGroup : R → α) (cGroup : C → α)
    (M : Matrix R C R₀) : Prop :=
  ∀ i j, rGroup i < cGroup j → M i j = 0

/-- Definitional unfolding of `Matrix.IsLowerBlockTriangularBy`. -/
theorem isLowerBlockTriangularBy_def [LT α] [Zero R₀] (rGroup : R → α) (cGroup : C → α)
    (M : Matrix R C R₀) :
    M.IsLowerBlockTriangularBy rGroup cGroup = ∀ i j, rGroup i < cGroup j → M i j = 0 := rfl

@[simp, grind =]
theorem isLowerBlockTriangularBy_iff [LT α] [Zero R₀] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C R₀} :
    M.IsLowerBlockTriangularBy rGroup cGroup ↔ ∀ i j, rGroup i < cGroup j → M i j = 0 := Iff.rfl

/-- The diagonal fiber block of `M : Matrix R C R₀` over `a : α` with respect to row grouping
`rGroup : R → α` and column grouping `cGroup : C → α`. -/
def diagFiberBlock (rGroup : R → α) (cGroup : C → α) (M : Matrix R C R₀) (a : α) :
    Matrix {i : R // rGroup i = a} {j : C // cGroup j = a} R₀ :=
  of fun i j ↦ M i.val j.val

/-- Definitional unfolding of `Matrix.diagFiberBlock`. -/
theorem diagFiberBlock_def (rGroup : R → α) (cGroup : C → α) (M : Matrix R C R₀) (a : α) :
    M.diagFiberBlock rGroup cGroup a = of fun i j ↦ M i.val j.val := rfl

@[simp, grind =]
theorem diagFiberBlock_apply (rGroup : R → α) (cGroup : C → α) (M : Matrix R C R₀) (a : α)
    (i : {i : R // rGroup i = a}) (j : {j : C // cGroup j = a}) :
    M.diagFiberBlock rGroup cGroup a i j = M i.val j.val := rfl

/-- Transpose duality: `Mᵀ` is lower block-triangular with respect to `(cGroup, rGroup)` if and
only if `M` is upper block-triangular with respect to `(rGroup, cGroup)`. -/
theorem isLowerBlockTriangularBy_transpose_iff [LT α] [Zero R₀] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C R₀} :
    Mᵀ.IsLowerBlockTriangularBy cGroup rGroup ↔ M.IsUpperBlockTriangularBy rGroup cGroup :=
  ⟨fun h i j hij ↦ h j i hij, fun h j i hij ↦ h i j hij⟩

/-- Transpose duality: `Mᵀ` is upper block-triangular with respect to `(cGroup, rGroup)` if and
only if `M` is lower block-triangular with respect to `(rGroup, cGroup)`. -/
theorem isUpperBlockTriangularBy_transpose_iff [LT α] [Zero R₀] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C R₀} :
    Mᵀ.IsUpperBlockTriangularBy cGroup rGroup ↔ M.IsLowerBlockTriangularBy rGroup cGroup :=
  ⟨fun h i j hij ↦ h j i hij, fun h j i hij ↦ h i j hij⟩

/-- Order-dual symmetry: `M` is lower block-triangular with respect to `(rGroup, cGroup)` on `α`
if and only if `M` is upper block-triangular with respect to `(OrderDual.toDual ∘ rGroup,
OrderDual.toDual ∘ cGroup)` on `αᵒᵈ`. -/
theorem isLowerBlockTriangularBy_iff_toDual [LT α] [Zero R₀] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C R₀} :
    M.IsLowerBlockTriangularBy rGroup cGroup ↔
      M.IsUpperBlockTriangularBy (OrderDual.toDual ∘ rGroup) (OrderDual.toDual ∘ cGroup) := Iff.rfl

/-- Compatibility with `Matrix.BlockTriangular` on square matrices with identical row and column
grouping. -/
theorem isUpperBlockTriangularBy_self_iff_blockTriangular [LT α] [Zero R₀] {b : R → α}
    {M : Matrix R R R₀} : M.IsUpperBlockTriangularBy b b ↔ M.BlockTriangular b := Iff.rfl

/-- On square matrices with identical grouping `b : R → α`, `diagFiberBlock b b M a` coincides
with `M.toSquareBlock b a`. -/
theorem diagFiberBlock_self_eq_toSquareBlock (b : R → α) (M : Matrix R R R₀) (a : α) :
    M.diagFiberBlock b b a = M.toSquareBlock b a := rfl

/-- The diagonal fiber block of `Mᵀ` at `a` is the transpose of the diagonal fiber block of `M`
at `a`. -/
@[simp]
theorem diagFiberBlock_transpose (rGroup : R → α) (cGroup : C → α) (M : Matrix R C R₀) (a : α) :
    Mᵀ.diagFiberBlock cGroup rGroup a = (M.diagFiberBlock rGroup cGroup a)ᵀ := rfl

/-- Submatrix permanence for `IsUpperBlockTriangularBy`. -/
theorem IsUpperBlockTriangularBy.submatrix [LT α] [Zero R₀] {R' C' : Type*}
    {rGroup : R → α} {cGroup : C → α} {M : Matrix R C R₀}
    (hM : M.IsUpperBlockTriangularBy rGroup cGroup) (f : R' → R) (g : C' → C) :
    (M.submatrix f g).IsUpperBlockTriangularBy (rGroup ∘ f) (cGroup ∘ g) :=
  fun i' j' hlt ↦ hM (f i') (g j') hlt

/-- Submatrix permanence for `IsLowerBlockTriangularBy`. -/
theorem IsLowerBlockTriangularBy.submatrix [LT α] [Zero R₀] {R' C' : Type*}
    {rGroup : R → α} {cGroup : C → α} {M : Matrix R C R₀}
    (hM : M.IsLowerBlockTriangularBy rGroup cGroup) (f : R' → R) (g : C' → C) :
    (M.submatrix f g).IsLowerBlockTriangularBy (rGroup ∘ f) (cGroup ∘ g) :=
  fun i' j' hlt ↦ hM (f i') (g j') hlt

/-- Flatten a Sigma-indexed family of rectangular blocks `B : ∀ a b : α, Matrix (ρ a) (κ b) R₀`
into a single matrix indexed by `(Σ a, ρ a) × (Σ b, κ b)`. -/
def ofSigmaBlocks {ρ : α → Type*} {κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) R₀) : Matrix (Σ a, ρ a) (Σ b, κ b) R₀ :=
  of fun i j ↦ B i.1 j.1 i.2 j.2

/-- Definitional unfolding of `Matrix.ofSigmaBlocks`. -/
theorem ofSigmaBlocks_def {ρ : α → Type*} {κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) R₀) :
    ofSigmaBlocks B = of fun i j ↦ B i.1 j.1 i.2 j.2 := rfl

@[simp, grind =]
theorem ofSigmaBlocks_apply {ρ : α → Type*} {κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) R₀) (i : Σ a, ρ a) (j : Σ b, κ b) :
    ofSigmaBlocks B i j = B i.1 j.1 i.2 j.2 := rfl

/-- Transpose of `ofSigmaBlocks B` swaps block indices and transposes each individual block. -/
@[simp]
theorem ofSigmaBlocks_transpose {ρ : α → Type*} {κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) R₀) :
    (ofSigmaBlocks B)ᵀ = ofSigmaBlocks fun b a ↦ (B a b)ᵀ := rfl

/-- `ofSigmaBlocks B` is upper block-triangular with respect to `Sigma.fst` if and only if every
strictly lower block `B a b` (`b < a`) vanishes. -/
theorem isUpperBlockTriangularBy_ofSigmaBlocks_iff [LT α] [Zero R₀]
    {ρ : α → Type*} {κ : α → Type*} {B : ∀ a b : α, Matrix (ρ a) (κ b) R₀} :
    (ofSigmaBlocks B).IsUpperBlockTriangularBy Sigma.fst Sigma.fst ↔
      ∀ a b : α, b < a → B a b = 0 :=
  ⟨fun h a b hlt ↦ ext fun x y ↦ h ⟨a, x⟩ ⟨b, y⟩ hlt,
    fun h ⟨a, x⟩ ⟨b, y⟩ hlt ↦ congr_fun₂ (h a b hlt) x y⟩

/-- `ofSigmaBlocks B` is lower block-triangular with respect to `Sigma.fst` if and only if every
strictly upper block `B a b` (`a < b`) vanishes. -/
theorem isLowerBlockTriangularBy_ofSigmaBlocks_iff [LT α] [Zero R₀]
    {ρ : α → Type*} {κ : α → Type*} {B : ∀ a b : α, Matrix (ρ a) (κ b) R₀} :
    (ofSigmaBlocks B).IsLowerBlockTriangularBy Sigma.fst Sigma.fst ↔
      ∀ a b : α, a < b → B a b = 0 :=
  ⟨fun h a b hlt ↦ ext fun x y ↦ h ⟨a, x⟩ ⟨b, y⟩ hlt,
    fun h ⟨a, x⟩ ⟨b, y⟩ hlt ↦ congr_fun₂ (h a b hlt) x y⟩

/-- Reindexing the `a`-fiber of `ofSigmaBlocks B` along `Equiv.sigmaSubtype a` recovers the
diagonal block `B a a`. -/
theorem diagFiberBlock_ofSigmaBlocks_reindex {ρ : α → Type*} {κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) R₀) (a : α) :
    ((ofSigmaBlocks B).diagFiberBlock Sigma.fst Sigma.fst a).reindex
        (Equiv.sigmaSubtype a) (Equiv.sigmaSubtype a) = B a a :=
  ext fun _ _ ↦ rfl

end FiberedDefs

/-! ### 2. Square determinant factorization and invertibility over commutative rings -/

section SquareDeterminant

/-- **Fibered block-triangular determinant factorization (upper).** Over any commutative ring `R₀`,
if `M : Matrix R R R₀` is upper block-triangular with respect to `rGroup : R → α`, then `M.det`
equals the product of the determinants of its diagonal fiber blocks. -/
theorem IsUpperBlockTriangularBy.det_eq_prod {α R R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] [Fintype R] [DecidableEq R] {rGroup : R → α} {M : Matrix R R R₀}
    (hM : M.IsUpperBlockTriangularBy rGroup rGroup) :
    M.det = ∏ a : α, (M.diagFiberBlock rGroup rGroup a).det := by
  classical
  let e : (Σ a : α, {i : R // rGroup i = a}) ≃ R := Equiv.sigmaFiberEquiv rGroup
  have hre : M.det = (M.submatrix e e).det := (det_reindex_self e.symm M).symm
  have hbt : (M.submatrix e e).BlockTriangular Sigma.fst := by
    rintro ⟨a, i, rfl⟩ ⟨b, j, rfl⟩ hba; exact hM i j hba
  rw [hre, hbt.det_fintype]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  let ea : {u : Σ b : α, {i : R // rGroup i = b} // u.1 = a} ≃ {i : R // rGroup i = a} :=
    Equiv.sigmaSubtype a
  have hsub : (M.submatrix e e).toSquareBlock Sigma.fst a =
      (M.diagFiberBlock rGroup rGroup a).reindex ea.symm ea.symm := by
    ext ⟨⟨b, i, hi⟩, hba⟩ ⟨⟨b', j, hj⟩, hb'a⟩
    dsimp at hba hb'a; subst hba; subst hb'a; rfl
  rw [hsub, det_reindex_self]

/-- **Fibered block-triangular determinant factorization (lower).** Over any commutative ring `R₀`,
if `M : Matrix R R R₀` is lower block-triangular with respect to `rGroup : R → α`, then `M.det`
equals the product of the determinants of its diagonal fiber blocks. -/
theorem IsLowerBlockTriangularBy.det_eq_prod {α R R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] [Fintype R] [DecidableEq R] {rGroup : R → α} {M : Matrix R R R₀}
    (hM : M.IsLowerBlockTriangularBy rGroup rGroup) :
    M.det = ∏ a : α, (M.diagFiberBlock rGroup rGroup a).det := by
  rw [← det_transpose, (isUpperBlockTriangularBy_transpose_iff.mpr hM).det_eq_prod]
  simp only [diagFiberBlock_transpose, det_transpose]

/-- **Fibered block-triangular invertibility criterion (upper).** Over any commutative ring `R₀`,
an upper block-triangular square matrix `M` is a unit if and only if every diagonal fiber block is
a unit. -/
theorem IsUpperBlockTriangularBy.isUnit_iff {α R R₀ : Type*} [Finite α] [LinearOrder α]
    [CommRing R₀] [Fintype R] [DecidableEq R] {rGroup : R → α} {M : Matrix R R R₀}
    (hM : M.IsUpperBlockTriangularBy rGroup rGroup) :
    IsUnit M ↔ ∀ a : α, IsUnit (M.diagFiberBlock rGroup rGroup a) := by
  cases nonempty_fintype α
  simp_rw [isUnit_iff_isUnit_det, hM.det_eq_prod, IsUnit.prod_univ_iff]

/-- **Fibered block-triangular invertibility criterion (lower).** Over any commutative ring `R₀`,
a lower block-triangular square matrix `M` is a unit if and only if every diagonal fiber block is
a unit. -/
theorem IsLowerBlockTriangularBy.isUnit_iff {α R R₀ : Type*} [Finite α] [LinearOrder α]
    [CommRing R₀] [Fintype R] [DecidableEq R] {rGroup : R → α} {M : Matrix R R R₀}
    (hM : M.IsLowerBlockTriangularBy rGroup rGroup) :
    IsUnit M ↔ ∀ a : α, IsUnit (M.diagFiberBlock rGroup rGroup a) := by
  cases nonempty_fintype α
  simp_rw [isUnit_iff_isUnit_det, hM.det_eq_prod, IsUnit.prod_univ_iff]

/-- **Sigma-block determinant factorization (upper).** Over any commutative ring `R₀`, if
`B a b = 0` whenever `b < a`, then `(ofSigmaBlocks B).det = ∏ a, (B a a).det`. -/
theorem det_ofSigmaBlocks_of_upper {α R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀} (hB : ∀ a b : α, b < a → B a b = 0) :
    (ofSigmaBlocks B).det = ∏ a : α, (B a a).det := by
  rw [(isUpperBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).det_eq_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hre := congr_arg det (diagFiberBlock_ofSigmaBlocks_reindex B a)
  rwa [det_reindex_self] at hre

/-- **Sigma-block determinant factorization (lower).** Over any commutative ring `R₀`, if
`B a b = 0` whenever `a < b`, then `(ofSigmaBlocks B).det = ∏ a, (B a a).det`. -/
theorem det_ofSigmaBlocks_of_lower {α R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀} (hB : ∀ a b : α, a < b → B a b = 0) :
    (ofSigmaBlocks B).det = ∏ a : α, (B a a).det := by
  rw [(isLowerBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).det_eq_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hre := congr_arg det (diagFiberBlock_ofSigmaBlocks_reindex B a)
  rwa [det_reindex_self] at hre

/-- **Sigma-block invertibility criterion (upper).** Over any commutative ring `R₀`, if
`B a b = 0` whenever `b < a`, then `ofSigmaBlocks B` is a unit if and only if every `B a a` is a
unit. -/
theorem isUnit_ofSigmaBlocks_iff_of_upper {α R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀} (hB : ∀ a b : α, b < a → B a b = 0) :
    IsUnit (ofSigmaBlocks B) ↔ ∀ a : α, IsUnit (B a a) := by
  simp_rw [isUnit_iff_isUnit_det, det_ofSigmaBlocks_of_upper hB, IsUnit.prod_univ_iff]

/-- **Sigma-block invertibility criterion (lower).** Over any commutative ring `R₀`, if
`B a b = 0` whenever `a < b`, then `ofSigmaBlocks B` is a unit if and only if every `B a a` is a
unit. -/
theorem isUnit_ofSigmaBlocks_iff_of_lower {α R₀ : Type*} [Fintype α] [LinearOrder α]
    [CommRing R₀] {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀} (hB : ∀ a b : α, a < b → B a b = 0) :
    IsUnit (ofSigmaBlocks B) ↔ ∀ a : α, IsUnit (B a a) := by
  simp_rw [isUnit_iff_isUnit_det, det_ofSigmaBlocks_of_lower hB, IsUnit.prod_univ_iff]

end SquareDeterminant

/-! ### 3. Full row rank, full column rank, and rank superadditivity over fields -/

section FieldRank

private lemma linearIndependent_rows_iff_rank_eq_card {K m n : Type*} [Field K]
    [Fintype m] [Finite n] (A : Matrix m n K) :
    LinearIndependent K A ↔ A.rank = Fintype.card m := by
  change LinearIndependent K A.row ↔ A.rank = Fintype.card m
  rw [← A.finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

private lemma linearIndependent_cols_iff_rank_eq_card {K m n : Type*} [Field K]
    [Finite m] [Fintype n] (A : Matrix m n K) :
    LinearIndependent K Aᵀ ↔ A.rank = Fintype.card n := by
  rw [linearIndependent_rows_iff_rank_eq_card Aᵀ, rank_transpose]

/-- **Full row rank for upper block-triangular matrices (linear-independence hypothesis).** If `M`
is upper block-triangular with respect to `(rGroup, cGroup)` and every diagonal fiber block has
`K`-linearly independent rows, then the rows of `M` are `K`-linearly independent. -/
theorem IsUpperBlockTriangularBy.linearIndependent_rows {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite R] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)) :
    LinearIndependent K M := by
  classical
  cases nonempty_fintype R
  change LinearIndependent K M.row
  rw [← vecMul_injective_iff]
  intro v w hvw
  have hvw' : v ᵥ* M = w ᵥ* M := hvw
  have hsub : (v - w) ᵥ* M = 0 := by rw [sub_vecMul, hvw', sub_self]
  suffices hv0 : v - w = 0 by exact sub_eq_zero.mp hv0
  by_contra hne
  let u := v - w
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hne
  let S : Finset R := Finset.univ.filter fun i ↦ u i ≠ 0
  have hS : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  let a₀ : α := (S.image rGroup).min' (hS.image rGroup)
  have ha₀_mem : a₀ ∈ S.image rGroup := Finset.min'_mem _ _
  obtain ⟨i₀, hi₀S, ha₀_eq⟩ := Finset.mem_image.mp ha₀_mem
  have hu_lt : ∀ i : R, rGroup i < rGroup i₀ → u i = 0 := fun i hlt ↦ by
    by_contra hui
    have hi_mem : rGroup i ∈ S.image rGroup :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩, rfl⟩
    have hmin : a₀ ≤ rGroup i := Finset.min'_le _ _ hi_mem
    rw [← ha₀_eq] at hmin
    exact not_le_of_gt hlt hmin
  let uBlock : {i : R // rGroup i = rGroup i₀} → K := fun i ↦ u i.val
  have huBlock_mul : uBlock ᵥ* M.diagFiberBlock rGroup cGroup (rGroup i₀) = 0 := by
    ext j
    change ∑ i : {i : R // rGroup i = rGroup i₀}, u i.val * M i.val j.val = 0
    have hj : ∑ i : R, u i * M i j.val = 0 := congr_fun hsub j.val
    rw [← hj, (Finset.sum_subtype (Finset.univ.filter fun i : R ↦ rGroup i = rGroup i₀)
      (fun _ ↦ by simp) (fun i ↦ u i * M i j.val)).symm]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
    have hne_grp : rGroup i ≠ rGroup i₀ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi_not
    rcases lt_or_gt_of_ne hne_grp with hlt | hgt
    · rw [hu_lt i hlt, zero_mul]
    · rw [hM i j.val (j.property.symm ▸ hgt), mul_zero]
  have hli₀ : Function.Injective (M.diagFiberBlock rGroup cGroup (rGroup i₀)).vecMul :=
    vecMul_injective_iff.mpr (hdiag (rGroup i₀))
  have huBlock_zero : uBlock = 0 := hli₀ (by simpa only [zero_vecMul] using huBlock_mul)
  exact (Finset.mem_filter.mp hi₀S).2 (congr_fun huBlock_zero ⟨i₀, rfl⟩)

/-- **Full row rank for upper block-triangular matrices.** If `M` is upper block-triangular with
respect to `(rGroup, cGroup)` and every diagonal fiber block has linearly independent rows, then
`M.rank = Fintype.card R`. -/
theorem IsUpperBlockTriangularBy.rank_eq_card_rows {α R C K : Type*} [LinearOrder α]
    [Field K] [Fintype R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)) :
    M.rank = Fintype.card R :=
  (linearIndependent_rows_iff_rank_eq_card M).mp (hM.linearIndependent_rows hdiag)

/-- **Full row rank for upper block-triangular matrices (rank hypothesis).** -/
theorem IsUpperBlockTriangularBy.linearIndependent_rows_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {i : R // rGroup i = a}] [∀ a, Finite {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {i : R // rGroup i = a}) :
    LinearIndependent K M :=
  hM.linearIndependent_rows fun a ↦ (linearIndependent_rows_iff_rank_eq_card _).mpr (hdiag a)

/-- **Full row rank equality for upper block-triangular matrices (rank hypothesis).** -/
theorem IsUpperBlockTriangularBy.rank_eq_card_rows_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Fintype R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {i : R // rGroup i = a}]
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {i : R // rGroup i = a}) :
    M.rank = Fintype.card R :=
  (linearIndependent_rows_iff_rank_eq_card M).mp (hM.linearIndependent_rows_of_rank_eq hdiag)

/-- **Full row rank for lower block-triangular matrices (linear-independence hypothesis).** -/
theorem IsLowerBlockTriangularBy.linearIndependent_rows {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite R] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)) :
    LinearIndependent K M :=
  (isLowerBlockTriangularBy_iff_toDual.mp hM).linearIndependent_rows fun a ↦
    hdiag (OrderDual.ofDual a)

/-- **Full row rank for lower block-triangular matrices.** -/
theorem IsLowerBlockTriangularBy.rank_eq_card_rows {α R C K : Type*} [LinearOrder α]
    [Field K] [Fintype R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)) :
    M.rank = Fintype.card R :=
  (linearIndependent_rows_iff_rank_eq_card M).mp (hM.linearIndependent_rows hdiag)

/-- **Full row rank for lower block-triangular matrices (rank hypothesis).** -/
theorem IsLowerBlockTriangularBy.linearIndependent_rows_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {i : R // rGroup i = a}] [∀ a, Finite {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {i : R // rGroup i = a}) :
    LinearIndependent K M :=
  hM.linearIndependent_rows fun a ↦ (linearIndependent_rows_iff_rank_eq_card _).mpr (hdiag a)

/-- **Full row rank equality for lower block-triangular matrices (rank hypothesis).** -/
theorem IsLowerBlockTriangularBy.rank_eq_card_rows_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Fintype R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {i : R // rGroup i = a}]
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {i : R // rGroup i = a}) :
    M.rank = Fintype.card R :=
  (linearIndependent_rows_iff_rank_eq_card M).mp (hM.linearIndependent_rows_of_rank_eq hdiag)

/-- **Full column rank for upper block-triangular matrices (linear-independence hypothesis).** -/
theorem IsUpperBlockTriangularBy.linearIndependent_cols {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    LinearIndependent K Mᵀ :=
  (isLowerBlockTriangularBy_transpose_iff.mpr hM).linearIndependent_rows hdiag

/-- **Injectivity of `mulVecLin` for upper block-triangular matrices with full-column-rank diagonal
blocks.** -/
theorem IsUpperBlockTriangularBy.mulVecLin_injective {α R C K : Type*} [LinearOrder α]
    [Field K] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    Function.Injective M.mulVecLin :=
  mulVec_injective_iff.mpr (hM.linearIndependent_cols hdiag)

/-- **Full column rank equality for upper block-triangular matrices.** -/
theorem IsUpperBlockTriangularBy.rank_eq_card_cols {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    M.rank = Fintype.card C :=
  (linearIndependent_cols_iff_rank_eq_card M).mp (hM.linearIndependent_cols hdiag)

/-- **Full column rank for upper block-triangular matrices (rank hypothesis).** -/
theorem IsUpperBlockTriangularBy.linearIndependent_cols_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    LinearIndependent K Mᵀ :=
  hM.linearIndependent_cols fun a ↦ (linearIndependent_cols_iff_rank_eq_card _).mpr (hdiag a)

/-- **Injectivity of `mulVecLin` for upper block-triangular matrices (rank hypothesis).** -/
theorem IsUpperBlockTriangularBy.mulVecLin_injective_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    Function.Injective M.mulVecLin :=
  mulVec_injective_iff.mpr (hM.linearIndependent_cols_of_rank_eq hdiag)

/-- **Full column rank equality for upper block-triangular matrices (rank hypothesis).** -/
theorem IsUpperBlockTriangularBy.rank_eq_card_cols_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    M.rank = Fintype.card C :=
  (linearIndependent_cols_iff_rank_eq_card M).mp (hM.linearIndependent_cols_of_rank_eq hdiag)

/-- **Full column rank for lower block-triangular matrices (linear-independence hypothesis).** -/
theorem IsLowerBlockTriangularBy.linearIndependent_cols {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    LinearIndependent K Mᵀ :=
  (isUpperBlockTriangularBy_transpose_iff.mpr hM).linearIndependent_rows hdiag

/-- **Injectivity of `mulVecLin` for lower block-triangular matrices with full-column-rank diagonal
blocks.** -/
theorem IsLowerBlockTriangularBy.mulVecLin_injective {α R C K : Type*} [LinearOrder α]
    [Field K] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    Function.Injective M.mulVecLin :=
  mulVec_injective_iff.mpr (hM.linearIndependent_cols hdiag)

/-- **Full column rank equality for lower block-triangular matrices.** -/
theorem IsLowerBlockTriangularBy.rank_eq_card_cols {α R C K : Type*} [LinearOrder α]
    [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α, LinearIndependent K (M.diagFiberBlock rGroup cGroup a)ᵀ) :
    M.rank = Fintype.card C :=
  (linearIndependent_cols_iff_rank_eq_card M).mp (hM.linearIndependent_cols hdiag)

/-- **Full column rank for lower block-triangular matrices (rank hypothesis).** -/
theorem IsLowerBlockTriangularBy.linearIndependent_cols_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    LinearIndependent K Mᵀ :=
  hM.linearIndependent_cols fun a ↦ (linearIndependent_cols_iff_rank_eq_card _).mpr (hdiag a)

/-- **Injectivity of `mulVecLin` for lower block-triangular matrices (rank hypothesis).** -/
theorem IsLowerBlockTriangularBy.mulVecLin_injective_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    Function.Injective M.mulVecLin :=
  mulVec_injective_iff.mpr (hM.linearIndependent_cols_of_rank_eq hdiag)

/-- **Full column rank equality for lower block-triangular matrices (rank hypothesis).** -/
theorem IsLowerBlockTriangularBy.rank_eq_card_cols_of_rank_eq {α R C K : Type*}
    [LinearOrder α] [Field K] [Finite R] [Fintype C] {rGroup : R → α} {cGroup : C → α}
    [∀ a, Fintype {j : C // cGroup j = a}]
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup)
    (hdiag : ∀ a : α,
      (M.diagFiberBlock rGroup cGroup a).rank = Fintype.card {j : C // cGroup j = a}) :
    M.rank = Fintype.card C :=
  (linearIndependent_cols_iff_rank_eq_card M).mp (hM.linearIndependent_cols_of_rank_eq hdiag)

private lemma exists_row_embedding_linearIndependent {K m n : Type*} [Field K] [Finite m]
    [Finite n] (A : Matrix m n K) :
    ∃ ι : Fin A.rank ↪ m, LinearIndependent K (A.submatrix ι id) := by
  obtain ⟨κ, f, hf_inj, hspan, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective f hf_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : A.rank = Fintype.card κ := by
    rw [← A.finrank_span_range_row, ← hspan, linearIndependent_iff_card_eq_finrank_span.mp hli,
      Set.finrank]
  let e : Fin A.rank ≃ κ := (Fin.castOrderIso hcard).toEquiv.trans (Fintype.equivFin κ).symm
  exact ⟨e.toEmbedding.trans ⟨f, hf_inj⟩, hli.comp e e.injective⟩

/-- **Rank superadditivity lower bound for upper block-triangular matrices.** Over any field `K`,
the rank of an upper block-triangular matrix is at least the sum of the ranks of its diagonal
fiber blocks. -/
theorem IsUpperBlockTriangularBy.sum_rank_diagFiberBlock_le {α R C K : Type*} [Fintype α]
    [LinearOrder α] [Field K] [Finite R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsUpperBlockTriangularBy rGroup cGroup) :
    ∑ a : α, (M.diagFiberBlock rGroup cGroup a).rank ≤ M.rank := by
  let r : α → ℕ := fun a ↦ (M.diagFiberBlock rGroup cGroup a).rank
  choose ι hι using fun a : α ↦
    exists_row_embedding_linearIndependent (M.diagFiberBlock rGroup cGroup a)
  let rowMap : (Σ a : α, Fin (r a)) → R := fun p ↦ (ι p.1 p.2).val
  let N : Matrix (Σ a : α, Fin (r a)) C K := M.submatrix rowMap id
  have hgrp : rGroup ∘ rowMap = Sigma.fst := funext fun ⟨a, t⟩ ↦ (ι a t).property
  have hN_bt : N.IsUpperBlockTriangularBy Sigma.fst cGroup := hgrp ▸ hM.submatrix rowMap id
  have hN_diag : ∀ a : α, LinearIndependent K (N.diagFiberBlock Sigma.fst cGroup a) := fun a ↦ by
    let ea : {p : Σ b : α, Fin (r b) // p.1 = a} ≃ Fin (r a) := Equiv.sigmaSubtype a
    have hsub : N.diagFiberBlock Sigma.fst cGroup a =
        ((M.diagFiberBlock rGroup cGroup a).submatrix (ι a) id).submatrix ea id := by
      ext ⟨⟨b, t⟩, hba⟩ j; dsimp at hba; subst hba; rfl
    exact hsub ▸ (hι a).comp ea ea.injective
  calc ∑ a : α, r a = Fintype.card (Σ a : α, Fin (r a)) := by simp [Fintype.card_sigma]
    _ = N.rank := (hN_bt.rank_eq_card_rows hN_diag).symm
    _ ≤ M.rank := rank_submatrix_le M rowMap id

/-- **Rank superadditivity lower bound for lower block-triangular matrices.** Over any field `K`,
the rank of a lower block-triangular matrix is at least the sum of the ranks of its diagonal
fiber blocks. -/
theorem IsLowerBlockTriangularBy.sum_rank_diagFiberBlock_le {α R C K : Type*} [Fintype α]
    [LinearOrder α] [Field K] [Finite R] [Finite C] {rGroup : R → α} {cGroup : C → α}
    {M : Matrix R C K} (hM : M.IsLowerBlockTriangularBy rGroup cGroup) :
    ∑ a : α, (M.diagFiberBlock rGroup cGroup a).rank ≤ M.rank := by
  calc ∑ a : α, (M.diagFiberBlock rGroup cGroup a).rank
      = ∑ a : α, (Mᵀ.diagFiberBlock cGroup rGroup a).rank :=
          Finset.sum_congr rfl fun a _ ↦ by rw [diagFiberBlock_transpose, rank_transpose]
    _ ≤ Mᵀ.rank := (isUpperBlockTriangularBy_transpose_iff.mpr hM).sum_rank_diagFiberBlock_le
    _ = M.rank := rank_transpose M

end FieldRank

/-! ### 4. Sigma-indexed block matrix rank and linear-independence corollaries -/

section SigmaFieldRank

private lemma linearIndependent_diagFiberBlock_ofSigmaBlocks_iff {α K : Type*} [Field K]
    {ρ κ : α → Type*} (B : ∀ a b : α, Matrix (ρ a) (κ b) K) (a : α) :
    LinearIndependent K ((ofSigmaBlocks B).diagFiberBlock Sigma.fst Sigma.fst a) ↔
      LinearIndependent K (B a a) := by
  let e : {p : Σ b : α, ρ b // p.1 = a} ≃ ρ a := Equiv.sigmaSubtype a
  let eC : {q : Σ b : α, κ b // q.1 = a} ≃ κ a := Equiv.sigmaSubtype a
  have hrel : (ofSigmaBlocks B).diagFiberBlock Sigma.fst Sigma.fst a = (B a a).submatrix e eC := by
    ext ⟨⟨b, x⟩, hb⟩ ⟨⟨b', y⟩, hb'⟩; dsimp at hb hb'; subst hb; subst hb'; rfl
  rw [hrel]
  change LinearIndependent K (((B a a).submatrix id eC).row ∘ e) ↔ LinearIndependent K (B a a).row
  rw [linearIndependent_equiv e]
  let L : (κ a → K) ≃ₗ[K] ({q : Σ b : α, κ b // q.1 = a} → K) := LinearEquiv.funCongrLeft K K eC
  exact ⟨fun h ↦ LinearIndependent.of_comp L.toLinearMap h, fun h ↦ h.map' L.toLinearMap L.ker⟩

private lemma rank_diagFiberBlock_ofSigmaBlocks {α K : Type*}
    [Field K] {ρ κ : α → Type*}
    (B : ∀ a b : α, Matrix (ρ a) (κ b) K) (a : α) :
    ((ofSigmaBlocks B).diagFiberBlock Sigma.fst Sigma.fst a).rank = (B a a).rank := by
  rw [← diagFiberBlock_ofSigmaBlocks_reindex B a, rank_reindex]

/-- **Sigma-block full row rank (upper).** -/
theorem linearIndependent_rows_ofSigmaBlocks_of_upper {α K : Type*} [Finite α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)) :
    LinearIndependent K (ofSigmaBlocks B) :=
  (isUpperBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).linearIndependent_rows fun a ↦
    (linearIndependent_diagFiberBlock_ofSigmaBlocks_iff B a).mpr (hdiag a)

/-- **Sigma-block full row rank (lower).** -/
theorem linearIndependent_rows_ofSigmaBlocks_of_lower {α K : Type*} [Finite α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)) :
    LinearIndependent K (ofSigmaBlocks B) :=
  (isLowerBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).linearIndependent_rows fun a ↦
    (linearIndependent_diagFiberBlock_ofSigmaBlocks_iff B a).mpr (hdiag a)

/-- **Sigma-block full row rank equality (upper).** -/
theorem rank_ofSigmaBlocks_eq_card_rows_of_upper {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Fintype (ρ a)] [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0)
    (hdiag : ∀ a : α, (B a a).rank = Fintype.card (ρ a)) :
    (ofSigmaBlocks B).rank = Fintype.card (Σ a, ρ a) :=
  (isUpperBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).rank_eq_card_rows_of_rank_eq fun a ↦ by
    rw [rank_diagFiberBlock_ofSigmaBlocks, hdiag a]
    exact Fintype.card_congr (Equiv.sigmaSubtype a).symm

/-- **Sigma-block full row rank equality (lower).** -/
theorem rank_ofSigmaBlocks_eq_card_rows_of_lower {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Fintype (ρ a)] [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0)
    (hdiag : ∀ a : α, (B a a).rank = Fintype.card (ρ a)) :
    (ofSigmaBlocks B).rank = Fintype.card (Σ a, ρ a) :=
  (isLowerBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).rank_eq_card_rows_of_rank_eq fun a ↦ by
    rw [rank_diagFiberBlock_ofSigmaBlocks, hdiag a]
    exact Fintype.card_congr (Equiv.sigmaSubtype a).symm

/-- **Sigma-block full column rank (upper).** -/
theorem linearIndependent_cols_ofSigmaBlocks_of_upper {α K : Type*} [Finite α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)ᵀ) :
    LinearIndependent K (ofSigmaBlocks B)ᵀ := by
  rw [ofSigmaBlocks_transpose]
  exact linearIndependent_rows_ofSigmaBlocks_of_lower (fun a b hab ↦ by simp [hB b a hab]) hdiag

/-- **Sigma-block full column rank (lower).** -/
theorem linearIndependent_cols_ofSigmaBlocks_of_lower {α K : Type*} [Finite α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)ᵀ) :
    LinearIndependent K (ofSigmaBlocks B)ᵀ := by
  rw [ofSigmaBlocks_transpose]
  exact linearIndependent_rows_ofSigmaBlocks_of_upper (fun a b hab ↦ by simp [hB b a hab]) hdiag

/-- **Sigma-block `mulVecLin` injectivity (upper).** -/
theorem mulVecLin_ofSigmaBlocks_injective_of_upper {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ b, Fintype (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)ᵀ) :
    Function.Injective (ofSigmaBlocks B).mulVecLin :=
  mulVec_injective_iff.mpr (linearIndependent_cols_ofSigmaBlocks_of_upper hB hdiag)

/-- **Sigma-block `mulVecLin` injectivity (lower).** -/
theorem mulVecLin_ofSigmaBlocks_injective_of_lower {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ b, Fintype (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0)
    (hdiag : ∀ a : α, LinearIndependent K (B a a)ᵀ) :
    Function.Injective (ofSigmaBlocks B).mulVecLin :=
  mulVec_injective_iff.mpr (linearIndependent_cols_ofSigmaBlocks_of_lower hB hdiag)

/-- **Sigma-block full column rank equality (upper).** -/
theorem rank_ofSigmaBlocks_eq_card_cols_of_upper {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)] [∀ b, Fintype (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0)
    (hdiag : ∀ a : α, (B a a).rank = Fintype.card (κ a)) :
    (ofSigmaBlocks B).rank = Fintype.card (Σ b, κ b) :=
  (isUpperBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).rank_eq_card_cols_of_rank_eq fun a ↦ by
    rw [rank_diagFiberBlock_ofSigmaBlocks, hdiag a]
    exact Fintype.card_congr (Equiv.sigmaSubtype a).symm

/-- **Sigma-block full column rank equality (lower).** -/
theorem rank_ofSigmaBlocks_eq_card_cols_of_lower {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)] [∀ b, Fintype (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0)
    (hdiag : ∀ a : α, (B a a).rank = Fintype.card (κ a)) :
    (ofSigmaBlocks B).rank = Fintype.card (Σ b, κ b) :=
  (isLowerBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).rank_eq_card_cols_of_rank_eq fun a ↦ by
    rw [rank_diagFiberBlock_ofSigmaBlocks, hdiag a]
    exact Fintype.card_congr (Equiv.sigmaSubtype a).symm

/-- **Sigma-block rank superadditivity lower bound (upper).** -/
theorem sum_rank_le_rank_ofSigmaBlocks_of_upper {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)] [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, b < a → B a b = 0) :
    ∑ a : α, (B a a).rank ≤ (ofSigmaBlocks B).rank := by
  rw [Finset.sum_congr rfl fun a _ ↦ (rank_diagFiberBlock_ofSigmaBlocks B a).symm]
  exact (isUpperBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).sum_rank_diagFiberBlock_le

/-- **Sigma-block rank superadditivity lower bound (lower).** -/
theorem sum_rank_le_rank_ofSigmaBlocks_of_lower {α K : Type*} [Fintype α] [LinearOrder α]
    [Field K] {ρ κ : α → Type*} [∀ a, Finite (ρ a)] [∀ b, Finite (κ b)]
    {B : ∀ a b : α, Matrix (ρ a) (κ b) K} (hB : ∀ a b : α, a < b → B a b = 0) :
    ∑ a : α, (B a a).rank ≤ (ofSigmaBlocks B).rank := by
  rw [Finset.sum_congr rfl fun a _ ↦ (rank_diagFiberBlock_ofSigmaBlocks B a).symm]
  exact (isLowerBlockTriangularBy_ofSigmaBlocks_iff.mpr hB).sum_rank_diagFiberBlock_le

end SigmaFieldRank

/-! ### 5. Binomial Vandermonde matrices, Pochhammer factorization, and characteristic-`p` rank -/

section BinomialVandermondeDefs

/-- The `ι × Fin k` binomial Vandermonde matrix over `R` with `(i, j)`-entry `((s i).choose j : R)`.
-/
def binomialVandermonde {ι : Type*} (s : ι → ℕ) (k : ℕ) (R : Type*) [Semiring R] :
    Matrix ι (Fin k) R :=
  of fun i j ↦ ((s i).choose j.val : R)

/-- Definitional unfolding of `Matrix.binomialVandermonde`. -/
theorem binomialVandermonde_def {ι : Type*} (s : ι → ℕ) (k : ℕ) (R : Type*) [Semiring R] :
    binomialVandermonde s k R = of fun i j ↦ ((s i).choose j.val : R) := rfl

@[simp, grind =]
theorem binomialVandermonde_apply {ι : Type*} (s : ι → ℕ) (k : ℕ) (R : Type*) [Semiring R]
    (i : ι) (j : Fin k) :
    binomialVandermonde s k R i j = ((s i).choose j.val : R) := rfl

/-- Naturality of `binomialVandermonde` under a row reindexing `f : ι' → ι`. -/
@[simp]
theorem binomialVandermonde_submatrix_id {ι ι' : Type*} (s : ι → ℕ) (k : ℕ) (R : Type*)
    [Semiring R] (f : ι' → ι) :
    (binomialVandermonde s k R).submatrix f id = binomialVandermonde (s ∘ f) k R := rfl

end BinomialVandermondeDefs

section BinomialVandermondeCommRing

/-- The `k × k` upper unitriangular matrix of coefficients of the descending Pochhammer polynomials
`descPochhammer R b` (`0 ≤ a, b < k`). -/
noncomputable def descPochhammerCoeffMatrix (R : Type*) [Ring R] (k : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  of fun a b ↦ (descPochhammer R b.val).coeff a.val

/-- Definitional unfolding of `Matrix.descPochhammerCoeffMatrix`. -/
theorem descPochhammerCoeffMatrix_def (R : Type*) [Ring R] (k : ℕ) :
    descPochhammerCoeffMatrix R k = of fun a b ↦ (descPochhammer R b.val).coeff a.val := rfl

@[simp, grind =]
theorem descPochhammerCoeffMatrix_apply (R : Type*) [Ring R] (k : ℕ) (a b : Fin k) :
    descPochhammerCoeffMatrix R k a b = (descPochhammer R b.val).coeff a.val := rfl

/-- `descPochhammerCoeffMatrix R k` is upper triangular over any ring `R`. -/
theorem isUpperTriangular_descPochhammerCoeffMatrix (R : Type*) [Ring R] (k : ℕ) :
    (descPochhammerCoeffMatrix R k).IsUpperTriangular := by
  by_cases hR : Nontrivial R
  · exact matrixOfPolynomials_isUpperTriangular (fun b : Fin k ↦ descPochhammer R b.val)
      fun b ↦ (TauCeti.descPochhammer_natDegree b.val).le
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact fun _ _ _ ↦ Subsingleton.elim _ _

/-- Over any commutative ring `R`, `descPochhammerCoeffMatrix R k` has determinant `1`. -/
@[simp]
theorem det_descPochhammerCoeffMatrix (R : Type*) [CommRing R] (k : ℕ) :
    (descPochhammerCoeffMatrix R k).det = 1 := by
  nontriviality R
  exact det_matrixOfPolynomials (fun b : Fin k ↦ descPochhammer R b.val)
    (fun b ↦ TauCeti.descPochhammer_natDegree b.val) (fun b ↦ TauCeti.monic_descPochhammer b.val)

/-- Over any commutative ring `R`, `descPochhammerCoeffMatrix R k` is a unit in
`Matrix (Fin k) (Fin k) R`. -/
theorem isUnit_descPochhammerCoeffMatrix (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (descPochhammerCoeffMatrix R k) := by
  rw [isUnit_iff_isUnit_det, det_descPochhammerCoeffMatrix]; exact isUnit_one

/-- Multiplying `binomialVandermonde s k R` on the right by the diagonal factorial matrix yields
the falling-factorial (`descPochhammer`) evaluation matrix. -/
theorem binomialVandermonde_mul_diagonal_factorial {ι R : Type*} [CommRing R] (s : ι → ℕ) (k : ℕ) :
    binomialVandermonde s k R * diagonal (fun j : Fin k ↦ ((j : ℕ).factorial : R)) =
      of fun i (j : Fin k) ↦ (descPochhammer R j.val).eval (s i : R) := by
  ext i j
  rw [mul_diagonal, binomialVandermonde_apply, of_apply,
    descPochhammer_eval_eq_descFactorial R (s i) j.val,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

/-- Factorization of `binomialVandermonde s k R * diagonal (j !)` into the rectangular power
Vandermonde matrix `(s i : R) ^ a` times the upper unitriangular Pochhammer coefficient matrix. -/
theorem binomialVandermonde_mul_diagonal_factorial_eq_mul_pochhammer {ι R : Type*} [CommRing R]
    (s : ι → ℕ) (k : ℕ) :
    binomialVandermonde s k R * diagonal (fun j : Fin k ↦ ((j : ℕ).factorial : R)) =
      of (fun i (a : Fin k) ↦ (s i : R) ^ (a : ℕ)) * descPochhammerCoeffMatrix R k := by
  rw [binomialVandermonde_mul_diagonal_factorial]
  nontriviality R
  ext i j
  rw [of_apply, Matrix.mul_apply, eval_eq_sum]
  have hsupp : (descPochhammer R j.val).support ⊆ Finset.range k :=
    supp_subset_range <| (TauCeti.descPochhammer_natDegree (R := R) j.val).trans_lt j.isLt
  rw [Polynomial.sum_eq_of_subset _ (fun n ↦ zero_mul ((s i : R) ^ n)) hsupp,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [of_apply, descPochhammerCoeffMatrix_apply, mul_comm]

/-- **Square determinant identity for binomial Vandermonde matrices.** Over any commutative ring
`R`, `(binomialVandermonde s k R).det * ∏ j : Fin k, (j.1.factorial : R)` equals the Vandermonde
determinant `(vandermonde fun i ↦ (s i : R)).det`. -/
theorem det_binomialVandermonde_mul_prod_factorial {R : Type*} [CommRing R] {k : ℕ}
    (s : Fin k → ℕ) :
    (binomialVandermonde s k R).det * (∏ j : Fin k, ((j : ℕ).factorial : R)) =
      (vandermonde fun i : Fin k ↦ (s i : R)).det := by
  have hfac := congr_arg det
    (binomialVandermonde_mul_diagonal_factorial_eq_mul_pochhammer (R := R) s k)
  rwa [det_mul, det_diagonal, det_mul, det_descPochhammerCoeffMatrix, mul_one] at hfac

end BinomialVandermondeCommRing

section BinomialVandermondeField

/-- Over an integral domain `R`, a square binomial Vandermonde matrix `binomialVandermonde s k R`
has nonzero determinant if and only if every `j!` (`j < k`) is nonzero in `R` and `i ↦ (s i : R)`
is injective. Notice that if `i ↦ (s i : R)` is already injective, `(vandermonde (s · : R)).det ≠ 0`
implies both `(binomialVandermonde s k R).det ≠ 0` and `∀ j : Fin k, (j.1.factorial : R) ≠ 0`
automatically! -/
theorem det_binomialVandermonde_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {s : Fin k → ℕ} :
    (binomialVandermonde s k R).det ≠ 0 ∧ (∀ j : Fin k, ((j : ℕ).factorial : R) ≠ 0) ↔
      Function.Injective (fun i : Fin k ↦ (s i : R)) := by
  rw [← det_vandermonde_ne_zero_iff, ← det_binomialVandermonde_mul_prod_factorial,
    mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp

/-- **Full column rank of `binomialVandermonde` over an arbitrary field.** If `k ≤ Fintype.card ι`
and `i ↦ (s i : K)` is injective, then `(binomialVandermonde s k K).rank = k` (and every `j!` for
`j < k` is automatically nonzero in `K` since `k` distinct naturals inject into `K`). -/
theorem rank_binomialVandermonde_eq {K ι : Type*} [Field K] [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (hk : k ≤ Fintype.card ι) (hinj : Function.Injective (fun i : ι ↦ (s i : K))) :
    (binomialVandermonde s k K).rank = k := by
  obtain ⟨e⟩ : Nonempty (Fin k ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hk)
  have hsub_det : (binomialVandermonde (s ∘ e) k K).det ≠ 0 :=
    (det_binomialVandermonde_ne_zero_iff.mpr (hinj.comp e.injective)).1
  refine le_antisymm (by simpa only [Fintype.card_fin] using
    (binomialVandermonde s k K).rank_le_card_width) ?_
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (binomialVandermonde (s ∘ e) k K).rank := (rank_of_det_ne_zero hsub_det).symm
    _ = ((binomialVandermonde s k K).submatrix e id).rank := rfl
    _ ≤ (binomialVandermonde s k K).rank := rank_submatrix_le _ e id

/-- **Injectivity of `mulVecLin` for `binomialVandermonde` over an arbitrary field.** -/
theorem mulVecLin_binomialVandermonde_injective {K ι : Type*} [Field K] [Fintype ι] {s : ι → ℕ}
    {k : ℕ} (hk : k ≤ Fintype.card ι) (hinj : Function.Injective (fun i : ι ↦ (s i : K))) :
    Function.Injective (binomialVandermonde s k K).mulVecLin := by
  rw [coe_mulVecLin, ← rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  exact rank_binomialVandermonde_eq hk hinj

/-- **Linear independence of columns of `binomialVandermonde` over an arbitrary field.** -/
theorem linearIndependent_cols_binomialVandermonde {K ι : Type*} [Field K] [Fintype ι] {s : ι → ℕ}
    {k : ℕ} (hk : k ≤ Fintype.card ι) (hinj : Function.Injective (fun i : ι ↦ (s i : K))) :
    LinearIndependent K (binomialVandermonde s k K)ᵀ :=
  mulVec_injective_iff.mp (mulVecLin_binomialVandermonde_injective hk hinj)

private lemma charP_cast_injective_aux (K : Type*) [Field K] {p m : ℕ} [CharP K p]
    {s : Fin m → ℕ} (hs_inj : Function.Injective s) (hs_lt : ∀ i, s i < p) :
    Function.Injective (fun i : Fin m ↦ (s i : K)) := fun i₁ i₂ hcast ↦
  hs_inj (CharP.natCast_injOn_Iio K p (hs_lt i₁) (hs_lt i₂) hcast)

/-- **Characteristic-`p` full column rank of `binomialVandermonde` (injective `s`).** Over a field
`K` of characteristic `p`, if `s : Fin m → ℕ` is injective with `s i < p` for all `i` and
`k ≤ m`, then `(binomialVandermonde s k K).rank = k`. -/
theorem rank_binomialVandermonde_eq_of_charP (K : Type*) [Field K] {p m k : ℕ} [CharP K p]
    {s : Fin m → ℕ} (hs_inj : Function.Injective s) (hs_lt : ∀ i, s i < p) (hk : k ≤ m) :
    (binomialVandermonde s k K).rank = k :=
  rank_binomialVandermonde_eq (by simpa only [Fintype.card_fin] using hk)
    (charP_cast_injective_aux K hs_inj hs_lt)

/-- **Characteristic-`p` injectivity of `mulVecLin` for `binomialVandermonde` (injective `s`).** -/
theorem mulVecLin_binomialVandermonde_injective_of_charP (K : Type*) [Field K] {p m k : ℕ}
    [CharP K p] {s : Fin m → ℕ} (hs_inj : Function.Injective s)
    (hs_lt : ∀ i, s i < p) (hk : k ≤ m) :
    Function.Injective (binomialVandermonde s k K).mulVecLin :=
  mulVecLin_binomialVandermonde_injective (by simpa only [Fintype.card_fin] using hk)
    (charP_cast_injective_aux K hs_inj hs_lt)

/-- **Characteristic-`p` linear independence of columns of `binomialVandermonde` (injective `s`).**
-/
theorem linearIndependent_cols_binomialVandermonde_of_charP (K : Type*) [Field K] {p m k : ℕ}
    [CharP K p] {s : Fin m → ℕ} (hs_inj : Function.Injective s)
    (hs_lt : ∀ i, s i < p) (hk : k ≤ m) :
    LinearIndependent K (binomialVandermonde s k K)ᵀ :=
  mulVec_injective_iff.mp (mulVecLin_binomialVandermonde_injective_of_charP K hs_inj hs_lt hk)

/-- **Characteristic-`p` linear independence of columns of `binomialVandermonde` (`StrictMono s`).**
-/
theorem linearIndependent_cols_binomialVandermonde_of_strictMono_charP (K : Type*) [Field K]
    {p m k : ℕ} [CharP K p] {s : Fin m → ℕ} (hs : StrictMono s)
    (hs_lt : ∀ i, s i < p) (hk : k ≤ m) :
    LinearIndependent K (binomialVandermonde s k K)ᵀ :=
  linearIndependent_cols_binomialVandermonde_of_charP K hs.injective hs_lt hk

/-- **Characteristic-`p` full column rank of `binomialVandermonde` (`StrictMono s`).** -/
theorem rank_binomialVandermonde_eq_of_strictMono_charP (K : Type*) [Field K] {p m k : ℕ}
    [CharP K p] {s : Fin m → ℕ} (hs : StrictMono s) (hs_lt : ∀ i, s i < p) (hk : k ≤ m) :
    (binomialVandermonde s k K).rank = k :=
  rank_binomialVandermonde_eq_of_charP K hs.injective hs_lt hk

/-- **Transposed rectangular rank formula `min (D + 1) n` in characteristic `p`.** Over any field
`K` of characteristic `p`, for injective `s : Fin n → ℕ` with `s i < p` and any `D : ℕ`, the
`(D + 1) × n` matrix `((s j).choose t : K)` has rank `min (D + 1) n`. -/
theorem rank_transpose_binomialVandermonde_eq_min_of_charP (K : Type*) [Field K] {p n : ℕ}
    [CharP K p] {s : Fin n → ℕ} (hs_inj : Function.Injective s)
    (hs_lt : ∀ i, s i < p) (D : ℕ) :
    (binomialVandermonde s (D + 1) K)ᵀ.rank = min (D + 1) n := by
  rw [rank_transpose]
  by_cases hle : D + 1 ≤ n
  · rw [min_eq_left hle]
    exact rank_binomialVandermonde_eq_of_charP K hs_inj hs_lt hle
  · have hnle : n ≤ D + 1 := Nat.le_of_not_ge hle
    rw [min_eq_right hnle]
    refine le_antisymm
      (by simpa only [Fintype.card_fin] using
        (binomialVandermonde s (D + 1) K).rank_le_card_height) ?_
    have hsub : (binomialVandermonde s (D + 1) K).submatrix id (Fin.castLE hnle) =
        binomialVandermonde s n K := ext fun _ _ ↦ rfl
    calc n = (binomialVandermonde s n K).rank :=
          (rank_binomialVandermonde_eq_of_charP K hs_inj hs_lt le_rfl).symm
      _ = ((binomialVandermonde s (D + 1) K).submatrix id (Fin.castLE hnle)).rank := by rw [hsub]
      _ ≤ (binomialVandermonde s (D + 1) K).rank := rank_submatrix_le _ id (Fin.castLE hnle)

end BinomialVandermondeField

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `2`-block upper block-triangular witness on `Fin 3` over `ℚ` with a nonzero off-diagonal
block (`M 0 2 = 3 ≠ 0`), determinant `24`, and full rank `3`. -/
theorem exists_upperBlockTriangularBy_rat_witness :
    ∃ (rGroup : Fin 3 → Fin 2) (M : Matrix (Fin 3) (Fin 3) ℚ),
      M.IsUpperBlockTriangularBy rGroup rGroup ∧
        M 0 2 ≠ 0 ∧ M.det = 24 ∧ M.rank = 3 := by
  let rGroup : Fin 3 → Fin 2 := ![0, 0, 1]
  let M : Matrix (Fin 3) (Fin 3) ℚ := of ![![1, 2, 3], ![0, 4, 5], ![0, 0, 6]]
  have hbt : M.IsUpperBlockTriangularBy rGroup rGroup := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [rGroup, M] at hij ⊢
  have hdet : M.det = 24 := by
    have htri : M.IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
    rw [det_of_isUpperTriangular htri, Fin.prod_univ_three]
    norm_num [M]
  have hrank : M.rank = 3 := by
    have hne : M.det ≠ 0 := by rw [hdet]; norm_num
    simpa using rank_of_det_ne_zero hne
  exact ⟨rGroup, M, hbt, by norm_num [M], hdet, hrank⟩

/-- Sharpness witness over `ℚ`: the `2 × 2` all-ones matrix fails `IsUpperBlockTriangularBy id id`
(and `IsLowerBlockTriangularBy id id`), has invertible `1 × 1` diagonal blocks of rank `1` each,
yet has determinant `0` and rank `1 < 2`. -/
theorem exists_not_upperBlockTriangularBy_rank_lt_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ,
      ¬ M.IsUpperBlockTriangularBy id id ∧
        ¬ M.IsLowerBlockTriangularBy id id ∧
        (∀ a : Fin 2, IsUnit (M.diagFiberBlock id id a)) ∧
        M.det = 0 ∧
        M.rank < ∑ a : Fin 2, (M.diagFiberBlock id id a).rank := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := of ![![1, 1], ![1, 1]]
  have hnotU : ¬ M.IsUpperBlockTriangularBy id id := by
    rw [isUpperBlockTriangularBy_iff]; push Not; exact ⟨1, 0, by decide, by norm_num [M]⟩
  have hnotL : ¬ M.IsLowerBlockTriangularBy id id := by
    rw [isLowerBlockTriangularBy_iff]; push Not; exact ⟨0, 1, by decide, by norm_num [M]⟩
  have hdiag_unit : ∀ a : Fin 2, IsUnit (M.diagFiberBlock id id a) := fun a ↦ by
    rw [isUnit_iff_isUnit_det, diagFiberBlock_self_eq_toSquareBlock, det_toSquareBlock_id]
    fin_cases a <;> norm_num [M]
  have hdet : M.det = 0 := by rw [det_fin_two]; norm_num [M]
  have hrank_le : M.rank ≤ 1 := by
    have hvec : M = vecMulVec (fun _ : Fin 2 ↦ (1 : ℚ)) (fun _ : Fin 2 ↦ (1 : ℚ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, vecMulVec_apply]
    exact hvec ▸ rank_vecMulVec_le _ _
  have hsum : ∑ a : Fin 2, (M.diagFiberBlock id id a).rank = 2 := by
    have hr : ∀ a : Fin 2, (M.diagFiberBlock id id a).rank = 1 := fun a ↦ by
      rw [rank_of_isUnit _ (hdiag_unit a)]
      exact Fintype.card_congr
        { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨a, rfl⟩,
          left_inv := fun ⟨_, hi⟩ ↦ Subtype.ext hi.symm, right_inv := fun () ↦ rfl }
    simp [hr]
  exact ⟨M, hnotU, hnotL, hdiag_unit, hdet, by omega⟩

/-- Sharpness witness in characteristic `3` (`ZMod 3`): for `s = ![0, 3]`, `StrictMono s` holds and
`k = 2 ≤ 2 < 3`, but dropping `∀ i, s i < 3` causes `binomialVandermonde s 2 (ZMod 3)` to have
rank `1 < 2` and determinant `0`. -/
theorem binomialVandermonde_char_three_rank_lt_witness :
    StrictMono (![0, 3] : Fin 2 → ℕ) ∧
      (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).det = 0 ∧
      (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).rank = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hthree : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have hs : StrictMono (![0, 3] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hB : binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3) =
      vecMulVec (fun _ : Fin 2 ↦ (1 : ZMod 3)) ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [binomialVandermonde_apply, vecMulVec_apply, hthree]
  have hdet : (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).det = 0 := by
    rw [det_fin_two]; simp [binomialVandermonde_apply, hthree]
  have hle : (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).rank ≤ 1 :=
    hB ▸ rank_vecMulVec_le _ _
  have hge : 1 ≤ (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).rank := by
    have hsub :
        ((binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).submatrix
          (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2))).det ≠ 0 := by
      rw [det_fin_one]; simp [binomialVandermonde_apply]
    calc 1 = Fintype.card (Fin 1) := by decide
      _ = ((binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).submatrix
            (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2))).rank :=
          (rank_of_det_ne_zero hsub).symm
      _ ≤ (binomialVandermonde (![0, 3] : Fin 2 → ℕ) 2 (ZMod 3)).rank := rank_submatrix_le _ _ _
  exact ⟨hs, hdet, le_antisymm hle hge⟩

end Witnesses

end Matrix

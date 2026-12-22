module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Data.Nat.Dist
public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block Matrix Splittings, Block Jacobi / Gauss–Seidel / SGS Preconditioners, and Two-Pass Identity

Algebraic, determinant, invertibility, symmetry, two-pass product, and block-tridiagonal theory for
stationary block matrix splittings on dependently typed block index spaces `Σ p : P, ι p`:

1. **Diagonal block extraction & `D - L - U` block decomposition**: `Matrix.blockDiagExtract`,
   `Matrix.blockDiagPart'` (via `Matrix.blockDiagonal'`), `Matrix.blockStrictLowerNegPart`,
   `Matrix.blockStrictUpperNegPart`, block triangularity (`Matrix.BlockTriangular`), and the
   exact trichotomy identity `A = A.blockDiagPart' - A.blockStrictLowerNegPart -
   A.blockStrictUpperNegPart`.
2. **Block preconditioners, determinants, units, and SGS symmetry**: `Matrix.blockJacobiPrecond`,
   `Matrix.blockFGSPrecond`, `Matrix.blockBGSPrecond`, and `Matrix.blockSGSPrecond`, exact block
   determinant product formulas over any commutative ring `R`, characterization of `IsUnit` via
   blockwise invertibility `∀ p, IsUnit (A.blockDiagExtract p)`, explicit closed-form inverse
   `A.blockSGSPrecond⁻¹ = A.blockBGSPrecond⁻¹ * A.blockDiagPart' * A.blockFGSPrecond⁻¹`, and
   unconditional symmetry preservation `Matrix.isSymm_blockSGSPrecond`.
3. **Nonsingular block splittings & Two-Pass theorem**: `Matrix.isMatrixSplitting_blockJacobi`,
   `Matrix.isMatrixSplitting_blockFGS`, `Matrix.isMatrixSplitting_blockBGS`,
   `Matrix.blockSGSPrecond_sub_eq`, `Matrix.isMatrixSplitting_blockSGS`, the iteration-operator
   factorization `Matrix.one_sub_blockBGS_mul_one_sub_blockFGS`
   (`(1 - M_B⁻¹ * A) * (1 - M_F⁻¹ * A) = 1 - M_SGS⁻¹ * A`), and the vector sweep identity
   `Matrix.splittingStep_blockBGS_blockFGS`.
4. **Block-tridiagonal matrices & dependent-block witnesses**: `Matrix.IsBlockTridiagonal` with
   closure under transpose, addition, negation, and scalar multiplication, together with concrete
   non-vacuity and sharpness witnesses on `Fin 2 → Type` with blocks `Fin 2` and `Fin 1` (and
   `Fin 3` for block-tridiagonal separation).

## Main declarations

- `Matrix.blockDiagExtract`, `Matrix.blockDiagPart'`, `Matrix.blockStrictLowerNegPart`,
  `Matrix.blockStrictUpperNegPart`,
  `Matrix.eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart`,
  `Matrix.blockDiagPart'_sub_self_eq_add`.
- `Matrix.blockJacobiPrecond`, `Matrix.blockFGSPrecond`, `Matrix.blockBGSPrecond`,
  `Matrix.blockSGSPrecond`, `Matrix.det_blockDiagPart'`, `Matrix.det_blockFGSPrecond`,
  `Matrix.det_blockBGSPrecond`, `Matrix.isUnit_blockDiagPart'_iff`,
  `Matrix.isUnit_blockFGSPrecond_iff`, `Matrix.isUnit_blockBGSPrecond_iff`,
  `Matrix.det_blockSGSPrecond_of_forall_isUnit`, `Matrix.isUnit_blockSGSPrecond_iff`,
  `Matrix.blockDiagPart'_inv`, `Matrix.blockSGSPrecond_inv`, `Matrix.isSymm_blockSGSPrecond`,
  `Matrix.isHermitian_blockSGSPrecond`.
- `Matrix.isMatrixSplitting_blockJacobi`, `Matrix.isMatrixSplitting_blockFGS`,
  `Matrix.isMatrixSplitting_blockBGS`, `Matrix.blockSGSPrecond_sub_eq`,
  `Matrix.isMatrixSplitting_blockSGS`, `Matrix.one_sub_blockBGS_mul_one_sub_blockFGS`,
  `Matrix.splittingStep_blockBGS_blockFGS`.
- `Matrix.IsBlockTridiagonal`, `Matrix.IsBlockTridiagonal.transpose`,
  `Matrix.IsBlockTridiagonal.add`, `Matrix.IsBlockTridiagonal.neg`,
  `Matrix.IsBlockTridiagonal.smul`.
- `Matrix.exists_blockSplitting_twoPass_witness`,
  `Matrix.exists_isUnit_not_isUnit_blockPreconds_witness`,
  `Matrix.exists_isBlockTridiagonal_and_not_witness`.

## References

* Radoslav Vuchkov, Eric C. Cyr, Aurya Javeed, Denis Ridzal, *A Parallel-in-Time Multigrid
  Preconditioner for Optimal Control*, arXiv:2405.04808 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Diagonal block extraction and block-diagonal part -/

section BlockDiagExtract
variable {P R : Type*} {ι : P → Type*}

/-- Extract the `(p, p)` diagonal block `A.submatrix (Sigma.mk p) (Sigma.mk p)` from a
dependently block-partitioned square matrix `A : Matrix (Σ p, ι p) (Σ p, ι p) R`. -/
def blockDiagExtract (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) : Matrix (ι p) (ι p) R :=
  A.submatrix (Sigma.mk p) (Sigma.mk p)

/-- Definitional formula for `Matrix.blockDiagExtract`. -/
theorem blockDiagExtract_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    A.blockDiagExtract p = A.submatrix (Sigma.mk p) (Sigma.mk p) := rfl

/-- Entrywise formula for `Matrix.blockDiagExtract`. -/
@[simp, grind =] theorem blockDiagExtract_apply (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P)
    (i j : ι p) : A.blockDiagExtract p i j = A ⟨p, i⟩ ⟨p, j⟩ := rfl

/-- Extracting the `p`-th diagonal block of `0` yields `0`. -/
@[simp, grind =] theorem blockDiagExtract_zero [Zero R] (p : P) :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockDiagExtract p = 0 := rfl

/-- Extracting the `p`-th diagonal block of `1` yields `1`. -/
@[simp, grind =] theorem blockDiagExtract_one [DecidableEq P] [∀ p, DecidableEq (ι p)]
    [Zero R] [One R] (p : P) :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockDiagExtract p = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Diagonal block extraction commutes with transposition. -/
@[simp, grind =] theorem blockDiagExtract_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (p : P) : Aᵀ.blockDiagExtract p = (A.blockDiagExtract p)ᵀ := rfl

/-- Diagonal block extraction commutes with conjugate transposition. -/
@[simp, grind =] theorem blockDiagExtract_conjTranspose [Star R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    Aᴴ.blockDiagExtract p = (A.blockDiagExtract p)ᴴ := rfl

/-- Diagonal block extraction commutes with matrix addition. -/
@[simp, grind =] theorem blockDiagExtract_add [Add R]
    (A B : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    (A + B).blockDiagExtract p = A.blockDiagExtract p + B.blockDiagExtract p := rfl

/-- Diagonal block extraction commutes with matrix negation. -/
@[simp, grind =] theorem blockDiagExtract_neg [Neg R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    (-A).blockDiagExtract p = -(A.blockDiagExtract p) := rfl

/-- Diagonal block extraction commutes with matrix subtraction. -/
@[simp, grind =] theorem blockDiagExtract_sub [Sub R]
    (A B : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    (A - B).blockDiagExtract p = A.blockDiagExtract p - B.blockDiagExtract p := rfl

/-- Diagonal block extraction commutes with scalar multiplication. -/
@[simp, grind =] theorem blockDiagExtract_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (p : P) :
    (c • A).blockDiagExtract p = c • A.blockDiagExtract p := rfl
end BlockDiagExtract

section BlockDiagPart
variable {P R : Type*} {ι : P → Type*} [DecidableEq P]

section Zero
variable [Zero R]

/-- The block-diagonal part `D` of `A : Matrix (Σ p, ι p) (Σ p, ι p) R`, formed as
`blockDiagonal' A.blockDiagExtract`. -/
def blockDiagPart' (A : Matrix (Σ p, ι p) (Σ p, ι p) R) : Matrix (Σ p, ι p) (Σ p, ι p) R :=
  blockDiagonal' A.blockDiagExtract

/-- Definitional formula for `Matrix.blockDiagPart'`. -/
theorem blockDiagPart'_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockDiagPart' = blockDiagonal' A.blockDiagExtract := rfl

/-- Within the same block `p`, entries of `A.blockDiagPart'` agree with `A`. -/
@[simp, grind =] theorem blockDiagPart'_apply_eq (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (p : P) (i j : ι p) : A.blockDiagPart' ⟨p, i⟩ ⟨p, j⟩ = A ⟨p, i⟩ ⟨p, j⟩ := by
  simp [blockDiagPart'_def]

/-- Off-diagonal block entries (`p ≠ q`) of `A.blockDiagPart'` vanish. -/
@[simp, grind =] theorem blockDiagPart'_apply_ne (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    {p q : P} (hpq : p ≠ q) (i : ι p) (j : ι q) : A.blockDiagPart' ⟨p, i⟩ ⟨q, j⟩ = 0 :=
  blockDiagonal'_apply_ne A.blockDiagExtract i j hpq

/-- The block-diagonal part of `0` is `0`. -/
@[simp, grind =] theorem blockDiagPart'_zero :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockDiagPart' = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases h : p = q
  · subst h; simp
  · simp [h]

/-- The block-diagonal part of `1` is `1`. -/
@[simp, grind =] theorem blockDiagPart'_one [∀ p, DecidableEq (ι p)] [One R] :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockDiagPart' = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases h : p = q
  · subst h; simp [Matrix.one_apply]
  · have hne : (⟨p, i⟩ : Σ r, ι r) ≠ ⟨q, j⟩ := fun heq ↦ h (congrArg Sigma.fst heq)
    simp [h, hne]

/-- Taking the block-diagonal part commutes with transposition. -/
@[simp, grind =] theorem blockDiagPart'_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockDiagPart' = A.blockDiagPart'ᵀ := by
  rw [blockDiagPart'_def, blockDiagPart'_def, blockDiagonal'_transpose]; congr 1

/-- `A.blockDiagPart'` is block upper triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockDiagPart' [Preorder P] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockDiagPart'.BlockTriangular Sigma.fst :=
  blockTriangular_blockDiagonal' A.blockDiagExtract

/-- `A.blockDiagPart'` is block lower triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockDiagPart'_toDual [Preorder P]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockDiagPart'.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ hpq
  exact blockDiagPart'_apply_ne A (ne_of_lt (OrderDual.toDual_lt_toDual.mp hpq)) i j
end Zero

/-- Taking the block-diagonal part commutes with conjugate transposition. -/
@[simp, grind =] theorem blockDiagPart'_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockDiagPart' = A.blockDiagPart'ᴴ := by
  rw [blockDiagPart'_def, blockDiagPart'_def, blockDiagonal'_conjTranspose]; congr 1

/-- Taking the block-diagonal part commutes with matrix addition. -/
@[simp, grind =] theorem blockDiagPart'_add [AddZeroClass R]
    (A B : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (A + B).blockDiagPart' = A.blockDiagPart' + B.blockDiagPart' := by
  rw [blockDiagPart'_def, blockDiagPart'_def, blockDiagPart'_def, ← blockDiagonal'_add]; rfl

/-- Taking the block-diagonal part commutes with matrix negation. -/
@[simp, grind =] theorem blockDiagPart'_neg [AddGroup R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (-A).blockDiagPart' = -A.blockDiagPart' := by
  rw [blockDiagPart'_def, blockDiagPart'_def, ← blockDiagonal'_neg]; rfl

/-- Taking the block-diagonal part commutes with matrix subtraction. -/
@[simp, grind =] theorem blockDiagPart'_sub [AddGroup R]
    (A B : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (A - B).blockDiagPart' = A.blockDiagPart' - B.blockDiagPart' := by
  rw [blockDiagPart'_def, blockDiagPart'_def, blockDiagPart'_def, ← blockDiagonal'_sub]; rfl

/-- Taking the block-diagonal part commutes with scalar multiplication. -/
@[simp, grind =] theorem blockDiagPart'_smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (c • A).blockDiagPart' = c • A.blockDiagPart' := by
  rw [blockDiagPart'_def, blockDiagPart'_def, ← blockDiagonal'_smul]; rfl
end BlockDiagPart

/-! ### 2. Strict block lower and upper parts and `D - L - U` decomposition -/

section BlockStrictParts
variable {P R : Type*} {ι : P → Type*}

section LTNegZero
variable [LT P] [DecidableLT P] [Neg R] [Zero R]

/-- The negated strictly block-lower-triangular part `L` of `A` (`L ⟨p, i⟩ ⟨q, j⟩ = -A ⟨p, i⟩
⟨q, j⟩` for `q < p` and `0` otherwise). -/
def blockStrictLowerNegPart (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Matrix (Σ p, ι p) (Σ p, ι p) R :=
  of fun ⟨p, i⟩ ⟨q, j⟩ ↦ if q < p then -A ⟨p, i⟩ ⟨q, j⟩ else 0

/-- Definitional formula for `Matrix.blockStrictLowerNegPart`. -/
theorem blockStrictLowerNegPart_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockStrictLowerNegPart = of fun ⟨p, i⟩ ⟨q, j⟩ ↦ if q < p then -A ⟨p, i⟩ ⟨q, j⟩ else 0 :=
  rfl

/-- Entrywise formula for `Matrix.blockStrictLowerNegPart`. -/
@[simp, grind =] theorem blockStrictLowerNegPart_apply (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (p q : P) (i : ι p) (j : ι q) :
    A.blockStrictLowerNegPart ⟨p, i⟩ ⟨q, j⟩ = if q < p then -A ⟨p, i⟩ ⟨q, j⟩ else 0 := rfl

/-- The negated strictly block-upper-triangular part `U` of `A` (`U ⟨p, i⟩ ⟨q, j⟩ = -A ⟨p, i⟩
⟨q, j⟩` for `p < q` and `0` otherwise). -/
def blockStrictUpperNegPart (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Matrix (Σ p, ι p) (Σ p, ι p) R :=
  of fun ⟨p, i⟩ ⟨q, j⟩ ↦ if p < q then -A ⟨p, i⟩ ⟨q, j⟩ else 0

/-- Definitional formula for `Matrix.blockStrictUpperNegPart`. -/
theorem blockStrictUpperNegPart_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockStrictUpperNegPart = of fun ⟨p, i⟩ ⟨q, j⟩ ↦ if p < q then -A ⟨p, i⟩ ⟨q, j⟩ else 0 :=
  rfl

/-- Entrywise formula for `Matrix.blockStrictUpperNegPart`. -/
@[simp, grind =] theorem blockStrictUpperNegPart_apply (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (p q : P) (i : ι p) (j : ι q) :
    A.blockStrictUpperNegPart ⟨p, i⟩ ⟨q, j⟩ = if p < q then -A ⟨p, i⟩ ⟨q, j⟩ else 0 := rfl

/-- Transposing swaps `blockStrictLowerNegPart` and `blockStrictUpperNegPart`. -/
@[simp, grind =] theorem blockStrictLowerNegPart_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockStrictLowerNegPart = A.blockStrictUpperNegPartᵀ := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp [transpose_apply]

/-- Transposing swaps `blockStrictUpperNegPart` and `blockStrictLowerNegPart`. -/
@[simp, grind =] theorem blockStrictUpperNegPart_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockStrictUpperNegPart = A.blockStrictLowerNegPartᵀ := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp [transpose_apply]
end LTNegZero

section PreorderTriangular
variable [Preorder P] [DecidableLT P]

/-- `A.blockStrictLowerNegPart` is block lower triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockStrictLowerNegPart [Neg R] [Zero R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockStrictLowerNegPart.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ hpq
  simp [not_lt_of_gt (OrderDual.toDual_lt_toDual.mp hpq)]

/-- `A.blockStrictUpperNegPart` is block upper triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockStrictUpperNegPart [Neg R] [Zero R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockStrictUpperNegPart.BlockTriangular Sigma.fst := by
  rintro ⟨p, i⟩ ⟨q, j⟩ hqp
  simp [not_lt_of_gt hqp]

/-- `A.blockDiagPart' - A.blockStrictLowerNegPart` is block lower triangular with respect to
`Sigma.fst`. -/
theorem blockTriangular_blockDiagPart'_sub_blockStrictLowerNegPart [DecidableEq P]
    [SubNegZeroMonoid R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (A.blockDiagPart' - A.blockStrictLowerNegPart).BlockTriangular
      (OrderDual.toDual ∘ Sigma.fst) :=
  (blockTriangular_blockDiagPart'_toDual A).sub (blockTriangular_blockStrictLowerNegPart A)

/-- `A.blockDiagPart' - A.blockStrictUpperNegPart` is block upper triangular with respect to
`Sigma.fst`. -/
theorem blockTriangular_blockDiagPart'_sub_blockStrictUpperNegPart [DecidableEq P]
    [SubNegZeroMonoid R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    (A.blockDiagPart' - A.blockStrictUpperNegPart).BlockTriangular Sigma.fst :=
  (blockTriangular_blockDiagPart' A).sub (blockTriangular_blockStrictUpperNegPart A)
end PreorderTriangular

section AddGroupStrict
variable [LT P] [DecidableLT P]

/-- The negated strictly block-lower-triangular part of `0` is `0`. -/
@[simp, grind =] theorem blockStrictLowerNegPart_zero [NegZeroClass R] :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockStrictLowerNegPart = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp

/-- The negated strictly block-upper-triangular part of `0` is `0`. -/
@[simp, grind =] theorem blockStrictUpperNegPart_zero [NegZeroClass R] :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockStrictUpperNegPart = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩; simp

/-- Conjugate transposition swaps `blockStrictLowerNegPart` and `blockStrictUpperNegPart`. -/
@[simp, grind =] theorem blockStrictLowerNegPart_conjTranspose [AddGroup R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockStrictLowerNegPart = A.blockStrictUpperNegPartᴴ := by
  ext ⟨p, i⟩ ⟨q, j⟩; by_cases h : q < p <;> simp [conjTranspose_apply, h]

/-- Conjugate transposition swaps `blockStrictUpperNegPart` and `blockStrictLowerNegPart`. -/
@[simp, grind =] theorem blockStrictUpperNegPart_conjTranspose [AddGroup R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockStrictUpperNegPart = A.blockStrictLowerNegPartᴴ := by
  ext ⟨p, i⟩ ⟨q, j⟩; by_cases h : p < q <;> simp [conjTranspose_apply, h]
end AddGroupStrict

section BlockDLU
variable [LinearOrder P] [DecidableEq P] [AddCommGroup R]

/-- Standard block `D - L - U` decomposition
`A = A.blockDiagPart' - A.blockStrictLowerNegPart - A.blockStrictUpperNegPart`. -/
theorem eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A = A.blockDiagPart' - A.blockStrictLowerNegPart - A.blockStrictUpperNegPart := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [hpq, hpq.ne, not_lt_of_gt hpq]
  · simp
  · simp [hqp, hqp.ne', not_lt_of_gt hqp]

/-- The off-diagonal block remainder `D - A` equals `L + U`. -/
theorem blockDiagPart'_sub_self_eq_add (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockDiagPart' - A = A.blockStrictLowerNegPart + A.blockStrictUpperNegPart := by
  nth_rw 2 [eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A]
  abel
end BlockDLU
end BlockStrictParts

/-! ### 3. Block Jacobi, Gauss–Seidel, and Symmetric Gauss–Seidel preconditioners -/

section Preconditioners
variable {P R : Type*} {ι : P → Type*} [DecidableEq P]

section JacobiPrecond
variable [Zero R]

/-- The block Jacobi preconditioner `M_J = A.blockDiagPart'`. -/
def blockJacobiPrecond (A : Matrix (Σ p, ι p) (Σ p, ι p) R) : Matrix (Σ p, ι p) (Σ p, ι p) R :=
  A.blockDiagPart'

/-- Definitional formula for `Matrix.blockJacobiPrecond`. -/
theorem blockJacobiPrecond_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockJacobiPrecond = A.blockDiagPart' := rfl

/-- The block Jacobi preconditioner of `0` is `0`. -/
@[simp, grind =] theorem blockJacobiPrecond_zero :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockJacobiPrecond = 0 := by
  simp [blockJacobiPrecond_def]

/-- The block Jacobi preconditioner of `1` is `1`. -/
@[simp, grind =] theorem blockJacobiPrecond_one [∀ p, DecidableEq (ι p)] [One R] :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockJacobiPrecond = 1 := by
  simp [blockJacobiPrecond_def]

/-- Taking the block Jacobi preconditioner commutes with transposition. -/
@[simp, grind =] theorem blockJacobiPrecond_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockJacobiPrecond = A.blockJacobiPrecondᵀ := by
  simp [blockJacobiPrecond_def]
end JacobiPrecond

/-- Taking the block Jacobi preconditioner commutes with conjugate transposition. -/
@[simp, grind =] theorem blockJacobiPrecond_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockJacobiPrecond = A.blockJacobiPrecondᴴ := by
  simp [blockJacobiPrecond_def]

section FGSBGSPrecond
variable [LT P] [DecidableLT P]

/-- The block Forward Gauss–Seidel (FGS) preconditioner `M_FGS = D - L`. -/
def blockFGSPrecond [Neg R] [Zero R] [Sub R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Matrix (Σ p, ι p) (Σ p, ι p) R :=
  A.blockDiagPart' - A.blockStrictLowerNegPart

/-- Definitional formula for `Matrix.blockFGSPrecond`. -/
theorem blockFGSPrecond_def [Neg R] [Zero R] [Sub R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockFGSPrecond = A.blockDiagPart' - A.blockStrictLowerNegPart := rfl

/-- The block Backward Gauss–Seidel (BGS) preconditioner `M_BGS = D - U`. -/
def blockBGSPrecond [Neg R] [Zero R] [Sub R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Matrix (Σ p, ι p) (Σ p, ι p) R :=
  A.blockDiagPart' - A.blockStrictUpperNegPart

/-- Definitional formula for `Matrix.blockBGSPrecond`. -/
theorem blockBGSPrecond_def [Neg R] [Zero R] [Sub R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockBGSPrecond = A.blockDiagPart' - A.blockStrictUpperNegPart := rfl

/-- The block FGS preconditioner of `0` is `0`. -/
@[simp, grind =] theorem blockFGSPrecond_zero [AddGroup R] :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockFGSPrecond = 0 := by
  simp [blockFGSPrecond_def]

/-- The block BGS preconditioner of `0` is `0`. -/
@[simp, grind =] theorem blockBGSPrecond_zero [AddGroup R] :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockBGSPrecond = 0 := by
  simp [blockBGSPrecond_def]

/-- Transposing swaps `blockFGSPrecond` and `blockBGSPrecond`. -/
@[simp, grind =] theorem blockFGSPrecond_transpose [AddGroup R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockFGSPrecond = A.blockBGSPrecondᵀ := by
  simp [blockFGSPrecond_def, blockBGSPrecond_def]

/-- Transposing swaps `blockBGSPrecond` and `blockFGSPrecond`. -/
@[simp, grind =] theorem blockBGSPrecond_transpose [AddGroup R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockBGSPrecond = A.blockFGSPrecondᵀ := by
  simp [blockFGSPrecond_def, blockBGSPrecond_def]

/-- Conjugate transposition swaps `blockFGSPrecond` and `blockBGSPrecond`. -/
@[simp, grind =] theorem blockFGSPrecond_conjTranspose [AddGroup R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockFGSPrecond = A.blockBGSPrecondᴴ := by
  simp [blockFGSPrecond_def, blockBGSPrecond_def]

/-- Conjugate transposition swaps `blockBGSPrecond` and `blockFGSPrecond`. -/
@[simp, grind =] theorem blockBGSPrecond_conjTranspose [AddGroup R] [StarAddMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockBGSPrecond = A.blockFGSPrecondᴴ := by
  simp [blockFGSPrecond_def, blockBGSPrecond_def]
end FGSBGSPrecond

section PreorderFGSBGS
variable [Preorder P] [DecidableLT P]

/-- The block FGS preconditioner of `1` is `1`. -/
@[simp, grind =] theorem blockFGSPrecond_one [∀ p, DecidableEq (ι p)] [AddGroup R] [One R] :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockFGSPrecond = 1 := by
  rw [blockFGSPrecond_def, blockDiagPart'_one]
  suffices h0 : (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockStrictLowerNegPart = 0 by
    rw [h0, sub_zero]
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hqp : q < p
  · have hne : (⟨p, i⟩ : Σ r, ι r) ≠ ⟨q, j⟩ := fun h ↦ hqp.ne' (congrArg Sigma.fst h)
    simp [hqp, one_apply_ne hne]
  · simp [hqp]

/-- The block BGS preconditioner of `1` is `1`. -/
@[simp, grind =] theorem blockBGSPrecond_one [∀ p, DecidableEq (ι p)] [AddGroup R] [One R] :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockBGSPrecond = 1 := by
  rw [blockBGSPrecond_def, blockDiagPart'_one]
  suffices h0 : (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockStrictUpperNegPart = 0 by
    rw [h0, sub_zero]
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hpq : p < q
  · have hne : (⟨p, i⟩ : Σ r, ι r) ≠ ⟨q, j⟩ := fun h ↦ hpq.ne (congrArg Sigma.fst h)
    simp [hpq, one_apply_ne hne]
  · simp [hpq]

/-- `A.blockFGSPrecond` is block lower triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockFGSPrecond [SubNegZeroMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockFGSPrecond.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) :=
  blockTriangular_blockDiagPart'_sub_blockStrictLowerNegPart A

/-- `A.blockBGSPrecond` is block upper triangular with respect to `Sigma.fst`. -/
theorem blockTriangular_blockBGSPrecond [SubNegZeroMonoid R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockBGSPrecond.BlockTriangular Sigma.fst :=
  blockTriangular_blockDiagPart'_sub_blockStrictUpperNegPart A
end PreorderFGSBGS

section SGSPrecond
variable [Fintype P] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [CommRing R]

section LT
variable [LT P] [DecidableLT P]

/-- The block Symmetric Gauss–Seidel (SGS) preconditioner
`M_SGS = (D - L) * D⁻¹ * (D - U)`. -/
noncomputable def blockSGSPrecond (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Matrix (Σ p, ι p) (Σ p, ι p) R :=
  A.blockFGSPrecond * A.blockDiagPart'⁻¹ * A.blockBGSPrecond

/-- Definitional formula for `Matrix.blockSGSPrecond`. -/
theorem blockSGSPrecond_def (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockSGSPrecond = A.blockFGSPrecond * A.blockDiagPart'⁻¹ * A.blockBGSPrecond := rfl

/-- The block SGS preconditioner of `0` is `0`. -/
@[simp, grind =] theorem blockSGSPrecond_zero :
    (0 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockSGSPrecond = 0 := by
  simp [blockSGSPrecond_def]

/-- Taking the block SGS preconditioner commutes with transposition. -/
@[simp, grind =] theorem blockSGSPrecond_transpose (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᵀ.blockSGSPrecond = A.blockSGSPrecondᵀ := by
  rw [blockSGSPrecond_def, blockSGSPrecond_def, blockFGSPrecond_transpose, blockDiagPart'_transpose,
    blockBGSPrecond_transpose, ← transpose_nonsing_inv, ← transpose_mul, ← transpose_mul,
    Matrix.mul_assoc]

/-- Taking the block SGS preconditioner commutes with conjugate transposition. -/
@[simp, grind =] theorem blockSGSPrecond_conjTranspose [StarRing R]
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    Aᴴ.blockSGSPrecond = A.blockSGSPrecondᴴ := by
  rw [blockSGSPrecond_def, blockSGSPrecond_def, blockFGSPrecond_conjTranspose,
    blockDiagPart'_conjTranspose, blockBGSPrecond_conjTranspose, ← conjTranspose_nonsing_inv,
    ← conjTranspose_mul, ← conjTranspose_mul, Matrix.mul_assoc]
end LT

/-- The block SGS preconditioner of `1` is `1`. -/
@[simp, grind =] theorem blockSGSPrecond_one [Preorder P] [DecidableLT P] :
    (1 : Matrix (Σ p, ι p) (Σ p, ι p) R).blockSGSPrecond = 1 := by
  simp [blockSGSPrecond_def]
end SGSPrecond
end Preconditioners

/-! ### 4. Determinants, unit criteria, SGS inverse, and symmetry over commutative rings -/

section DetAndUnits
variable {P R : Type*} {ι : P → Type*} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [CommRing R]

/-- Determinant of the block-diagonal part `A.blockDiagPart'` as the product of diagonal block
determinants. -/
@[simp, grind =] theorem det_blockDiagPart' (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockDiagPart'.det = ∏ p : P, (A.blockDiagExtract p).det := by
  rw [blockDiagPart'_def, det_blockDiagonal']

/-- `A.blockDiagPart'` is a unit if and only if every diagonal block `A.blockDiagExtract p` is a
unit. -/
@[simp, grind =] theorem isUnit_blockDiagPart'_iff {A : Matrix (Σ p, ι p) (Σ p, ι p) R} :
    IsUnit A.blockDiagPart' ↔ ∀ p : P, IsUnit (A.blockDiagExtract p) := by
  rw [isUnit_iff_isUnit_det, det_blockDiagPart', IsUnit.prod_iff]
  simp_rw [Finset.mem_univ, true_imp_iff, ← isUnit_iff_isUnit_det]

/-- Blockwise inversion of `A.blockDiagPart'` when every diagonal block is a unit. -/
theorem blockDiagPart'_inv (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.blockDiagPart'⁻¹ = blockDiagonal' fun p ↦ (A.blockDiagExtract p)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [blockDiagPart'_def, ← blockDiagonal'_mul]
  have h1 : (fun p ↦ A.blockDiagExtract p * (A.blockDiagExtract p)⁻¹) = 1 :=
    funext fun p ↦ mul_nonsing_inv _ ((A.blockDiagExtract p).isUnit_iff_isUnit_det.mp (hdiag p))
  rw [h1, blockDiagonal'_one]

section LinearOrderDet
variable [LinearOrder P]

/-- Determinant of the block Forward Gauss–Seidel preconditioner `A.blockFGSPrecond`. -/
@[simp, grind =] theorem det_blockFGSPrecond (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockFGSPrecond.det = ∏ p : P, (A.blockDiagExtract p).det := by
  rw [(blockTriangular_blockFGSPrecond A).det_fintype]
  have htoDual : Function.Bijective (OrderDual.toDual : P → Pᵒᵈ) :=
    ⟨OrderDual.toDual.injective, fun d ↦ ⟨OrderDual.ofDual d, rfl⟩⟩
  refine (Fintype.prod_bijective OrderDual.toDual htoDual _ _ fun p ↦ ?_).symm
  let e : { x : Σ q, ι q // (OrderDual.toDual ∘ Sigma.fst) x = OrderDual.toDual p } ≃ ι p :=
    { toFun := fun ⟨⟨q, j⟩, h⟩ ↦ cast (congrArg ι (OrderDual.toDual.injective h)) j
      invFun := fun i ↦ ⟨⟨p, i⟩, rfl⟩
      left_inv := fun ⟨⟨q, j⟩, h⟩ ↦ by
        obtain rfl : q = p := OrderDual.toDual.injective h; rfl
      right_inv := fun _ ↦ rfl }
  rw [← det_reindex_self e]
  congr 1; ext i j
  change A.blockDiagExtract p i j = A.blockFGSPrecond ⟨p, i⟩ ⟨p, j⟩
  simp [blockFGSPrecond_def]

/-- Determinant of the block Backward Gauss–Seidel preconditioner `A.blockBGSPrecond`. -/
@[simp, grind =] theorem det_blockBGSPrecond (A : Matrix (Σ p, ι p) (Σ p, ι p) R) :
    A.blockBGSPrecond.det = ∏ p : P, (A.blockDiagExtract p).det := by
  rw [← det_transpose, ← blockFGSPrecond_transpose, det_blockFGSPrecond]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [blockDiagExtract_transpose, det_transpose]

/-- `A.blockFGSPrecond` is a unit if and only if every diagonal block `A.blockDiagExtract p` is a
unit. -/
@[simp, grind =] theorem isUnit_blockFGSPrecond_iff {A : Matrix (Σ p, ι p) (Σ p, ι p) R} :
    IsUnit A.blockFGSPrecond ↔ ∀ p : P, IsUnit (A.blockDiagExtract p) := by
  rw [isUnit_iff_isUnit_det, det_blockFGSPrecond, IsUnit.prod_iff]
  simp_rw [Finset.mem_univ, true_imp_iff, ← isUnit_iff_isUnit_det]

/-- `A.blockBGSPrecond` is a unit if and only if every diagonal block `A.blockDiagExtract p` is a
unit. -/
@[simp, grind =] theorem isUnit_blockBGSPrecond_iff {A : Matrix (Σ p, ι p) (Σ p, ι p) R} :
    IsUnit A.blockBGSPrecond ↔ ∀ p : P, IsUnit (A.blockDiagExtract p) := by
  rw [isUnit_iff_isUnit_det, det_blockBGSPrecond, IsUnit.prod_iff]
  simp_rw [Finset.mem_univ, true_imp_iff, ← isUnit_iff_isUnit_det]

/-- Determinant of `A.blockSGSPrecond` when every diagonal block is a unit. -/
theorem det_blockSGSPrecond_of_forall_isUnit (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.blockSGSPrecond.det = ∏ p : P, (A.blockDiagExtract p).det := by
  have hDdet : IsUnit A.blockDiagPart'.det :=
    A.blockDiagPart'.isUnit_iff_isUnit_det.mp (isUnit_blockDiagPart'_iff.mpr hdiag)
  rw [blockSGSPrecond_def, det_mul, det_mul, det_blockFGSPrecond, det_blockBGSPrecond,
    mul_assoc, ← det_blockDiagPart', det_nonsing_inv_mul_det _ hDdet, mul_one, det_blockDiagPart']

/-- `A.blockSGSPrecond` is a unit if and only if every diagonal block `A.blockDiagExtract p` is a
unit. -/
@[simp, grind =] theorem isUnit_blockSGSPrecond_iff {A : Matrix (Σ p, ι p) (Σ p, ι p) R} :
    IsUnit A.blockSGSPrecond ↔ ∀ p : P, IsUnit (A.blockDiagExtract p) := by
  refine ⟨fun hS ↦ ?_, fun hdiag ↦ ?_⟩
  · have hSdet : IsUnit A.blockSGSPrecond.det := A.blockSGSPrecond.isUnit_iff_isUnit_det.mp hS
    rw [blockSGSPrecond_def, det_mul, det_mul] at hSdet
    exact isUnit_blockFGSPrecond_iff.mp
      (A.blockFGSPrecond.isUnit_iff_isUnit_det.mpr
        (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hSdet)))
  · have hF : IsUnit A.blockFGSPrecond := isUnit_blockFGSPrecond_iff.mpr hdiag
    have hDinv : IsUnit A.blockDiagPart'⁻¹ :=
      isUnit_nonsing_inv_iff.mpr (isUnit_blockDiagPart'_iff.mpr hdiag)
    have hB : IsUnit A.blockBGSPrecond := isUnit_blockBGSPrecond_iff.mpr hdiag
    rw [blockSGSPrecond_def]
    exact (hF.mul hDinv).mul hB

/-- Closed-form inverse `A.blockSGSPrecond⁻¹ = A.blockBGSPrecond⁻¹ * A.blockDiagPart' *
A.blockFGSPrecond⁻¹` when every diagonal block is a unit. -/
theorem blockSGSPrecond_inv (A : Matrix (Σ p, ι p) (Σ p, ι p) R)
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.blockSGSPrecond⁻¹ = A.blockBGSPrecond⁻¹ * A.blockDiagPart' * A.blockFGSPrecond⁻¹ := by
  have hDdet : IsUnit A.blockDiagPart'.det :=
    A.blockDiagPart'.isUnit_iff_isUnit_det.mp (isUnit_blockDiagPart'_iff.mpr hdiag)
  rw [blockSGSPrecond_def, mul_inv_rev, mul_inv_rev, nonsing_inv_nonsing_inv _ hDdet,
    Matrix.mul_assoc]
end LinearOrderDet

section Symmetry
variable [LT P] [DecidableLT P]

/-- Symmetry preservation: if `A.IsSymm`, then `A.blockSGSPrecond.IsSymm`. -/
theorem isSymm_blockSGSPrecond {A : Matrix (Σ p, ι p) (Σ p, ι p) R} (hA : A.IsSymm) :
    A.blockSGSPrecond.IsSymm := by
  rw [IsSymm, ← blockSGSPrecond_transpose, hA.eq]

/-- Hermitian preservation: if `A.IsHermitian`, then `A.blockSGSPrecond.IsHermitian`. -/
theorem isHermitian_blockSGSPrecond [StarRing R] {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hA : A.IsHermitian) : A.blockSGSPrecond.IsHermitian := by
  rw [IsHermitian, ← blockSGSPrecond_conjTranspose, hA.eq]
end Symmetry
end DetAndUnits

/-! ### 5. Nonsingular block splittings and the Two-Pass SGS theorem -/

section BlockSplittingsAndTwoPass
variable {P R : Type*} {ι : P → Type*} [LinearOrder P] [DecidableEq P]
  [Fintype P] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] [CommRing R]

/-- Block Jacobi splitting: when every diagonal block is a unit, `(M_J, L + U)` is a nonsingular
matrix splitting of `A`. -/
theorem isMatrixSplitting_blockJacobi {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.IsMatrixSplitting A.blockJacobiPrecond
      (A.blockStrictLowerNegPart + A.blockStrictUpperNegPart) := by
  rw [isMatrixSplitting_iff, blockJacobiPrecond_def, ← blockDiagPart'_sub_self_eq_add]
  exact ⟨isUnit_blockDiagPart'_iff.mpr hdiag, (sub_sub_cancel A.blockDiagPart' A).symm⟩

/-- Block Forward Gauss–Seidel splitting: when every diagonal block is a unit, `(M_FGS, U)` is a
nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_blockFGS {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.IsMatrixSplitting A.blockFGSPrecond A.blockStrictUpperNegPart := by
  rw [isMatrixSplitting_iff, blockFGSPrecond_def]
  exact ⟨(isUnit_blockFGSPrecond_iff (A := A)).mpr hdiag,
    eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A⟩

/-- Block Backward Gauss–Seidel splitting: when every diagonal block is a unit, `(M_BGS, L)` is a
nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_blockBGS {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.IsMatrixSplitting A.blockBGSPrecond A.blockStrictLowerNegPart := by
  rw [isMatrixSplitting_iff, blockBGSPrecond_def]
  refine ⟨(isUnit_blockBGSPrecond_iff (A := A)).mpr hdiag, ?_⟩
  conv_lhs => rw [eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A]
  abel

/-- Remainder formula `M_SGS - A = L * D⁻¹ * U` when every diagonal block is a unit. -/
theorem blockSGSPrecond_sub_eq {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.blockSGSPrecond - A =
      A.blockStrictLowerNegPart * A.blockDiagPart'⁻¹ * A.blockStrictUpperNegPart := by
  have hDdet : IsUnit A.blockDiagPart'.det :=
    A.blockDiagPart'.isUnit_iff_isUnit_det.mp (isUnit_blockDiagPart'_iff.mpr hdiag)
  have hDDinv : A.blockDiagPart' * A.blockDiagPart'⁻¹ = 1 := mul_nonsing_inv _ hDdet
  have hDinvD : A.blockDiagPart'⁻¹ * A.blockDiagPart' = 1 := nonsing_inv_mul _ hDdet
  set D := A.blockDiagPart'
  set L := A.blockStrictLowerNegPart
  set U := A.blockStrictUpperNegPart
  have hA : A = D - L - U :=
    eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A
  rw [blockSGSPrecond_def, blockFGSPrecond_def, blockBGSPrecond_def]
  calc
    (D - L) * D⁻¹ * (D - U) - A
        = (D * D⁻¹ - L * D⁻¹) * (D - U) - (D - L - U) := by rw [Matrix.sub_mul, hA]
    _ = (1 - L * D⁻¹) * (D - U) - (D - L - U) := by rw [hDDinv]
    _ = (D - U) - (L * D⁻¹ * D - L * D⁻¹ * U) - (D - L - U) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    _ = (D - U) - (L - L * D⁻¹ * U) - (D - L - U) := by
          rw [Matrix.mul_assoc L D⁻¹ D, hDinvD, Matrix.mul_one]
    _ = L * D⁻¹ * U := by abel

/-- Block Symmetric Gauss–Seidel splitting: when every diagonal block is a unit,
`(M_SGS, L * D⁻¹ * U)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_blockSGS {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    A.IsMatrixSplitting A.blockSGSPrecond
      (A.blockStrictLowerNegPart * A.blockDiagPart'⁻¹ * A.blockStrictUpperNegPart) := by
  rw [isMatrixSplitting_iff]
  refine ⟨isUnit_blockSGSPrecond_iff.mpr hdiag, ?_⟩
  rw [← blockSGSPrecond_sub_eq hdiag, sub_sub_cancel]

private lemma blockBGS_inv_mul_blockDiagPart'_mul_blockFGS_inv
    (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    (1 - A.blockBGSPrecond⁻¹ * A) * A.blockFGSPrecond⁻¹ + A.blockBGSPrecond⁻¹ =
      A.blockSGSPrecond⁻¹ := by
  have hFdet : IsUnit A.blockFGSPrecond.det :=
    A.blockFGSPrecond.isUnit_iff_isUnit_det.mp (isUnit_blockFGSPrecond_iff.mpr hdiag)
  have hBdet : IsUnit A.blockBGSPrecond.det :=
    A.blockBGSPrecond.isUnit_iff_isUnit_det.mp (isUnit_blockBGSPrecond_iff.mpr hdiag)
  have hsum : A.blockFGSPrecond + A.blockBGSPrecond - A = A.blockDiagPart' := by
    rw [blockFGSPrecond_def, blockBGSPrecond_def]
    conv_lhs =>
      arg 2
      rw [eq_blockDiagPart'_sub_blockStrictLowerNegPart_sub_blockStrictUpperNegPart A]
    abel
  have ht1 : A.blockBGSPrecond⁻¹ * A.blockFGSPrecond * A.blockFGSPrecond⁻¹ =
      A.blockBGSPrecond⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hFdet, Matrix.mul_one]
  have ht2 : A.blockBGSPrecond⁻¹ * A.blockBGSPrecond * A.blockFGSPrecond⁻¹ =
      A.blockFGSPrecond⁻¹ := by
    rw [nonsing_inv_mul _ hBdet, Matrix.one_mul]
  calc
    (1 - A.blockBGSPrecond⁻¹ * A) * A.blockFGSPrecond⁻¹ + A.blockBGSPrecond⁻¹
        = A.blockFGSPrecond⁻¹ + A.blockBGSPrecond⁻¹ -
            A.blockBGSPrecond⁻¹ * A * A.blockFGSPrecond⁻¹ := by
          rw [Matrix.sub_mul, Matrix.one_mul]; abel
    _ = A.blockBGSPrecond⁻¹ * A.blockBGSPrecond * A.blockFGSPrecond⁻¹ +
          A.blockBGSPrecond⁻¹ * A.blockFGSPrecond * A.blockFGSPrecond⁻¹ -
          A.blockBGSPrecond⁻¹ * A * A.blockFGSPrecond⁻¹ := by rw [ht1, ht2]
    _ = A.blockBGSPrecond⁻¹ * (A.blockFGSPrecond + A.blockBGSPrecond - A) *
          A.blockFGSPrecond⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]; abel
    _ = A.blockSGSPrecond⁻¹ := by rw [hsum, blockSGSPrecond_inv A hdiag]

/-- **Two-Pass Block Gauss–Seidel Iteration Factorization**: when every diagonal block is a unit,
`(1 - A.blockBGSPrecond⁻¹ * A) * (1 - A.blockFGSPrecond⁻¹ * A) = 1 - A.blockSGSPrecond⁻¹ * A`. -/
theorem one_sub_blockBGS_mul_one_sub_blockFGS {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) :
    (1 - A.blockBGSPrecond⁻¹ * A) * (1 - A.blockFGSPrecond⁻¹ * A) =
      1 - A.blockSGSPrecond⁻¹ * A := by
  have hmid := blockBGS_inv_mul_blockDiagPart'_mul_blockFGS_inv A hdiag
  calc
    (1 - A.blockBGSPrecond⁻¹ * A) * (1 - A.blockFGSPrecond⁻¹ * A)
        = (1 - A.blockBGSPrecond⁻¹ * A) -
            (1 - A.blockBGSPrecond⁻¹ * A) * (A.blockFGSPrecond⁻¹ * A) := by
          rw [Matrix.mul_sub, Matrix.mul_one]
    _ = 1 - (((1 - A.blockBGSPrecond⁻¹ * A) * A.blockFGSPrecond⁻¹ + A.blockBGSPrecond⁻¹) * A) := by
          rw [Matrix.add_mul, ← Matrix.mul_assoc]; abel
    _ = 1 - A.blockSGSPrecond⁻¹ * A := by rw [hmid]

/-- **Two-Pass Vector Sweep Theorem**: applying one block Forward Gauss–Seidel step followed by
one block Backward Gauss–Seidel step equals one block Symmetric Gauss–Seidel step on every vector
`x` and right-hand side `b`. -/
theorem splittingStep_blockBGS_blockFGS {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    (hdiag : ∀ p : P, IsUnit (A.blockDiagExtract p)) (b x : (Σ p, ι p) → R) :
    splittingStep A.blockBGSPrecond A.blockStrictLowerNegPart b
        (splittingStep A.blockFGSPrecond A.blockStrictUpperNegPart b x) =
      splittingStep A.blockSGSPrecond
        (A.blockStrictLowerNegPart * A.blockDiagPart'⁻¹ * A.blockStrictUpperNegPart) b x := by
  have hiter_eq : ∀ {M N : Matrix (Σ p, ι p) (Σ p, ι p) R}, A.IsMatrixSplitting M N →
      splittingIterMatrix M N = 1 - M⁻¹ * A := fun hsp ↦ by
    rw [← one_sub_splittingIterMatrix hsp, sub_sub_cancel]
  have hGF : splittingIterMatrix A.blockFGSPrecond A.blockStrictUpperNegPart =
      1 - A.blockFGSPrecond⁻¹ * A := hiter_eq (isMatrixSplitting_blockFGS hdiag)
  have hGB : splittingIterMatrix A.blockBGSPrecond A.blockStrictLowerNegPart =
      1 - A.blockBGSPrecond⁻¹ * A := hiter_eq (isMatrixSplitting_blockBGS hdiag)
  have hGS : splittingIterMatrix A.blockSGSPrecond
      (A.blockStrictLowerNegPart * A.blockDiagPart'⁻¹ * A.blockStrictUpperNegPart) =
      1 - A.blockSGSPrecond⁻¹ * A := hiter_eq (isMatrixSplitting_blockSGS hdiag)
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingStep_eq_splittingIterMatrix_mulVec_add, hGF, hGB, hGS,
    mulVec_add, mulVec_mulVec, mulVec_mulVec, add_assoc, ← add_mulVec,
    one_sub_blockBGS_mul_one_sub_blockFGS hdiag,
    blockBGS_inv_mul_blockDiagPart'_mul_blockFGS_inv A hdiag]
end BlockSplittingsAndTwoPass

/-! ### 6. Block-tridiagonal matrices -/

section BlockTridiagonal
variable {P R : Type*} {ι : P → Type*}

/-- A block matrix `A : Matrix (Σ p, ι p) (Σ p, ι p) R` is **block tridiagonal** relative to a
block numbering `idx : P → ℕ` if all entries between blocks with `1 < Nat.dist (idx p) (idx q)`
vanish. -/
def IsBlockTridiagonal [Zero R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (idx : P → ℕ) : Prop :=
  ∀ p q (i : ι p) (j : ι q), 1 < Nat.dist (idx p) (idx q) → A ⟨p, i⟩ ⟨q, j⟩ = 0

/-- Definitional formula for `Matrix.IsBlockTridiagonal`. -/
theorem isBlockTridiagonal_def [Zero R] (A : Matrix (Σ p, ι p) (Σ p, ι p) R) (idx : P → ℕ) :
    A.IsBlockTridiagonal idx ↔
      ∀ p q (i : ι p) (j : ι q), 1 < Nat.dist (idx p) (idx q) → A ⟨p, i⟩ ⟨q, j⟩ = 0 := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockTridiagonal`. -/
@[simp, grind =] theorem isBlockTridiagonal_iff [Zero R]
    {A : Matrix (Σ p, ι p) (Σ p, ι p) R} {idx : P → ℕ} :
    A.IsBlockTridiagonal idx ↔
      ∀ p q (i : ι p) (j : ι q), 1 < Nat.dist (idx p) (idx q) → A ⟨p, i⟩ ⟨q, j⟩ = 0 := Iff.rfl

/-- Block tridiagonality is preserved under matrix transposition. -/
theorem IsBlockTridiagonal.transpose [Zero R] {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    {idx : P → ℕ} (h : A.IsBlockTridiagonal idx) : Aᵀ.IsBlockTridiagonal idx :=
  fun p q i j hd ↦ h q p j i (Nat.dist_comm (idx p) (idx q) ▸ hd)

/-- Block tridiagonality is preserved under matrix addition. -/
theorem IsBlockTridiagonal.add [AddZeroClass R] {A B : Matrix (Σ p, ι p) (Σ p, ι p) R}
    {idx : P → ℕ} (hA : A.IsBlockTridiagonal idx) (hB : B.IsBlockTridiagonal idx) :
    (A + B).IsBlockTridiagonal idx := fun p q i j hd ↦ by
  simp [hA p q i j hd, hB p q i j hd]

/-- Block tridiagonality is preserved under matrix negation. -/
theorem IsBlockTridiagonal.neg [NegZeroClass R] {A : Matrix (Σ p, ι p) (Σ p, ι p) R}
    {idx : P → ℕ} (hA : A.IsBlockTridiagonal idx) : (-A).IsBlockTridiagonal idx :=
  fun p q i j hd ↦ by simp [hA p q i j hd]

/-- Block tridiagonality is preserved under scalar multiplication. -/
theorem IsBlockTridiagonal.smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {A : Matrix (Σ p, ι p) (Σ p, ι p) R} {idx : P → ℕ} (hA : A.IsBlockTridiagonal idx) :
    (c • A).IsBlockTridiagonal idx := fun p q i j hd ↦ by simp [hA p q i j hd]
end BlockTridiagonal

/-! ### 7. Concrete dependent-block non-vacuity and sharpness witnesses -/

section DependentBlockWitnesses
private abbrev twoBlockFin : Fin 2 → Type := fun p ↦ Fin (if p = 0 then 2 else 1)

private abbrev threeBlockFin : Fin 3 → Type := fun p ↦ Fin (if p = 0 then 2 else 1)

private def posWitnessMat : Matrix (Σ p, twoBlockFin p) (Σ p, twoBlockFin p) ℝ :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
    if p = 0 ∧ q = 0 then (if i.val = 0 ∧ j.val = 0 then 2 else 1)
    else if p = 1 ∧ q = 1 then 2
    else if (p = 0 ∧ i.val = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0 ∧ j.val = 0) then 1
    else 0

private def posWitnessInv : Matrix (Σ p, twoBlockFin p) (Σ p, twoBlockFin p) ℝ :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
    if p = 0 ∧ q = 0 then
      (if i.val = 0 ∧ j.val = 0 then 2 else if i.val = 1 ∧ j.val = 1 then 3 else -2)
    else if p = 1 ∧ q = 1 then 1
    else if (p = 0 ∧ i.val = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0 ∧ j.val = 0) then -1
    else 1

private def negWitnessMat : Matrix (Σ p, twoBlockFin p) (Σ p, twoBlockFin p) ℝ :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
    if (p = 0 ∧ i.val = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0 ∧ j.val = 0) ∨
        (p = 0 ∧ q = 0 ∧ i.val = 1 ∧ j.val = 1) then 1
    else 0

private lemma posWitnessMat_diag_isUnit :
    ∀ p : Fin 2, IsUnit (posWitnessMat.blockDiagExtract p) := fun p ↦ by
  fin_cases p
  · refine isUnit_iff_exists_inv.mpr ⟨Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [posWitnessMat, Matrix.mul_apply, twoBlockFin] <;> norm_num
  · refine isUnit_iff_exists_inv.mpr ⟨Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹, ?_⟩
    ext i j; fin_cases i; fin_cases j
    simp [posWitnessMat, Matrix.mul_apply, twoBlockFin]

/-- Positive dependent-block witness on `Σ p : Fin 2, twoBlockFin p` (blocks `Fin 2` and `Fin 1`):
`A` is symmetric and invertible with invertible diagonal blocks, non-trivial off-diagonal blocks
(`blockSGSPrecond ≠ blockFGSPrecond`), and satisfies the Two-Pass SGS matrix and vector
identities. -/
theorem exists_blockSplitting_twoPass_witness :
    ∃ (ι : Fin 2 → Type) (_ : ∀ p, Fintype (ι p)) (_ : ∀ p, DecidableEq (ι p))
      (A : Matrix (Σ p, ι p) (Σ p, ι p) ℝ),
      IsUnit A ∧ A.IsSymm ∧ (∀ p, IsUnit (A.blockDiagExtract p)) ∧
        A.blockSGSPrecond ≠ A.blockFGSPrecond ∧
        (1 - A.blockBGSPrecond⁻¹ * A) * (1 - A.blockFGSPrecond⁻¹ * A) =
          1 - A.blockSGSPrecond⁻¹ * A ∧
        ∀ b x : (Σ p, ι p) → ℝ,
          splittingStep A.blockBGSPrecond A.blockStrictLowerNegPart b
              (splittingStep A.blockFGSPrecond A.blockStrictUpperNegPart b x) =
            splittingStep A.blockSGSPrecond
              (A.blockStrictLowerNegPart * A.blockDiagPart'⁻¹ * A.blockStrictUpperNegPart) b x := by
  refine ⟨twoBlockFin, inferInstance, inferInstance, posWitnessMat, ?_, ?_,
    posWitnessMat_diag_isUnit, ?_,
    one_sub_blockBGS_mul_one_sub_blockFGS posWitnessMat_diag_isUnit,
    fun b x ↦ splittingStep_blockBGS_blockFGS posWitnessMat_diag_isUnit b x⟩
  · refine isUnit_iff_exists_inv.mpr ⟨posWitnessInv, ?_⟩
    ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
      simp [posWitnessMat, posWitnessInv, Matrix.mul_apply, Fintype.sum_sigma, twoBlockFin] <;>
      norm_num
  · ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
      simp [posWitnessMat, twoBlockFin]
  · intro heq
    have hsub := congrArg (· - posWitnessMat) heq
    rw [blockSGSPrecond_sub_eq posWitnessMat_diag_isUnit,
      (isMatrixSplitting_blockFGS posWitnessMat_diag_isUnit).sub_eq] at hsub
    have hLDU_01 :
        (posWitnessMat.blockStrictLowerNegPart * posWitnessMat.blockDiagPart'⁻¹ *
          posWitnessMat.blockStrictUpperNegPart) ⟨(0 : Fin 2), 0⟩ ⟨(1 : Fin 2), 0⟩ = 0 := by
      simp [Matrix.mul_apply, Fintype.sum_sigma, twoBlockFin, posWitnessMat]
    have hU_01 :
        posWitnessMat.blockStrictUpperNegPart ⟨(0 : Fin 2), 0⟩ ⟨(1 : Fin 2), 0⟩ = -1 := by
      simp [posWitnessMat]
    have hent := congr_fun (congr_fun hsub ⟨(0 : Fin 2), 0⟩) ⟨(1 : Fin 2), 0⟩
    simp [hLDU_01, hU_01] at hent

/-- Negative sharpness witness on `Σ p : Fin 2, twoBlockFin p`: `A` is invertible (`IsUnit A`),
yet its diagonal blocks fail `IsUnit`, so `blockDiagPart'`, `blockJacobiPrecond`, `blockFGSPrecond`,
`blockBGSPrecond`, and `blockSGSPrecond` all fail `IsUnit`. -/
theorem exists_isUnit_not_isUnit_blockPreconds_witness :
    ∃ (ι : Fin 2 → Type) (_ : ∀ p, Fintype (ι p)) (_ : ∀ p, DecidableEq (ι p))
      (A : Matrix (Σ p, ι p) (Σ p, ι p) ℝ),
      IsUnit A ∧ (∃ p, ¬ IsUnit (A.blockDiagExtract p)) ∧
        ¬ IsUnit A.blockDiagPart' ∧ ¬ IsUnit A.blockJacobiPrecond ∧
        ¬ IsUnit A.blockFGSPrecond ∧ ¬ IsUnit A.blockBGSPrecond ∧
        ¬ IsUnit A.blockSGSPrecond := by
  have hnot1 : ¬ IsUnit (negWitnessMat.blockDiagExtract 1) := fun h1 ↦ by
    have hdet : IsUnit (negWitnessMat.blockDiagExtract 1).det :=
      (negWitnessMat.blockDiagExtract 1).isUnit_iff_isUnit_det.mp h1
    have h0 : (negWitnessMat.blockDiagExtract 1).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 1) fun j ↦ by simp [negWitnessMat]
    rw [h0] at hdet; exact not_isUnit_zero hdet
  refine ⟨twoBlockFin, inferInstance, inferInstance, negWitnessMat, ?_, ⟨1, hnot1⟩,
    fun h ↦ hnot1 ((isUnit_blockDiagPart'_iff.mp h) 1),
    fun h ↦ hnot1 ((isUnit_blockDiagPart'_iff.mp (blockJacobiPrecond_def negWitnessMat ▸ h)) 1),
    fun h ↦ hnot1 ((isUnit_blockFGSPrecond_iff.mp h) 1),
    fun h ↦ hnot1 ((isUnit_blockBGSPrecond_iff.mp h) 1),
    fun h ↦ hnot1 ((isUnit_blockSGSPrecond_iff.mp h) 1)⟩
  refine isUnit_iff_exists_inv.mpr ⟨negWitnessMat, ?_⟩
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [negWitnessMat, Matrix.mul_apply, Fintype.sum_sigma, twoBlockFin]

/-- Positive and negative dependent-block witnesses for `Matrix.IsBlockTridiagonal` on
`Σ p : Fin 3, threeBlockFin p` relative to `Fin.val`. -/
theorem exists_isBlockTridiagonal_and_not_witness :
    ∃ (ι : Fin 3 → Type) (_ : ∀ p, Fintype (ι p)) (_ : ∀ p, DecidableEq (ι p))
      (A B : Matrix (Σ p, ι p) (Σ p, ι p) ℝ),
      A.IsBlockTridiagonal Fin.val ∧ ¬ B.IsBlockTridiagonal Fin.val := by
  let A : Matrix (Σ p, threeBlockFin p) (Σ p, threeBlockFin p) ℝ :=
    Matrix.of fun ⟨p, _⟩ ⟨q, _⟩ ↦ if Nat.dist p.val q.val ≤ 1 then 1 else 0
  let B : Matrix (Σ p, threeBlockFin p) (Σ p, threeBlockFin p) ℝ :=
    Matrix.of fun ⟨p, _⟩ ⟨q, _⟩ ↦ if p = 0 ∧ q = 2 then 1 else 0
  refine ⟨threeBlockFin, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro p q i j hpq
    simp [A, not_le.mpr hpq]
  · intro hB
    have h02 := hB 0 2 (0 : Fin 2) (0 : Fin 1) (by decide)
    simp [B] at h02
end DependentBlockWitnesses

end Matrix

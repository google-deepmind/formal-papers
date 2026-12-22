module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Composition
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Partial Transposes, Positive Partial Transpose Matrices, and Choi's Partial-Trace Inequalities

This module develops the linear-algebraic and order-theoretic calculus of bipartite partial
transposes (`PaperLib.Matrix.partialTransposeLeft` and `PaperLib.Matrix.partialTransposeRight`),
positive partial transpose matrices (`PaperLib.Matrix.IsPPT`), bipartite block reshuffling
(`PaperLib.Matrix.blockSwap`), scalar trace bounds
(`PaperLib.Matrix.PosSemidef.trace_smul_one_sub`), Choi's partial-trace operator inequalities, and
concrete `Fin 2 × Fin 2` separation witnesses (`PaperLib.Matrix.maxEntangledFinTwo`).

## Main definitions

* `PaperLib.Matrix.partialTransposeLeft`, `PaperLib.Matrix.partialTransposeRight`,
  `PaperLib.Matrix.partialTransposeLeftLinearEquiv`,
  `PaperLib.Matrix.partialTransposeRightLinearEquiv`: partial transposes on
  `Matrix (m × n) (m × n) R` and their bundled linear equivalences.
* `PaperLib.Matrix.IsPPT`: positive partial transpose predicate (`A.PosSemidef` and
  `(partialTransposeLeft A).PosSemidef`).
* `PaperLib.Matrix.blockSwap`, `PaperLib.Matrix.blockSwapStarAlgEquiv`: bipartite block reshuffling
  `A.submatrix Prod.swap Prod.swap` between `Matrix (m × n) (m × n) R` and
  `Matrix (n × m) (n × m) R`, bundled as a star-algebra equivalence.
* `PaperLib.Matrix.maxEntangledFinTwo`: concrete `Fin 2 × Fin 2` unnormalized maximally
  entangled projector.

## Main results

* `PaperLib.Matrix.IsPPT.kronecker`, `PaperLib.Matrix.IsPPT.blockSwap`,
  `PaperLib.Matrix.IsPPT.transpose`: closure of `IsPPT` under nonnegative linear combinations,
  transposes, bipartite block swapping, and positive semidefinite Kronecker products.
* `PaperLib.Matrix.PosSemidef.trace_smul_one_sub`,
  `PaperLib.Matrix.PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub`,
  `PaperLib.Matrix.PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add`,
  `PaperLib.Matrix.PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_sub`,
  `PaperLib.Matrix.PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_add`: scalar trace
  domination and Choi's partial-trace inequalities for positive semidefinite bipartite matrices,
  together with their `PaperLib.Matrix.IsPPT` specializations.
* `PaperLib.Matrix.posSemidef_maxEntangledFinTwo`,
  `PaperLib.Matrix.not_posSemidef_partialTransposeLeft_maxEntangledFinTwo`,
  `PaperLib.Matrix.not_isPPT_maxEntangledFinTwo`,
  `PaperLib.Matrix.not_posSemidef_one_kronecker_partialTraceLeft_sub_maxEntangledFinTwo`: concrete
  `Fin 2 × Fin 2` maximally entangled state separation witnesses.

## References

* A. Peres, *Separability Criterion for Density Matrices*, Phys. Rev. Lett. **77** (1996),
  1413–1415. DOI: `10.1103/physrevlett.77.1413`.
* M. Horodecki, P. Horodecki, and R. Horodecki, *Separability of mixed states: necessary and
  sufficient conditions*, Phys. Lett. A **223** (1996), 1–8. DOI: `10.1016/s0375-9601(96)00706-2`.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007.
  DOI: `10.1515/9781400827787`.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2003.
  DOI: `10.1017/cbo9780511546631`.
* E. Størmer, *Positive Linear Maps of Operator Algebras*, Springer, 2012.
  DOI: `10.1007/978-3-642-34369-8`.
* Yongtao Li, Weijun Liu, Yang Huang, *A new matrix inequality involving partial traces*,
  arXiv:2002.09649 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped ComplexOrder Kronecker

/-! ### 1. Partial transposes on bipartite product-indexed matrices -/

section PartialTransposeBasic

variable {R m n : Type*}

/-- The partial transpose over the first tensor factor of a bipartite square matrix
`A : Matrix (m × n) (m × n) R`, swapping the first-factor row and column indices while preserving
each `n × n` block (`partialTransposeLeft A p q = A (q.1, p.2) (p.1, q.2)`). -/
def partialTransposeLeft (A : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  of fun p q ↦ A (q.1, p.2) (p.1, q.2)

/-- The partial transpose over the second tensor factor of a bipartite square matrix
`A : Matrix (m × n) (m × n) R`, transposing each `n × n` block in place while preserving the
`m × m` block indices (`partialTransposeRight A p q = A (p.1, q.2) (q.1, p.2)`). -/
def partialTransposeRight (A : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  of fun p q ↦ A (p.1, q.2) (q.1, p.2)

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeLeft`. -/
theorem partialTransposeLeft_def (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft A = of fun p q ↦ A (q.1, p.2) (p.1, q.2) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeRight`. -/
theorem partialTransposeRight_def (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight A = of fun p q ↦ A (p.1, q.2) (q.1, p.2) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.partialTransposeLeft`. -/
@[simp, grind =] theorem partialTransposeLeft_apply (A : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeLeft A p q = A (q.1, p.2) (p.1, q.2) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.partialTransposeRight`. -/
@[simp, grind =] theorem partialTransposeRight_apply (A : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeRight A p q = A (p.1, q.2) (q.1, p.2) := by rfl

/-- `PaperLib.Matrix.partialTransposeLeft` is an involution. -/
@[simp, grind =] theorem partialTransposeLeft_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeLeft A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- `PaperLib.Matrix.partialTransposeRight` is an involution. -/
@[simp, grind =]
theorem partialTransposeRight_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeRight A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- The left partial transpose of the zero matrix is zero. -/
@[simp, grind =] theorem partialTransposeLeft_zero [Zero R] :
    partialTransposeLeft (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

/-- The right partial transpose of the zero matrix is zero. -/
@[simp, grind =] theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

/-- `PaperLib.Matrix.partialTransposeLeft` preserves matrix addition. -/
@[simp, grind =] theorem partialTransposeLeft_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (A + B) = partialTransposeLeft A + partialTransposeLeft B := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` preserves matrix addition. -/
@[simp, grind =] theorem partialTransposeRight_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B := by rfl

/-- `PaperLib.Matrix.partialTransposeLeft` commutes with negation. -/
@[simp, grind =] theorem partialTransposeLeft_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (-A) = -partialTransposeLeft A := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` commutes with negation. -/
@[simp, grind =] theorem partialTransposeRight_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (-A) = -partialTransposeRight A := by rfl

/-- `PaperLib.Matrix.partialTransposeLeft` preserves matrix subtraction. -/
@[simp, grind =] theorem partialTransposeLeft_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (A - B) = partialTransposeLeft A - partialTransposeLeft B := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` preserves matrix subtraction. -/
@[simp, grind =] theorem partialTransposeRight_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeRight (A - B) = partialTransposeRight A - partialTransposeRight B := by rfl

/-- `PaperLib.Matrix.partialTransposeLeft` commutes with scalar multiplication. -/
@[simp, grind =] theorem partialTransposeLeft_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (c • A) = c • partialTransposeLeft A := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` commutes with scalar multiplication. -/
@[simp, grind =] theorem partialTransposeRight_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (c • A) = c • partialTransposeRight A := by rfl

/-- The left partial transpose fixes the bipartite identity matrix. -/
@[simp, grind =] theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeLeft (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [_root_.Matrix.one_apply, eq_comm]

/-- The right partial transpose fixes the bipartite identity matrix. -/
@[simp, grind =]
theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeRight (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [_root_.Matrix.one_apply, eq_comm]

/-- `PaperLib.Matrix.partialTransposeLeft` commutes with conjugate transposition. -/
@[simp, grind =]
theorem partialTransposeLeft_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Aᴴ = (partialTransposeLeft A)ᴴ := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` commutes with conjugate transposition. -/
@[simp, grind =]
theorem partialTransposeRight_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight Aᴴ = (partialTransposeRight A)ᴴ := by rfl

/-- A bipartite matrix has Hermitian left partial transpose if and only if it is Hermitian. -/
@[simp, grind =] theorem isHermitian_partialTransposeLeft_iff [Star R]
    {A : Matrix (m × n) (m × n) R} : (partialTransposeLeft A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsHermitian, ← partialTransposeLeft_partialTransposeLeft A,
      ← partialTransposeLeft_conjTranspose, h.eq]
  · rw [IsHermitian, ← partialTransposeLeft_conjTranspose, h.eq]

/-- A bipartite matrix has Hermitian right partial transpose if and only if it is Hermitian. -/
@[simp, grind =] theorem isHermitian_partialTransposeRight_iff [Star R]
    {A : Matrix (m × n) (m × n) R} : (partialTransposeRight A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsHermitian, ← partialTransposeRight_partialTransposeRight A,
      ← partialTransposeRight_conjTranspose, h.eq]
  · rw [IsHermitian, ← partialTransposeRight_conjTranspose, h.eq]

/-- `PaperLib.Matrix.partialTransposeLeft` preserves the matrix trace. -/
@[simp, grind =] theorem trace_partialTransposeLeft [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (partialTransposeLeft A).trace = A.trace := by rfl

/-- `PaperLib.Matrix.partialTransposeRight` preserves the matrix trace. -/
@[simp, grind =] theorem trace_partialTransposeRight [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (partialTransposeRight A).trace = A.trace := by rfl

/-- Under `Matrix.comp`, the left partial transpose corresponds to transposing the outer `m × m`
block matrix `M : Matrix m m (Matrix n n R)`. -/
theorem partialTransposeLeft_comp (M : Matrix m m (Matrix n n R)) :
    partialTransposeLeft (comp m m n n R M) = comp m m n n R Mᵀ := by rfl

/-- Under `Matrix.comp`, the right partial transpose corresponds to entrywise transposing each
inner `n × n` block of `M : Matrix m m (Matrix n n R)`. -/
theorem partialTransposeRight_comp (M : Matrix m m (Matrix n n R)) :
    partialTransposeRight (comp m m n n R M) = comp m m n n R (M.map transpose) := by rfl

/-- Composing the right partial transpose after the left partial transpose yields the full
transpose. -/
@[simp, grind =] theorem partialTransposeRight_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeLeft A) = Aᵀ := by rfl

/-- Composing the left partial transpose after the right partial transpose yields the full
transpose. -/
@[simp, grind =] theorem partialTransposeLeft_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeRight A) = Aᵀ := by rfl

/-- The left partial transpose of the full transpose is the right partial transpose. -/
@[simp, grind =] theorem partialTransposeLeft_transpose (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Aᵀ = partialTransposeRight A := by rfl

/-- The right partial transpose of the full transpose is the left partial transpose. -/
@[simp, grind =] theorem partialTransposeRight_transpose (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight Aᵀ = partialTransposeLeft A := by rfl

/-- The full transpose of the left partial transpose is the right partial transpose. -/
theorem transpose_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A)ᵀ = partialTransposeRight A := by rfl

/-- The full transpose of the right partial transpose is the left partial transpose. -/
theorem transpose_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A)ᵀ = partialTransposeLeft A := by rfl

/-- Over a commutative star-ring with partial order, `partialTransposeRight A` is positive
semidefinite if and only if `partialTransposeLeft A` is positive semidefinite. -/
theorem posSemidef_partialTransposeRight_iff [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} :
    (partialTransposeRight A).PosSemidef ↔ (partialTransposeLeft A).PosSemidef := by
  rw [← transpose_partialTransposeLeft, posSemidef_transpose_iff]

/-- The left partial transpose of a Kronecker product `X ⊗ₖ Y` transposes the first factor:
`partialTransposeLeft (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y`. -/
@[simp, grind =] theorem partialTransposeLeft_kronecker [Mul R] (X : Matrix m m R)
    (Y : Matrix n n R) : partialTransposeLeft (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y := by rfl

/-- The right partial transpose of a Kronecker product `X ⊗ₖ Y` transposes the second factor:
`partialTransposeRight (X ⊗ₖ Y) = X ⊗ₖ Yᵀ`. -/
@[simp, grind =] theorem partialTransposeRight_kronecker [Mul R] (X : Matrix m m R)
    (Y : Matrix n n R) : partialTransposeRight (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by rfl

/-- Tracing out the first tensor factor absorbs the left partial transpose:
`(partialTransposeLeft A).partialTraceLeft = A.partialTraceLeft`. -/
@[simp, grind =] theorem partialTraceLeft_partialTransposeLeft [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A).partialTraceLeft = A.partialTraceLeft := by
  ext k l; simp [partialTraceLeft_apply]

/-- Tracing out the second tensor factor after the left partial transpose transposes the reduced
matrix: `(partialTransposeLeft A).partialTraceRight = (A.partialTraceRight)ᵀ`. -/
@[simp, grind =] theorem partialTraceRight_partialTransposeLeft [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A).partialTraceRight = (A.partialTraceRight)ᵀ := by
  ext i j; simp [partialTraceRight_apply]

/-- Tracing out the first tensor factor after the right partial transpose transposes the reduced
matrix: `(partialTransposeRight A).partialTraceLeft = (A.partialTraceLeft)ᵀ`. -/
@[simp, grind =] theorem partialTraceLeft_partialTransposeRight [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A).partialTraceLeft = (A.partialTraceLeft)ᵀ := by
  ext k l; simp [partialTraceLeft_apply]

/-- Tracing out the second tensor factor absorbs the right partial transpose:
`(partialTransposeRight A).partialTraceRight = A.partialTraceRight`. -/
@[simp, grind =] theorem partialTraceRight_partialTransposeRight [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A).partialTraceRight = A.partialTraceRight := by
  ext i j; simp [partialTraceRight_apply]

end PartialTransposeBasic

section PartialTransposeLinearEquiv
variable (m n R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α]

/-- `PaperLib.Matrix.partialTransposeLeft` bundled as an involutive `R`-linear equivalence on
`Matrix (m × n) (m × n) α`. -/
def partialTransposeLeftLinearEquiv :
    Matrix (m × n) (m × n) α ≃ₗ[R] Matrix (m × n) (m × n) α where
  toFun := partialTransposeLeft
  invFun := partialTransposeLeft
  left_inv := partialTransposeLeft_partialTransposeLeft
  right_inv := partialTransposeLeft_partialTransposeLeft
  map_add' := partialTransposeLeft_add
  map_smul' := partialTransposeLeft_smul

/-- `PaperLib.Matrix.partialTransposeRight` bundled as an involutive `R`-linear equivalence on
`Matrix (m × n) (m × n) α`. -/
def partialTransposeRightLinearEquiv :
    Matrix (m × n) (m × n) α ≃ₗ[R] Matrix (m × n) (m × n) α where
  toFun := partialTransposeRight
  invFun := partialTransposeRight
  left_inv := partialTransposeRight_partialTransposeRight
  right_inv := partialTransposeRight_partialTransposeRight
  map_add' := partialTransposeRight_add
  map_smul' := partialTransposeRight_smul

variable {m n R α}

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeLeftLinearEquiv`. -/
theorem partialTransposeLeftLinearEquiv_def :
    partialTransposeLeftLinearEquiv m n R α =
      { toFun := partialTransposeLeft, invFun := partialTransposeLeft,
        left_inv := partialTransposeLeft_partialTransposeLeft,
        right_inv := partialTransposeLeft_partialTransposeLeft,
        map_add' := partialTransposeLeft_add, map_smul' := partialTransposeLeft_smul } := by rfl

/-- Definitional expansion of `PaperLib.Matrix.partialTransposeRightLinearEquiv`. -/
theorem partialTransposeRightLinearEquiv_def :
    partialTransposeRightLinearEquiv m n R α =
      { toFun := partialTransposeRight, invFun := partialTransposeRight,
        left_inv := partialTransposeRight_partialTransposeRight,
        right_inv := partialTransposeRight_partialTransposeRight,
        map_add' := partialTransposeRight_add, map_smul' := partialTransposeRight_smul } := by rfl

/-- Applying `PaperLib.Matrix.partialTransposeLeftLinearEquiv` computes
`PaperLib.Matrix.partialTransposeLeft`. -/
@[simp, grind =] theorem partialTransposeLeftLinearEquiv_apply (A : Matrix (m × n) (m × n) α) :
    partialTransposeLeftLinearEquiv m n R α A = partialTransposeLeft A := by rfl

/-- Applying the inverse of `PaperLib.Matrix.partialTransposeLeftLinearEquiv` computes
`PaperLib.Matrix.partialTransposeLeft`. -/
@[simp, grind =] theorem partialTransposeLeftLinearEquiv_symm_apply (A : Matrix (m × n) (m × n) α) :
    (partialTransposeLeftLinearEquiv m n R α).symm A = partialTransposeLeft A := by rfl

/-- Applying `PaperLib.Matrix.partialTransposeRightLinearEquiv` computes
`PaperLib.Matrix.partialTransposeRight`. -/
@[simp, grind =] theorem partialTransposeRightLinearEquiv_apply (A : Matrix (m × n) (m × n) α) :
    partialTransposeRightLinearEquiv m n R α A = partialTransposeRight A := by rfl

/-- Applying the inverse of `PaperLib.Matrix.partialTransposeRightLinearEquiv` computes
`PaperLib.Matrix.partialTransposeRight`. -/
@[simp, grind =]
theorem partialTransposeRightLinearEquiv_symm_apply (A : Matrix (m × n) (m × n) α) :
    (partialTransposeRightLinearEquiv m n R α).symm A = partialTransposeRight A := by rfl

end PartialTransposeLinearEquiv

/-! ### 2. Positive partial transpose (`IsPPT`) -/

section IsPPT

section Ring

variable {R m n : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- A bipartite matrix `A : Matrix (m × n) (m × n) R` has **positive partial transpose** (`IsPPT`)
if both `A` and its left partial transpose `partialTransposeLeft A` are positive semidefinite. -/
def IsPPT (A : Matrix (m × n) (m × n) R) : Prop :=
  A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef

/-- Definitional expansion of `PaperLib.Matrix.IsPPT`. -/
theorem isPPT_def (A : Matrix (m × n) (m × n) R) :
    IsPPT A ↔ A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef := by rfl

/-- Characterization of `PaperLib.Matrix.IsPPT` as positive semidefiniteness of `A` and
`partialTransposeLeft A`. -/
@[grind =] theorem isPPT_iff {A : Matrix (m × n) (m × n) R} :
    IsPPT A ↔ A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef := by rfl

/-- A matrix with positive partial transpose is positive semidefinite. -/
theorem IsPPT.posSemidef {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : A.PosSemidef := hA.1

/-- The left partial transpose of a positive partial transpose matrix is positive semidefinite. -/
theorem IsPPT.posSemidef_partialTransposeLeft {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    (partialTransposeLeft A).PosSemidef := hA.2

/-- `PaperLib.Matrix.IsPPT` is preserved under `PaperLib.Matrix.partialTransposeLeft`. -/
theorem IsPPT.partialTransposeLeft {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    IsPPT (partialTransposeLeft A) :=
  ⟨hA.2, by simpa only [partialTransposeLeft_partialTransposeLeft] using hA.1⟩

/-- `partialTransposeLeft A` has positive partial transpose if and only if `A` does. -/
@[simp] theorem isPPT_partialTransposeLeft_iff {A : Matrix (m × n) (m × n) R} :
    IsPPT (partialTransposeLeft A) ↔ IsPPT A :=
  ⟨fun h ↦ by simpa only [partialTransposeLeft_partialTransposeLeft] using h.partialTransposeLeft,
    IsPPT.partialTransposeLeft⟩

/-- `PaperLib.Matrix.IsPPT` is preserved under conjugate transposition. -/
theorem IsPPT.conjTranspose {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT Aᴴ :=
  ⟨hA.1.conjTranspose, by simpa only [partialTransposeLeft_conjTranspose] using hA.2.conjTranspose⟩

/-- The zero bipartite matrix has positive partial transpose. -/
protected theorem IsPPT.zero : IsPPT (0 : Matrix (m × n) (m × n) R) :=
  ⟨.zero, by simpa only [partialTransposeLeft_zero] using _root_.Matrix.PosSemidef.zero⟩

/-- The bipartite identity matrix over a star-ordered ring has positive partial transpose. -/
protected theorem IsPPT.one [StarOrderedRing R] [DecidableEq m] [DecidableEq n] :
    IsPPT (1 : Matrix (m × n) (m × n) R) :=
  ⟨.one, by simpa only [partialTransposeLeft_one] using _root_.Matrix.PosSemidef.one⟩

/-- The sum of two positive partial transpose matrices is positive partial transpose. -/
protected theorem IsPPT.add [AddLeftMono R] {A B : Matrix (m × n) (m × n) R}
    (hA : IsPPT A) (hB : IsPPT B) : IsPPT (A + B) :=
  ⟨hA.1.add hB.1, by simpa only [partialTransposeLeft_add] using hA.2.add hB.2⟩

/-- Scaling a positive partial transpose matrix by a nonnegative scalar preserves
`PaperLib.Matrix.IsPPT`. -/
protected theorem IsPPT.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α R] [StarModule α R] [PosSMulMono α R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) {c : α} (hc : 0 ≤ c) : IsPPT (c • A) :=
  ⟨hA.1.smul hc, by simpa only [partialTransposeLeft_smul] using hA.2.smul hc⟩

end Ring

section CommRing
variable {R m n : Type*} [CommRing R] [PartialOrder R] [StarRing R]

/-- Over a commutative star-ring with partial order, the right partial transpose of a positive
partial transpose matrix is positive semidefinite. -/
theorem IsPPT.posSemidef_partialTransposeRight {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    (partialTransposeRight A).PosSemidef :=
  posSemidef_partialTransposeRight_iff.mpr hA.2

/-- Over a commutative star-ring with partial order, `PaperLib.Matrix.IsPPT` is preserved under
full transposition. -/
theorem IsPPT.transpose {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT Aᵀ :=
  ⟨hA.1.transpose,
    by rw [partialTransposeLeft_transpose]; exact hA.posSemidef_partialTransposeRight⟩

/-- Over a commutative star-ring with partial order, `PaperLib.Matrix.IsPPT` is preserved under
`PaperLib.Matrix.partialTransposeRight`. -/
theorem IsPPT.partialTransposeRight {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    IsPPT (partialTransposeRight A) :=
  ⟨hA.posSemidef_partialTransposeRight,
    by rw [partialTransposeLeft_partialTransposeRight]; exact hA.1.transpose⟩

end CommRing

/-- Over `ℝ` or `ℂ`, the Kronecker product of two positive semidefinite matrices has positive
partial transpose. -/
theorem IsPPT.kronecker {𝕜 m n : Type*} [RCLike 𝕜]
    {X : Matrix m m 𝕜} {Y : Matrix n n 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    IsPPT (X ⊗ₖ Y) :=
  ⟨hX.kronecker hY, by rw [partialTransposeLeft_kronecker]; exact hX.transpose.kronecker hY⟩

end IsPPT

/-! ### 3. Bipartite block reshuffling (`blockSwap`) -/

section BlockSwap

variable {R m n : Type*}

/-- Bipartite block reshuffling of `A : Matrix (m × n) (m × n) R` into `Matrix (n × m) (n × m) R`
by swapping the two tensor-factor indices on both rows and columns
(`blockSwap A = A.submatrix Prod.swap Prod.swap`). -/
def blockSwap (A : Matrix (m × n) (m × n) R) : Matrix (n × m) (n × m) R :=
  A.submatrix Prod.swap Prod.swap

/-- Definitional expansion of `PaperLib.Matrix.blockSwap`. -/
theorem blockSwap_def (A : Matrix (m × n) (m × n) R) :
    blockSwap A = A.submatrix Prod.swap Prod.swap := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockSwap`. -/
@[simp, grind =] theorem blockSwap_apply (A : Matrix (m × n) (m × n) R) (p q : n × m) :
    blockSwap A p q = A p.swap q.swap := by rfl

/-- `PaperLib.Matrix.blockSwap` is involutive upon swapping `(m, n)` and `(n, m)`. -/
@[simp, grind =] theorem blockSwap_blockSwap (A : Matrix (m × n) (m × n) R) :
    blockSwap (blockSwap A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- `PaperLib.Matrix.blockSwap` maps the zero matrix to zero. -/
@[simp, grind =] theorem blockSwap_zero [Zero R] :
    blockSwap (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

/-- `PaperLib.Matrix.blockSwap` maps the bipartite identity matrix to the swapped bipartite identity
matrix. -/
@[simp, grind =] theorem blockSwap_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    blockSwap (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp [_root_.Matrix.one_apply, and_comm]

/-- `PaperLib.Matrix.blockSwap` preserves matrix addition. -/
@[simp, grind =] theorem blockSwap_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A + B) = blockSwap A + blockSwap B := by rfl

/-- `PaperLib.Matrix.blockSwap` commutes with matrix negation. -/
@[simp, grind =] theorem blockSwap_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    blockSwap (-A) = -blockSwap A := by rfl

/-- `PaperLib.Matrix.blockSwap` preserves matrix subtraction. -/
@[simp, grind =] theorem blockSwap_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A - B) = blockSwap A - blockSwap B := by rfl

/-- `PaperLib.Matrix.blockSwap` commutes with scalar multiplication. -/
@[simp, grind =]
theorem blockSwap_smul {α : Type*} [SMul α R] (c : α) (A : Matrix (m × n) (m × n) R) :
    blockSwap (c • A) = c • blockSwap A := by rfl

/-- `PaperLib.Matrix.blockSwap` is multiplicative with respect to matrix multiplication. -/
theorem blockSwap_mul [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A * B) = blockSwap A * blockSwap B :=
  (submatrix_mul_equiv A B (Equiv.prodComm n m) (Equiv.prodComm n m) (Equiv.prodComm n m)).symm

/-- `PaperLib.Matrix.blockSwap` commutes with conjugate transposition. -/
@[simp, grind =] theorem blockSwap_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    blockSwap Aᴴ = (blockSwap A)ᴴ := by rfl

/-- `PaperLib.Matrix.blockSwap` commutes with transposition. -/
@[simp, grind =] theorem blockSwap_transpose (A : Matrix (m × n) (m × n) R) :
    blockSwap Aᵀ = (blockSwap A)ᵀ := by rfl

/-- Conjugation representation of `PaperLib.Matrix.blockSwap` by the Kronecker commutation matrices
`Matrix.kroneckerComm`. -/
theorem blockSwap_eq_kroneckerComm_mul [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix (m × n) (m × n) R) :
    blockSwap A = kroneckerComm R n m * A * kroneckerComm R m n :=
  (kroneckerComm_mul_mul_kroneckerComm A).symm

/-- `PaperLib.Matrix.blockSwap` preserves the matrix trace. -/
@[simp, grind =]
theorem trace_blockSwap [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (blockSwap A).trace = A.trace := by
  simp [trace, Fintype.sum_prod_type, Finset.sum_comm (γ := n)]

/-- `blockSwap A` is Hermitian if and only if `A` is Hermitian. -/
@[simp, grind =]
theorem isHermitian_blockSwap_iff [Star R] {A : Matrix (m × n) (m × n) R} :
    (blockSwap A).IsHermitian ↔ A.IsHermitian :=
  ⟨fun h ↦ by rw [IsHermitian, ← blockSwap_blockSwap A, ← blockSwap_conjTranspose, h.eq],
    fun h ↦ by rw [IsHermitian, ← blockSwap_conjTranspose, h.eq]⟩

/-- `blockSwap A` is positive semidefinite if and only if `A` is positive semidefinite. -/
@[simp, grind =] theorem posSemidef_blockSwap_iff [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : (blockSwap A).PosSemidef ↔ A.PosSemidef :=
  posSemidef_submatrix_equiv (Equiv.prodComm n m)

/-- Bipartite block swapping preserves positive semidefiniteness. -/
theorem PosSemidef.blockSwap [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : A.PosSemidef) : (blockSwap A).PosSemidef :=
  posSemidef_blockSwap_iff.mpr hA

/-- `blockSwap A` is positive definite if and only if `A` is positive definite. -/
@[simp, grind =] theorem posDef_blockSwap_iff [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : (blockSwap A).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix Prod.swap_injective⟩
  have h' := h.submatrix Prod.swap_injective
  rwa [← blockSwap_def, blockSwap_blockSwap] at h'

/-- Bipartite block swapping preserves positive definiteness. -/
theorem PosDef.blockSwap [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : A.PosDef) : (blockSwap A).PosDef :=
  posDef_blockSwap_iff.mpr hA

/-- Over a commutative magma, `PaperLib.Matrix.blockSwap` swaps the factors of a Kronecker product:
`blockSwap (X ⊗ₖ Y) = Y ⊗ₖ X`. -/
@[simp, grind =] theorem blockSwap_kronecker [CommMagma R] (X : Matrix m m R) (Y : Matrix n n R) :
    blockSwap (X ⊗ₖ Y) = Y ⊗ₖ X := submatrix_swap_kronecker X Y

/-- The first partial trace of `blockSwap A` equals the second partial trace of `A`. -/
@[simp, grind =] theorem partialTraceLeft_blockSwap [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (blockSwap A).partialTraceLeft = A.partialTraceRight := by
  ext i j; simp [partialTraceLeft_apply, partialTraceRight_apply]

/-- The second partial trace of `blockSwap A` equals the first partial trace of `A`. -/
@[simp, grind =] theorem partialTraceRight_blockSwap [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (blockSwap A).partialTraceRight = A.partialTraceLeft := by
  ext k l; simp [partialTraceLeft_apply, partialTraceRight_apply]

/-- Intertwining of `PaperLib.Matrix.blockSwap` with `PaperLib.Matrix.partialTransposeLeft` and
`PaperLib.Matrix.partialTransposeRight`: `blockSwap (partialTransposeLeft A) =
partialTransposeRight (blockSwap A)`. -/
theorem blockSwap_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    blockSwap (partialTransposeLeft A) = partialTransposeRight (blockSwap A) := by rfl

/-- Intertwining of `PaperLib.Matrix.blockSwap` with `PaperLib.Matrix.partialTransposeRight` and
`PaperLib.Matrix.partialTransposeLeft`: `blockSwap (partialTransposeRight A) =
partialTransposeLeft (blockSwap A)`. -/
theorem blockSwap_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    blockSwap (partialTransposeRight A) = partialTransposeLeft (blockSwap A) := by rfl

/-- Over a commutative star-ring with partial order, `blockSwap A` has positive partial transpose
if and only if `A` has positive partial transpose. -/
@[simp] theorem isPPT_blockSwap_iff [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : IsPPT (blockSwap A) ↔ IsPPT A := by
  rw [isPPT_def, isPPT_def, posSemidef_blockSwap_iff, ← blockSwap_partialTransposeRight,
    posSemidef_blockSwap_iff, posSemidef_partialTransposeRight_iff]

/-- Over a commutative star-ring with partial order, `PaperLib.Matrix.blockSwap` preserves
`PaperLib.Matrix.IsPPT`. -/
theorem IsPPT.blockSwap [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT (blockSwap A) :=
  isPPT_blockSwap_iff.mpr hA

end BlockSwap

section BlockSwapStarAlgEquiv
variable (m n R α : Type*) [Fintype m] [Fintype n] [AddCommMonoid α] [Mul α] [Star α] [SMul R α]

/-- `PaperLib.Matrix.blockSwap` bundled as a star-algebra equivalence
`Matrix (m × n) (m × n) α ≃⋆ₐ[R] Matrix (n × m) (n × m) α`. -/
def blockSwapStarAlgEquiv :
    Matrix (m × n) (m × n) α ≃⋆ₐ[R] Matrix (n × m) (n × m) α where
  toFun := blockSwap
  invFun := blockSwap
  left_inv := blockSwap_blockSwap
  right_inv := blockSwap_blockSwap
  map_mul' := blockSwap_mul
  map_add' := blockSwap_add
  map_smul' := blockSwap_smul
  map_star' := blockSwap_conjTranspose

variable {m n R α}

/-- Definitional expansion of `PaperLib.Matrix.blockSwapStarAlgEquiv`. -/
theorem blockSwapStarAlgEquiv_def :
    blockSwapStarAlgEquiv m n R α =
      { toFun := blockSwap, invFun := blockSwap, left_inv := blockSwap_blockSwap,
        right_inv := blockSwap_blockSwap, map_mul' := blockSwap_mul, map_add' := blockSwap_add,
        map_smul' := blockSwap_smul, map_star' := blockSwap_conjTranspose } := by rfl

/-- Applying `PaperLib.Matrix.blockSwapStarAlgEquiv` computes `PaperLib.Matrix.blockSwap`. -/
@[simp, grind =] theorem blockSwapStarAlgEquiv_apply (A : Matrix (m × n) (m × n) α) :
    blockSwapStarAlgEquiv m n R α A = blockSwap A := by rfl

/-- Applying `(PaperLib.Matrix.blockSwapStarAlgEquiv m n R α).symm` computes
`PaperLib.Matrix.blockSwap`. -/
@[simp, grind =] theorem blockSwapStarAlgEquiv_symm_apply (B : Matrix (n × m) (n × m) α) :
    (blockSwapStarAlgEquiv m n R α).symm B = blockSwap B := by rfl

end BlockSwapStarAlgEquiv

/-! ### 4. Scalar trace bound and Choi's partial-trace inequalities -/

section TraceDominance

open scoped MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Scalar trace bound for positive semidefinite matrices**: for any positive semidefinite matrix
`B : Matrix n n 𝕜` over `ℝ` or `ℂ`, `B.trace • 1 - B` is positive semidefinite. -/
theorem PosSemidef.trace_smul_one_sub [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    (B.trace • (1 : Matrix n n 𝕜) - B).PosSemidef := by
  let ev := hB.1.eigenvalues
  let U : Matrix n n 𝕜 := hB.1.eigenvectorUnitary
  have htr : B.trace = ∑ j : n, (ev j : 𝕜) := by
    conv_lhs =>
      rw [hB.1.spectral_theorem, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
        Unitary.coe_star_mul_self, _root_.Matrix.one_mul, trace_diagonal]
    rfl
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  have hconst : diagonal (fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) =
      (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsmul : (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) =
      U * diagonal (fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) * Uᴴ := by
    rw [hconst, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one, hu]
  have hsub_diag : (diagonal fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) - diagonal (RCLike.ofReal ∘ ev) =
      diagonal fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag : (diagonal fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)).PosSemidef := by
    refine _root_.Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr ?_)
    exact Finset.single_le_sum (fun j _ ↦ hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  have heq : B.trace • (1 : Matrix n n 𝕜) - B =
      U * diagonal (fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)) * Uᴴ := by
    calc
      B.trace • (1 : Matrix n n 𝕜) - B
        = (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) -
            U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
          rw [htr]; congr 1
          rw [hB.1.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      _ = U * diagonal (fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)) * Uᴴ := by
          rw [hsmul, ← _root_.Matrix.sub_mul, ← _root_.Matrix.mul_sub, hsub_diag]
  rw [heq]
  exact hdiag.mul_mul_conjTranspose_same U

/-- For a positive semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.trace • 1 - A.partialTraceLeft` is positive semidefinite. -/
theorem PosSemidef.trace_smul_one_sub_partialTraceLeft [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix n n 𝕜) - A.partialTraceLeft).PosSemidef := by
  simpa only [trace_partialTraceLeft] using PosSemidef.trace_smul_one_sub hA.partialTraceLeft

/-- For a positive semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.trace • 1 - A.partialTraceRight` is positive semidefinite. -/
theorem PosSemidef.trace_smul_one_sub_partialTraceRight [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix m m 𝕜) - A.partialTraceRight).PosSemidef := by
  simpa only [trace_partialTraceRight] using PosSemidef.trace_smul_one_sub hA.partialTraceRight

/-- For a positive semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.trace • 1 - 1 ⊗ₖ A.partialTraceLeft` is positive semidefinite. -/
theorem PosSemidef.trace_smul_one_sub_one_kronecker_partialTraceLeft
    [DecidableEq m] [DecidableEq n] {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (m × n) (m × n) 𝕜) -
      (1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft).PosSemidef := by
  have h := (_root_.Matrix.PosSemidef.one (n := m) (R := 𝕜)).kronecker
    (PosSemidef.trace_smul_one_sub_partialTraceLeft hA)
  have heq : (1 : Matrix m m 𝕜) ⊗ₖ (A.trace • (1 : Matrix n n 𝕜) - A.partialTraceLeft) =
      A.trace • (1 : Matrix (m × n) (m × n) 𝕜) - (1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi, hk]
  rwa [heq] at h

/-- For a positive semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.trace • 1 - A.partialTraceRight ⊗ₖ 1` is positive semidefinite. -/
theorem PosSemidef.trace_smul_one_sub_partialTraceRight_kronecker_one
    [DecidableEq m] [DecidableEq n] {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (m × n) (m × n) 𝕜) -
      A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜)).PosSemidef := by
  have h := (PosSemidef.trace_smul_one_sub_partialTraceRight hA).kronecker
    (_root_.Matrix.PosSemidef.one (n := n) (R := 𝕜))
  have heq : (A.trace • (1 : Matrix m m 𝕜) - A.partialTraceRight) ⊗ₖ (1 : Matrix n n 𝕜) =
      A.trace • (1 : Matrix (m × n) (m × n) 𝕜) - A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi, hk]
  rwa [heq] at h

end TraceDominance

section ChoiRightBounds

open scoped MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]

omit [Finite m] in
private lemma posSemidef_choi_rankOne_sign [DecidableEq n] (s : 𝕜) (hs_star : star s = s)
    (hs_sq : s * s = 1) (v : m × n → 𝕜) :
    ((partialTransposeLeft (vecMulVec v (star v))).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft (vecMulVec v (star v))).PosSemidef := by
  let w : n → n → m × n → 𝕜 := fun a b p ↦
    (if p.2 = a then star (v (p.1, b)) else 0) + s * (if p.2 = b then star (v (p.1, a)) else 0)
  have hsum : (∑ a : n, ∑ b : n, vecMulVec (w a b) (star (w a b))).PosSemidef :=
    posSemidef_sum _ fun a _ ↦ posSemidef_sum _ fun b _ ↦ posSemidef_vecMulVec_self_star (w a b)
  have heq : ∑ a : n, ∑ b : n, vecMulVec (w a b) (star (w a b)) =
      (2 : ℝ) • ((partialTransposeLeft (vecMulVec v (star v))).partialTraceRight ⊗ₖ
        (1 : Matrix n n 𝕜) + s • partialTransposeLeft (vecMulVec v (star v))) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [_root_.Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, w, star_add, star_mul',
      hs_star, apply_ite star, star_star, star_zero]
    have h1 : (∑ a : n, ∑ b : n,
        (if k = a then star (v (i, b)) else 0) * (if l = a then v (j, b) else 0)) =
        if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0 := by
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      · simp [hkl]
    have h2 : (∑ a : n, ∑ b : n,
        (if k = a then star (v (i, b)) else 0) * (s * if l = b then v (j, a) else 0)) =
        s * (v (j, k) * star (v (i, l))) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have h3 : (∑ a : n, ∑ b : n,
        (s * if k = b then star (v (i, a)) else 0) * (if l = a then v (j, b) else 0)) =
        s * (v (j, k) * star (v (i, l))) := by
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have h4 : (∑ a : n, ∑ b : n,
        (s * if k = b then star (v (i, a)) else 0) * (s * if l = b then v (j, a) else 0)) =
        if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0 := by
      rw [Finset.sum_comm]
      have hss : ∀ x y : 𝕜, (s * x) * (s * y) = x * y := fun x y ↦ by
        calc (s * x) * (s * y) = (s * s) * (x * y) := by ring
          _ = x * y := by rw [hs_sq, one_mul]
      simp only [hss]
      exact h1
    have hexp : (∑ a : n, ∑ b : n,
        ((if k = a then star (v (i, b)) else 0) + s * if k = b then star (v (i, a)) else 0) *
          ((if l = a then v (j, b) else 0) + s * if l = b then v (j, a) else 0)) =
        2 * ((if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0) +
          s * (v (j, k) * star (v (i, l)))) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, h1, h2, h3, h4]
      ring
    rw [hexp]
    simp only [_root_.Matrix.smul_apply, _root_.Matrix.add_apply, kronecker_apply,
      partialTraceRight_apply, partialTransposeLeft_apply, vecMulVec_apply, Pi.star_apply,
      _root_.Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul, two_mul]
  rw [heq] at hsum
  simpa [smul_smul] using hsum.smul (a := (2⁻¹ : ℝ)) (by positivity)

private lemma posSemidef_choi_sign [DecidableEq n] (s : 𝕜) (hs_star : star s = s)
    (hs_sq : s * s = 1) {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite m
  obtain ⟨C, hC⟩ : ∃ C : Matrix (m × n) (m × n) 𝕜, A = star C * C := by
    classical
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let D : Matrix (m × n) (m × n) 𝕜 := Cᴴ
  have hAD : A = ∑ r : m × n, vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r) := by
    rw [hC, star_eq_conjTranspose]
    ext p q
    simp [D, _root_.Matrix.mul_apply, _root_.Matrix.sum_apply, vecMulVec_apply]
  have hlin : ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft A) =
      ∑ r : m × n,
        ((partialTransposeLeft (vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r))).partialTraceRight
          ⊗ₖ (1 : Matrix n n 𝕜) +
          s • partialTransposeLeft (vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r))) := by
    rw [hAD]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [_root_.Matrix.sum_apply, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
      kronecker_apply, partialTraceRight_apply, partialTransposeLeft_apply, Finset.sum_add_distrib,
      Finset.smul_sum, Finset.sum_mul]
    rw [add_left_inj, Finset.sum_comm]
  rw [hlin]
  exact posSemidef_sum _ fun r _ ↦
    posSemidef_choi_rankOne_sign s hs_star hs_sq (fun p ↦ D p r)

/-- **Choi's partial-trace inequality (right reduced matrix, minus branch)**: for any positive
semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`(partialTransposeLeft A).partialTraceRight ⊗ₖ 1 - partialTransposeLeft A` is positive
semidefinite. -/
theorem PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) -
      partialTransposeLeft A).PosSemidef := by
  simpa [sub_eq_add_neg] using
    posSemidef_choi_sign (-1 : 𝕜) (by simp) (by norm_num) hA

/-- **Choi's partial-trace inequality (right reduced matrix, plus branch)**: for any positive
semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`(partialTransposeLeft A).partialTraceRight ⊗ₖ 1 + partialTransposeLeft A` is positive
semidefinite. -/
theorem PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      partialTransposeLeft A).PosSemidef := by
  simpa using posSemidef_choi_sign (1 : 𝕜) (by simp) (by norm_num) hA

/-- For a positive partial transpose matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.partialTraceRight ⊗ₖ 1 - A` is positive semidefinite. -/
theorem IsPPT.partialTraceRight_kronecker_one_sub [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    (A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) - A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub
      hA.posSemidef_partialTransposeLeft

/-- For a positive partial transpose matrix `A : Matrix (m × n) (m × n) 𝕜`,
`A.partialTraceRight ⊗ₖ 1 + A` is positive semidefinite. -/
theorem IsPPT.partialTraceRight_kronecker_one_add [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    (A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) + A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add
      hA.posSemidef_partialTransposeLeft

end ChoiRightBounds

section ChoiLeftBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Finite n]

/-- **Choi's partial-trace inequality (left reduced matrix, minus branch)**: for any positive
semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`1 ⊗ₖ (partialTransposeLeft A).partialTraceLeft - partialTransposeLeft A` is positive
semidefinite. -/
theorem PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_sub [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((1 : Matrix m m 𝕜) ⊗ₖ (partialTransposeLeft A).partialTraceLeft -
      partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite n
  have h := (PosSemidef.blockSwap
    (PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub
      (PosSemidef.blockSwap hA))).transpose
  rwa [← blockSwap_partialTransposeRight, partialTraceRight_blockSwap,
    partialTraceLeft_partialTransposeRight, blockSwap_sub, blockSwap_kronecker,
    blockSwap_blockSwap, transpose_sub, transpose_kronecker, transpose_one, transpose_transpose,
    transpose_partialTransposeRight, ← partialTraceLeft_partialTransposeLeft] at h

/-- **Choi's partial-trace inequality (left reduced matrix, plus branch)**: for any positive
semidefinite bipartite matrix `A : Matrix (m × n) (m × n) 𝕜`,
`1 ⊗ₖ (partialTransposeLeft A).partialTraceLeft + partialTransposeLeft A` is positive
semidefinite. -/
theorem PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_add [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((1 : Matrix m m 𝕜) ⊗ₖ (partialTransposeLeft A).partialTraceLeft +
      partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite n
  have h := (PosSemidef.blockSwap
    (PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add
      (PosSemidef.blockSwap hA))).transpose
  rwa [← blockSwap_partialTransposeRight, partialTraceRight_blockSwap,
    partialTraceLeft_partialTransposeRight, blockSwap_add, blockSwap_kronecker,
    blockSwap_blockSwap, transpose_add, transpose_kronecker, transpose_one, transpose_transpose,
    transpose_partialTransposeRight, ← partialTraceLeft_partialTransposeLeft] at h

/-- For a positive partial transpose matrix `A : Matrix (m × n) (m × n) 𝕜`,
`1 ⊗ₖ A.partialTraceLeft - A` is positive semidefinite. -/
theorem IsPPT.one_kronecker_partialTraceLeft_sub [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    ((1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft - A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_sub
      hA.posSemidef_partialTransposeLeft

/-- For a positive partial transpose matrix `A : Matrix (m × n) (m × n) 𝕜`,
`1 ⊗ₖ A.partialTraceLeft + A` is positive semidefinite. -/
theorem IsPPT.one_kronecker_partialTraceLeft_add [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    ((1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft + A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_add
      hA.posSemidef_partialTransposeLeft

end ChoiLeftBounds

/-! ### 5. Concrete separation witnesses on `Fin 2 × Fin 2` (`maxEntangledFinTwo`) -/

section Witnesses

/-- Unnormalized maximally entangled state matrix on `Fin 2 × Fin 2` over a semiring `R`, defined
as the rank-one outer product `vecMulVec v v` of `v (i, j) = if i = j then 1 else 0`. -/
def maxEntangledFinTwo (R : Type*) [Semiring R] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)
    (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)

/-- Definitional expansion of `PaperLib.Matrix.maxEntangledFinTwo`. -/
theorem maxEntangledFinTwo_def (R : Type*) [Semiring R] :
    maxEntangledFinTwo R =
      vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)
        (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0) := by rfl

/-- Entrywise formula for `PaperLib.Matrix.maxEntangledFinTwo`. -/
@[simp, grind =] theorem maxEntangledFinTwo_apply {R : Type*} [Semiring R] (p q : Fin 2 × Fin 2) :
    maxEntangledFinTwo R p q =
      (if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0) := by rfl

/-- The first partial trace of `PaperLib.Matrix.maxEntangledFinTwo R` is the `2 × 2` identity
matrix. -/
@[simp, grind =] theorem partialTraceLeft_maxEntangledFinTwo (R : Type*) [Semiring R] :
    (maxEntangledFinTwo R).partialTraceLeft = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply]

/-- The second partial trace of `PaperLib.Matrix.maxEntangledFinTwo R` is the `2 × 2` identity
matrix. -/
@[simp, grind =] theorem partialTraceRight_maxEntangledFinTwo (R : Type*) [Semiring R] :
    (maxEntangledFinTwo R).partialTraceRight = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceRight_apply]

section RCLike
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over `ℝ` or `ℂ`, `PaperLib.Matrix.maxEntangledFinTwo 𝕜` is positive semidefinite. -/
theorem posSemidef_maxEntangledFinTwo : (maxEntangledFinTwo 𝕜).PosSemidef := by
  let v : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  have hv : star v = v := by ext p; simp [v, apply_ite star]
  have heq : maxEntangledFinTwo 𝕜 = vecMulVec v (star v) := by rw [hv]; rfl
  rw [heq]; exact posSemidef_vecMulVec_self_star v

/-- Over `ℝ` or `ℂ`, the left partial transpose
`partialTransposeLeft (PaperLib.Matrix.maxEntangledFinTwo 𝕜)` is **not** positive semidefinite
(witnessing that `PosSemidef` does not imply `IsPPT`). -/
theorem not_posSemidef_partialTransposeLeft_maxEntangledFinTwo :
    ¬ (partialTransposeLeft (maxEntangledFinTwo 𝕜)).PosSemidef := by
  intro h
  let x : Fin 2 × Fin 2 → 𝕜 := fun p ↦
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hx := h.dotProduct_mulVec_nonneg x
  have hval : star x ⬝ᵥ (partialTransposeLeft (maxEntangledFinTwo 𝕜) *ᵥ x) = (-2 : 𝕜) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      partialTransposeLeft_apply, maxEntangledFinTwo_apply, Pi.star_apply, x]
    norm_num [Prod.ext_iff]
  rw [hval, RCLike.nonneg_iff] at hx
  have hre : RCLike.re (-2 : 𝕜) = -2 := by simp
  linarith [hx.1]

/-- Over `ℝ` or `ℂ`, `PaperLib.Matrix.maxEntangledFinTwo 𝕜` is not a positive partial transpose
(`IsPPT`) matrix. -/
theorem not_isPPT_maxEntangledFinTwo : ¬ IsPPT (maxEntangledFinTwo 𝕜) :=
  fun h ↦ not_posSemidef_partialTransposeLeft_maxEntangledFinTwo h.posSemidef_partialTransposeLeft

/-- Over `ℝ` or `ℂ`, `1 ⊗ₖ (maxEntangledFinTwo 𝕜).partialTraceLeft - maxEntangledFinTwo 𝕜` is
**not** positive semidefinite, showing that the `IsPPT` hypothesis in
`PaperLib.Matrix.IsPPT.one_kronecker_partialTraceLeft_sub` cannot be weakened to `PosSemidef`. -/
theorem not_posSemidef_one_kronecker_partialTraceLeft_sub_maxEntangledFinTwo :
    ¬ ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ (maxEntangledFinTwo 𝕜).partialTraceLeft -
      maxEntangledFinTwo 𝕜).PosSemidef := by
  intro h
  let x : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  have hx := h.dotProduct_mulVec_nonneg x
  rw [partialTraceLeft_maxEntangledFinTwo, one_kronecker_one] at hx
  have hval : star x ⬝ᵥ (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) -
      maxEntangledFinTwo 𝕜) *ᵥ x) = (-2 : 𝕜) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, x]
    norm_num
  rw [hval, RCLike.nonneg_iff] at hx
  have hre : RCLike.re (-2 : 𝕜) = -2 := by simp
  linarith [hx.1]

end RCLike

end Witnesses

end PaperLib.Matrix

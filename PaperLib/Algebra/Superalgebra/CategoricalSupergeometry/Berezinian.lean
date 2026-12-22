module

public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Algebra.DualNumber

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Algebra.Superalgebra.Hom

/-!
# Even Block Supermatrices, Schur Complements, and the Berezinian

This module develops `(m | n) × (m | n)` block supermatrices, matrix supertraces, Schur complements,
and Berezin's superdeterminant (the Berezinian) over a `ZMod 2`-graded ring or supercommutative
`R₀`-superalgebra `A = 𝒜 0 ⊕ 𝒜 1` under standard Lean axioms, proving subalgebra closure, Koszul
supertrace commutation, the invertibility criterion (`2` invertible in `R₀`), the dual Schur
formula, multiplicativity, Jacobi dual-number linearization, and the `(1 | 1)` Grassmann
off-diagonal witness.

## Main definitions

* `PaperLib.Superalgebra.IsEvenSupermatrix`, `PaperLib.Superalgebra.IsOddSupermatrix`,
  `PaperLib.Superalgebra.evenSupermatrixSubalgebra`, `PaperLib.Superalgebra.EvenSupermatrix`,
  `PaperLib.Superalgebra.EvenSupermatrix.toMatrix`, `PaperLib.Superalgebra.EvenSupermatrix.swap`,
  `PaperLib.Superalgebra.EvenSupermatrix.blockDiag`,
  `PaperLib.Superalgebra.EvenSupermatrix.toSubalgebraAlgEquiv`,
  `PaperLib.Superalgebra.oddMulOdd`, `PaperLib.Superalgebra.evenOddMulLeft`,
  `PaperLib.Superalgebra.evenOddMulRight`.
* `PaperLib.Superalgebra.matrixSupertrace`, `PaperLib.Superalgebra.EvenSupermatrix.supertrace`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinianHom`.
* `PaperLib.Superalgebra.dualNumberPerturbation`, `PaperLib.Superalgebra.grassmannSupermatrix`.

## Main results

* `PaperLib.Superalgebra.IsEvenSupermatrix.mul`, `PaperLib.Superalgebra.IsOddSupermatrix.mul`,
  `PaperLib.Superalgebra.trace_odd_mul_odd_comm`,
  `PaperLib.Superalgebra.matrixSupertrace_mul_comm`,
  `PaperLib.Superalgebra.matrixSupertrace_odd_mul_odd_comm`,
  `PaperLib.Superalgebra.EvenSupermatrix.supertrace_mul_comm`.
* `PaperLib.Superalgebra.EvenSupermatrix.isUnit_schurP_of_isUnit_P`,
  `PaperLib.Superalgebra.EvenSupermatrix.isUnit_schurS_of_isUnit_S`,
  `PaperLib.Superalgebra.EvenSupermatrix.isUnit_toMatrix_iff`,
  `PaperLib.Superalgebra.EvenSupermatrix.isUnit_iff`,
  `PaperLib.Superalgebra.EvenSupermatrix.isUnit_berezinian`,
  `PaperLib.Superalgebra.det_one_sub_oddMulOdd_mul_det_one_sub_oddMulOdd`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_eq_det_mul_inverse_schur`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_mul`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_swap`,
  `PaperLib.Superalgebra.EvenSupermatrix.berezinian_inv`.
* `PaperLib.Superalgebra.det_one_add_eps_smul`,
  `PaperLib.Superalgebra.berezinian_dualNumberPerturbation`,
  `PaperLib.Superalgebra.berezinian_grassmannSupermatrix`,
  `PaperLib.Superalgebra.berezinian_grassmannSupermatrix_ne_one`.

## Implementation notes

- overview of supertraces, block supermatrices,
  and the Berezinian.
-
  - part (1): `PaperLib.Superalgebra.IsEvenSupermatrix`, `PaperLib.Superalgebra.IsOddSupermatrix`,
    `PaperLib.Superalgebra.evenSupermatrixSubalgebra`, `PaperLib.Superalgebra.oddMulOdd`,
    `PaperLib.Superalgebra.evenOddMulLeft`, `PaperLib.Superalgebra.evenOddMulRight`,
    `PaperLib.Superalgebra.EvenSupermatrix`, `PaperLib.Superalgebra.EvenSupermatrix.toMatrix`,
    `PaperLib.Superalgebra.EvenSupermatrix.swap`, `PaperLib.Superalgebra.EvenSupermatrix.blockDiag`.
  - part (2): `PaperLib.Superalgebra.matrixSupertrace`,
    `PaperLib.Superalgebra.EvenSupermatrix.supertrace`.
  - part (3): `PaperLib.Superalgebra.EvenSupermatrix.berezinian`.
-
  - part (1): `PaperLib.Superalgebra.IsEvenSupermatrix.add`,
    `PaperLib.Superalgebra.IsEvenSupermatrix.neg`, `PaperLib.Superalgebra.isEvenSupermatrix_one`,
    `PaperLib.Superalgebra.IsEvenSupermatrix.mul`, `PaperLib.Superalgebra.IsOddSupermatrix.mul`,
    `PaperLib.Superalgebra.EvenSupermatrix.toSubalgebraAlgEquiv`.
  - part (2): `PaperLib.Superalgebra.trace_odd_mul_odd_comm`,
    `PaperLib.Superalgebra.matrixSupertrace_mul_comm`,
    `PaperLib.Superalgebra.EvenSupermatrix.supertrace_mul_comm`,
    `PaperLib.Superalgebra.matrixSupertrace_odd_mul_odd_comm`.
-
  - part (1): `PaperLib.Superalgebra.EvenSupermatrix.berezinian_one`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_of_Q_eq_zero`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_of_R_eq_zero`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_blockDiag`.
  - part (2): `PaperLib.Superalgebra.EvenSupermatrix.isUnit_schurP_of_isUnit_P`,
    `PaperLib.Superalgebra.EvenSupermatrix.isUnit_schurS_of_isUnit_S`,
    `PaperLib.Superalgebra.EvenSupermatrix.isUnit_iff`,
    `PaperLib.Superalgebra.EvenSupermatrix.isUnit_toMatrix_iff`,
    `PaperLib.Superalgebra.EvenSupermatrix.isUnit_berezinian`.
  - part (3): `PaperLib.Superalgebra.det_one_sub_oddMulOdd_mul_det_one_sub_oddMulOdd`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_eq_det_mul_inverse_schur`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_swap`.
  - part (4): `PaperLib.Superalgebra.EvenSupermatrix.berezinian_mul`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_mul_of_isUnit`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinianHom`,
    `PaperLib.Superalgebra.EvenSupermatrix.berezinian_inv`.
  - part (5): `PaperLib.Superalgebra.grassmannSupermatrix`,
    `PaperLib.Superalgebra.isUnit_grassmannSupermatrix`,
    `PaperLib.Superalgebra.berezinian_grassmannSupermatrix`,
    `PaperLib.Superalgebra.berezinian_grassmannSupermatrix_ne_one`.
-
  - part (1): `PaperLib.Superalgebra.det_one_add_eps_smul`.
  - part (2): `PaperLib.Superalgebra.dualNumberPerturbation`,
    `PaperLib.Superalgebra.isUnit_blocks_dualNumberPerturbation`,
    `PaperLib.Superalgebra.berezinian_dualNumberPerturbation`.

## References

* F. A. Berezin, *Introduction to Superanalysis*, Math. Phys. Appl. Math. **9**, D. Reidel,
  Dordrecht, 1987, `doi:10.1007/978-94-017-1963-6`.
* Y. I. Manin, *Gauge Field Theory and Complex Geometry*, 2nd ed., Grundlehren math. Wiss. **289**,
  Springer, Berlin, 1997, `doi:10.1007/978-3-662-07386-5`.
* V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lect. Notes
  Math. **11**, Amer. Math. Soc., Providence, RI, 2004, `doi:10.1090/cln/011`.
* C. Carmeli, L. Caston, and R. Fioresi, *Mathematical Foundations of Supersymmetry*, EMS Ser.
  Lect. Math., EMS Press, 2011, `doi:10.4171/097`.
* D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Math. Surveys (1980),
  `doi:10.1070/rm1980v035n01abeh001545`.

## Tags

superalgebra, supermatrix, Berezinian, superdeterminant, supertrace, Schur complement
-/

public section
open scoped Matrix

namespace PaperLib
open _root_.Superalgebra

namespace Superalgebra

/-! ### Even and odd block supermatrix predicates and subalgebra closure -/

section ParityPredicates
variable {A σ m n : Type*} [SetLike σ A]
/-- `M` is an even supermatrix if diagonal blocks lie in `𝒜 0` and off-diagonal blocks in `𝒜 1`. -/
@[expose]
def IsEvenSupermatrix (𝒜 : ZMod 2 → σ) (M : Matrix (m ⊕ n) (m ⊕ n) A) : Prop :=
  (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 0) ∧ (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 1) ∧
    (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 1) ∧ (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 0)

/-- Definitional unfolding of `IsEvenSupermatrix 𝒜 M`. -/
theorem isEvenSupermatrix_def (𝒜 : ZMod 2 → σ) (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    IsEvenSupermatrix 𝒜 M = ((∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 0) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 1) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 1) ∧
      (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 0)) := rfl

/-- Block-entry characterization of `IsEvenSupermatrix 𝒜 M`. -/
@[grind =] theorem isEvenSupermatrix_iff {𝒜 : ZMod 2 → σ} {M : Matrix (m ⊕ n) (m ⊕ n) A} :
    IsEvenSupermatrix 𝒜 M ↔ (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 0) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 1) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 1) ∧
      (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 0) := Iff.rfl

/-- Characterization of `IsEvenSupermatrix` on a block matrix `Matrix.fromBlocks P Q R S`. -/
@[grind =] theorem isEvenSupermatrix_fromBlocks_iff {𝒜 : ZMod 2 → σ} {P : Matrix m m A}
    {Q : Matrix m n A} {R : Matrix n m A} {S : Matrix n n A} :
    IsEvenSupermatrix 𝒜 (Matrix.fromBlocks P Q R S) ↔ (∀ i j, P i j ∈ 𝒜 0) ∧
      (∀ i j, Q i j ∈ 𝒜 1) ∧ (∀ i j, R i j ∈ 𝒜 1) ∧ (∀ i j, S i j ∈ 𝒜 0) := Iff.rfl

/-- `M` is an odd supermatrix if diagonal blocks lie in `𝒜 1` and off-diagonal blocks in `𝒜 0`. -/
@[expose]
def IsOddSupermatrix (𝒜 : ZMod 2 → σ) (M : Matrix (m ⊕ n) (m ⊕ n) A) : Prop :=
  (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 1) ∧ (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 0) ∧
    (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 0) ∧ (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 1)

/-- Definitional unfolding of `IsOddSupermatrix 𝒜 M`. -/
theorem isOddSupermatrix_def (𝒜 : ZMod 2 → σ) (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    IsOddSupermatrix 𝒜 M = ((∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 1) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 0) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 0) ∧
      (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 1)) := rfl

/-- Block-entry characterization of `IsOddSupermatrix 𝒜 M`. -/
@[grind =] theorem isOddSupermatrix_iff {𝒜 : ZMod 2 → σ} {M : Matrix (m ⊕ n) (m ⊕ n) A} :
    IsOddSupermatrix 𝒜 M ↔ (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ 𝒜 1) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ 𝒜 0) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ 𝒜 0) ∧
      (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ 𝒜 1) := Iff.rfl

/-- Characterization of `IsOddSupermatrix` on a block matrix `Matrix.fromBlocks P Q R S`. -/
@[grind =] theorem isOddSupermatrix_fromBlocks_iff {𝒜 : ZMod 2 → σ} {P : Matrix m m A}
    {Q : Matrix m n A} {R : Matrix n m A} {S : Matrix n n A} :
    IsOddSupermatrix 𝒜 (Matrix.fromBlocks P Q R S) ↔ (∀ i j, P i j ∈ 𝒜 1) ∧
      (∀ i j, Q i j ∈ 𝒜 0) ∧ (∀ i j, R i j ∈ 𝒜 0) ∧ (∀ i j, S i j ∈ 𝒜 1) := Iff.rfl
end ParityPredicates

section ParityClosure
variable {A σ m n : Type*}
/-- The zero block matrix is an even supermatrix. -/
@[grind ←] theorem isEvenSupermatrix_zero [Zero A] [SetLike σ A] [ZeroMemClass σ A]
    (𝒜 : ZMod 2 → σ) : IsEvenSupermatrix 𝒜 (0 : Matrix (m ⊕ n) (m ⊕ n) A) :=
  ⟨fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _⟩

/-- The zero block matrix is an odd supermatrix. -/
@[grind ←] theorem isOddSupermatrix_zero [Zero A] [SetLike σ A] [ZeroMemClass σ A]
    (𝒜 : ZMod 2 → σ) : IsOddSupermatrix 𝒜 (0 : Matrix (m ⊕ n) (m ⊕ n) A) :=
  ⟨fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _⟩

/-- Even supermatrices are closed under addition. -/
theorem IsEvenSupermatrix.add [Add A] [SetLike σ A] [AddMemClass σ A] {𝒜 : ZMod 2 → σ}
    {M₁ M₂ : Matrix (m ⊕ n) (m ⊕ n) A} (h₁ : IsEvenSupermatrix 𝒜 M₁)
    (h₂ : IsEvenSupermatrix 𝒜 M₂) : IsEvenSupermatrix 𝒜 (M₁ + M₂) :=
  ⟨fun i j ↦ add_mem (h₁.1 i j) (h₂.1 i j), fun i j ↦ add_mem (h₁.2.1 i j) (h₂.2.1 i j),
    fun i j ↦ add_mem (h₁.2.2.1 i j) (h₂.2.2.1 i j),
    fun i j ↦ add_mem (h₁.2.2.2 i j) (h₂.2.2.2 i j)⟩

/-- Even supermatrices are closed under negation. -/
theorem IsEvenSupermatrix.neg [Neg A] [SetLike σ A] [NegMemClass σ A] {𝒜 : ZMod 2 → σ}
    {M : Matrix (m ⊕ n) (m ⊕ n) A} (h : IsEvenSupermatrix 𝒜 M) : IsEvenSupermatrix 𝒜 (-M) :=
  ⟨fun i j ↦ neg_mem (h.1 i j), fun i j ↦ neg_mem (h.2.1 i j),
    fun i j ↦ neg_mem (h.2.2.1 i j), fun i j ↦ neg_mem (h.2.2.2 i j)⟩

/-- The identity block matrix is an even supermatrix. -/
@[grind ←] theorem isEvenSupermatrix_one [Zero A] [One A] [SetLike σ A] [ZeroMemClass σ A]
    (𝒜 : ZMod 2 → σ) [SetLike.GradedOne 𝒜] [DecidableEq m] [DecidableEq n] :
    IsEvenSupermatrix 𝒜 (1 : Matrix (m ⊕ n) (m ⊕ n) A) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ ?_⟩ <;>
    simp only [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> split_ifs <;>
    first | exact SetLike.one_mem_graded 𝒜 | exact zero_mem _

private lemma sum_mul_mem_graded {ι : Type*} [Fintype ι] [NonUnitalNonAssocSemiring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ZMod 2 → σ} [SetLike.GradedMul 𝒜] {p q r : ZMod 2}
    (hpq : p + q = r) {f g : ι → A} (hf : ∀ k, f k ∈ 𝒜 p) (hg : ∀ k, g k ∈ 𝒜 q) :
    ∑ k : ι, f k * g k ∈ 𝒜 r := sum_mem fun k _ ↦ hpq ▸ SetLike.mul_mem_graded (hf k) (hg k)

/-- Even supermatrices are closed under matrix multiplication. -/
theorem IsEvenSupermatrix.mul [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ZMod 2 → σ} [SetLike.GradedMul 𝒜]
    {M₁ M₂ : Matrix (m ⊕ n) (m ⊕ n) A} (h₁ : IsEvenSupermatrix 𝒜 M₁)
    (h₂ : IsEvenSupermatrix 𝒜 M₂) : IsEvenSupermatrix 𝒜 (M₁ * M₂) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
  · exact add_mem (sum_mul_mem_graded (zero_add 0) (h₁.1 i) (h₂.1 · j))
      (sum_mem fun k _ ↦ odd_mul_odd_mem_zero (h₁.2.1 i k) (h₂.2.2.1 k j))
  · exact add_mem (sum_mul_mem_graded (zero_add 1) (h₁.1 i) (h₂.2.1 · j))
      (sum_mul_mem_graded (add_zero 1) (h₁.2.1 i) (h₂.2.2.2 · j))
  · exact add_mem (sum_mul_mem_graded (add_zero 1) (h₁.2.2.1 i) (h₂.1 · j))
      (sum_mul_mem_graded (zero_add 1) (h₁.2.2.2 i) (h₂.2.2.1 · j))
  · exact add_mem (sum_mem fun k _ ↦ odd_mul_odd_mem_zero (h₁.2.2.1 i k) (h₂.2.1 k j))
      (sum_mul_mem_graded (zero_add 0) (h₁.2.2.2 i) (h₂.2.2.2 · j))

/-- The product of two odd supermatrices is an even supermatrix. -/
theorem IsOddSupermatrix.mul [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ZMod 2 → σ} [SetLike.GradedMul 𝒜]
    {N₁ N₂ : Matrix (m ⊕ n) (m ⊕ n) A} (h₁ : IsOddSupermatrix 𝒜 N₁)
    (h₂ : IsOddSupermatrix 𝒜 N₂) : IsEvenSupermatrix 𝒜 (N₁ * N₂) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
  · exact add_mem (sum_mem fun k _ ↦ odd_mul_odd_mem_zero (h₁.1 i k) (h₂.1 k j))
      (sum_mul_mem_graded (zero_add 0) (h₁.2.1 i) (h₂.2.2.1 · j))
  · exact add_mem (sum_mul_mem_graded (add_zero 1) (h₁.1 i) (h₂.2.1 · j))
      (sum_mul_mem_graded (zero_add 1) (h₁.2.1 i) (h₂.2.2.2 · j))
  · exact add_mem (sum_mul_mem_graded (zero_add 1) (h₁.2.2.1 i) (h₂.1 · j))
      (sum_mul_mem_graded (add_zero 1) (h₁.2.2.2 i) (h₂.2.2.1 · j))
  · exact add_mem (sum_mul_mem_graded (zero_add 0) (h₁.2.2.1 i) (h₂.2.1 · j))
      (sum_mem fun k _ ↦ odd_mul_odd_mem_zero (h₁.2.2.2 i k) (h₂.2.2.2 k j))
end ParityClosure

section EvenSupermatrixSubalgebra
variable {R₀ A : Type*} [CommSemiring R₀] [Semiring A] [Algebra R₀ A]
variable (𝒜 : ZMod 2 → Submodule R₀ A) [SetLike.GradedMonoid 𝒜]
/-- Scalar diagonal matrices over `R₀` are even supermatrices. -/
theorem isEvenSupermatrix_algebraMap (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (r : R₀) :
    IsEvenSupermatrix 𝒜 (algebraMap R₀ (Matrix (m ⊕ n) (m ⊕ n) A) r) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _, fun _ _ ↦ ?_⟩ <;>
    simp only [Matrix.algebraMap_matrix_apply, Sum.inl.injEq, Sum.inr.injEq] <;> split_ifs <;>
    first | exact SetLike.algebraMap_mem_graded 𝒜 r | exact zero_mem _

/-- The `R₀`-subalgebra of even `(m | n) × (m | n)` block supermatrices. -/
@[expose]
def evenSupermatrixSubalgebra (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : Subalgebra R₀ (Matrix (m ⊕ n) (m ⊕ n) A) where
  carrier := {M | IsEvenSupermatrix 𝒜 M}; mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isEvenSupermatrix_one 𝒜; add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isEvenSupermatrix_zero 𝒜; algebraMap_mem' := isEvenSupermatrix_algebraMap 𝒜 m n

/-- Carrier set of `evenSupermatrixSubalgebra 𝒜 m n`. -/
theorem evenSupermatrixSubalgebra_def (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : (evenSupermatrixSubalgebra 𝒜 m n : Set (Matrix (m ⊕ n) (m ⊕ n) A)) =
      {M | IsEvenSupermatrix 𝒜 M} := rfl

/-- Membership in `evenSupermatrixSubalgebra 𝒜 m n` is equivalent to `IsEvenSupermatrix 𝒜 M`. -/
@[simp, grind =] theorem mem_evenSupermatrixSubalgebra_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {M : Matrix (m ⊕ n) (m ⊕ n) A} :
    M ∈ evenSupermatrixSubalgebra 𝒜 m n ↔ IsEvenSupermatrix 𝒜 M := Iff.rfl
end EvenSupermatrixSubalgebra

/-! ### Parity-typed block matrix products and bundled `EvenSupermatrix` -/

section HomogeneousMatrixProducts
variable {R₀ A : Type*} [CommSemiring R₀] [Semiring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SetLike.GradedMonoid 𝒜]
/-- Product of odd-valued matrices `Q` and `R`, landing in `Matrix l n ↥(𝒜 0)`. -/
@[expose]
def oddMulOdd {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1)) (R : Matrix m n ↥(𝒜 1)) :
    Matrix l n ↥(𝒜 0) := Matrix.of fun i k ↦ ∑ j : m,
      ⟨(Q i j : A) * (R j k : A), odd_mul_odd_mem_zero (Q i j).property (R j k).property⟩

/-- Definitional unfolding of `oddMulOdd Q R`. -/
theorem oddMulOdd_def {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1))
    (R : Matrix m n ↥(𝒜 1)) : oddMulOdd Q R = Matrix.of fun i k ↦ ∑ j : m,
      ⟨(Q i j : A) * (R j k : A), odd_mul_odd_mem_zero (Q i j).property (R j k).property⟩ := rfl

/-- Ambient entry formula for `oddMulOdd Q R i k` in `A`. -/
@[simp, grind =] theorem coe_oddMulOdd_apply {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1))
    (R : Matrix m n ↥(𝒜 1)) (i : l) (k : n) :
    (oddMulOdd Q R i k : A) = ∑ j : m, (Q i j : A) * (R j k : A) := by simp [oddMulOdd]

/-- Left action of an even-valued matrix `P` on `Q : Matrix m n ↥(𝒜 1)`. -/
@[expose]
def evenOddMulLeft {l m n : Type*} [Fintype m] (P : Matrix l m ↥(𝒜 0)) (Q : Matrix m n ↥(𝒜 1)) :
    Matrix l n ↥(𝒜 1) := Matrix.of fun i k ↦ ∑ j : m,
      ⟨(P i j : A) * (Q j k : A),
        by simpa using SetLike.mul_mem_graded (P i j).property (Q j k).property⟩

/-- Definitional unfolding of `evenOddMulLeft P Q`. -/
theorem evenOddMulLeft_def {l m n : Type*} [Fintype m] (P : Matrix l m ↥(𝒜 0))
    (Q : Matrix m n ↥(𝒜 1)) : evenOddMulLeft P Q = Matrix.of fun i k ↦ ∑ j : m,
      ⟨(P i j : A) * (Q j k : A),
        by simpa using SetLike.mul_mem_graded (P i j).property (Q j k).property⟩ := rfl

/-- Ambient entry formula for `evenOddMulLeft P Q i k` in `A`. -/
@[simp, grind =] theorem coe_evenOddMulLeft_apply {l m n : Type*} [Fintype m]
    (P : Matrix l m ↥(𝒜 0)) (Q : Matrix m n ↥(𝒜 1)) (i : l) (k : n) :
    (evenOddMulLeft P Q i k : A) = ∑ j : m, (P i j : A) * (Q j k : A) := by simp [evenOddMulLeft]

/-- Right action of an even-valued matrix `S` on `Q : Matrix l m ↥(𝒜 1)`. -/
@[expose]
def evenOddMulRight {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1)) (S : Matrix m n ↥(𝒜 0)) :
    Matrix l n ↥(𝒜 1) := Matrix.of fun i k ↦ ∑ j : m,
      ⟨(Q i j : A) * (S j k : A),
        by simpa using SetLike.mul_mem_graded (Q i j).property (S j k).property⟩

/-- Definitional unfolding of `evenOddMulRight Q S`. -/
theorem evenOddMulRight_def {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1))
    (S : Matrix m n ↥(𝒜 0)) : evenOddMulRight Q S = Matrix.of fun i k ↦ ∑ j : m,
      ⟨(Q i j : A) * (S j k : A),
        by simpa using SetLike.mul_mem_graded (Q i j).property (S j k).property⟩ := rfl

/-- Ambient entry formula for `evenOddMulRight Q S i k` in `A`. -/
@[simp, grind =] theorem coe_evenOddMulRight_apply {l m n : Type*} [Fintype m]
    (Q : Matrix l m ↥(𝒜 1)) (S : Matrix m n ↥(𝒜 0)) (i : l) (k : n) :
    (evenOddMulRight Q S i k : A) = ∑ j : m, (Q i j : A) * (S j k : A) := by simp [evenOddMulRight]

/-- Left zero absorption for `oddMulOdd`. -/
@[simp, grind =] theorem oddMulOdd_zero_left {l m n : Type*} [Fintype m] (R : Matrix m n ↥(𝒜 1)) :
    oddMulOdd (0 : Matrix l m ↥(𝒜 1)) R = 0 := by ext : 2; simp

/-- Right zero absorption for `oddMulOdd`. -/
@[simp, grind =] theorem oddMulOdd_zero_right {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1)) :
    oddMulOdd Q (0 : Matrix m n ↥(𝒜 1)) = 0 := by ext : 2; simp

/-- Left zero absorption for `evenOddMulLeft`. -/
@[simp, grind =] theorem evenOddMulLeft_zero_left {l m n : Type*} [Fintype m]
    (Q : Matrix m n ↥(𝒜 1)) : evenOddMulLeft (0 : Matrix l m ↥(𝒜 0)) Q = 0 := by ext : 2; simp

/-- Right zero absorption for `evenOddMulLeft`. -/
@[simp, grind =] theorem evenOddMulLeft_zero_right {l m n : Type*} [Fintype m]
    (P : Matrix l m ↥(𝒜 0)) : evenOddMulLeft P (0 : Matrix m n ↥(𝒜 1)) = 0 := by ext : 2; simp

/-- Left zero absorption for `evenOddMulRight`. -/
@[simp, grind =] theorem evenOddMulRight_zero_left {l m n : Type*} [Fintype m]
    (S : Matrix m n ↥(𝒜 0)) : evenOddMulRight (0 : Matrix l m ↥(𝒜 1)) S = 0 := by ext : 2; simp

/-- Right zero absorption for `evenOddMulRight`. -/
@[simp, grind =] theorem evenOddMulRight_zero_right {l m n : Type*} [Fintype m]
    (Q : Matrix l m ↥(𝒜 1)) : evenOddMulRight Q (0 : Matrix m n ↥(𝒜 0)) = 0 := by ext : 2; simp

/-- Left identity law for `evenOddMulLeft`. -/
@[simp, grind =] theorem evenOddMulLeft_one_left {m n : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix m n ↥(𝒜 1)) : evenOddMulLeft (1 : Matrix m m ↥(𝒜 0)) Q = Q := by
  ext i k : 2; simp only [coe_evenOddMulLeft_apply, Matrix.one_apply]
  simp_rw [show ∀ j : m, (((if i = j then (1 : ↥(𝒜 0)) else 0) : ↥(𝒜 0)) : A) * (Q j k : A) =
    if i = j then (Q j k : A) else 0 from fun _ ↦ by split_ifs <;> simp, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Right identity law for `evenOddMulRight`. -/
@[simp, grind =] theorem evenOddMulRight_one_right {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix m n ↥(𝒜 1)) : evenOddMulRight Q (1 : Matrix n n ↥(𝒜 0)) = Q := by
  ext i k : 2; simp only [coe_evenOddMulRight_apply, Matrix.one_apply]
  simp_rw [show ∀ j : n, (Q i j : A) * (((if j = k then (1 : ↥(𝒜 0)) else 0) : ↥(𝒜 0)) : A) =
    if j = k then (Q i j : A) else 0 from fun _ ↦ by split_ifs <;> simp, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma oddMulOdd_add_left {l m n : Type*} [Fintype m] (Q₁ Q₂ : Matrix l m ↥(𝒜 1))
    (R : Matrix m n ↥(𝒜 1)) : oddMulOdd (Q₁ + Q₂) R = oddMulOdd Q₁ R + oddMulOdd Q₂ R := by
  ext : 2; simp [add_mul, Finset.sum_add_distrib]

private lemma oddMulOdd_add_right {l m n : Type*} [Fintype m] (Q : Matrix l m ↥(𝒜 1))
    (R₁ R₂ : Matrix m n ↥(𝒜 1)) : oddMulOdd Q (R₁ + R₂) = oddMulOdd Q R₁ + oddMulOdd Q R₂ := by
  ext : 2; simp [mul_add, Finset.sum_add_distrib]

private lemma evenOddMulRight_add_left {l m n : Type*} [Fintype m] (Q₁ Q₂ : Matrix l m ↥(𝒜 1))
    (S : Matrix m n ↥(𝒜 0)) :
    evenOddMulRight (Q₁ + Q₂) S = evenOddMulRight Q₁ S + evenOddMulRight Q₂ S := by
  ext : 2; simp [add_mul, Finset.sum_add_distrib]

private lemma evenOddMulLeft_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (P₁ : Matrix l m ↥(𝒜 0)) (P₂ : Matrix m n ↥(𝒜 0)) (Q : Matrix n p ↥(𝒜 1)) :
    evenOddMulLeft (P₁ * P₂) Q = evenOddMulLeft P₁ (evenOddMulLeft P₂ Q) := by
  ext : 2; simp only [coe_evenOddMulLeft_apply, Matrix.mul_apply, Submodule.coe_sum,
    SetLike.GradeZero.coe_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma evenOddMulRight_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (Q : Matrix l m ↥(𝒜 1)) (S₁ : Matrix m n ↥(𝒜 0)) (S₂ : Matrix n p ↥(𝒜 0)) :
    evenOddMulRight Q (S₁ * S₂) = evenOddMulRight (evenOddMulRight Q S₁) S₂ := by
  ext : 2; simp only [coe_evenOddMulRight_apply, Matrix.mul_apply, Submodule.coe_sum,
    SetLike.GradeZero.coe_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm.symm

private lemma oddMulOdd_evenOddMulLeft {l m n p : Type*} [Fintype m] [Fintype n]
    (Q : Matrix l m ↥(𝒜 1)) (S : Matrix m n ↥(𝒜 0)) (R : Matrix n p ↥(𝒜 1)) :
    oddMulOdd Q (evenOddMulLeft S R) = oddMulOdd (evenOddMulRight Q S) R := by
  ext : 2; simp only [coe_oddMulOdd_apply, coe_evenOddMulLeft_apply, coe_evenOddMulRight_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma mul_oddMulOdd {l m n p : Type*} [Fintype m] [Fintype n]
    (P : Matrix l m ↥(𝒜 0)) (Q : Matrix m n ↥(𝒜 1)) (R : Matrix n p ↥(𝒜 1)) :
    P * oddMulOdd Q R = oddMulOdd (evenOddMulLeft P Q) R := by
  ext : 2; simp only [Matrix.mul_apply, Submodule.coe_sum, SetLike.GradeZero.coe_mul,
    coe_oddMulOdd_apply, coe_evenOddMulLeft_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma oddMulOdd_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (Q : Matrix l m ↥(𝒜 1)) (R : Matrix m n ↥(𝒜 1)) (P : Matrix n p ↥(𝒜 0)) :
    oddMulOdd Q R * P = oddMulOdd Q (evenOddMulRight R P) := by
  ext : 2; simp only [Matrix.mul_apply, Submodule.coe_sum, SetLike.GradeZero.coe_mul,
    coe_oddMulOdd_apply, coe_evenOddMulRight_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm.symm
end HomogeneousMatrixProducts

/-- Bundled `(m | n) × (m | n)` even block supermatrix `(P, Q, R, S)`. -/
@[ext]
structure EvenSupermatrix {A σ : Type*} [SetLike σ A] (𝒜 : ZMod 2 → σ) (m n : Type*) where
  /-- Top-left `(m × m)` even block. -/ P : Matrix m m ↥(𝒜 0)
  /-- Top-right `(m × n)` odd block. -/ Q : Matrix m n ↥(𝒜 1)
  /-- Bottom-left `(n × m)` odd block. -/ R : Matrix n m ↥(𝒜 1)
  /-- Bottom-right `(n × n)` even block. -/ S : Matrix n n ↥(𝒜 0)

namespace EvenSupermatrix
section Basic
variable {A σ m n : Type*} [SetLike σ A] {𝒜 : ZMod 2 → σ}
/-- Ambient block matrix in `Matrix (m ⊕ n) (m ⊕ n) A` formed by coercing all four blocks. -/
@[expose]
def toMatrix (M : EvenSupermatrix 𝒜 m n) : Matrix (m ⊕ n) (m ⊕ n) A :=
  Matrix.fromBlocks (M.P.map Subtype.val) (M.Q.map Subtype.val)
    (M.R.map Subtype.val) (M.S.map Subtype.val)

/-- Definitional unfolding of `M.toMatrix`. -/
theorem toMatrix_def (M : EvenSupermatrix 𝒜 m n) : M.toMatrix =
  Matrix.fromBlocks (M.P.map Subtype.val) (M.Q.map Subtype.val)
    (M.R.map Subtype.val) (M.S.map Subtype.val) := rfl

/-- The top-left block of `M.toMatrix` is `M.P.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₁₁_toMatrix (M : EvenSupermatrix 𝒜 m n) :
    M.toMatrix.toBlocks₁₁ = M.P.map Subtype.val := rfl

/-- The bottom-right block of `M.toMatrix` is `M.S.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₂₂_toMatrix (M : EvenSupermatrix 𝒜 m n) :
    M.toMatrix.toBlocks₂₂ = M.S.map Subtype.val := rfl

/-- The ambient embedding `toMatrix` is injective. -/
theorem toMatrix_injective :
    Function.Injective (toMatrix : EvenSupermatrix 𝒜 m n → Matrix (m ⊕ n) (m ⊕ n) A) := by
  intro M₁ M₂ h; rw [toMatrix_def, toMatrix_def, Matrix.fromBlocks_inj] at h
  exact EvenSupermatrix.ext (Matrix.map_injective Subtype.val_injective h.1)
    (Matrix.map_injective Subtype.val_injective h.2.1)
    (Matrix.map_injective Subtype.val_injective h.2.2.1)
    (Matrix.map_injective Subtype.val_injective h.2.2.2)

/-- Every `EvenSupermatrix` embeds into `Matrix (m ⊕ n) (m ⊕ n) A` as an even supermatrix. -/
@[grind ←] theorem isEvenSupermatrix_toMatrix (M : EvenSupermatrix 𝒜 m n) :
    IsEvenSupermatrix 𝒜 M.toMatrix :=
  ⟨fun i j ↦ (M.P i j).property, fun i j ↦ (M.Q i j).property,
    fun i j ↦ (M.R i j).property, fun i j ↦ (M.S i j).property⟩

/-- Parity-swapped `(n | m)` even supermatrix `(S, R, Q, P)`. -/
@[expose]
def swap (M : EvenSupermatrix 𝒜 m n) : EvenSupermatrix 𝒜 n m := ⟨M.S, M.R, M.Q, M.P⟩

/-- Definitional unfolding of `M.swap`. -/
theorem swap_def (M : EvenSupermatrix 𝒜 m n) : M.swap = ⟨M.S, M.R, M.Q, M.P⟩ := rfl

/-- Top-left block of `M.swap` is `M.S`. -/
@[simp, grind =] theorem swap_P (M : EvenSupermatrix 𝒜 m n) : M.swap.P = M.S := rfl

/-- Top-right block of `M.swap` is `M.R`. -/
@[simp, grind =] theorem swap_Q (M : EvenSupermatrix 𝒜 m n) : M.swap.Q = M.R := rfl

/-- Bottom-left block of `M.swap` is `M.Q`. -/
@[simp, grind =] theorem swap_R (M : EvenSupermatrix 𝒜 m n) : M.swap.R = M.Q := rfl

/-- Bottom-right block of `M.swap` is `M.P`. -/
@[simp, grind =] theorem swap_S (M : EvenSupermatrix 𝒜 m n) : M.swap.S = M.P := rfl

/-- Parity swap `swap` is involutive. -/
@[simp, grind =] theorem swap_swap (M : EvenSupermatrix 𝒜 m n) : M.swap.swap = M := rfl
end Basic

section AdditiveStructure
variable {R₀ A m n : Type*} [Ring R₀] [Ring A] [Module R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A}
/-- Zero even supermatrix. -/
instance instZero : Zero (EvenSupermatrix 𝒜 m n) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Entrywise addition of even supermatrices. -/
instance instAdd : Add (EvenSupermatrix 𝒜 m n) :=
  ⟨fun M₁ M₂ ↦ ⟨M₁.P + M₂.P, M₁.Q + M₂.Q, M₁.R + M₂.R, M₁.S + M₂.S⟩⟩

/-- Entrywise negation of even supermatrices. -/
instance instNeg : Neg (EvenSupermatrix 𝒜 m n) := ⟨fun M ↦ ⟨-M.P, -M.Q, -M.R, -M.S⟩⟩

/-- Entrywise subtraction of even supermatrices. -/
instance instSub : Sub (EvenSupermatrix 𝒜 m n) :=
  ⟨fun M₁ M₂ ↦ ⟨M₁.P - M₂.P, M₁.Q - M₂.Q, M₁.R - M₂.R, M₁.S - M₂.S⟩⟩

/-- Entrywise scalar action on even supermatrices. -/
instance instSMul {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)] :
    SMul S₀ (EvenSupermatrix 𝒜 m n) := ⟨fun c M ↦ ⟨c • M.P, c • M.Q, c • M.R, c • M.S⟩⟩

/-- `toMatrix` sends `0` to `0`. -/
@[simp, grind =] theorem toMatrix_zero : (0 : EvenSupermatrix 𝒜 m n).toMatrix = 0 := by
  ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves addition. -/
@[simp, grind =] theorem toMatrix_add (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ + M₂).toMatrix = M₁.toMatrix + M₂.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves negation. -/
@[simp, grind =] theorem toMatrix_neg (M : EvenSupermatrix 𝒜 m n) :
    (-M).toMatrix = -M.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves subtraction. -/
@[simp, grind =] theorem toMatrix_sub (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ - M₂).toMatrix = M₁.toMatrix - M₂.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves `R₀`-scalar multiplication. -/
@[simp, grind =] theorem toMatrix_smul (r : R₀) (M : EvenSupermatrix 𝒜 m n) :
    (r • M).toMatrix = r • M.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- Additive commutative group structure on `EvenSupermatrix 𝒜 m n`. -/
instance instAddCommGroup : AddCommGroup (EvenSupermatrix 𝒜 m n) :=
  Function.Injective.addCommGroup toMatrix toMatrix_injective toMatrix_zero toMatrix_add
    toMatrix_neg toMatrix_sub (fun _ _ ↦ by ext (_ | _) (_ | _) : 1 <;> rfl)
    (fun _ _ ↦ by ext (_ | _) (_ | _) : 1 <;> rfl)

/-- `R₀`-module structure on `EvenSupermatrix 𝒜 m n`. -/
instance instModule : Module R₀ (EvenSupermatrix 𝒜 m n) :=
  Function.Injective.module R₀ ⟨⟨toMatrix, toMatrix_zero⟩, toMatrix_add⟩ toMatrix_injective
    toMatrix_smul

/-- Block-diagonal even supermatrix with diagonal blocks `P` and `S` and vanishing odd blocks. -/
@[expose]
def blockDiag (𝒜 : ZMod 2 → Submodule R₀ A) (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    EvenSupermatrix 𝒜 m n := ⟨P, 0, 0, S⟩

/-- Definitional unfolding of `blockDiag 𝒜 P S`. -/
theorem blockDiag_def (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    blockDiag 𝒜 P S = ⟨P, 0, 0, S⟩ := rfl

/-- Top-left block of `blockDiag 𝒜 P S` is `P`. -/
@[simp, grind =] theorem blockDiag_P (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    (blockDiag 𝒜 P S).P = P := rfl

/-- Top-right block of `blockDiag 𝒜 P S` is `0`. -/
@[simp, grind =] theorem blockDiag_Q (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    (blockDiag 𝒜 P S).Q = 0 := rfl

/-- Bottom-left block of `blockDiag 𝒜 P S` is `0`. -/
@[simp, grind =] theorem blockDiag_R (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    (blockDiag 𝒜 P S).R = 0 := rfl

/-- Bottom-right block of `blockDiag 𝒜 P S` is `S`. -/
@[simp, grind =] theorem blockDiag_S (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    (blockDiag 𝒜 P S).S = S := rfl
end AdditiveStructure

section AlgebraStructure
variable {R₀ A m n : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SetLike.GradedMonoid 𝒜]
/-- Identity even supermatrix with diagonal `1` blocks and off-diagonal `0` blocks. -/
instance instOne [DecidableEq m] [DecidableEq n] : One (EvenSupermatrix 𝒜 m n) := ⟨⟨1, 0, 0, 1⟩⟩

/-- Top-left block of the identity even supermatrix is `1`. -/
@[simp, grind =] theorem one_P [DecidableEq m] [DecidableEq n] :
    (1 : EvenSupermatrix 𝒜 m n).P = 1 := rfl

/-- Top-right block of the identity even supermatrix is `0`. -/
@[simp, grind =] theorem one_Q [DecidableEq m] [DecidableEq n] :
    (1 : EvenSupermatrix 𝒜 m n).Q = 0 := rfl

/-- Bottom-left block of the identity even supermatrix is `0`. -/
@[simp, grind =] theorem one_R [DecidableEq m] [DecidableEq n] :
    (1 : EvenSupermatrix 𝒜 m n).R = 0 := rfl

/-- Bottom-right block of the identity even supermatrix is `1`. -/
@[simp, grind =] theorem one_S [DecidableEq m] [DecidableEq n] :
    (1 : EvenSupermatrix 𝒜 m n).S = 1 := rfl

/-- Block multiplication of `(m | n)` even supermatrices. -/
instance instMul [Fintype m] [Fintype n] : Mul (EvenSupermatrix 𝒜 m n) :=
  ⟨fun M₁ M₂ ↦ ⟨M₁.P * M₂.P + oddMulOdd M₁.Q M₂.R,
    evenOddMulLeft M₁.P M₂.Q + evenOddMulRight M₁.Q M₂.S,
    evenOddMulRight M₁.R M₂.P + evenOddMulLeft M₁.S M₂.R,
    oddMulOdd M₁.R M₂.Q + M₁.S * M₂.S⟩⟩

/-- Top-left block formula for `M₁ * M₂`. -/
@[simp, grind =] theorem mul_P [Fintype m] [Fintype n] (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ * M₂).P = M₁.P * M₂.P + oddMulOdd M₁.Q M₂.R := rfl

/-- Top-right block formula for `M₁ * M₂`. -/
@[simp, grind =] theorem mul_Q [Fintype m] [Fintype n] (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ * M₂).Q = evenOddMulLeft M₁.P M₂.Q + evenOddMulRight M₁.Q M₂.S := rfl

/-- Bottom-left block formula for `M₁ * M₂`. -/
@[simp, grind =] theorem mul_R [Fintype m] [Fintype n] (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ * M₂).R = evenOddMulRight M₁.R M₂.P + evenOddMulLeft M₁.S M₂.R := rfl

/-- Bottom-right block formula for `M₁ * M₂`. -/
@[simp, grind =] theorem mul_S [Fintype m] [Fintype n] (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ * M₂).S = oddMulOdd M₁.R M₂.Q + M₁.S * M₂.S := rfl

/-- `toMatrix` sends `1` to `1`. -/
@[simp, grind =] theorem toMatrix_one [DecidableEq m] [DecidableEq n] :
    (1 : EvenSupermatrix 𝒜 m n).toMatrix = 1 := by
  ext (_ | _) (_ | _) : 1
  · simp only [toMatrix_def, one_P, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.one_apply,
      Sum.inl.injEq]; split_ifs <;> rfl
  · rfl
  · rfl
  · simp only [toMatrix_def, one_S, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.one_apply,
      Sum.inr.injEq]; split_ifs <;> rfl

/-- `toMatrix` preserves multiplication of even supermatrices. -/
@[simp, grind =] theorem toMatrix_mul [Fintype m] [Fintype n] (M₁ M₂ : EvenSupermatrix 𝒜 m n) :
    (M₁ * M₂).toMatrix = M₁.toMatrix * M₂.toMatrix := by
  rw [toMatrix_def, toMatrix_def, toMatrix_def, Matrix.fromBlocks_multiply]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> (ext : 1; simp [Matrix.mul_apply])

/-- Associative unital ring structure on `EvenSupermatrix 𝒜 m n`. -/
instance instRing [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Ring (EvenSupermatrix 𝒜 m n) where
  __ := instAddCommGroup; __ := instOne; __ := instMul
  left_distrib _ _ _ := toMatrix_injective <| by simp [mul_add]
  right_distrib _ _ _ := toMatrix_injective <| by simp [add_mul]
  zero_mul _ := toMatrix_injective <| by simp
  mul_zero _ := toMatrix_injective <| by simp
  mul_assoc _ _ _ := toMatrix_injective <| by simp [mul_assoc]
  one_mul _ := toMatrix_injective <| by simp
  mul_one _ := toMatrix_injective <| by simp

/-- `R₀`-algebra structure on `EvenSupermatrix 𝒜 m n`. -/
instance instAlgebra [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Algebra R₀ (EvenSupermatrix 𝒜 m n) :=
  Algebra.ofModule (fun _ _ _ ↦ toMatrix_injective <| by simp)
    (fun _ _ _ ↦ toMatrix_injective <| by simp)

/-- `toMatrix` intertwines `algebraMap R₀ (EvenSupermatrix 𝒜 m n)` with ambient matrix scalars. -/
@[simp, grind =] theorem toMatrix_algebraMap [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : R₀) : (algebraMap R₀ (EvenSupermatrix 𝒜 m n) r).toMatrix =
      algebraMap R₀ (Matrix (m ⊕ n) (m ⊕ n) A) r := by
  rw [Algebra.algebraMap_eq_smul_one, toMatrix_smul, toMatrix_one, Algebra.algebraMap_eq_smul_one]

/-- Canonical `R₀`-algebra isomorphism with `evenSupermatrixSubalgebra 𝒜 m n`. -/
@[expose]
def toSubalgebraAlgEquiv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    EvenSupermatrix 𝒜 m n ≃ₐ[R₀] evenSupermatrixSubalgebra 𝒜 m n where
  toFun M := ⟨M.toMatrix, M.isEvenSupermatrix_toMatrix⟩
  invFun N := ⟨Matrix.of fun i j ↦ ⟨N.val (Sum.inl i) (Sum.inl j), N.property.1 i j⟩,
    Matrix.of fun i j ↦ ⟨N.val (Sum.inl i) (Sum.inr j), N.property.2.1 i j⟩,
    Matrix.of fun i j ↦ ⟨N.val (Sum.inr i) (Sum.inl j), N.property.2.2.1 i j⟩,
    Matrix.of fun i j ↦ ⟨N.val (Sum.inr i) (Sum.inr j), N.property.2.2.2 i j⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := Subtype.ext <| by ext (_ | _) (_ | _) : 1 <;> rfl
  map_mul' M₁ M₂ := Subtype.ext (toMatrix_mul M₁ M₂)
  map_add' M₁ M₂ := Subtype.ext (toMatrix_add M₁ M₂)
  map_smul' r M := Subtype.ext (toMatrix_smul r M)

/-- Coercing `toSubalgebraAlgEquiv M` to an ambient matrix yields `M.toMatrix`. -/
@[simp, grind =] theorem coe_toSubalgebraAlgEquiv_apply [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : EvenSupermatrix 𝒜 m n) :
    ((toSubalgebraAlgEquiv (𝒜 := 𝒜) (m := m) (n := n) M : evenSupermatrixSubalgebra 𝒜 m n) :
      Matrix (m ⊕ n) (m ⊕ n) A) = M.toMatrix := rfl

/-- Applying `toMatrix` to `toSubalgebraAlgEquiv.symm N` recovers the ambient matrix
`(N : Matrix (m ⊕ n) (m ⊕ n) A)`. -/
@[simp, grind =] theorem toMatrix_toSubalgebraAlgEquiv_symm [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (N : evenSupermatrixSubalgebra 𝒜 m n) :
    ((toSubalgebraAlgEquiv (𝒜 := 𝒜) (m := m) (n := n)).symm N).toMatrix =
      (N : Matrix (m ⊕ n) (m ⊕ n) A) :=
  congrArg Subtype.val ((toSubalgebraAlgEquiv (𝒜 := 𝒜) (m := m) (n := n)).apply_symm_apply N)

private lemma isUnit_of_mul_eq_one [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M N : EvenSupermatrix 𝒜 m n} (h₁ : M * N = 1) (h₂ : N * M = 1) : IsUnit M :=
  ⟨⟨M, N, h₁, h₂⟩, rfl⟩

private def upperUnipotent [DecidableEq m] [DecidableEq n] (X : Matrix m n ↥(𝒜 1)) :
    EvenSupermatrix 𝒜 m n := ⟨1, X, 0, 1⟩

private lemma isUnit_upperUnipotent [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ↥(𝒜 1)) : IsUnit (upperUnipotent X) :=
  isUnit_of_mul_eq_one (N := upperUnipotent (-X))
    (by ext : 1 <;> simp [upperUnipotent]) (by ext : 1 <;> simp [upperUnipotent])

private def lowerUnipotent [DecidableEq m] [DecidableEq n] (Y : Matrix n m ↥(𝒜 1)) :
    EvenSupermatrix 𝒜 m n := ⟨1, 0, Y, 1⟩

private lemma isUnit_lowerUnipotent [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix n m ↥(𝒜 1)) : IsUnit (lowerUnipotent Y) :=
  isUnit_of_mul_eq_one (N := lowerUnipotent (-Y))
    (by ext : 1 <;> simp [lowerUnipotent]) (by ext : 1 <;> simp [lowerUnipotent])

/-- A block-diagonal even supermatrix with unit diagonal blocks is a unit. -/
theorem isUnit_blockDiag_of_isUnit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Matrix m m ↥(𝒜 0)} {S : Matrix n n ↥(𝒜 0)} (hP : IsUnit P) (hS : IsUnit S) :
    IsUnit (blockDiag 𝒜 P S) := by
  rcases hP with ⟨uP, rfl⟩; rcases hS with ⟨uS, rfl⟩
  exact isUnit_of_mul_eq_one (N := blockDiag 𝒜 (↑uP⁻¹) (↑uS⁻¹))
    (by ext : 1 <;> simp) (by ext : 1 <;> simp)
end AlgebraStructure
end EvenSupermatrix

/-! ### Matrix supertrace and Koszul supertrace commutativity -/

section MatrixSupertrace
variable {A m n : Type*} [Fintype m] [Fintype n]
/-- The matrix supertrace `tr(M₁₁) - tr(M₂₂)` of an `(m ⊕ n) × (m ⊕ n)` block matrix. -/
@[expose]
def matrixSupertrace [AddCommGroup A] (M : Matrix (m ⊕ n) (m ⊕ n) A) : A :=
  M.toBlocks₁₁.trace - M.toBlocks₂₂.trace

/-- Definitional unfolding of `matrixSupertrace M`. -/
theorem matrixSupertrace_def [AddCommGroup A] (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    matrixSupertrace M = M.toBlocks₁₁.trace - M.toBlocks₂₂.trace := rfl

/-- Evaluation of `matrixSupertrace` on a block matrix `Matrix.fromBlocks P Q R S`. -/
@[simp, grind =] theorem matrixSupertrace_fromBlocks [AddCommGroup A] (P : Matrix m m A)
    (Q : Matrix m n A) (R : Matrix n m A) (S : Matrix n n A) :
    matrixSupertrace (Matrix.fromBlocks P Q R S) = P.trace - S.trace := rfl

/-- Even-valued supertrace `tr(P) - tr(S) ∈ ↥(𝒜 0)` of a bundled `EvenSupermatrix`. -/
@[expose]
def EvenSupermatrix.supertrace {R₀ : Type*} [Ring R₀] [Ring A] [Module R₀ A]
    {𝒜 : ZMod 2 → Submodule R₀ A} (M : EvenSupermatrix 𝒜 m n) : ↥(𝒜 0) := M.P.trace - M.S.trace

/-- Definitional unfolding of `M.supertrace`. -/
theorem EvenSupermatrix.supertrace_def {R₀ : Type*} [Ring R₀] [Ring A] [Module R₀ A]
    {𝒜 : ZMod 2 → Submodule R₀ A} (M : EvenSupermatrix 𝒜 m n) :
    M.supertrace = M.P.trace - M.S.trace := rfl

/-- Ambient coercion of `M.supertrace` to `A` equals `matrixSupertrace M.toMatrix`. -/
@[simp, grind =] theorem EvenSupermatrix.coe_supertrace {R₀ : Type*} [Ring R₀] [Ring A]
    [Module R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A} (M : EvenSupermatrix 𝒜 m n) :
    (M.supertrace : A) = matrixSupertrace M.toMatrix := by
  simp [EvenSupermatrix.supertrace, matrixSupertrace, Matrix.trace]

/-- Over a supercommutative graded ring, `(Q * R).trace = -(R * Q).trace` for odd matrices. -/
theorem trace_odd_mul_odd_comm {σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ZMod 2 → σ}
    [IsSuperCommutative 𝒜] {Q : Matrix m n A} {R : Matrix n m A}
    (hQ : ∀ i j, Q i j ∈ 𝒜 1) (hR : ∀ i j, R i j ∈ 𝒜 1) : (Q * R).trace = -(R * Q).trace := by
  calc (Q * R).trace = ∑ i : m, ∑ j : n, -(R j i * Q i j) := Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ odd_mul_odd_comm (hQ i j) (hR j i)
    _ = -(R * Q).trace := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]; rfl

private lemma trace_even_mul_even_comm {σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ZMod 2 → σ}
    [IsSuperCommutative 𝒜] {P₁ : Matrix m n A} {P₂ : Matrix n m A}
    (hP₁ : ∀ i j, P₁ i j ∈ 𝒜 0) (hP₂ : ∀ i j, P₂ i j ∈ 𝒜 0) :
    (P₁ * P₂).trace = (P₂ * P₁).trace := by
  calc (P₁ * P₂).trace = ∑ i : m, ∑ j : n, P₂ j i * P₁ i j := Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          simpa using IsSuperCommutative.mul_comm_koszul (hP₁ i j) (hP₂ j i)
    _ = (P₂ * P₁).trace := Finset.sum_comm

private lemma matrixSupertrace_mul_eq [Ring A] (M₁ M₂ : Matrix (m ⊕ n) (m ⊕ n) A) :
    matrixSupertrace (M₁ * M₂) =
      (M₁.toBlocks₁₁ * M₂.toBlocks₁₁).trace + (M₁.toBlocks₁₂ * M₂.toBlocks₂₁).trace -
        ((M₁.toBlocks₂₁ * M₂.toBlocks₁₂).trace + (M₁.toBlocks₂₂ * M₂.toBlocks₂₂).trace) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks M₂]
  rw [Matrix.fromBlocks_multiply, matrixSupertrace_fromBlocks, Matrix.trace_add, Matrix.trace_add]

/-- Over a supercommutative graded ring, `matrixSupertrace` commutes on even supermatrices. -/
theorem matrixSupertrace_mul_comm {σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ZMod 2 → σ}
    [IsSuperCommutative 𝒜] {M₁ M₂ : Matrix (m ⊕ n) (m ⊕ n) A}
    (h₁ : IsEvenSupermatrix 𝒜 M₁) (h₂ : IsEvenSupermatrix 𝒜 M₂) :
    matrixSupertrace (M₁ * M₂) = matrixSupertrace (M₂ * M₁) := by
  have hp : (M₁.toBlocks₁₁ * M₂.toBlocks₁₁).trace = _ := trace_even_mul_even_comm h₁.1 h₂.1
  have hs : (M₁.toBlocks₂₂ * M₂.toBlocks₂₂).trace = _ := trace_even_mul_even_comm h₁.2.2.2 h₂.2.2.2
  have hqr : (M₁.toBlocks₁₂ * M₂.toBlocks₂₁).trace = _ := trace_odd_mul_odd_comm h₁.2.1 h₂.2.2.1
  have hrq : (M₁.toBlocks₂₁ * M₂.toBlocks₁₂).trace = _ := trace_odd_mul_odd_comm h₁.2.2.1 h₂.2.1
  rw [matrixSupertrace_mul_eq, matrixSupertrace_mul_eq, hp, hs, hqr, hrq]; abel

/-- Even-valued supertrace commutativity `(M₁ * M₂).supertrace = (M₂ * M₁).supertrace`. -/
theorem EvenSupermatrix.supertrace_mul_comm {R₀ : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {𝒜 : ZMod 2 → Submodule R₀ A} [SetLike.GradedMonoid 𝒜] [IsSuperCommutative 𝒜]
    (M₁ M₂ : EvenSupermatrix 𝒜 m n) : (M₁ * M₂).supertrace = (M₂ * M₁).supertrace :=
  Subtype.ext <| by
    simpa using matrixSupertrace_mul_comm M₁.isEvenSupermatrix_toMatrix
      M₂.isEvenSupermatrix_toMatrix

/-- Over a supercommutative graded ring, `matrixSupertrace` anticommutes on odd supermatrices. -/
theorem matrixSupertrace_odd_mul_odd_comm {σ : Type*} [Ring A] [SetLike σ A] {𝒜 : ZMod 2 → σ}
    [IsSuperCommutative 𝒜] {N₁ N₂ : Matrix (m ⊕ n) (m ⊕ n) A}
    (h₁ : IsOddSupermatrix 𝒜 N₁) (h₂ : IsOddSupermatrix 𝒜 N₂) :
    matrixSupertrace (N₁ * N₂) = -matrixSupertrace (N₂ * N₁) := by
  have hp : (N₁.toBlocks₁₁ * N₂.toBlocks₁₁).trace = _ := trace_odd_mul_odd_comm h₁.1 h₂.1
  have hs : (N₁.toBlocks₂₂ * N₂.toBlocks₂₂).trace = _ := trace_odd_mul_odd_comm h₁.2.2.2 h₂.2.2.2
  have hqr : (N₁.toBlocks₁₂ * N₂.toBlocks₂₁).trace = _ := trace_even_mul_even_comm h₁.2.1 h₂.2.2.1
  have hrq : (N₁.toBlocks₂₁ * N₂.toBlocks₁₂).trace = _ := trace_even_mul_even_comm h₁.2.2.1 h₂.2.1
  rw [matrixSupertrace_mul_eq, matrixSupertrace_mul_eq, hp, hs, hqr, hrq]; abel
end MatrixSupertrace

/-! ### Invertibility criterion, dual Schur formula, and multiplicativity of the Berezinian -/

section OddPairHelpers
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜]
private def oddPair (x y : ↥(𝒜 1)) : ↥(𝒜 0) :=
  ⟨(x : A) * (y : A), odd_mul_odd_mem_zero x.property y.property⟩

private def evenMulOdd (a : ↥(𝒜 0)) (x : ↥(𝒜 1)) : ↥(𝒜 1) :=
  ⟨(a : A) * (x : A), by simpa using SetLike.mul_mem_graded a.property x.property⟩

private lemma oddPair_evenMulOdd_left (a : ↥(𝒜 0)) (x y : ↥(𝒜 1)) :
    oddPair (evenMulOdd a x) y = a * oddPair x y := Subtype.ext (mul_assoc (a : A) (x : A) (y : A))
end OddPairHelpers

section OddPairSuperComm
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
private lemma oddPair_comm (x y : ↥(𝒜 1)) : oddPair x y = -oddPair y x :=
  Subtype.ext (odd_mul_odd_comm x.property y.property)

private lemma oddPair_mul_oddPair_mid (x u v y : ↥(𝒜 1)) :
    oddPair x u * oddPair v y = oddPair u v * oddPair x y := Subtype.ext <| by
  change ((x : A) * (u : A)) * ((v : A) * (y : A)) = ((u : A) * (v : A)) * ((x : A) * (y : A))
  rw [mul_assoc (x : A), ← mul_assoc (u : A) (v : A) (y : A), ← mul_assoc (x : A),
    (commute_of_mem_zero (odd_mul_odd_mem_zero u.property v.property) (x : A)).symm.eq,
    mul_assoc]

private lemma oddPair_evenMulOdd_right (a : ↥(𝒜 0)) (x y : ↥(𝒜 1)) :
    oddPair x (evenMulOdd a y) = a * oddPair x y := Subtype.ext <| by
  change (x : A) * ((a : A) * (y : A)) = (a : A) * ((x : A) * (y : A))
  rw [← mul_assoc, (commute_of_mem_zero a.property (x : A)).symm.eq, mul_assoc]

private lemma det_fromBlocks_unit {t : Type*} [Fintype t] [DecidableEq t]
    (a b : ↥(𝒜 0)) (hab : a * b = 1) (c r : t → ↥(𝒜 0)) (D : Matrix t t ↥(𝒜 0)) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a) (Matrix.of fun _ j ↦ r j)
        (Matrix.of fun i _ ↦ c i) D).det = a * (D - Matrix.of fun i j ↦ c i * b * r j).det := by
  let A₁₁ : Matrix Unit Unit ↥(𝒜 0) := Matrix.of fun _ _ ↦ a
  let B₁₁ : Matrix Unit Unit ↥(𝒜 0) := Matrix.of fun _ _ ↦ b
  have hba : b * a = 1 := by rw [mul_comm, hab]
  let _ : Invertible A₁₁ := ⟨B₁₁, by ext ⟨⟩ ⟨⟩ : 1; simp [A₁₁, B₁₁, Matrix.mul_apply, hba],
    by ext ⟨⟩ ⟨⟩ : 1; simp [A₁₁, B₁₁, Matrix.mul_apply, hab]⟩
  have hinv : ⅟A₁₁ = B₁₁ := rfl
  have hs : Matrix.of (fun (i : t) (_ : Unit) ↦ c i) * B₁₁ * Matrix.of (fun _ : Unit ↦ r) =
      Matrix.of fun i j ↦ c i * b * r j := by ext : 1; simp [B₁₁, Matrix.mul_apply]
  rw [Matrix.det_fromBlocks₁₁, hinv, hs]; simp [Matrix.det_unique]
end OddPairSuperComm

section DualSchurCore
variable {R₀ A : Type*} [CommRing R₀] [Invertible (2 : R₀)] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
private def rankOneOdd {n : Type*} (v u : n → ↥(𝒜 1)) : Matrix n n ↥(𝒜 0) :=
  Matrix.of fun j k ↦ oddPair (v j) (u k)

private def sumUnitEquivOption (α : Type*) : Unit ⊕ α ≃ Option α :=
  ⟨Sum.elim (fun _ ↦ none) some, fun o ↦ Option.casesOn o (Sum.inl ()) Sum.inr,
    fun x ↦ by rcases x with ⟨⟨⟩⟩ | _ <;> rfl, fun o ↦ by cases o <;> rfl⟩

private lemma step1_rankOne {n : Type*} [Fintype n] [DecidableEq n] (u v : n → ↥(𝒜 1)) :
    (1 - ∑ k : n, oddPair (u k) (v k)) * (1 - rankOneOdd v u).det = 1 := by
  revert u v ‹DecidableEq n›
  refine Fintype.induction_empty_option (P := fun (t : Type _) [Fintype t] ↦ ∀ [DecidableEq t]
    (u v : t → ↥(𝒜 1)), (1 - ∑ k : t, oddPair (u k) (v k)) * (1 - rankOneOdd v u).det = 1)
    ?_ ?_ ?_ n
  · intro t₁ t₂ _ e ih _ u v
    let _ : Fintype t₁ := Fintype.ofEquiv t₂ e.symm; let _ : DecidableEq t₁ := Equiv.decidableEq e
    have hsub : (1 - rankOneOdd v u).submatrix e e = 1 - rankOneOdd (v ∘ e) (u ∘ e) := by
      ext : 1; simp [rankOneOdd, Matrix.one_apply, e.injective.eq_iff]
    rw [← e.sum_comp (fun k ↦ oddPair (u k) (v k)),
      ← Matrix.det_submatrix_equiv_self e (1 - rankOneOdd v u), hsub]; exact ih (u ∘ e) (v ∘ e)
  · intro _ _ _; simp [Matrix.det_isEmpty]
  · intro t _ ih _ u v; classical
    let e := sumUnitEquivOption t; let u₀ := u none; let v₀ := v none
    let u' : t → ↥(𝒜 1) := fun j ↦ u (some j); let v' : t → ↥(𝒜 1) := fun j ↦ v (some j)
    let α₀ : ↥(𝒜 0) := oddPair u₀ v₀; let u'' : t → ↥(𝒜 1) := fun k ↦ evenMulOdd (1 + α₀) (u' k)
    have h1 : (1 + α₀) * (1 - α₀) = 1 := by
      have hsq : α₀ * α₀ = 0 := Subtype.ext <| by
        change ((u₀ : A) * (v₀ : A)) * ((u₀ : A) * (v₀ : A)) = 0
        rw [← sq]; exact mul_odd_sq_eq_zero u₀.property v₀.property
      linear_combination -hsq
    have hblock : (1 - rankOneOdd v u).submatrix e e = Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ 1 + α₀) (Matrix.of fun _ k ↦ -oddPair v₀ (u' k))
        (Matrix.of fun j _ ↦ -oddPair (v' j) u₀) (1 - rankOneOdd v' u') := by
      ext (⟨⟩ | _) (⟨⟩ | _) : 1 <;> simp [e, sumUnitEquivOption, rankOneOdd, α₀, u₀, v₀, u', v',
        oddPair_comm v₀ u₀, sub_neg_eq_add, Matrix.one_apply]
    have hschur : (1 - rankOneOdd v' u') - (Matrix.of fun j k ↦
        (-oddPair (v' j) u₀) * (1 - α₀) * (-oddPair v₀ (u' k))) = 1 - rankOneOdd v' u'' := by
      ext j k : 1
      have hkill : oddPair (v' j) u₀ * α₀ = 0 := Subtype.ext <| by
        change ((v' j : A) * (u₀ : A)) * ((u₀ : A) * (v₀ : A)) = 0
        rw [mul_assoc (v' j : A) (u₀ : A), ← mul_assoc (u₀ : A) (u₀ : A) (v₀ : A),
          mul_self_eq_zero_of_mem_one u₀.property, zero_mul, mul_zero]
      have hm : (-oddPair (v' j) u₀) * (1 - α₀) * (-oddPair v₀ (u' k)) =
          α₀ * oddPair (v' j) (u' k) := by
        rw [← oddPair_mul_oddPair_mid (v' j) u₀ v₀ (u' k)]
        linear_combination -hkill * oddPair v₀ (u' k)
      simp only [Matrix.sub_apply, Matrix.of_apply, hm, rankOneOdd, u'',
        oddPair_evenMulOdd_right]; ring
    have halg : (1 - (α₀ + ∑ k : t, oddPair (u' k) (v' k))) * (1 + α₀) =
        1 - ∑ k : t, oddPair (u'' k) (v' k) := by
      simp only [u'', oddPair_evenMulOdd_left, ← Finset.mul_sum]; linear_combination h1
    rw [Fintype.sum_option, ← Matrix.det_submatrix_equiv_self e (1 - rankOneOdd v u), hblock,
      det_fromBlocks_unit (1 + α₀) (1 - α₀) h1, hschur, ← mul_assoc, halg]; exact ih u'' v'

/-- **Fundamental odd-matrix determinant reciprocity**: when `2` is invertible in `R₀`, for any odd
matrices `U : Matrix m n ↥(𝒜 1)` and `V : Matrix n m ↥(𝒜 1)`,
`(1 - oddMulOdd U V).det * (1 - oddMulOdd V U).det = 1` in `↥(𝒜 0)`. -/
theorem det_one_sub_oddMulOdd_mul_det_one_sub_oddMulOdd
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ↥(𝒜 1)) (V : Matrix n m ↥(𝒜 1)) :
    (1 - oddMulOdd U V).det * (1 - oddMulOdd V U).det = 1 := by
  revert U V ‹DecidableEq m›
  refine Fintype.induction_empty_option (P := fun (s : Type _) [Fintype s] ↦ ∀ [DecidableEq s]
    (U : Matrix s n ↥(𝒜 1)) (V : Matrix n s ↥(𝒜 1)),
    (1 - oddMulOdd U V).det * (1 - oddMulOdd V U).det = 1) ?_ ?_ ?_ m
  · intro s₁ s₂ _ e ih _ U V
    let _ : Fintype s₁ := Fintype.ofEquiv s₂ e.symm; let _ : DecidableEq s₁ := Equiv.decidableEq e
    let U₁ := U.submatrix e id; let V₁ := V.submatrix id e
    have hsub : (1 - oddMulOdd U V).submatrix e e = 1 - oddMulOdd U₁ V₁ := by
      ext : 1; simp [oddMulOdd, U₁, V₁, Matrix.one_apply, e.injective.eq_iff]
    have hVU : oddMulOdd V U = oddMulOdd V₁ U₁ := by
      ext j k : 2; simpa [U₁, V₁] using (e.sum_comp (fun i ↦ (V j i : A) * (U i k : A))).symm
    rw [← Matrix.det_submatrix_equiv_self e (1 - oddMulOdd U V), hsub, hVU]; exact ih U₁ V₁
  · intro _ U V
    have hVU : oddMulOdd V U = 0 := by ext : 1; simp [oddMulOdd]
    simp [Matrix.det_isEmpty, hVU]
  · intro s _ ih _ U V; classical
    let e := sumUnitEquivOption s
    let u : n → ↥(𝒜 1) := fun k ↦ U none k; let v : n → ↥(𝒜 1) := fun k ↦ V k none
    let U' : Matrix s n ↥(𝒜 1) := Matrix.of fun i k ↦ U (some i) k
    let V' : Matrix n s ↥(𝒜 1) := Matrix.of fun k j ↦ V k (some j)
    let α : ↥(𝒜 0) := ∑ k : n, oddPair (u k) (v k); let M : Matrix n n ↥(𝒜 0) := rankOneOdd v u
    let β : ↥(𝒜 0) := (1 - M).det; let W : Matrix n n ↥(𝒜 0) := 1 + β • M
    have hαβ : (1 - α) * β = 1 := step1_rankOne u v
    have hMM : M * M = α • M := by
      ext j k : 1; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, M, rankOneOdd,
        Matrix.of_apply, α, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ oddPair_mul_oddPair_mid (v j) (u l) (v l) (u k)
    have hMW : (1 - M) * W = 1 := by
      ext j k : 1
      have hexp : (1 - M) * (1 + β • M) = 1 + β • M - M - β • (M * M) := by
        rw [sub_mul, one_mul, mul_add, mul_one, mul_smul_comm]; abel
      change ((1 - M) * (1 + β • M)) j k = _; rw [hexp, hMM]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hαβ * M j k
    let V'' : Matrix n s ↥(𝒜 1) := evenOddMulLeft W V'
    have hVU_fact : 1 - oddMulOdd V U = (1 - M) * (1 - oddMulOdd V'' U') := by
      have hsplit : 1 - oddMulOdd V U = (1 - M) - oddMulOdd V' U' := by
        ext : 2; simp only [Matrix.sub_apply, Submodule.coe_sub, coe_oddMulOdd_apply, M,
          rankOneOdd, oddPair, Matrix.of_apply, Fintype.sum_option, u, v, U', V']; abel
      rw [mul_sub, mul_one, mul_oddMulOdd, ← evenOddMulLeft_mul, hMW,
        evenOddMulLeft_one_left, hsplit]
    have hUV_block : (1 - oddMulOdd U V).submatrix e e = Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ 1 - α) (Matrix.of fun _ j ↦ -∑ l : n, oddPair (u l) (V' l j))
        (Matrix.of fun i _ ↦ -∑ k : n, oddPair (U' i k) (v k)) (1 - oddMulOdd U' V') := by
      ext (⟨⟩ | _) (⟨⟩ | _) : 1 <;> simp [e, sumUnitEquivOption, oddMulOdd, α, oddPair, u, v,
        U', V', Matrix.one_apply]
    have heOL_add : ∀ A₁ A₂ : Matrix n n ↥(𝒜 0),
        evenOddMulLeft (A₁ + A₂) V' = evenOddMulLeft A₁ V' + evenOddMulLeft A₂ V' := fun _ _ ↦ by
      ext : 2; simp [add_mul, Finset.sum_add_distrib]
    have hUV''_eq : oddMulOdd U' V'' = oddMulOdd U' V' + β • oddMulOdd U' (evenOddMulLeft M V') :=
      by rw [show V'' = evenOddMulLeft (1 + β • M) V' from rfl, heOL_add, evenOddMulLeft_one_left,
          oddMulOdd_add_right]
         congr 1; ext i j : 2
         simp only [coe_oddMulOdd_apply, coe_evenOddMulLeft_apply, Matrix.smul_apply, smul_eq_mul,
           SetLike.GradeZero.coe_mul, Finset.mul_sum]
         refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
         rw [mul_assoc (β : A), ← mul_assoc (U' i k : A) (β : A),
           (commute_of_mem_zero β.property (U' i k : A)).symm.eq, mul_assoc]
    have hUV_schur : (1 - oddMulOdd U' V') - (Matrix.of fun i j ↦
        (-∑ k : n, oddPair (U' i k) (v k)) * β * (-∑ l : n, oddPair (u l) (V' l j))) =
        1 - oddMulOdd U' V'' := by
      ext i j : 1
      have hterm : (-∑ k : n, oddPair (U' i k) (v k)) * β * (-∑ l : n, oddPair (u l) (V' l j)) =
          β * (oddMulOdd U' (evenOddMulLeft M V')) i j := by
        rw [show (-∑ k : n, oddPair (U' i k) (v k)) * β * (-∑ l : n, oddPair (u l) (V' l j)) =
          β * ((∑ k : n, oddPair (U' i k) (v k)) * (∑ l : n, oddPair (u l) (V' l j))) by ring]
        congr 1; apply Subtype.ext
        simp only [SetLike.GradeZero.coe_mul, Submodule.coe_sum, coe_oddMulOdd_apply,
          coe_evenOddMulLeft_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [oddPair, M, rankOneOdd, mul_assoc]
      simp only [Matrix.sub_apply, Matrix.of_apply, hterm, hUV''_eq, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [← Matrix.det_submatrix_equiv_self e (1 - oddMulOdd U V), hUV_block,
      det_fromBlocks_unit (1 - α) β hαβ, hUV_schur, hVU_fact, Matrix.det_mul]
    linear_combination ((1 - oddMulOdd U' V'').det * (1 - oddMulOdd V'' U').det) * hαβ +
      ih U' V''
end DualSchurCore

section BerezinianCharFree
variable {R₀ A m n : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
private lemma map_evenToBodyQuotient_oddMulOdd {l p q : Type*} [Fintype p]
    (Q : Matrix l p ↥(𝒜 1)) (R : Matrix p q ↥(𝒜 1)) :
    (oddMulOdd Q R).map (evenToBodyQuotient 𝒜) = 0 := by
  ext i k : 1; change Ideal.Quotient.mk (bodyIdeal 𝒜) (oddMulOdd Q R i k : A) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, coe_oddMulOdd_apply]
  exact sum_mem fun j _ ↦
    (bodyIdeal 𝒜).mul_mem_left _ (mem_bodyIdeal_of_mem_one (R j k).property)
namespace EvenSupermatrix
private lemma eq_udl_of_isUnit_S {M : EvenSupermatrix 𝒜 m n} (hS : IsUnit M.S) :
    M = upperUnipotent (evenOddMulRight M.Q M.S⁻¹) *
        blockDiag 𝒜 (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R) M.S *
        lowerUnipotent (evenOddMulLeft M.S⁻¹ M.R) := by
  have hSS := Matrix.mul_nonsing_inv M.S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS)
  have hS'S := Matrix.nonsing_inv_mul M.S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS)
  ext : 1 <;> simp [upperUnipotent, lowerUnipotent, oddMulOdd_evenOddMulLeft,
    ← evenOddMulRight_mul, ← evenOddMulLeft_mul, hSS, hS'S]

/-- Berezin's superdeterminant `det(P - Q S⁻¹ R) · det(S)⁻¹ ∈ ↥(𝒜 0)` of `M = (P, Q, R, S)`. -/
@[expose]
noncomputable def berezinian (M : EvenSupermatrix 𝒜 m n) : ↥(𝒜 0) :=
  (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R).det * Ring.inverse M.S.det

/-- Definitional unfolding of `M.berezinian`. -/
theorem berezinian_def (M : EvenSupermatrix 𝒜 m n) :
    M.berezinian = (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R).det * Ring.inverse M.S.det :=
  rfl

/-- On the identity even supermatrix, `berezinian` equals `1`. -/
@[simp, grind =] theorem berezinian_one : (1 : EvenSupermatrix 𝒜 m n).berezinian = 1 := by
  simp [berezinian]

/-- Block-triangular formula (`Q = 0`): `M.berezinian = det(P) · det(S)⁻¹`. -/
theorem berezinian_of_Q_eq_zero {M : EvenSupermatrix 𝒜 m n} (hQ : M.Q = 0) :
    M.berezinian = M.P.det * Ring.inverse M.S.det := by simp [berezinian, hQ]

/-- Block-triangular formula (`R = 0`): `M.berezinian = det(P) · det(S)⁻¹`. -/
theorem berezinian_of_R_eq_zero {M : EvenSupermatrix 𝒜 m n} (hR : M.R = 0) :
    M.berezinian = M.P.det * Ring.inverse M.S.det := by simp [berezinian, hR]

/-- Berezinian of a block-diagonal even supermatrix `blockDiag 𝒜 P S` equals
`P.det * Ring.inverse S.det`. -/
@[simp, grind =] theorem berezinian_blockDiag (P : Matrix m m ↥(𝒜 0)) (S : Matrix n n ↥(𝒜 0)) :
    (blockDiag 𝒜 P S).berezinian = P.det * Ring.inverse S.det := by simp [berezinian]

private lemma berezinian_upperUnipotent_mul (X : Matrix m n ↥(𝒜 1)) (M : EvenSupermatrix 𝒜 m n)
    (hS : IsUnit M.S) : (upperUnipotent X * M).berezinian = M.berezinian := by
  have hSS := Matrix.mul_nonsing_inv M.S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS)
  simp only [berezinian_def, upperUnipotent, mul_P, mul_Q, mul_R, mul_S, one_mul,
    evenOddMulLeft_one_left, evenOddMulRight_zero_left, zero_add, oddMulOdd_zero_left]
  congr 2; rw [evenOddMulRight_add_left, ← evenOddMulRight_mul, hSS, evenOddMulRight_one_right,
    oddMulOdd_add_left]; abel

private lemma berezinian_mul_lowerUnipotent (M : EvenSupermatrix 𝒜 m n) (Y : Matrix n m ↥(𝒜 1))
    (hS : IsUnit M.S) : (M * lowerUnipotent Y).berezinian = M.berezinian := by
  have hS'S := Matrix.nonsing_inv_mul M.S (Matrix.isUnit_iff_isUnit_det _ |>.mp hS)
  simp only [berezinian_def, lowerUnipotent, mul_P, mul_Q, mul_R, mul_S, mul_one,
    evenOddMulLeft_zero_right, zero_add, evenOddMulRight_one_right, oddMulOdd_zero_right]
  congr 2; rw [oddMulOdd_add_right, oddMulOdd_evenOddMulLeft, ← evenOddMulRight_mul, hS'S,
    evenOddMulRight_one_right]; abel

private lemma berezinian_blockDiag_mul (A' : Matrix m m ↥(𝒜 0)) (D' : Matrix n n ↥(𝒜 0))
    (M : EvenSupermatrix 𝒜 m n) (hD' : IsUnit D') :
    (blockDiag 𝒜 A' D' * M).berezinian = (blockDiag 𝒜 A' D').berezinian * M.berezinian := by
  have hD'inv := Matrix.nonsing_inv_mul D' ((Matrix.isUnit_iff_isUnit_det _).mp hD')
  simp only [berezinian_def, blockDiag_P, blockDiag_Q, blockDiag_R, blockDiag_S, mul_P, mul_Q,
    mul_R, mul_S, oddMulOdd_zero_left, add_zero, zero_add, evenOddMulRight_zero_left, sub_zero]
  have hc : evenOddMulRight (evenOddMulLeft A' M.Q) M.S⁻¹ =
      evenOddMulLeft A' (evenOddMulRight M.Q M.S⁻¹) := by
    ext : 2; simp only [coe_evenOddMulLeft_apply, coe_evenOddMulRight_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]; exact Finset.sum_comm.symm
  have hschur : A' * M.P -
      oddMulOdd (evenOddMulRight (evenOddMulLeft A' M.Q) (D' * M.S)⁻¹) (evenOddMulLeft D' M.R) =
      A' * (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R) := by
    rw [Matrix.mul_inv_rev D' M.S, ← oddMulOdd_evenOddMulLeft, ← evenOddMulLeft_mul,
      mul_assoc M.S⁻¹ D'⁻¹ D', hD'inv, mul_one, oddMulOdd_evenOddMulLeft, hc, mul_sub,
      mul_oddMulOdd]
  rw [hschur, Matrix.det_mul, Matrix.det_mul, Ring.mul_inverse_rev]; ring

private lemma berezinian_mul_blockDiag (M : EvenSupermatrix 𝒜 m n)
    (A' : Matrix m m ↥(𝒜 0)) (D' : Matrix n n ↥(𝒜 0)) (hD' : IsUnit D') :
    (M * blockDiag 𝒜 A' D').berezinian = M.berezinian * (blockDiag 𝒜 A' D').berezinian := by
  have hDD' := Matrix.mul_nonsing_inv D' ((Matrix.isUnit_iff_isUnit_det _).mp hD')
  simp only [berezinian_def, blockDiag_P, blockDiag_Q, blockDiag_R, blockDiag_S, mul_P, mul_Q,
    mul_R, mul_S, oddMulOdd_zero_right, add_zero, zero_add, evenOddMulLeft_zero_right, sub_zero]
  have hschur : M.P * A' -
      oddMulOdd (evenOddMulRight (evenOddMulRight M.Q D') (M.S * D')⁻¹) (evenOddMulRight M.R A') =
      (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R) * A' := by
    rw [Matrix.mul_inv_rev M.S D', ← evenOddMulRight_mul, ← mul_assoc D' D'⁻¹ M.S⁻¹, hDD',
      one_mul, sub_mul, oddMulOdd_mul]
  rw [hschur, Matrix.det_mul, Matrix.det_mul, Ring.mul_inverse_rev]; ring
end EvenSupermatrix
end BerezinianCharFree

section InvertibilityAndBerezinian
variable {R₀ A m n : Type*} [CommRing R₀] [Invertible (2 : R₀)] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
private lemma isUnit_mapMatrix_evenToBodyQuotient_iff {l : Type*} [Fintype l] [DecidableEq l]
    {P : Matrix l l ↥(𝒜 0)} :
    IsUnit ((evenToBodyQuotient 𝒜).toRingHom.mapMatrix P) ↔ IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact isUnit_evenToBodyQuotient_iff (𝒜 := 𝒜)
namespace EvenSupermatrix
private lemma isUnit_sub_oddMulOdd {l p : Type*} [Fintype l] [DecidableEq l] [Fintype p]
    {P : Matrix l l ↥(𝒜 0)} (hP : IsUnit P) (Q : Matrix l p ↥(𝒜 1)) (R : Matrix p l ↥(𝒜 1)) :
    IsUnit (P - oddMulOdd Q R) := by
  rw [← isUnit_mapMatrix_evenToBodyQuotient_iff (𝒜 := 𝒜), map_sub]
  have hz : (evenToBodyQuotient 𝒜).toRingHom.mapMatrix (oddMulOdd Q R) = 0 :=
    map_evenToBodyQuotient_oddMulOdd Q R
  rwa [hz, sub_zero, isUnit_mapMatrix_evenToBodyQuotient_iff (𝒜 := 𝒜)]

/-- If `M.P` is a unit over `↥(𝒜 0)`, then its Schur complement `M.P - Q S⁻¹ R` is also a unit. -/
theorem isUnit_schurP_of_isUnit_P {M : EvenSupermatrix 𝒜 m n} (hP : IsUnit M.P) :
    IsUnit (M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R) := isUnit_sub_oddMulOdd hP _ _

/-- If `M.S` is a unit over `↥(𝒜 0)`, then its dual Schur complement `M.S - R P⁻¹ Q` is a unit. -/
theorem isUnit_schurS_of_isUnit_S {M : EvenSupermatrix 𝒜 m n} (hS : IsUnit M.S) :
    IsUnit (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)) := isUnit_sub_oddMulOdd hS _ _

private lemma isUnit_blocks_of_isUnit_toMatrix {M : EvenSupermatrix 𝒜 m n}
    (hM : IsUnit M.toMatrix) : IsUnit M.P ∧ IsUnit M.S := by
  have hMb := hM.map (bodyQuotientMk 𝒜).toRingHom.mapMatrix
  have hblocks : (bodyQuotientMk 𝒜).toRingHom.mapMatrix M.toMatrix =
      Matrix.fromBlocks ((evenToBodyQuotient 𝒜).toRingHom.mapMatrix M.P) 0 0
        ((evenToBodyQuotient 𝒜).toRingHom.mapMatrix M.S) := by
    ext (i | i) (j | j) : 1
    · rfl
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_bodyIdeal_of_mem_one (M.Q i j).property)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_bodyIdeal_of_mem_one (M.R i j).property)
    · rfl
  rwa [hblocks, Matrix.isUnit_fromBlocks_zero₁₂,
    isUnit_mapMatrix_evenToBodyQuotient_iff, isUnit_mapMatrix_evenToBodyQuotient_iff] at hMb

/-- **Invertibility criterion (bundled form)**: `M : EvenSupermatrix 𝒜 m n` is a unit iff both `M.P`
and `M.S` are units over `↥(𝒜 0)`. -/
theorem isUnit_iff {M : EvenSupermatrix 𝒜 m n} : IsUnit M ↔ IsUnit M.P ∧ IsUnit M.S :=
  ⟨fun hM ↦ isUnit_blocks_of_isUnit_toMatrix
      (((hM.map (toSubalgebraAlgEquiv (𝒜 := 𝒜) (m := m) (n := n)).toAlgHom.toMonoidHom).map
        (evenSupermatrixSubalgebra 𝒜 m n).val.toMonoidHom)),
    fun ⟨hP, hS⟩ ↦ M.eq_udl_of_isUnit_S hS ▸ ((isUnit_upperUnipotent _).mul
      (isUnit_blockDiag_of_isUnit (M.isUnit_schurP_of_isUnit_P hP) hS)).mul
      (isUnit_lowerUnipotent _)⟩

/-- **Invertibility criterion (ambient matrix form)**: `M.toMatrix` is a unit iff both `M.P` and
`M.S` are units over `↥(𝒜 0)`. -/
theorem isUnit_toMatrix_iff {M : EvenSupermatrix 𝒜 m n} :
    IsUnit M.toMatrix ↔ IsUnit M.P ∧ IsUnit M.S :=
  ⟨isUnit_blocks_of_isUnit_toMatrix, fun h ↦
    ((isUnit_iff.mpr h).map
        (toSubalgebraAlgEquiv (𝒜 := 𝒜) (m := m) (n := n)).toAlgHom.toMonoidHom).map
      (evenSupermatrixSubalgebra 𝒜 m n).val.toMonoidHom⟩

/-- If `M.P` and `M.S` are units over `↥(𝒜 0)`, then `M.berezinian` is a unit in `↥(𝒜 0)`. -/
theorem isUnit_berezinian {M : EvenSupermatrix 𝒜 m n} (hP : IsUnit M.P) (hS : IsUnit M.S) :
    IsUnit M.berezinian := by
  rcases (Matrix.isUnit_iff_isUnit_det _).mp hS with ⟨uS, huS⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_schurP_of_isUnit_P hP)).mul
    (by rw [← huS, Ring.inverse_unit]; exact uS⁻¹.isUnit)

/-- **Dual Schur formula**: when `M.P` and `M.S` are invertible over `↥(𝒜 0)`,
`M.berezinian = M.P.det * Ring.inverse (M.S - R P⁻¹ Q).det`. -/
theorem berezinian_eq_det_mul_inverse_schur {M : EvenSupermatrix 𝒜 m n}
    (hP : IsUnit M.P) (hS : IsUnit M.S) :
    M.berezinian = M.P.det * Ring.inverse (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det := by
  let U := evenOddMulLeft M.P⁻¹ M.Q; let V := evenOddMulLeft M.S⁻¹ M.R
  have hPU : evenOddMulLeft M.P U = M.Q := by
    rw [← evenOddMulLeft_mul, Matrix.mul_nonsing_inv M.P ((Matrix.isUnit_iff_isUnit_det _).mp hP),
      evenOddMulLeft_one_left]
  have hSV : evenOddMulLeft M.S V = M.R := by
    rw [← evenOddMulLeft_mul, Matrix.mul_nonsing_inv M.S ((Matrix.isUnit_iff_isUnit_det _).mp hS),
      evenOddMulLeft_one_left]
  have hschurP : M.P - oddMulOdd (evenOddMulRight M.Q M.S⁻¹) M.R = M.P * (1 - oddMulOdd U V) := by
    rw [mul_sub, mul_one, mul_oddMulOdd, hPU, oddMulOdd_evenOddMulLeft]
  have hschurS : M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q) = M.S * (1 - oddMulOdd V U) := by
    rw [mul_sub, mul_one, mul_oddMulOdd, hSV]
  have hrec := det_one_sub_oddMulOdd_mul_det_one_sub_oddMulOdd U V
  let uVU : (↥(𝒜 0))ˣ := ⟨(1 - oddMulOdd V U).det, (1 - oddMulOdd U V).det,
    by rw [mul_comm, hrec], hrec⟩
  have hUV_eq : (1 - oddMulOdd U V).det = Ring.inverse (1 - oddMulOdd V U).det := by
    change (1 - oddMulOdd U V).det = Ring.inverse (uVU : ↥(𝒜 0)); rw [Ring.inverse_unit]; rfl
  rw [berezinian_def, hschurP, hschurS, Matrix.det_mul, Matrix.det_mul, hUV_eq,
    Ring.mul_inverse_rev]; ring

/-- Parity-swap formula `M.swap.berezinian = Ring.inverse M.berezinian` for unit blocks `P, S`. -/
theorem berezinian_swap {M : EvenSupermatrix 𝒜 m n} (hP : IsUnit M.P) (hS : IsUnit M.S) :
    M.swap.berezinian = Ring.inverse M.berezinian := by
  have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hschurS := (Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_schurS_of_isUnit_S hS)
  have hprod : M.swap.berezinian * M.berezinian = 1 := by
    rw [berezinian_def M.swap, swap_P, swap_Q, swap_R, swap_S,
      M.berezinian_eq_det_mul_inverse_schur hP hS, ← oddMulOdd_evenOddMulLeft]
    calc ((M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det * Ring.inverse M.P.det) *
          (M.P.det * Ring.inverse (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det)
        = ((M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det *
            Ring.inverse (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det) *
            (M.P.det * Ring.inverse M.P.det) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hschurS, Ring.mul_inverse_cancel _ hPdet, mul_one]
  linear_combination hprod * Ring.inverse M.berezinian - M.swap.berezinian *
    Ring.mul_inverse_cancel _ (M.isUnit_berezinian hP hS)

private lemma berezinian_lowerUnipotent_mul_upperUnipotent
    (Y : Matrix n m ↥(𝒜 1)) (X : Matrix m n ↥(𝒜 1)) :
    (lowerUnipotent Y * upperUnipotent X).berezinian = 1 := by
  let L := lowerUnipotent Y * upperUnipotent X
  have hLP : L.P = 1 := by simp [L, lowerUnipotent, upperUnipotent]
  have hSunit : IsUnit L.S :=
    (isUnit_iff.mp ((isUnit_lowerUnipotent Y).mul (isUnit_upperUnipotent X))).2
  have h1inv : (1 : Matrix m m ↥(𝒜 0))⁻¹ = 1 := by simp
  rw [L.berezinian_eq_det_mul_inverse_schur (hLP ▸ isUnit_one) hSunit, hLP, h1inv]
  simp [L, lowerUnipotent, upperUnipotent]

/-- **Multiplicativity of the Berezinian** for invertible even supermatrices `M₁, M₂`. -/
theorem berezinian_mul {M₁ M₂ : EvenSupermatrix 𝒜 m n}
    (hP₁ : IsUnit M₁.P) (hS₁ : IsUnit M₁.S) (hP₂ : IsUnit M₂.P) (hS₂ : IsUnit M₂.S) :
    (M₁ * M₂).berezinian = M₁.berezinian * M₂.berezinian := by
  let U₁ := upperUnipotent (evenOddMulRight M₁.Q M₁.S⁻¹)
  let D₁ := blockDiag 𝒜 (M₁.P - oddMulOdd (evenOddMulRight M₁.Q M₁.S⁻¹) M₁.R) M₁.S
  let L₁ := lowerUnipotent (evenOddMulLeft M₁.S⁻¹ M₁.R)
  let U₂ := upperUnipotent (evenOddMulRight M₂.Q M₂.S⁻¹)
  let D₂ := blockDiag 𝒜 (M₂.P - oddMulOdd (evenOddMulRight M₂.Q M₂.S⁻¹) M₂.R) M₂.S
  let L₂ := lowerUnipotent (evenOddMulLeft M₂.S⁻¹ M₂.R)
  have hM₁ : M₁ = U₁ * D₁ * L₁ := M₁.eq_udl_of_isUnit_S hS₁
  have hM₂ : M₂ = U₂ * D₂ * L₂ := M₂.eq_udl_of_isUnit_S hS₂
  have hD₁u := isUnit_blockDiag_of_isUnit (M₁.isUnit_schurP_of_isUnit_P hP₁) hS₁
  have hD₂u := isUnit_blockDiag_of_isUnit (M₂.isUnit_schurP_of_isUnit_P hP₂) hS₂
  have hBer : ∀ (M D : EvenSupermatrix 𝒜 m n) (X : Matrix m n ↥(𝒜 1)) (Y : Matrix n m ↥(𝒜 1)),
      M = upperUnipotent X * D * lowerUnipotent Y → IsUnit D → IsUnit D.S →
        M.berezinian = D.berezinian := by
    rintro _ D X Y rfl hDu hDS
    rw [berezinian_mul_lowerUnipotent _ _ (isUnit_iff.mp ((isUnit_upperUnipotent X).mul hDu)).2,
      berezinian_upperUnipotent_mul _ D hDS]
  have hmid : IsUnit (D₁ * (L₁ * U₂ * D₂)) :=
    hD₁u.mul (((isUnit_lowerUnipotent _).mul (isUnit_upperUnipotent _)).mul hD₂u)
  have hassoc : M₁ * M₂ = U₁ * (D₁ * (L₁ * U₂ * D₂)) * L₂ := by rw [hM₁, hM₂]; simp only [mul_assoc]
  rw [hBer (M₁ * M₂) _ _ _ hassoc hmid (isUnit_iff.mp hmid).2, berezinian_blockDiag_mul _ _ _ hS₁,
    berezinian_mul_blockDiag _ _ _ hS₂, berezinian_lowerUnipotent_mul_upperUnipotent, one_mul,
    hBer M₁ D₁ _ _ hM₁ hD₁u hS₁, hBer M₂ D₂ _ _ hM₂ hD₂u hS₂]

/-- Multiplicativity of `berezinian` stated under `IsUnit M₁` and `IsUnit M₂`. -/
theorem berezinian_mul_of_isUnit {M₁ M₂ : EvenSupermatrix 𝒜 m n}
    (h₁ : IsUnit M₁) (h₂ : IsUnit M₂) :
    (M₁ * M₂).berezinian = M₁.berezinian * M₂.berezinian :=
  berezinian_mul (isUnit_iff.mp h₁).1 (isUnit_iff.mp h₁).2
    (isUnit_iff.mp h₂).1 (isUnit_iff.mp h₂).2

/-- The **Berezinian group homomorphism** `(EvenSupermatrix 𝒜 m n)ˣ →* (↥(𝒜 0))ˣ`. -/
@[expose]
noncomputable def berezinianHom : (EvenSupermatrix 𝒜 m n)ˣ →* (↥(𝒜 0))ˣ where
  toFun u := ⟨(u : EvenSupermatrix 𝒜 m n).berezinian, (↑u⁻¹ : EvenSupermatrix 𝒜 m n).berezinian,
    by rw [← berezinian_mul_of_isUnit u.isUnit u⁻¹.isUnit, u.mul_inv, berezinian_one],
    by rw [← berezinian_mul_of_isUnit u⁻¹.isUnit u.isUnit, u.inv_mul, berezinian_one]⟩
  map_one' := Units.ext berezinian_one
  map_mul' u₁ u₂ := Units.ext (berezinian_mul_of_isUnit u₁.isUnit u₂.isUnit)

/-- Underlying even scalar value of `berezinianHom u` is
`(u : EvenSupermatrix 𝒜 m n).berezinian`. -/
@[simp, grind =] theorem coe_berezinianHom (u : (EvenSupermatrix 𝒜 m n)ˣ) :
    (berezinianHom u : ↥(𝒜 0)) = (u : EvenSupermatrix 𝒜 m n).berezinian := rfl

/-- Matrix-inverse law `(↑u⁻¹).berezinian = Ring.inverse u.1.berezinian`. -/
theorem berezinian_inv (u : (EvenSupermatrix 𝒜 m n)ˣ) :
    (↑u⁻¹ : EvenSupermatrix 𝒜 m n).berezinian =
      Ring.inverse (u : EvenSupermatrix 𝒜 m n).berezinian := by
  change (↑(berezinianHom u)⁻¹ : ↥(𝒜 0)) = Ring.inverse (berezinianHom u : ↥(𝒜 0))
  rw [Ring.inverse_unit]
end EvenSupermatrix
end InvertibilityAndBerezinian

/-! ### First-order dual-number linearization and nontrivial Grassmann witness -/

section DualNumberLinearization
variable {R₀ : Type*} [CommRing R₀]
/-- First-order Jacobi linearization `det (1 + ε • X.map algebraMap) = 1 + tr(X) • ε`. -/
theorem det_one_add_eps_smul {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m R₀) :
    (1 + (DualNumber.eps : DualNumber R₀) • X.map (algebraMap R₀ (DualNumber R₀))).det =
      1 + X.trace • (DualNumber.eps : DualNumber R₀) := by
  let φ : Polynomial R₀ →+* DualNumber R₀ :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom R₀ R₀) DualNumber.eps
  have hφC : ∀ r : R₀, φ (Polynomial.C r) = algebraMap R₀ (DualNumber R₀) r := fun r ↦ by
    simp [φ, TrivSqZeroExt.algebraMap_eq_inl]
  have hφX : φ Polynomial.X = DualNumber.eps := by simp [φ]
  have hφX2 : φ (Polynomial.X ^ 2) = 0 := by rw [map_pow, hφX, DualNumber.eps_pow_two]
  have hmat : φ.mapMatrix (1 + (Polynomial.X : Polynomial R₀) • X.map Polynomial.C) =
      1 + (DualNumber.eps : DualNumber R₀) • X.map (algebraMap R₀ (DualNumber R₀)) := by
    ext : 1; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hφC, hφX]
    split_ifs <;> simp
  have hdet := congrArg φ (Matrix.det_one_add_X_smul X)
  rw [RingHom.map_det, hmat] at hdet
  rw [hdet, Algebra.smul_def X.trace (DualNumber.eps : DualNumber R₀)]
  simp [map_add, map_one, map_mul, hφX2, Algebra.smul_def, hφC, hφX]

private def toPurelyEven (a : DualNumber R₀) : ↥(purelyEvenGrading R₀ (DualNumber R₀) 0) :=
  ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩

private def toPurelyEvenRingHom :
    DualNumber R₀ →+* ↥(purelyEvenGrading R₀ (DualNumber R₀) 0) where
  toFun := toPurelyEven; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private lemma dualNumber_mul_sub_eps (a b : R₀) :
    (1 + a • (DualNumber.eps : DualNumber R₀)) * (1 - b • (DualNumber.eps : DualNumber R₀)) =
      1 + (a - b) • (DualNumber.eps : DualNumber R₀) := by ext <;> simp [sub_eq_add_neg, add_comm]

/-- Block-diagonal infinitesimal perturbation `diag(I_m + ε X, I_n + ε W)` over `DualNumber R₀`. -/
@[expose]
def dualNumberPerturbation {m n : Type*} [DecidableEq m] [DecidableEq n]
    (X : Matrix m m R₀) (W : Matrix n n R₀) :
    EvenSupermatrix (purelyEvenGrading R₀ (DualNumber R₀)) m n :=
  EvenSupermatrix.blockDiag (purelyEvenGrading R₀ (DualNumber R₀))
    ((1 + (DualNumber.eps : DualNumber R₀) • X.map (algebraMap R₀ (DualNumber R₀))).map
      (fun a ↦ ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩))
    ((1 + (DualNumber.eps : DualNumber R₀) • W.map (algebraMap R₀ (DualNumber R₀))).map
      (fun a ↦ ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩))

/-- Definitional unfolding of `dualNumberPerturbation X W`. -/
theorem dualNumberPerturbation_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (X : Matrix m m R₀) (W : Matrix n n R₀) :
    dualNumberPerturbation X W =
      EvenSupermatrix.blockDiag (purelyEvenGrading R₀ (DualNumber R₀))
        ((1 + (DualNumber.eps : DualNumber R₀) • X.map (algebraMap R₀ (DualNumber R₀))).map
           (fun a ↦ ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩))
        ((1 + (DualNumber.eps : DualNumber R₀) • W.map (algebraMap R₀ (DualNumber R₀))).map
           (fun a ↦ ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩)) := rfl

private def dualBlock {l : Type*} [DecidableEq l] (Y : Matrix l l R₀) :
    Matrix l l ↥(purelyEvenGrading R₀ (DualNumber R₀) 0) :=
  (1 + (DualNumber.eps : DualNumber R₀) • Y.map (algebraMap R₀ (DualNumber R₀))).map
    (fun a ↦ ⟨a, mem_purelyEvenGrading_zero R₀ (DualNumber R₀) a⟩)

private lemma dualBlock_det_unit {l : Type*} [Fintype l] [DecidableEq l] (Y : Matrix l l R₀) :
    (dualBlock Y).det = toPurelyEven (1 + Y.trace • (DualNumber.eps : DualNumber R₀)) ∧
      Ring.inverse (dualBlock Y).det =
        toPurelyEven (1 - Y.trace • (DualNumber.eps : DualNumber R₀)) ∧
      IsUnit (dualBlock Y) := by
  have hM : dualBlock Y = (toPurelyEvenRingHom (R₀ := R₀)).mapMatrix
      (1 + (DualNumber.eps : DualNumber R₀) • Y.map (algebraMap R₀ (DualNumber R₀))) := rfl
  have hdet : (dualBlock Y).det = toPurelyEven (1 + Y.trace • (DualNumber.eps : DualNumber R₀)) :=
    by rw [hM, ← RingHom.map_det]; exact congrArg toPurelyEven (det_one_add_eps_smul Y)
  have h1 : (1 + Y.trace • (DualNumber.eps : DualNumber R₀)) *
      (1 - Y.trace • (DualNumber.eps : DualNumber R₀)) = 1 := by
    simpa using dualNumber_mul_sub_eps Y.trace Y.trace
  let u : (↥(purelyEvenGrading R₀ (DualNumber R₀) 0))ˣ :=
    ⟨toPurelyEven (1 + Y.trace • (DualNumber.eps : DualNumber R₀)),
      toPurelyEven (1 - Y.trace • (DualNumber.eps : DualNumber R₀)),
      Subtype.ext h1, Subtype.ext ((mul_comm _ _).trans h1)⟩
  have hu : (dualBlock Y).det = (u : ↥(purelyEvenGrading R₀ (DualNumber R₀) 0)) := hdet
  refine ⟨hdet, by rw [hu, Ring.inverse_unit]; rfl, ?_⟩
  exact (Matrix.isUnit_iff_isUnit_det (dualBlock Y)).mpr (by rw [hu]; exact u.isUnit)

/-- Both diagonal blocks `P` and `S` of `dualNumberPerturbation X W` are invertible. -/
theorem isUnit_blocks_dualNumberPerturbation {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m m R₀) (W : Matrix n n R₀) :
    IsUnit (dualNumberPerturbation X W).P ∧ IsUnit (dualNumberPerturbation X W).S :=
  ⟨(dualBlock_det_unit X).2.2, (dualBlock_det_unit W).2.2⟩

/-- **First-order linearization of the Berezinian to the supertrace** over `DualNumber R₀`. -/
theorem berezinian_dualNumberPerturbation {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m m R₀) (W : Matrix n n R₀) :
    ((dualNumberPerturbation X W).berezinian : DualNumber R₀) =
      1 + (X.trace - W.trace) • (DualNumber.eps : DualNumber R₀) := by
  have hber : (dualNumberPerturbation X W).berezinian =
      (dualBlock X).det * Ring.inverse (dualBlock W).det :=
    EvenSupermatrix.berezinian_blockDiag (dualBlock X) (dualBlock W)
  rw [hber, (dualBlock_det_unit X).1, (dualBlock_det_unit W).2.1, SetLike.GradeZero.coe_mul]
  exact dualNumber_mul_sub_eps X.trace W.trace
end DualNumberLinearization

section GrassmannWitness
/-- The `(1 | 1)` Grassmann even supermatrix `[[1, θ₀], [θ₁, 1]]` over
`ExteriorAlgebra R (R × R)`. -/
@[expose]
def grassmannSupermatrix (R : Type*) [CommRing R] :
    EvenSupermatrix (CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))) Unit Unit :=
  ⟨1, Matrix.of fun _ _ ↦ ⟨grassmannTheta0 R, grassmannTheta0_mem_one R⟩,
    Matrix.of fun _ _ ↦ ⟨grassmannTheta1 R, grassmannTheta1_mem_one R⟩, 1⟩

/-- Definitional unfolding of `grassmannSupermatrix R`. -/
theorem grassmannSupermatrix_def (R : Type*) [CommRing R] : grassmannSupermatrix R =
    ⟨1, Matrix.of fun _ _ ↦ ⟨grassmannTheta0 R, grassmannTheta0_mem_one R⟩,
      Matrix.of fun _ _ ↦ ⟨grassmannTheta1 R, grassmannTheta1_mem_one R⟩, 1⟩ := rfl

/-- Over any commutative ring `R` with `2` invertible, `grassmannSupermatrix R` is a unit. -/
theorem isUnit_grassmannSupermatrix (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsUnit (grassmannSupermatrix R) := EvenSupermatrix.isUnit_iff.mpr ⟨isUnit_one, isUnit_one⟩

/-- Exact formula `(grassmannSupermatrix R).berezinian = 1 - grassmannTheta01Even R`. -/
@[simp, grind =] theorem berezinian_grassmannSupermatrix (R : Type*) [CommRing R] :
    (grassmannSupermatrix R).berezinian = 1 - grassmannTheta01Even R := by
  rw [EvenSupermatrix.berezinian_def]
  have hS : (grassmannSupermatrix R).S = 1 := rfl
  have hP : (grassmannSupermatrix R).P = 1 := rfl
  have h1inv : (1 : Matrix Unit Unit
      ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R)) 0))⁻¹ = 1 := by simp
  rw [hS, hP, h1inv, evenOddMulRight_one_right, Matrix.det_one, Ring.inverse_one, mul_one,
    Matrix.det_unique]
  exact Subtype.ext (by simp [grassmannSupermatrix_def, grassmannTheta01_def])

/-- Over `ℚ`, `grassmannSupermatrix ℚ` is invertible with `berezinian = 1 - θ₀θ₁ ≠ 1`. -/
theorem berezinian_grassmannSupermatrix_ne_one :
    IsUnit (grassmannSupermatrix ℚ) ∧
      (grassmannSupermatrix ℚ).berezinian = 1 - grassmannTheta01Even ℚ ∧
      (grassmannSupermatrix ℚ).berezinian ≠ 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨isUnit_grassmannSupermatrix ℚ, berezinian_grassmannSupermatrix ℚ, ?_⟩
  rw [berezinian_grassmannSupermatrix]
  exact fun h ↦ grassmannTheta01Even_ne_zero ℚ (sub_eq_self.mp h)

/-- Positive and negative `[Nontrivial]` witnesses for `IsEvenSupermatrix` and `IsOddSupermatrix`
over `ExteriorAlgebra ℚ (ℚ × ℚ)` on `(Fin 2 ⊕ Fin 2)` block matrices. -/
example :
    (∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ExteriorAlgebra ℚ (ℚ × ℚ)),
        IsEvenSupermatrix (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ))) M ∧
          ¬ IsOddSupermatrix (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ))) M) ∧
      (∃ N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ExteriorAlgebra ℚ (ℚ × ℚ)),
        IsOddSupermatrix (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ))) N ∧
          ¬ IsEvenSupermatrix (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ))) N) := by
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (ℚ × ℚ))
  have h1_not_odd : (1 : ExteriorAlgebra ℚ (ℚ × ℚ)) ∉ 𝒜 1 := fun h1 ↦ by
    have hmem : (1 : ExteriorAlgebra ℚ (ℚ × ℚ)) ∈ 𝒜 0 ⊓ 𝒜 1 := ⟨SetLike.one_mem_graded 𝒜, h1⟩
    rw [inf_eq_bot 𝒜, Submodule.mem_bot] at hmem; exact one_ne_zero hmem
  have h1_block : ∀ i j : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℚ (ℚ × ℚ))) i j ∈ 𝒜 0 := fun i j ↦ by
    rw [Matrix.one_apply]; split_ifs
    · exact SetLike.one_mem_graded 𝒜
    · exact zero_mem _
  exact ⟨⟨1, isEvenSupermatrix_one 𝒜, fun hodd ↦ h1_not_odd (by simpa using hodd.1 0 0)⟩,
    ⟨Matrix.fromBlocks (Matrix.of fun _ _ ↦ grassmannTheta0 ℚ) 1 1 0,
      ⟨fun _ _ ↦ grassmannTheta0_mem_one ℚ, h1_block, h1_block, fun _ _ ↦ zero_mem _⟩,
      fun heven ↦ h1_not_odd (by simpa using heven.2.1 0 0)⟩⟩
end GrassmannWitness
end Superalgebra
end PaperLib

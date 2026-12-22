module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Noncommutative Matrix Products, Column-Row General Linear Groups, and Basis Actions

This module develops row-by-column (`Matrix.rcMul`) and column-by-row (`Matrix.crMul`) matrix
multiplication over arbitrary noncommutative semirings without assuming commutativity of entries,
together with transpose duality, opposite-ring equivalence, two-sided nonsingularity, the
row-by-column and column-by-row general linear groups `Matrix.RcGL` and `Matrix.CrGL`, and left
module vector-basis contraction and change-of-basis actions.

## Main declarations

- `Matrix.rcMul`, `Matrix.crMul`: row-by-column and column-by-row matrix products over arbitrary
  `[Fintype p] [Mul A] [AddCommMonoid A]`, with `@[simp, grind =]` entry formulas and
  `Matrix.rcMul_eq_mul`.
- `Matrix.transpose_rcMul`, `Matrix.transpose_crMul`, `Matrix.crMul_eq_map_unop_rcMul_op`,
  `Matrix.rcMul_eq_map_unop_crMul_op`, `Matrix.crMul_eq_rcMul_of_comm`,
  `Matrix.forall_crMul_eq_rcMul_iff_mul_comm`: transpose duality, opposite-ring bridges, and
  commutative collapse characterizing `Mul`-commutativity.
- `Matrix.IsRcNonsingular`, `Matrix.IsCrNonsingular`, `Matrix.rcInv`, `Matrix.crInv`:
  two-sided nonsingularity predicates and canonical inverses, with unit and transpose bridges.
- `Matrix.RcGL`, `Matrix.CrGL`, `Matrix.crGLEquivRcGL`: row-by-column and column-by-row general
  linear groups over arbitrary semirings and their canonical group isomorphism.
- `Matrix.leftColVecComb`, `Matrix.leftRowVecComb`, `Matrix.vecCrMul`, `Matrix.vecRcMul`,
  `Matrix.basisCrMul`, `Matrix.basisRcMul`: left linear combinations, right coordinate actions,
  left basis actions, and change-of-basis contraction identities.

## References

* Aleks Kleyn, *Covariance in Non-Commutative Algebra*, arXiv:2306.00880 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Row-by-column and column-by-row products, algebraic laws, and duality -/

section MulAdd

variable {m n p A : Type*} [Fintype p] [Mul A] [AddCommMonoid A]

/-- Row-by-column matrix product `(a.rcMul b) i j = ∑ k, a i k * b k j` over arbitrary
noncommutative scalars. -/
def rcMul (a : Matrix m p A) (b : Matrix p n A) : Matrix m n A :=
  of fun i j ↦ ∑ k, a i k * b k j

/-- Column-by-row matrix product `(a.crMul b) j i = ∑ k, a k i * b j k` over arbitrary
noncommutative scalars, dual to `Matrix.rcMul` under transposition without reversing factor
order. -/
def crMul (a : Matrix p m A) (b : Matrix n p A) : Matrix n m A :=
  of fun j i ↦ ∑ k, a k i * b j k

/-- Definitional expansion of `Matrix.rcMul`. -/
theorem rcMul_def (a : Matrix m p A) (b : Matrix p n A) :
    a.rcMul b = of fun i j ↦ ∑ k, a i k * b k j := rfl

/-- Definitional expansion of `Matrix.crMul`. -/
theorem crMul_def (a : Matrix p m A) (b : Matrix n p A) :
    a.crMul b = of fun j i ↦ ∑ k, a k i * b j k := rfl

/-- Entry formula for the row-by-column matrix product `Matrix.rcMul`. -/
@[simp, grind =]
theorem rcMul_apply (a : Matrix m p A) (b : Matrix p n A) (i : m) (j : n) :
    (a.rcMul b) i j = ∑ k, a i k * b k j := rfl

/-- Entry formula for the column-by-row matrix product `Matrix.crMul`. -/
@[simp, grind =]
theorem crMul_apply (a : Matrix p m A) (b : Matrix n p A) (j : n) (i : m) :
    (a.crMul b) j i = ∑ k, a k i * b j k := rfl

/-- Row-by-column multiplication `Matrix.rcMul` coincides with standard matrix multiplication. -/
theorem rcMul_eq_mul (a : Matrix m p A) (b : Matrix p n A) : a.rcMul b = a * b := rfl

/-- Transposing a row-by-column product converts it into the column-by-row product of the
transposes without reversing order. -/
theorem transpose_rcMul (a : Matrix m p A) (b : Matrix p n A) :
    (a.rcMul b)ᵀ = aᵀ.crMul bᵀ := by ext j i; simp

/-- Transposing a column-by-row product converts it into the row-by-column product of the
transposes without reversing order. -/
theorem transpose_crMul (a : Matrix p m A) (b : Matrix n p A) :
    (a.crMul b)ᵀ = aᵀ.rcMul bᵀ := by ext i j; simp

/-- Column-by-row multiplication expressed as row-by-column multiplication in reversed order over
the multiplicative opposite `Aᵐᵒᵖ`. -/
theorem crMul_eq_map_unop_rcMul_op (a : Matrix p m A) (b : Matrix n p A) :
    a.crMul b = ((b.map MulOpposite.op).rcMul (a.map MulOpposite.op)).map MulOpposite.unop := by
  ext j i; simp

/-- Row-by-column multiplication expressed as column-by-row multiplication in reversed order over
the multiplicative opposite `Aᵐᵒᵖ`. -/
theorem rcMul_eq_map_unop_crMul_op (a : Matrix m p A) (b : Matrix p n A) :
    a.rcMul b = ((b.map MulOpposite.op).crMul (a.map MulOpposite.op)).map MulOpposite.unop := by
  ext i j; simp

end MulAdd

section Comm

variable {m n p A : Type*} [Fintype p]

/-- Over a commutative magma, `a.crMul b` collapses to `b.rcMul a`. -/
theorem crMul_eq_rcMul_of_comm [CommMagma A] [AddCommMonoid A]
    (a : Matrix p m A) (b : Matrix n p A) : a.crMul b = b.rcMul a := by
  ext j i; simp [mul_comm]

/-- Over a commutative magma, transposing a row-by-column product reverses factors. -/
theorem transpose_rcMul_of_comm [CommMagma A] [AddCommMonoid A]
    (a : Matrix m p A) (b : Matrix p n A) : (a.rcMul b)ᵀ = bᵀ.rcMul aᵀ := by
  rw [transpose_rcMul, crMul_eq_rcMul_of_comm]

/-- Over a commutative magma, transposing a column-by-row product reverses factors. -/
theorem transpose_crMul_of_comm [CommMagma A] [AddCommMonoid A]
    (a : Matrix p m A) (b : Matrix n p A) : (a.crMul b)ᵀ = bᵀ.crMul aᵀ := by
  rw [transpose_crMul, ← crMul_eq_rcMul_of_comm]

/-- For nonempty index types over a `NonUnitalNonAssocSemiring`, `a.crMul b = b.rcMul a` holds
for all matrices if and only if scalar multiplication on `A` is commutative. -/
theorem forall_crMul_eq_rcMul_iff_mul_comm [Nonempty m] [Nonempty n] [Nonempty p]
    [NonUnitalNonAssocSemiring A] :
    (∀ (a : Matrix p m A) (b : Matrix n p A), a.crMul b = b.rcMul a) ↔
      ∀ x y : A, x * y = y * x := by
  refine ⟨fun h x y ↦ ?_, fun h a b ↦ by ext j i; simp [h]⟩
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨k₀⟩ := ‹Nonempty p›
  let a : Matrix p m A := of fun k _ ↦ if k = k₀ then x else 0
  let b : Matrix n p A := of fun _ k ↦ if k = k₀ then y else 0
  have hij := congrArg (fun M : Matrix n m A ↦ M j₀ i₀) (h a b)
  have hl : (a.crMul b) j₀ i₀ = x * y := by
    rw [crMul_apply]
    exact (Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [a, hk]) (by simp)).trans
      (by simp [a, b])
  have hr : (b.rcMul a) j₀ i₀ = y * x := by
    rw [rcMul_apply]
    exact (Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [b, hk]) (by simp)).trans
      (by simp [a, b])
  rwa [hl, hr] at hij

end Comm

section NonUnitalNonAssocSemiring

variable {m n p A : Type*} [Fintype p] [NonUnitalNonAssocSemiring A]

@[simp] theorem zero_rcMul (b : Matrix p n A) : (0 : Matrix m p A).rcMul b = 0 := by ext i j; simp

@[simp] theorem rcMul_zero (a : Matrix m p A) : a.rcMul (0 : Matrix p n A) = 0 := by ext i j; simp

@[simp] theorem zero_crMul (b : Matrix n p A) : (0 : Matrix p m A).crMul b = 0 := by ext j i; simp

@[simp] theorem crMul_zero (a : Matrix p m A) : a.crMul (0 : Matrix n p A) = 0 := by ext j i; simp

/-- Right distributivity of `Matrix.rcMul` over matrix addition. -/
theorem rcMul_add (a : Matrix m p A) (b c : Matrix p n A) :
    a.rcMul (b + c) = a.rcMul b + a.rcMul c := Matrix.mul_add a b c

/-- Left distributivity of `Matrix.rcMul` over matrix addition. -/
theorem add_rcMul (a b : Matrix m p A) (c : Matrix p n A) :
    (a + b).rcMul c = a.rcMul c + b.rcMul c := Matrix.add_mul a b c

/-- Right distributivity of `Matrix.crMul` over matrix addition. -/
theorem crMul_add (a : Matrix p m A) (b c : Matrix n p A) :
    a.crMul (b + c) = a.crMul b + a.crMul c := by
  apply transpose_injective
  rw [transpose_crMul, transpose_add, transpose_add, transpose_crMul, transpose_crMul, rcMul_add]

/-- Left distributivity of `Matrix.crMul` over matrix addition. -/
theorem add_crMul (a b : Matrix p m A) (c : Matrix n p A) :
    (a + b).crMul c = a.crMul c + b.crMul c := by
  apply transpose_injective
  rw [transpose_crMul, transpose_add, transpose_add, transpose_crMul, transpose_crMul, add_rcMul]

end NonUnitalNonAssocSemiring

section NonAssocSemiring

variable {m n p A : Type*} [Fintype p] [DecidableEq p] [NonAssocSemiring A]

@[simp] theorem one_rcMul (b : Matrix p n A) : (1 : Matrix p p A).rcMul b = b := Matrix.one_mul b

@[simp] theorem rcMul_one (a : Matrix m p A) : a.rcMul (1 : Matrix p p A) = a := Matrix.mul_one a

@[simp]
theorem one_crMul (b : Matrix n p A) : (1 : Matrix p p A).crMul b = b := by
  apply transpose_injective; rw [transpose_crMul, transpose_one, one_rcMul]

@[simp]
theorem crMul_one (a : Matrix p m A) : a.crMul (1 : Matrix p p A) = a := by
  apply transpose_injective; rw [transpose_crMul, transpose_one, rcMul_one]

end NonAssocSemiring

section NonUnitalSemiring

variable {m n p q A : Type*} [Fintype p] [Fintype q] [NonUnitalSemiring A]

/-- Associativity of row-by-column matrix multiplication. -/
theorem rcMul_assoc (a : Matrix m p A) (b : Matrix p q A) (c : Matrix q n A) :
    (a.rcMul b).rcMul c = a.rcMul (b.rcMul c) := Matrix.mul_assoc a b c

/-- Associativity of column-by-row matrix multiplication without commutativity of scalars. -/
theorem crMul_assoc (a : Matrix p m A) (b : Matrix q p A) (c : Matrix n q A) :
    (a.crMul b).crMul c = a.crMul (b.crMul c) := by
  apply transpose_injective
  rw [transpose_crMul, transpose_crMul, transpose_crMul, transpose_crMul, rcMul_assoc]

end NonUnitalSemiring

/-! ### Nonsingularity, two-sided inverses, and general linear groups -/

section Nonsingular

variable {n A : Type*} [DecidableEq n] [Fintype n] [Semiring A]

/-- A square matrix `a : Matrix n n A` is row-by-column nonsingular if it admits a two-sided
inverse with respect to `Matrix.rcMul`. -/
def IsRcNonsingular (a : Matrix n n A) : Prop :=
  ∃ b : Matrix n n A, a.rcMul b = 1 ∧ b.rcMul a = 1

/-- A square matrix `a : Matrix n n A` is column-by-row nonsingular if it admits a two-sided
inverse with respect to `Matrix.crMul`. -/
def IsCrNonsingular (a : Matrix n n A) : Prop :=
  ∃ b : Matrix n n A, a.crMul b = 1 ∧ b.crMul a = 1

@[simp, grind =]
theorem isRcNonsingular_iff (a : Matrix n n A) :
    a.IsRcNonsingular ↔ ∃ b : Matrix n n A, a.rcMul b = 1 ∧ b.rcMul a = 1 := Iff.rfl

@[simp, grind =]
theorem isCrNonsingular_iff (a : Matrix n n A) :
    a.IsCrNonsingular ↔ ∃ b : Matrix n n A, a.crMul b = 1 ∧ b.crMul a = 1 := Iff.rfl

/-- Row-by-column nonsingularity is equivalent to being a unit in `Matrix n n A`. -/
theorem isRcNonsingular_iff_isUnit (a : Matrix n n A) : a.IsRcNonsingular ↔ IsUnit a :=
  isUnit_iff_exists.symm

/-- A matrix `a` is column-by-row nonsingular if and only if its transpose `aᵀ` is
row-by-column nonsingular. -/
theorem isCrNonsingular_iff_isRcNonsingular_transpose (a : Matrix n n A) :
    a.IsCrNonsingular ↔ aᵀ.IsRcNonsingular := by
  constructor
  · rintro ⟨b, hab, hba⟩
    exact ⟨bᵀ, by rw [← transpose_crMul, hab, transpose_one],
      by rw [← transpose_crMul, hba, transpose_one]⟩
  · rintro ⟨b, hab, hba⟩
    refine ⟨bᵀ, ?_, ?_⟩ <;>
    · apply transpose_injective
      rwa [transpose_crMul, transpose_transpose, transpose_one]

/-- Transposing converts column-by-row nonsingularity of `aᵀ` into row-by-column nonsingularity
of `a`. -/
theorem isCrNonsingular_transpose_iff (a : Matrix n n A) :
    aᵀ.IsCrNonsingular ↔ a.IsRcNonsingular := by
  rw [isCrNonsingular_iff_isRcNonsingular_transpose, transpose_transpose]

/-- Transposing converts row-by-column nonsingularity of `aᵀ` into column-by-row nonsingularity
of `a`. -/
theorem isRcNonsingular_transpose_iff (a : Matrix n n A) :
    aᵀ.IsRcNonsingular ↔ a.IsCrNonsingular :=
  (isCrNonsingular_iff_isRcNonsingular_transpose a).symm

/-- Column-by-row nonsingularity of `a` is equivalent to `IsUnit aᵀ` in `Matrix n n A`. -/
theorem isCrNonsingular_iff_isUnit_transpose (a : Matrix n n A) :
    a.IsCrNonsingular ↔ IsUnit aᵀ :=
  (isCrNonsingular_iff_isRcNonsingular_transpose a).trans (isRcNonsingular_iff_isUnit aᵀ)

theorem isRcNonsingular_one : (1 : Matrix n n A).IsRcNonsingular :=
  ⟨1, one_rcMul 1, one_rcMul 1⟩

theorem isCrNonsingular_one : (1 : Matrix n n A).IsCrNonsingular :=
  ⟨1, one_crMul 1, one_crMul 1⟩

/-- The row-by-column product of two row-by-column nonsingular matrices is row-by-column
nonsingular. -/
theorem IsRcNonsingular.rcMul {a b : Matrix n n A}
    (ha : a.IsRcNonsingular) (hb : b.IsRcNonsingular) : (a.rcMul b).IsRcNonsingular := by
  obtain ⟨a', ha1, ha2⟩ := ha; obtain ⟨b', hb1, hb2⟩ := hb
  refine ⟨b'.rcMul a', ?_, ?_⟩
  · rw [rcMul_assoc, ← rcMul_assoc b b' a', hb1, one_rcMul, ha1]
  · rw [rcMul_assoc, ← rcMul_assoc a' a b, ha2, one_rcMul, hb2]

/-- The column-by-row product of two column-by-row nonsingular matrices is column-by-row
nonsingular. -/
theorem IsCrNonsingular.crMul {a b : Matrix n n A}
    (ha : a.IsCrNonsingular) (hb : b.IsCrNonsingular) : (a.crMul b).IsCrNonsingular := by
  rw [isCrNonsingular_iff_isRcNonsingular_transpose, transpose_crMul]
  exact ((isCrNonsingular_iff_isRcNonsingular_transpose a).mp ha).rcMul
    ((isCrNonsingular_iff_isRcNonsingular_transpose b).mp hb)

/-- Over a nontrivial semiring and nonempty index type, the zero matrix is not row-by-column
nonsingular. -/
theorem not_isRcNonsingular_zero [Nonempty n] [Nontrivial A] :
    ¬ (0 : Matrix n n A).IsRcNonsingular := by
  rintro ⟨b, h, -⟩
  rw [zero_rcMul] at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi := congrArg (fun M : Matrix n n A ↦ M i i) h
  simp at hi

/-- Over a nontrivial semiring and nonempty index type, the zero matrix is not column-by-row
nonsingular. -/
theorem not_isCrNonsingular_zero [Nonempty n] [Nontrivial A] :
    ¬ (0 : Matrix n n A).IsCrNonsingular := by
  rw [isCrNonsingular_iff_isRcNonsingular_transpose, transpose_zero]
  exact not_isRcNonsingular_zero

/-- Canonical two-sided row-by-column inverse of `a : Matrix n n A` (returning `0` when `a` is
not row-by-column nonsingular). -/
noncomputable def rcInv (a : Matrix n n A) : Matrix n n A := by
  classical exact if h : a.IsRcNonsingular then h.choose else 0

/-- Canonical two-sided column-by-row inverse of `a : Matrix n n A`, defined by transpose
duality as `(aᵀ.rcInv)ᵀ` (returning `0` when `a` is not column-by-row nonsingular). -/
noncomputable def crInv (a : Matrix n n A) : Matrix n n A := (aᵀ.rcInv)ᵀ

/-- Definitional expansion of `Matrix.crInv`. -/
theorem crInv_def (a : Matrix n n A) : a.crInv = (aᵀ.rcInv)ᵀ := rfl

/-- Right cancellation `a.rcMul a.rcInv = 1` for a row-by-column nonsingular matrix `a`. -/
theorem IsRcNonsingular.rcMul_rcInv {a : Matrix n n A} (ha : a.IsRcNonsingular) :
    a.rcMul a.rcInv = 1 := by
  classical simpa only [rcInv, ha, ↓reduceDIte] using ha.choose_spec.1

/-- Left cancellation `a.rcInv.rcMul a = 1` for a row-by-column nonsingular matrix `a`. -/
theorem IsRcNonsingular.rcInv_rcMul {a : Matrix n n A} (ha : a.IsRcNonsingular) :
    a.rcInv.rcMul a = 1 := by
  classical simpa only [rcInv, ha, ↓reduceDIte] using ha.choose_spec.2

/-- Uniqueness of the two-sided row-by-column inverse. -/
theorem eq_rcInv_of_rcMul_eq_one {a b : Matrix n n A}
    (hab : a.rcMul b = 1) (hba : b.rcMul a = 1) : b = a.rcInv := by
  have ha : a.IsRcNonsingular := ⟨b, hab, hba⟩
  calc
    b = (1 : Matrix n n A).rcMul b := (one_rcMul b).symm
    _ = (a.rcInv.rcMul a).rcMul b := by rw [ha.rcInv_rcMul]
    _ = a.rcInv.rcMul (a.rcMul b) := rcMul_assoc _ _ _
    _ = a.rcInv := by rw [hab, rcMul_one]

/-- The row-by-column inverse of a row-by-column nonsingular matrix is row-by-column
nonsingular. -/
theorem IsRcNonsingular.rcInv {a : Matrix n n A} (ha : a.IsRcNonsingular) :
    a.rcInv.IsRcNonsingular := ⟨a, ha.rcInv_rcMul, ha.rcMul_rcInv⟩

@[simp]
theorem transpose_crInv (a : Matrix n n A) : a.crInvᵀ = aᵀ.rcInv := transpose_transpose _

theorem transpose_rcInv (a : Matrix n n A) : a.rcInvᵀ = aᵀ.crInv := by
  rw [crInv_def, transpose_transpose]

/-- Right cancellation `a.crMul a.crInv = 1` for a column-by-row nonsingular matrix `a`. -/
theorem IsCrNonsingular.crMul_crInv {a : Matrix n n A} (ha : a.IsCrNonsingular) :
    a.crMul a.crInv = 1 := by
  apply transpose_injective
  rw [transpose_crMul, transpose_crInv, transpose_one]
  exact ((isCrNonsingular_iff_isRcNonsingular_transpose a).mp ha).rcMul_rcInv

/-- Left cancellation `a.crInv.crMul a = 1` for a column-by-row nonsingular matrix `a`. -/
theorem IsCrNonsingular.crInv_crMul {a : Matrix n n A} (ha : a.IsCrNonsingular) :
    a.crInv.crMul a = 1 := by
  apply transpose_injective
  rw [transpose_crMul, transpose_crInv, transpose_one]
  exact ((isCrNonsingular_iff_isRcNonsingular_transpose a).mp ha).rcInv_rcMul

/-- Uniqueness of the two-sided column-by-row inverse. -/
theorem eq_crInv_of_crMul_eq_one {a b : Matrix n n A}
    (hab : a.crMul b = 1) (hba : b.crMul a = 1) : b = a.crInv := by
  apply transpose_injective
  rw [transpose_crInv]
  exact eq_rcInv_of_rcMul_eq_one (by rw [← transpose_crMul, hab, transpose_one])
    (by rw [← transpose_crMul, hba, transpose_one])

/-- The column-by-row inverse of a column-by-row nonsingular matrix is column-by-row
nonsingular. -/
theorem IsCrNonsingular.crInv {a : Matrix n n A} (ha : a.IsCrNonsingular) :
    a.crInv.IsCrNonsingular := ⟨a, ha.crInv_crMul, ha.crMul_crInv⟩

@[simp] theorem rcInv_one : (1 : Matrix n n A).rcInv = 1 :=
  (eq_rcInv_of_rcMul_eq_one (one_rcMul 1) (one_rcMul 1)).symm

@[simp] theorem crInv_one : (1 : Matrix n n A).crInv = 1 :=
  (eq_crInv_of_crMul_eq_one (one_crMul 1) (one_crMul 1)).symm

/-- Reversal formula `(a.rcMul b).rcInv = b.rcInv.rcMul a.rcInv` for row-by-column nonsingular
matrices. -/
theorem rcInv_rcMul {a b : Matrix n n A} (ha : a.IsRcNonsingular) (hb : b.IsRcNonsingular) :
    (a.rcMul b).rcInv = b.rcInv.rcMul a.rcInv := by
  symm
  refine eq_rcInv_of_rcMul_eq_one ?_ ?_
  · rw [rcMul_assoc, ← rcMul_assoc b b.rcInv a.rcInv, hb.rcMul_rcInv, one_rcMul, ha.rcMul_rcInv]
  · rw [rcMul_assoc, ← rcMul_assoc a.rcInv a b, ha.rcInv_rcMul, one_rcMul, hb.rcInv_rcMul]

/-- Reversal formula `(a.crMul b).crInv = b.crInv.crMul a.crInv` for column-by-row nonsingular
matrices. -/
theorem crInv_crMul {a b : Matrix n n A} (ha : a.IsCrNonsingular) (hb : b.IsCrNonsingular) :
    (a.crMul b).crInv = b.crInv.crMul a.crInv := by
  apply transpose_injective
  rw [transpose_crInv, transpose_crMul, transpose_crMul, transpose_crInv, transpose_crInv]
  exact rcInv_rcMul ((isCrNonsingular_iff_isRcNonsingular_transpose a).mp ha)
    ((isCrNonsingular_iff_isRcNonsingular_transpose b).mp hb)

end Nonsingular

/-- The row-by-column general linear group `RcGL n A`, equal to the unit group `(Matrix n n A)ˣ`
over an arbitrary semiring `A`. -/
abbrev RcGL (n : Type*) (A : Type*) [DecidableEq n] [Fintype n] [Semiring A] :=
  (Matrix n n A)ˣ

/-- The column-by-row general linear group `CrGL n A` over an arbitrary semiring `A`, represented
purely by the underlying unit `transposeUnit : (Matrix n n A)ˣ` corresponding to `g.matᵀ`. -/
@[ext]
structure CrGL (n : Type*) (A : Type*) [DecidableEq n] [Fintype n] [Semiring A] where
  /-- The transposed matrix viewed as a unit in `Matrix n n A`. -/
  transposeUnit : (Matrix n n A)ˣ

section GeneralLinearGroup

variable {n A : Type*} [DecidableEq n] [Fintype n] [Semiring A]

namespace CrGL

/-- The underlying `n × n` matrix of an element of `Matrix.CrGL n A`. -/
def mat (g : CrGL n A) : Matrix n n A :=
  (g.transposeUnit : Matrix n n A)ᵀ

/-- Definitional expansion of `Matrix.CrGL.mat`. -/
theorem mat_def (g : CrGL n A) : g.mat = (g.transposeUnit : Matrix n n A)ᵀ :=
  rfl

/-- Multiplicative group structure on `Matrix.CrGL n A`, transported along `CrGL.transposeUnit`
so that `(g₁ * g₂).mat = g₁.mat.crMul g₂.mat`. -/
instance instGroup : Group (CrGL n A) where
  mul g₁ g₂ := ⟨g₁.transposeUnit * g₂.transposeUnit⟩
  one := ⟨1⟩
  inv g := ⟨g.transposeUnit⁻¹⟩
  div g₁ g₂ := ⟨g₁.transposeUnit / g₂.transposeUnit⟩
  npow k g := ⟨g.transposeUnit ^ k⟩
  zpow k g := ⟨g.transposeUnit ^ k⟩
  mul_assoc _ _ _ := CrGL.ext (mul_assoc _ _ _)
  one_mul _ := CrGL.ext (one_mul _)
  mul_one _ := CrGL.ext (mul_one _)
  div_eq_mul_inv _ _ := CrGL.ext (div_eq_mul_inv _ _)
  npow_zero _ := CrGL.ext (pow_zero _)
  npow_succ _ _ := CrGL.ext (pow_succ _ _)
  zpow_zero' _ := CrGL.ext (zpow_zero _)
  zpow_succ' k g := CrGL.ext (by
    change g.transposeUnit ^ ((k + 1 : ℕ) : ℤ) = g.transposeUnit ^ (k : ℤ) * g.transposeUnit
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' _ _ := CrGL.ext (zpow_negSucc _ _)
  inv_mul_cancel _ := CrGL.ext (inv_mul_cancel _)

@[simp, grind =]
theorem mat_one : (1 : CrGL n A).mat = 1 :=
  transpose_one

@[simp, grind =]
theorem mat_mul (g₁ g₂ : CrGL n A) : (g₁ * g₂).mat = g₁.mat.crMul g₂.mat := by
  apply transpose_injective
  rw [transpose_crMul]
  simp only [mat_def, transpose_transpose, rcMul_eq_mul]
  rfl

/-- The matrix of the group inverse `g⁻¹` in `CrGL n A` is the column-by-row inverse
`g.mat.crInv`. -/
@[simp, grind =]
theorem mat_inv (g : CrGL n A) : g⁻¹.mat = g.mat.crInv := by
  refine eq_crInv_of_crMul_eq_one ?_ ?_
  · rw [← mat_mul, mul_inv_cancel, mat_one]
  · rw [← mat_mul, inv_mul_cancel, mat_one]

/-- Right column-by-row cancellation `g.mat.crMul g⁻¹.mat = 1`. -/
theorem crMul_inv_mat (g : CrGL n A) : g.mat.crMul g⁻¹.mat = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

/-- Left column-by-row cancellation `g⁻¹.mat.crMul g.mat = 1`. -/
theorem inv_mat_crMul (g : CrGL n A) : g⁻¹.mat.crMul g.mat = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

/-- Every element of `Matrix.CrGL n A` has a column-by-row nonsingular underlying matrix. -/
theorem isCrNonsingular_mat (g : CrGL n A) : g.mat.IsCrNonsingular :=
  ⟨g⁻¹.mat, g.crMul_inv_mat, g.inv_mat_crMul⟩

/-- Two elements of `Matrix.CrGL n A` are equal if their underlying matrices agree. -/
theorem ext_mat {g₁ g₂ : CrGL n A} (h : g₁.mat = g₂.mat) : g₁ = g₂ := by
  ext1
  exact Units.ext (transpose_injective h)

/-- Construct an element of `Matrix.CrGL n A` from a pair of two-sided column-by-row inverses. -/
def mkOfCrMul (a b : Matrix n n A) (hab : a.crMul b = 1) (hba : b.crMul a = 1) : CrGL n A :=
  ⟨⟨aᵀ, bᵀ, by rw [← rcMul_eq_mul, ← transpose_crMul, hab, transpose_one],
    by rw [← rcMul_eq_mul, ← transpose_crMul, hba, transpose_one]⟩⟩

@[simp]
theorem mat_mkOfCrMul (a b : Matrix n n A) (hab : a.crMul b = 1) (hba : b.crMul a = 1) :
    (mkOfCrMul a b hab hba).mat = a :=
  transpose_transpose a

end CrGL

/-- Promote a column-by-row nonsingular matrix to an element of `Matrix.CrGL n A`. -/
noncomputable def IsCrNonsingular.toCrGL {a : Matrix n n A} (ha : a.IsCrNonsingular) :
    CrGL n A :=
  CrGL.mkOfCrMul a a.crInv ha.crMul_crInv ha.crInv_crMul

@[simp]
theorem IsCrNonsingular.mat_toCrGL {a : Matrix n n A} (ha : a.IsCrNonsingular) :
    ha.toCrGL.mat = a :=
  transpose_transpose a

/-- Promote a row-by-column nonsingular matrix to an element of `Matrix.RcGL n A`. -/
noncomputable def IsRcNonsingular.toRcGL {a : Matrix n n A} (ha : a.IsRcNonsingular) :
    RcGL n A :=
  ⟨a, a.rcInv, ha.rcMul_rcInv, ha.rcInv_rcMul⟩

@[simp]
theorem IsRcNonsingular.val_toRcGL {a : Matrix n n A} (ha : a.IsRcNonsingular) :
    (ha.toRcGL : Matrix n n A) = a :=
  rfl

/-- Canonical group isomorphism `CrGL n A ≃* RcGL n A` sending `g` to `g.transposeUnit`
(corresponding on underlying matrices to transposition `g.mat ↦ g.matᵀ`, without reversing
factor order). -/
@[simps]
def crGLEquivRcGL : CrGL n A ≃* RcGL n A where
  toFun := CrGL.transposeUnit
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end GeneralLinearGroup

section Witnesses

/-- Concrete positive witness of row-by-column nonsingularity on `Matrix (Fin 2) (Fin 2) ℤ`:
the upper-triangular shear `[[1, 1], [0, 1]]`. -/
theorem exists_isRcNonsingular_int :
    ∃ a : Matrix (Fin 2) (Fin 2) ℤ, a.IsRcNonsingular := by
  let a : Matrix (Fin 2) (Fin 2) ℤ :=
    of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℤ :=
    of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  refine ⟨a, b, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, Fin.sum_univ_two]

/-- Concrete negative witness of row-by-column nonsingularity on `Matrix (Fin 2) (Fin 2) ℤ`:
the rank-one idempotent `[[1, 0], [0, 0]]`. -/
theorem exists_not_isRcNonsingular_int :
    ∃ a : Matrix (Fin 2) (Fin 2) ℤ, ¬ a.IsRcNonsingular := by
  let a : Matrix (Fin 2) (Fin 2) ℤ := of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨a, ?_⟩
  rintro ⟨b, hab, -⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hab
  simp [a] at h11

/-- Concrete positive witness of column-by-row nonsingularity on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_isCrNonsingular_int :
    ∃ a : Matrix (Fin 2) (Fin 2) ℤ, a.IsCrNonsingular := by
  obtain ⟨a, ha⟩ := exists_isRcNonsingular_int
  exact ⟨aᵀ, (isCrNonsingular_transpose_iff a).mpr ha⟩

/-- Concrete negative witness of column-by-row nonsingularity on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_not_isCrNonsingular_int :
    ∃ a : Matrix (Fin 2) (Fin 2) ℤ, ¬ a.IsCrNonsingular := by
  obtain ⟨a, ha⟩ := exists_not_isRcNonsingular_int
  exact ⟨aᵀ, by rwa [isCrNonsingular_transpose_iff]⟩

/-- Concrete separation witness over the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`:
column-by-row multiplication differs from reversed row-by-column multiplication when scalars
do not commute. -/
theorem exists_crMul_ne_rcMul_matrix_int :
    ∃ a b : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ), a.crMul b ≠ b.rcMul a := by
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℤ := of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℤ := of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hne : e₀₁ * e₁₀ ≠ e₁₀ * e₀₁ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [e₀₁, e₁₀, Matrix.mul_apply] at h00
  by_contra h
  push Not at h
  exact hne ((forall_crMul_eq_rcMul_iff_mul_comm.mp h) e₀₁ e₁₀)

end Witnesses

/-! ### Vector combinations, right coordinate actions, and left basis actions -/

section VecBasisDefs

/-- Left linear combination of a family `e : ι → V` with column-convention coordinates
`v : ι → A`, defined as `∑ i, v i • e i`. -/
def leftColVecComb {ι A V : Type*} [Fintype ι] [SMul A V] [AddCommMonoid V]
    (v : ι → A) (e : ι → V) : V :=
  ∑ i, v i • e i

/-- Left linear combination of a family `e : ι → V` with row-convention coordinates
`v : ι → A`, defined as `∑ i, v i • e i`. -/
def leftRowVecComb {ι A V : Type*} [Fintype ι] [SMul A V] [AddCommMonoid V]
    (v : ι → A) (e : ι → V) : V :=
  ∑ i, v i • e i

/-- Right coordinate action of `a : Matrix ι₂ ι₁ A` on `v : ι₁ → A` compatible with
column-by-row matrix multiplication: `(vecCrMul v a) j = ∑ i, v i * a j i`. -/
def vecCrMul {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) : ι₂ → A :=
  fun j ↦ ∑ i, v i * a j i

/-- Right coordinate action of `a : Matrix ι₁ ι₂ A` on `v : ι₁ → A` compatible with
row-by-column matrix multiplication: `(vecRcMul v a) j = ∑ i, v i * a i j`. -/
def vecRcMul {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) : ι₂ → A :=
  fun j ↦ ∑ i, v i * a i j

/-- Left action of `a : Matrix ι₂ ι₁ A` on a family `e : ι₂ → V` compatible with
column-by-row matrix multiplication: `(basisCrMul a e) i = ∑ j, a j i • e j`. -/
def basisCrMul {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₂ ι₁ A) (e : ι₂ → V) : ι₁ → V :=
  fun i ↦ ∑ j, a j i • e j

/-- Left action of `a : Matrix ι₁ ι₂ A` on a family `e : ι₂ → V` compatible with
row-by-column matrix multiplication: `(basisRcMul a e) i = ∑ j, a i j • e j`. -/
def basisRcMul {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₁ ι₂ A) (e : ι₂ → V) : ι₁ → V :=
  fun i ↦ ∑ j, a i j • e j

theorem leftColVecComb_def {ι A V : Type*} [Fintype ι] [SMul A V] [AddCommMonoid V]
    (v : ι → A) (e : ι → V) : leftColVecComb v e = ∑ i, v i • e i := rfl

theorem leftRowVecComb_def {ι A V : Type*} [Fintype ι] [SMul A V] [AddCommMonoid V]
    (v : ι → A) (e : ι → V) : leftRowVecComb v e = ∑ i, v i • e i := rfl

/-- The row-convention and column-convention left linear combinations agree identically. -/
theorem leftRowVecComb_eq_leftColVecComb {ι A V : Type*} [Fintype ι] [SMul A V] [AddCommMonoid V]
    (v : ι → A) (e : ι → V) : leftRowVecComb v e = leftColVecComb v e := rfl

@[simp, grind =]
theorem vecCrMul_apply {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) (j : ι₂) :
    vecCrMul v a j = ∑ i, v i * a j i := rfl

@[simp, grind =]
theorem vecRcMul_apply {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) (j : ι₂) :
    vecRcMul v a j = ∑ i, v i * a i j := rfl

@[simp, grind =]
theorem basisCrMul_apply {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₂ ι₁ A) (e : ι₂ → V) (i : ι₁) :
    basisCrMul a e i = ∑ j, a j i • e j := rfl

@[simp, grind =]
theorem basisRcMul_apply {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₁ ι₂ A) (e : ι₂ → V) (i : ι₁) :
    basisRcMul a e i = ∑ j, a i j • e j := rfl

/-- Transpose bridge identifying `vecCrMul v aᵀ` with `vecRcMul v a`. -/
@[simp]
theorem vecCrMul_transpose {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) : vecCrMul v aᵀ = vecRcMul v a := rfl

/-- Transpose bridge identifying `vecRcMul v aᵀ` with `vecCrMul v a`. -/
theorem vecRcMul_transpose {ι₁ ι₂ A : Type*} [Fintype ι₁] [Mul A] [AddCommMonoid A]
    (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) : vecRcMul v aᵀ = vecCrMul v a := rfl

/-- Transpose bridge identifying `basisCrMul aᵀ e` with `basisRcMul a e`. -/
@[simp]
theorem basisCrMul_transpose {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₁ ι₂ A) (e : ι₂ → V) : basisCrMul aᵀ e = basisRcMul a e := rfl

/-- Transpose bridge identifying `basisRcMul aᵀ e` with `basisCrMul a e`. -/
theorem basisRcMul_transpose {ι₁ ι₂ A V : Type*} [Fintype ι₂] [SMul A V] [AddCommMonoid V]
    (a : Matrix ι₂ ι₁ A) (e : ι₂ → V) : basisRcMul aᵀ e = basisCrMul a e := rfl

end VecBasisDefs

section VecCombLinearity

variable {ι A V : Type*} [Fintype ι] [Semiring A] [AddCommMonoid V] [Module A V]

@[simp] theorem leftColVecComb_zero_left (e : ι → V) : leftColVecComb (0 : ι → A) e = 0 := by
  simp [leftColVecComb_def]

@[simp] theorem leftColVecComb_zero_right (v : ι → A) : leftColVecComb v (0 : ι → V) = 0 := by
  simp [leftColVecComb_def]

theorem leftColVecComb_add_left (v w : ι → A) (e : ι → V) :
    leftColVecComb (v + w) e = leftColVecComb v e + leftColVecComb w e := by
  simp [leftColVecComb_def, add_smul, Finset.sum_add_distrib]

theorem leftColVecComb_add_right (v : ι → A) (e₁ e₂ : ι → V) :
    leftColVecComb v (e₁ + e₂) = leftColVecComb v e₁ + leftColVecComb v e₂ := by
  simp [leftColVecComb_def, smul_add, Finset.sum_add_distrib]

theorem leftColVecComb_smul_left (r : A) (v : ι → A) (e : ι → V) :
    leftColVecComb (r • v) e = r • leftColVecComb v e := by
  simp [leftColVecComb_def, mul_smul, Finset.smul_sum]

@[simp] theorem leftColVecComb_single [DecidableEq ι] (i : ι) (r : A) (e : ι → V) :
    leftColVecComb (Pi.single i r) e = r • e i := by
  rw [leftColVecComb_def]
  exact (Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)).trans
    (by simp)

@[simp] theorem leftRowVecComb_zero_left (e : ι → V) : leftRowVecComb (0 : ι → A) e = 0 :=
  leftColVecComb_zero_left e

@[simp] theorem leftRowVecComb_zero_right (v : ι → A) : leftRowVecComb v (0 : ι → V) = 0 :=
  leftColVecComb_zero_right v

theorem leftRowVecComb_add_left (v w : ι → A) (e : ι → V) :
    leftRowVecComb (v + w) e = leftRowVecComb v e + leftRowVecComb w e :=
  leftColVecComb_add_left v w e

theorem leftRowVecComb_add_right (v : ι → A) (e₁ e₂ : ι → V) :
    leftRowVecComb v (e₁ + e₂) = leftRowVecComb v e₁ + leftRowVecComb v e₂ :=
  leftColVecComb_add_right v e₁ e₂

theorem leftRowVecComb_smul_left (r : A) (v : ι → A) (e : ι → V) :
    leftRowVecComb (r • v) e = r • leftRowVecComb v e :=
  leftColVecComb_smul_left r v e

@[simp] theorem leftRowVecComb_single [DecidableEq ι] (i : ι) (r : A) (e : ι → V) :
    leftRowVecComb (Pi.single i r) e = r • e i :=
  leftColVecComb_single i r e

end VecCombLinearity

section VecMulLinearity

variable {ι₁ ι₂ A : Type*} [Fintype ι₁] [Semiring A]

@[simp]
theorem zero_vecCrMul (a : Matrix ι₂ ι₁ A) : vecCrMul (0 : ι₁ → A) a = 0 := by
  ext j; simp

@[simp]
theorem vecCrMul_zero (v : ι₁ → A) : vecCrMul v (0 : Matrix ι₂ ι₁ A) = 0 := by
  ext j; simp

theorem add_vecCrMul (v w : ι₁ → A) (a : Matrix ι₂ ι₁ A) :
    vecCrMul (v + w) a = vecCrMul v a + vecCrMul w a := by
  ext j; simp [add_mul, Finset.sum_add_distrib]

theorem vecCrMul_add (v : ι₁ → A) (a b : Matrix ι₂ ι₁ A) :
    vecCrMul v (a + b) = vecCrMul v a + vecCrMul v b := by
  ext j; simp [mul_add, Finset.sum_add_distrib]

theorem smul_vecCrMul (r : A) (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) :
    vecCrMul (r • v) a = r • vecCrMul v a := by
  ext j; simp [mul_assoc, Finset.mul_sum]

theorem single_vecCrMul [DecidableEq ι₁] (i : ι₁) (r : A) (a : Matrix ι₂ ι₁ A) :
    vecCrMul (Pi.single i r) a = fun j ↦ r * a j i := by
  ext j
  rw [vecCrMul_apply]
  exact (Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)).trans
    (by simp)

@[simp]
theorem zero_vecRcMul (a : Matrix ι₁ ι₂ A) : vecRcMul (0 : ι₁ → A) a = 0 := by
  ext j; simp

@[simp]
theorem vecRcMul_zero (v : ι₁ → A) : vecRcMul v (0 : Matrix ι₁ ι₂ A) = 0 := by
  ext j; simp

theorem add_vecRcMul (v w : ι₁ → A) (a : Matrix ι₁ ι₂ A) :
    vecRcMul (v + w) a = vecRcMul v a + vecRcMul w a := by
  ext j; simp [add_mul, Finset.sum_add_distrib]

theorem vecRcMul_add (v : ι₁ → A) (a b : Matrix ι₁ ι₂ A) :
    vecRcMul v (a + b) = vecRcMul v a + vecRcMul v b := by
  ext j; simp [mul_add, Finset.sum_add_distrib]

theorem smul_vecRcMul (r : A) (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) :
    vecRcMul (r • v) a = r • vecRcMul v a := by
  ext j; simp [mul_assoc, Finset.mul_sum]

theorem single_vecRcMul [DecidableEq ι₁] (i : ι₁) (r : A) (a : Matrix ι₁ ι₂ A) :
    vecRcMul (Pi.single i r) a = fun j ↦ r * a i j := by
  ext j
  rw [vecRcMul_apply]
  exact (Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)).trans
    (by simp)

end VecMulLinearity

section BasisMulLinearity

variable {ι₁ ι₂ A V : Type*} [Fintype ι₂] [Semiring A] [AddCommMonoid V] [Module A V]

@[simp]
theorem zero_basisCrMul (e : ι₂ → V) : basisCrMul (0 : Matrix ι₂ ι₁ A) e = 0 := by
  ext i; simp

@[simp]
theorem basisCrMul_zero (a : Matrix ι₂ ι₁ A) : basisCrMul a (0 : ι₂ → V) = 0 := by
  ext i; simp

theorem add_basisCrMul (a b : Matrix ι₂ ι₁ A) (e : ι₂ → V) :
    basisCrMul (a + b) e = basisCrMul a e + basisCrMul b e := by
  ext i; simp [add_smul, Finset.sum_add_distrib]

theorem basisCrMul_add (a : Matrix ι₂ ι₁ A) (e₁ e₂ : ι₂ → V) :
    basisCrMul a (e₁ + e₂) = basisCrMul a e₁ + basisCrMul a e₂ := by
  ext i; simp [smul_add, Finset.sum_add_distrib]

theorem smul_basisCrMul (r : A) (a : Matrix ι₂ ι₁ A) (e : ι₂ → V) :
    basisCrMul (r • a) e = r • basisCrMul a e := by
  ext i; simp [mul_smul, Finset.smul_sum]

theorem basisCrMul_single [DecidableEq ι₂] (a : Matrix ι₂ ι₁ A) (j : ι₂) (x : V) :
    basisCrMul a (Pi.single j x) = fun i ↦ a j i • x := by
  ext i
  rw [basisCrMul_apply]
  exact (Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)).trans
    (by simp)

@[simp]
theorem zero_basisRcMul (e : ι₂ → V) : basisRcMul (0 : Matrix ι₁ ι₂ A) e = 0 := by
  ext i; simp

@[simp]
theorem basisRcMul_zero (a : Matrix ι₁ ι₂ A) : basisRcMul a (0 : ι₂ → V) = 0 := by
  ext i; simp

theorem add_basisRcMul (a b : Matrix ι₁ ι₂ A) (e : ι₂ → V) :
    basisRcMul (a + b) e = basisRcMul a e + basisRcMul b e := by
  ext i; simp [add_smul, Finset.sum_add_distrib]

theorem basisRcMul_add (a : Matrix ι₁ ι₂ A) (e₁ e₂ : ι₂ → V) :
    basisRcMul a (e₁ + e₂) = basisRcMul a e₁ + basisRcMul a e₂ := by
  ext i; simp [smul_add, Finset.sum_add_distrib]

theorem smul_basisRcMul (r : A) (a : Matrix ι₁ ι₂ A) (e : ι₂ → V) :
    basisRcMul (r • a) e = r • basisRcMul a e := by
  ext i; simp [mul_smul, Finset.smul_sum]

theorem basisRcMul_single [DecidableEq ι₂] (a : Matrix ι₁ ι₂ A) (j : ι₂) (x : V) :
    basisRcMul a (Pi.single j x) = fun i ↦ a i j • x := by
  ext i
  rw [basisRcMul_apply]
  exact (Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)).trans
    (by simp)

end BasisMulLinearity

section VecBasisActions

private lemma sum_smul_right {κ A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
    (s : Finset κ) (f : κ → A) (x : V) : (∑ k ∈ s, f k) • x = ∑ k ∈ s, f k • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

variable {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]

@[simp]
theorem vecCrMul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → A) :
    vecCrMul v (1 : Matrix ι ι A) = v := by
  ext j
  rw [vecCrMul_apply]
  refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)).trans ?_
  · simp [one_apply_ne (Ne.symm hi)]
  · simp

@[simp]
theorem vecRcMul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → A) :
    vecRcMul v (1 : Matrix ι ι A) = v := by
  rw [← vecCrMul_transpose, transpose_one, vecCrMul_one]

@[simp]
theorem one_basisCrMul {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) :
    basisCrMul (1 : Matrix ι ι A) e = e := by
  ext i
  rw [basisCrMul_apply]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [one_apply_ne hj]
  · simp

@[simp]
theorem one_basisRcMul {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) :
    basisRcMul (1 : Matrix ι ι A) e = e := by
  rw [← basisCrMul_transpose, transpose_one, one_basisCrMul]

/-- Right action associativity for `Matrix.vecCrMul` with respect to `Matrix.crMul`. -/
theorem vecCrMul_vecCrMul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) (b : Matrix ι₃ ι₂ A) :
    vecCrMul (vecCrMul v a) b = vecCrMul v (a.crMul b) := by
  ext k
  simp only [vecCrMul_apply, crMul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Right action associativity for `Matrix.vecRcMul` with respect to `Matrix.rcMul`. -/
theorem vecRcMul_vecRcMul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) (b : Matrix ι₂ ι₃ A) :
    vecRcMul (vecRcMul v a) b = vecRcMul v (a.rcMul b) := by
  rw [← vecCrMul_transpose, ← vecCrMul_transpose, vecCrMul_vecCrMul, ← transpose_rcMul,
    vecCrMul_transpose]

/-- Left action associativity for `Matrix.basisCrMul` with respect to `Matrix.crMul`. -/
theorem basisCrMul_basisCrMul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃]
    (a : Matrix ι₂ ι₁ A) (b : Matrix ι₃ ι₂ A) (e : ι₃ → V) :
    basisCrMul a (basisCrMul b e) = basisCrMul (a.crMul b) e := by
  ext i
  simp only [basisCrMul_apply, crMul_apply, Finset.smul_sum, sum_smul_right, mul_smul]
  exact Finset.sum_comm

/-- Left action associativity for `Matrix.basisRcMul` with respect to `Matrix.rcMul`. -/
theorem basisRcMul_basisRcMul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃]
    (a : Matrix ι₁ ι₂ A) (b : Matrix ι₂ ι₃ A) (e : ι₃ → V) :
    basisRcMul a (basisRcMul b e) = basisRcMul (a.rcMul b) e := by
  rw [← basisCrMul_transpose, ← basisCrMul_transpose, basisCrMul_basisCrMul,
    ← transpose_rcMul, basisCrMul_transpose]

/-- Adjointness / contraction law pairing `leftColVecComb`, `basisCrMul`, and `vecCrMul`. -/
theorem leftColVecComb_basisCrMul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v : ι₁ → A) (a : Matrix ι₂ ι₁ A) (e : ι₂ → V) :
    leftColVecComb v (basisCrMul a e) = leftColVecComb (vecCrMul v a) e := by
  simp only [leftColVecComb_def, basisCrMul_apply, vecCrMul_apply, Finset.smul_sum,
    sum_smul_right, mul_smul]
  exact Finset.sum_comm

/-- Adjointness / contraction law pairing `leftRowVecComb`, `basisRcMul`, and `vecRcMul`. -/
theorem leftRowVecComb_basisRcMul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v : ι₁ → A) (a : Matrix ι₁ ι₂ A) (e : ι₂ → V) :
    leftRowVecComb v (basisRcMul a e) = leftRowVecComb (vecRcMul v a) e := by
  rw [leftRowVecComb_eq_leftColVecComb, ← basisCrMul_transpose, leftColVecComb_basisCrMul,
    vecCrMul_transpose, ← leftRowVecComb_eq_leftColVecComb]

/-- Change-of-basis invariance under column-by-row action: multiplying coordinates on the right by
`a.crInv` and the family on the left by `a` preserves `leftColVecComb v e`. -/
theorem leftColVecComb_vecCrMul_crInv_basisCrMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι A} (ha : a.IsCrNonsingular) (v : ι → A) (e : ι → V) :
    leftColVecComb (vecCrMul v a.crInv) (basisCrMul a e) = leftColVecComb v e := by
  rw [leftColVecComb_basisCrMul, vecCrMul_vecCrMul, ha.crInv_crMul, vecCrMul_one]

/-- Change-of-basis invariance under row-by-column action: multiplying coordinates on the right by
`a.rcInv` and the family on the left by `a` preserves `leftRowVecComb v e`. -/
theorem leftRowVecComb_vecRcMul_rcInv_basisRcMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι A} (ha : a.IsRcNonsingular) (v : ι → A) (e : ι → V) :
    leftRowVecComb (vecRcMul v a.rcInv) (basisRcMul a e) = leftRowVecComb v e := by
  rw [leftRowVecComb_basisRcMul, vecRcMul_vecRcMul, ha.rcInv_rcMul, vecRcMul_one]

end VecBasisActions

end Matrix

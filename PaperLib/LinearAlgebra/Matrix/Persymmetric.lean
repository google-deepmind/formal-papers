/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Persymmetric, Skew-Persymmetric, and Anti-Diagonally Hollow Matrices

This file defines persymmetric, skew-persymmetric, and anti-diagonally hollow square matrices over
`Fin n` using `Matrix.antitranspose`, constructs their `Submodule` structures, and establishes
the vanishing of anti-diagonal entries of skew-persymmetric matrices when `2` is non-torsion.

## Main definitions

* `Matrix.IsPersymmetric`: predicate characterizing `n × n` matrices satisfying
  `A.antitranspose = A`.
* `Matrix.persymmetricSubmodule`: the `R`-submodule of persymmetric `n × n` matrices over a
  semiring `R`.
* `Matrix.IsSkewPersymmetric`: predicate characterizing `n × n` matrices satisfying
  `A = -A.antitranspose`.
* `Matrix.skewPersymmetricSubmodule`: the `R`-submodule of skew-persymmetric `n × n` matrices over
  a ring `R`.
* `Matrix.IsAntidiagHollow`: predicate characterizing `n × n` matrices with `A i i.rev = 0` for all
  `i : Fin n`.
* `Matrix.antidiagHollowSubmodule`: the `R`-submodule of anti-diagonally hollow `n × n` matrices
  over a semiring `R`.

## Main results

* `Matrix.isPersymmetric_iff`, `Matrix.isSkewPersymmetric_iff`, `Matrix.isAntidiagHollow_iff`:
  entrywise characterizations across the main anti-diagonal.
* Algebraic closure (`0`, `1`, `+`, `-`, `•`, `ᵀ`) for persymmetric, skew-persymmetric, and
  anti-diagonally hollow matrices.
* `Matrix.IsSkewPersymmetric.isAntidiagHollow_of_two_nsmul`,
  `Matrix.IsSkewPersymmetric.isAntidiagHollow`,
  `Matrix.skewPersymmetricSubmodule_le_antidiagHollowSubmodule`: skew-persymmetric matrices are
  anti-diagonally hollow whenever `2` is non-torsion (in particular over characteristic-zero
  domains).

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944.
* A. Cantoni and P. Butler, "Eigenvalues and eigenvectors of symmetric centrosymmetric matrices",
  *Linear Algebra and its Applications* 13 (1976), 275–288, doi:10.1016/0024-3795(76)90101-4.
* J. R. Weaver, "Centrosymmetric (cross-symmetric) matrices, their basic properties, eigenvalues,
  and eigenvectors", *The American Mathematical Monthly* 92 (1985), 711–717,
  doi:10.1080/00029890.1985.11971719.
* Jordan Bounds, Ellis Edinkrah, *Commuting maps on the Heisenberg algebra*, arXiv:2511.16638
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section Persymmetric

/-- A square matrix `A` indexed by `Fin n` is *persymmetric* if it equals its antitranspose,
i.e., `A j.rev i.rev = A i j` for all `i j : Fin n` (symmetry across the main anti-diagonal). -/
def IsPersymmetric {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  A.antitranspose = A

/-- Definitional characterization of `Matrix.IsPersymmetric`. -/
theorem isPersymmetric_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    A.IsPersymmetric ↔ A.antitranspose = A :=
  Iff.rfl

/-- Entrywise characterization of persymmetric matrices. -/
theorem isPersymmetric_iff {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    A.IsPersymmetric ↔ ∀ i j : Fin n, A j.rev i.rev = A i j := by
  rw [isPersymmetric_def]
  constructor
  · intro h i j
    rw [← antitranspose_apply A i j, h]
  · intro h
    ext i j
    rw [antitranspose_apply]
    exact h i j

/-- Entrywise symmetry of a persymmetric matrix across the anti-diagonal. -/
theorem IsPersymmetric.apply {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsPersymmetric) (i j : Fin n) : A j.rev i.rev = A i j :=
  (isPersymmetric_iff A).mp hA i j

/-- The zero matrix is persymmetric. -/
theorem isPersymmetric_zero {n : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin n) (Fin n) R).IsPersymmetric :=
  antitranspose_zero

/-- The identity matrix is persymmetric. -/
theorem isPersymmetric_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsPersymmetric :=
  antitranspose_one

/-- The sum of two persymmetric matrices is persymmetric. -/
theorem IsPersymmetric.add {n : ℕ} {R : Type*} [Add R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsPersymmetric) (hB : B.IsPersymmetric) : (A + B).IsPersymmetric := by
  rw [isPersymmetric_def, antitranspose_add, hA, hB]

/-- The negation of a persymmetric matrix is persymmetric. -/
theorem IsPersymmetric.neg {n : ℕ} {R : Type*} [Neg R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsPersymmetric) : (-A).IsPersymmetric := by
  rw [isPersymmetric_def, antitranspose_neg, hA]

/-- The difference of two persymmetric matrices is persymmetric. -/
theorem IsPersymmetric.sub {n : ℕ} {R : Type*} [Sub R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsPersymmetric) (hB : B.IsPersymmetric) : (A - B).IsPersymmetric := by
  rw [isPersymmetric_def, antitranspose_sub, hA, hB]

/-- A scalar multiple of a persymmetric matrix is persymmetric. -/
theorem IsPersymmetric.smul {n : ℕ} {R S : Type*} [SMul R S] (c : R)
    {A : Matrix (Fin n) (Fin n) S} (hA : A.IsPersymmetric) : (c • A).IsPersymmetric := by
  rw [isPersymmetric_def, antitranspose_smul, hA]

/-- The transpose of a persymmetric matrix is persymmetric. -/
theorem IsPersymmetric.transpose {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsPersymmetric) : Aᵀ.IsPersymmetric := by
  rw [isPersymmetric_iff]
  intro i j
  simp only [Matrix.transpose_apply]
  exact hA.apply j i

/-- The `R`-submodule of persymmetric `n × n` matrices over a semiring `R`. -/
def persymmetricSubmodule (n : ℕ) (R : Type*) [Semiring R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsPersymmetric}
  zero_mem' := isPersymmetric_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

/-- Membership characterization for `Matrix.persymmetricSubmodule`. -/
@[simp, grind =]
theorem mem_persymmetricSubmodule_iff {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ persymmetricSubmodule n R ↔ A.IsPersymmetric :=
  Iff.rfl

end Persymmetric

section SkewPersymmetric

/-- A square matrix `A` indexed by `Fin n` is *skew-persymmetric* if `A = -A.antitranspose`,
i.e., `A i j = -A j.rev i.rev` for all `i j : Fin n`. -/
def IsSkewPersymmetric {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  A = -A.antitranspose

/-- Definitional characterization of `Matrix.IsSkewPersymmetric`. -/
theorem isSkewPersymmetric_def {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) :
    A.IsSkewPersymmetric ↔ A = -A.antitranspose :=
  Iff.rfl

/-- Entrywise characterization of skew-persymmetric matrices. -/
theorem isSkewPersymmetric_iff {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) :
    A.IsSkewPersymmetric ↔ ∀ i j : Fin n, A i j = -A j.rev i.rev := by
  rw [isSkewPersymmetric_def]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa only [Matrix.neg_apply, antitranspose_apply] using hij
  · intro h
    ext i j
    simp only [Matrix.neg_apply, antitranspose_apply]
    exact h i j

/-- Equivalence between `A = -A.antitranspose` and `A.antitranspose = -A` under involutive
negation. -/
theorem isSkewPersymmetric_iff_antitranspose_eq_neg {n : ℕ} {R : Type*} [InvolutiveNeg R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsSkewPersymmetric ↔ A.antitranspose = -A := by
  rw [isSkewPersymmetric_def]
  constructor
  · intro h
    calc
      A.antitranspose = (-A.antitranspose).antitranspose := congrArg antitranspose h
      _ = -A.antitranspose.antitranspose := antitranspose_neg _
      _ = -A := congrArg Neg.neg (antitranspose_antitranspose A)
  · intro h
    rw [h, neg_neg]

/-- Entrywise skew-symmetry of a skew-persymmetric matrix across the anti-diagonal. -/
theorem IsSkewPersymmetric.apply_eq_neg {n : ℕ} {R : Type*} [Neg R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSkewPersymmetric) (i j : Fin n) :
    A i j = -A j.rev i.rev :=
  (isSkewPersymmetric_iff A).mp hA i j

/-- The zero matrix is skew-persymmetric. -/
theorem isSkewPersymmetric_zero {n : ℕ} {R : Type*} [NegZeroClass R] :
    (0 : Matrix (Fin n) (Fin n) R).IsSkewPersymmetric := by
  rw [isSkewPersymmetric_iff]
  intro i j
  simp

/-- The sum of two skew-persymmetric matrices is skew-persymmetric. -/
theorem IsSkewPersymmetric.add {n : ℕ} {R : Type*} [SubtractionCommMonoid R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSkewPersymmetric) (hB : B.IsSkewPersymmetric) : (A + B).IsSkewPersymmetric := by
  rw [isSkewPersymmetric_iff]
  intro i j
  simp only [Matrix.add_apply, hA.apply_eq_neg i j, hB.apply_eq_neg i j, neg_add]

/-- The negation of a skew-persymmetric matrix is skew-persymmetric. -/
theorem IsSkewPersymmetric.neg {n : ℕ} {R : Type*} [Neg R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSkewPersymmetric) : (-A).IsSkewPersymmetric := by
  rw [isSkewPersymmetric_def, antitranspose_neg]
  exact congrArg Neg.neg hA

/-- The difference of two skew-persymmetric matrices is skew-persymmetric. -/
theorem IsSkewPersymmetric.sub {n : ℕ} {R : Type*} [SubtractionCommMonoid R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSkewPersymmetric) (hB : B.IsSkewPersymmetric) : (A - B).IsSkewPersymmetric := by
  rw [isSkewPersymmetric_iff]
  intro i j
  simp only [Matrix.sub_apply, hA.apply_eq_neg i j, hB.apply_eq_neg i j, sub_eq_add_neg, neg_add]

/-- A scalar multiple of a skew-persymmetric matrix is skew-persymmetric. -/
theorem IsSkewPersymmetric.smul {n : ℕ} {R S : Type*} [Semiring R] [AddCommGroup S] [Module R S]
    (c : R) {A : Matrix (Fin n) (Fin n) S} (hA : A.IsSkewPersymmetric) :
    (c • A).IsSkewPersymmetric := by
  rw [isSkewPersymmetric_def, antitranspose_smul, ← smul_neg]
  exact congrArg (c • ·) hA

/-- The transpose of a skew-persymmetric matrix is skew-persymmetric. -/
theorem IsSkewPersymmetric.transpose {n : ℕ} {R : Type*} [Neg R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSkewPersymmetric) : Aᵀ.IsSkewPersymmetric := by
  rw [isSkewPersymmetric_iff]
  intro i j
  simp only [Matrix.transpose_apply]
  exact hA.apply_eq_neg j i

/-- The `R`-submodule of skew-persymmetric `n × n` matrices over a ring `R`. -/
def skewPersymmetricSubmodule (n : ℕ) (R : Type*) [Ring R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsSkewPersymmetric}
  zero_mem' := isSkewPersymmetric_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

/-- Membership characterization for `Matrix.skewPersymmetricSubmodule`. -/
@[simp, grind =]
theorem mem_skewPersymmetricSubmodule_iff {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ skewPersymmetricSubmodule n R ↔ A.IsSkewPersymmetric :=
  Iff.rfl

end SkewPersymmetric

section AntidiagHollow

/-- A square matrix `A` indexed by `Fin n` is *anti-diagonally hollow* if every entry on its
main anti-diagonal vanishes: `A i i.rev = 0` for all `i : Fin n`. -/
def IsAntidiagHollow {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i : Fin n, A i i.rev = 0

/-- Definitional characterization of `Matrix.IsAntidiagHollow`. -/
theorem isAntidiagHollow_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    A.IsAntidiagHollow ↔ ∀ i : Fin n, A i i.rev = 0 :=
  Iff.rfl

/-- Entrywise characterization of anti-diagonally hollow matrices. -/
theorem isAntidiagHollow_iff {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    A.IsAntidiagHollow ↔ ∀ i : Fin n, A i i.rev = 0 :=
  Iff.rfl

/-- The zero matrix is anti-diagonally hollow. -/
theorem isAntidiagHollow_zero {n : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin n) (Fin n) R).IsAntidiagHollow :=
  fun _ ↦ rfl

/-- The sum of two anti-diagonally hollow matrices is anti-diagonally hollow. -/
theorem IsAntidiagHollow.add {n : ℕ} {R : Type*} [AddZeroClass R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsAntidiagHollow) (hB : B.IsAntidiagHollow) : (A + B).IsAntidiagHollow := by
  intro i
  simp only [Matrix.add_apply, hA i, hB i, add_zero]

/-- The negation of an anti-diagonally hollow matrix is anti-diagonally hollow. -/
theorem IsAntidiagHollow.neg {n : ℕ} {R : Type*} [NegZeroClass R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsAntidiagHollow) : (-A).IsAntidiagHollow := by
  intro i
  simp only [Matrix.neg_apply, hA i, neg_zero]

/-- The difference of two anti-diagonally hollow matrices is anti-diagonally hollow. -/
theorem IsAntidiagHollow.sub {n : ℕ} {R : Type*} [SubNegZeroMonoid R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsAntidiagHollow) (hB : B.IsAntidiagHollow) : (A - B).IsAntidiagHollow := by
  intro i
  simp only [Matrix.sub_apply, hA i, hB i, sub_zero]

/-- A scalar multiple of an anti-diagonally hollow matrix is anti-diagonally hollow. -/
theorem IsAntidiagHollow.smul {n : ℕ} {R S : Type*} [Zero S] [SMulZeroClass R S] (c : R)
    {A : Matrix (Fin n) (Fin n) S} (hA : A.IsAntidiagHollow) : (c • A).IsAntidiagHollow := by
  intro i
  simp only [Matrix.smul_apply, hA i, smul_zero]

/-- The `R`-submodule of anti-diagonally hollow `n × n` matrices over a semiring `R`. -/
def antidiagHollowSubmodule (n : ℕ) (R : Type*) [Semiring R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsAntidiagHollow}
  zero_mem' := isAntidiagHollow_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

/-- Membership characterization for `Matrix.antidiagHollowSubmodule`. -/
@[simp, grind =]
theorem mem_antidiagHollowSubmodule_iff {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ antidiagHollowSubmodule n R ↔ A.IsAntidiagHollow :=
  Iff.rfl

/-- Every skew-persymmetric matrix over an additive group with no `2`-torsion is anti-diagonally
hollow. -/
theorem IsSkewPersymmetric.isAntidiagHollow_of_two_nsmul {n : ℕ} {R : Type*} [AddGroup R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSkewPersymmetric)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) : A.IsAntidiagHollow := by
  intro i
  have h := hA.apply_eq_neg i i.rev
  rw [Fin.rev_rev] at h
  refine h2 (A i i.rev) ?_
  calc
    (2 : ℕ) • A i i.rev = A i i.rev + A i i.rev := two_nsmul _
    _ = A i i.rev + -A i i.rev := congrArg (A i i.rev + ·) h
    _ = 0 := add_neg_cancel _

/-- Every skew-persymmetric matrix over a characteristic-zero domain is anti-diagonally hollow. -/
theorem IsSkewPersymmetric.isAntidiagHollow {n : ℕ} {R : Type*} [Ring R] [NoZeroDivisors R]
    [CharZero R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSkewPersymmetric) :
    A.IsAntidiagHollow := by
  refine hA.isAntidiagHollow_of_two_nsmul fun x hx ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero] at hx
  exact hx.resolve_left two_ne_zero

/-- Over a characteristic-zero domain, the submodule of skew-persymmetric matrices is contained in
the submodule of anti-diagonally hollow matrices. -/
theorem skewPersymmetricSubmodule_le_antidiagHollowSubmodule (n : ℕ) (R : Type*)
    [Ring R] [NoZeroDivisors R] [CharZero R] :
    skewPersymmetricSubmodule n R ≤ antidiagHollowSubmodule n R :=
  fun A hA ↦ ((mem_skewPersymmetricSubmodule_iff A).mp hA).isAntidiagHollow

end AntidiagHollow

end Matrix

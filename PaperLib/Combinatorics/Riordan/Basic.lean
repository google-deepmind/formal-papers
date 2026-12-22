module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.LinearAlgebra.Matrix.Block

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Riordan Arrays and the Riordan Group

This module develops the algebraic theory of infinite lower-triangular matrices over semirings, the
formal power-series shift operator, proper Riordan arrays `(g, f)` over arbitrary commutative
rings, the Fundamental Theorem of Riordan Arrays (FTRA), the Riordan group structure, and canonical
combinatorial examples including Pascal's triangle, Raney $m$-Fuss–Catalan arrays, and the Catalan
triangle.

## Main declarations

- **Infinite lower-triangular matrices (`Matrix`)**: `Matrix.ltMul`, `Matrix.ltMulVec`,
  `Matrix.leadPrincipal`, `Matrix.IsLowerTriangular.ltMul`, `Matrix.IsLowerTriangular.ltMul_assoc`,
  `Matrix.IsLowerTriangular.one_ltMul`, `Matrix.IsLowerTriangular.ltMul_one`,
  `Matrix.IsLowerTriangular.ltMulVec_one`, `Matrix.IsLowerTriangular.ltMulVec_ltMul`,
  `Matrix.IsLowerTriangular.leadPrincipal_ltMul`, `Matrix.leadPrincipal_one`,
  `Matrix.IsLowerTriangular.leadPrincipal_isLowerTriangular`.
- **Power series shift (`PowerSeries`)**: `PowerSeries.shift`, `PowerSeries.coeff_shift`,
  `PowerSeries.X_mul_shift_add_C`, `PowerSeries.X_mul_shift_of_constantCoeff_zero`,
  `PowerSeries.shift_X_mul`, `PowerSeries.shift_mul_of_constantCoeff_zero`,
  `PowerSeries.isUnit_shift_iff`, `PowerSeries.map_shift`.
- **Riordan arrays and the Riordan group (`Combinatorics`)**: `Combinatorics.RiordanArray`,
  `Combinatorics.RiordanArray.IsNormalized`, `Combinatorics.RiordanArray.hasSubst_f`,
  `Combinatorics.RiordanArray.isUnit_g`, `Combinatorics.RiordanArray.isUnit_shift_f`,
  `Combinatorics.RiordanArray.entry`, `Combinatorics.RiordanArray.toMatrix`,
  `Combinatorics.RiordanArray.leadPrincipal`, `Combinatorics.RiordanArray.toMatrix_injective`,
  `Combinatorics.RiordanArray.ltMulVec_toMatrix`, `Combinatorics.RiordanArray.mk_ltMulVec_toMatrix`,
  `Combinatorics.RiordanArray.instGroup`, `Combinatorics.RiordanArray.toMatrix_one`,
  `Combinatorics.RiordanArray.toMatrix_mul`, `Combinatorics.RiordanArray.inv_f`,
  `Combinatorics.RiordanArray.inv_g`, `Combinatorics.RiordanArray.toMatrix_mul_inv`,
  `Combinatorics.RiordanArray.toMatrix_inv_mul`, `Combinatorics.RiordanArray.isNormalized_one`,
  `Combinatorics.RiordanArray.IsNormalized.mul`, `Combinatorics.RiordanArray.IsNormalized.inv`.
- **Canonical examples and witnesses (`Combinatorics`)**: `Combinatorics.invOneSubX`,
  `Combinatorics.RiordanArray.pascal`, `Combinatorics.RiordanArray.pascal_entry`,
  `Combinatorics.RiordanArray.inv_pascal_g`, `Combinatorics.RiordanArray.inv_pascal_f`,
  `Combinatorics.RiordanArray.inv_pascal_entry`, `Combinatorics.RiordanArray.fussCatalan`,
  `Combinatorics.RiordanArray.fussCatalan_entry`, `Combinatorics.RiordanArray.catalan`,
  `Combinatorics.RiordanArray.pascal_int_four_two`,
  `Combinatorics.RiordanArray.exists_mul_ne_mul_int`.

## References

* Tian-Xiao He, *The Vertical Recursive Relation of Riordan Arrays and Their Matrix
  Representation*, arXiv:2206.12898 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Infinite Lower-Triangular Matrix Algebra -/

namespace Matrix

section LtMul

variable {R : Type*}

/-- Lower-triangular product `A.ltMul B` of `ℕ × ℕ` matrices over `R`, with `(i, k)`-entry
`∑ j ∈ Finset.range (i + 1), A i j * B j k`. When `A` and `B` are lower triangular, this is the
ordinary infinite matrix product. -/
def ltMul [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i k ↦ ∑ j ∈ Finset.range (i + 1), A i j * B j k

/-- Unfolding formula for `Matrix.ltMul`. -/
theorem ltMul_def [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) :
    A.ltMul B = Matrix.of fun i k ↦ ∑ j ∈ Finset.range (i + 1), A i j * B j k :=
  rfl

/-- Entry evaluation for `Matrix.ltMul`. -/
@[simp, grind =]
theorem ltMul_apply [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) (i k : ℕ) :
    (A.ltMul B) i k = ∑ j ∈ Finset.range (i + 1), A i j * B j k :=
  rfl

/-- Lower-triangular matrix-vector product `A.ltMulVec u`, sending `i` to
`∑ k ∈ Finset.range (i + 1), A i k * u k`. -/
def ltMulVec [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) (u : ℕ → R) : ℕ → R :=
  fun i ↦ ∑ k ∈ Finset.range (i + 1), A i k * u k

/-- Unfolding formula for `Matrix.ltMulVec`. -/
theorem ltMulVec_def [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) (u : ℕ → R) :
    A.ltMulVec u = fun i ↦ ∑ k ∈ Finset.range (i + 1), A i k * u k :=
  rfl

/-- Entry evaluation for `Matrix.ltMulVec`. -/
@[simp, grind =]
theorem ltMulVec_apply [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) (u : ℕ → R) (i : ℕ) :
    A.ltMulVec u i = ∑ k ∈ Finset.range (i + 1), A i k * u k :=
  rfl

/-- The `(n + 1) × (n + 1)` leading principal submatrix of an `ℕ × ℕ` matrix `A`. -/
def leadPrincipal (A : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  A.submatrix Fin.val Fin.val

/-- Unfolding formula for `Matrix.leadPrincipal`. -/
theorem leadPrincipal_def (A : Matrix ℕ ℕ R) (n : ℕ) :
    A.leadPrincipal n = A.submatrix Fin.val Fin.val :=
  rfl

/-- Entry evaluation for `Matrix.leadPrincipal`. -/
@[simp, grind =]
theorem leadPrincipal_apply (A : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin (n + 1)) :
    A.leadPrincipal n i j = A i.val j.val :=
  rfl

/-- The `(n + 1) × (n + 1)` leading principal submatrix of the `ℕ × ℕ` identity matrix is `1`. -/
@[simp]
theorem leadPrincipal_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix ℕ ℕ R).leadPrincipal n = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

private lemma sum_range_lt_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {B : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular) {i j : ℕ} (hji : j ≤ i) (v : ℕ → R) :
    ∑ k ∈ Finset.range (i + 1), B j k * v k = ∑ k ∈ Finset.range (j + 1), B j k * v k := by
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hji))
  · simp only [Finset.mem_range, not_lt] at hk2
    have hjk : OrderDual.toDual k < OrderDual.toDual j :=
      OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_le hk2)
    rw [hB hjk, zero_mul]

namespace IsLowerTriangular

/-- If `B` is lower triangular, then `A.ltMul B` is lower triangular. -/
theorem ltMul [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular) :
    (A.ltMul B).IsLowerTriangular := by
  intro i k hik
  rw [ltMul_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : OrderDual.toDual k < OrderDual.toDual j :=
    OrderDual.toDual_lt_toDual.mpr
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (OrderDual.toDual_lt_toDual.mp hik))
  rw [hB hjk, mul_zero]

/-- If `B` is lower triangular, then `ltMul` is associative: `(A.ltMul B).ltMul C = A.ltMul
(B.ltMul C)`. -/
theorem ltMul_assoc [Semiring R] {A B C : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular) :
    (A.ltMul B).ltMul C = A.ltMul (B.ltMul C) := by
  ext i l
  simp only [ltMul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum, sum_range_lt_of_isLowerTriangular hB
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- The `ℕ × ℕ` identity matrix is a left identity for `Matrix.ltMul`. -/
@[simp]
theorem one_ltMul [NonAssocSemiring R] (A : Matrix ℕ ℕ R) :
    (1 : Matrix ℕ ℕ R).ltMul A = A := by
  ext i k
  rw [ltMul_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))

/-- A lower-triangular `ℕ × ℕ` matrix has `1` as a right identity for `Matrix.ltMul`. -/
theorem ltMul_one [NonAssocSemiring R] {A : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) :
    A.ltMul 1 = A := by
  ext i k
  rw [ltMul_apply]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)))
  · have hik : OrderDual.toDual k < OrderDual.toDual i :=
      OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_not_ge hki)
    rw [hA hik, Finset.sum_eq_zero]
    intro j hj
    have hjk : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_of_not_ge hki))
    simp [hjk]

/-- The `ℕ × ℕ` identity matrix acts as the identity on sequences via `Matrix.ltMulVec`. -/
@[simp]
theorem ltMulVec_one [NonAssocSemiring R] (u : ℕ → R) :
    (1 : Matrix ℕ ℕ R).ltMulVec u = u := by
  ext i
  rw [ltMulVec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))

/-- Compatibility of `Matrix.ltMulVec` with `Matrix.ltMul` when the right factor is lower
triangular: `(A.ltMul B).ltMulVec u = A.ltMulVec (B.ltMulVec u)`. -/
theorem ltMulVec_ltMul [Semiring R] {A B : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular)
    (u : ℕ → R) : (A.ltMul B).ltMulVec u = A.ltMulVec (B.ltMulVec u) := by
  ext i
  simp only [ltMulVec_apply, ltMul_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.mul_sum, sum_range_lt_of_isLowerTriangular hB
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- When `A` is lower triangular, passing to `(n + 1) × (n + 1)` leading principal submatrices
is multiplicative for `Matrix.ltMul`. -/
theorem leadPrincipal_ltMul [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (n : ℕ) :
    (A.ltMul B).leadPrincipal n = A.leadPrincipal n * B.leadPrincipal n := by
  ext i k
  rw [leadPrincipal_apply, ltMul_apply, Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
  have hfin :
      ∑ j ∈ Finset.range (n + 1),
        (if h : j < n + 1 then (A.leadPrincipal n) i ⟨j, h⟩ * (B.leadPrincipal n) ⟨j, h⟩ k else 0) =
      ∑ j ∈ Finset.range (n + 1), A i.val j * B j k.val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  rw [hfin]
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j _ hj2 ↦ ?_
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) i.isLt)
  · simp only [Finset.mem_range, not_lt] at hj2
    have hij : OrderDual.toDual j < OrderDual.toDual i.val :=
      OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_le hj2)
    rw [hA hij, zero_mul]

/-- Leading principal submatrices of a lower-triangular `ℕ × ℕ` matrix are lower triangular. -/
theorem leadPrincipal_isLowerTriangular [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (n : ℕ) : (A.leadPrincipal n).IsLowerTriangular :=
  fun _ _ hij ↦ hA hij

end IsLowerTriangular

end LtMul

end Matrix

/-! ### 2. Formal Power Series Shift -/

namespace PowerSeries

section Shift

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- Shift operator on formal power series, sending `φ = ∑ n, aₙ Xⁿ` to
`∑ n, aₙ₊₁ Xⁿ = (φ - φ(0)) / X`. -/
noncomputable def shift (φ : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff (n + 1) φ

/-- Unfolding formula for `PowerSeries.shift`. -/
theorem shift_def (φ : R⟦X⟧) : shift φ = mk fun n ↦ coeff (n + 1) φ :=
  rfl

/-- Coefficient evaluation for `PowerSeries.shift`. -/
@[simp, grind =]
theorem coeff_shift (φ : R⟦X⟧) (n : ℕ) : coeff n (shift φ) = coeff (n + 1) φ :=
  coeff_mk n _

/-- `PowerSeries.shift` is additive. -/
@[simp]
theorem shift_add (φ ψ : R⟦X⟧) : shift (φ + ψ) = shift φ + shift ψ := by
  ext n; simp

/-- `PowerSeries.shift` commutes with scalar multiplication. -/
@[simp]
theorem shift_smul {S : Type*} [Semiring S] [Module S R] (a : S) (φ : R⟦X⟧) :
    shift (a • φ) = a • shift φ := by
  ext n; simp

/-- Shifting the indeterminate `X` gives `1`. -/
@[simp]
theorem shift_X : shift (X : R⟦X⟧) = 1 := by
  ext n; simp [coeff_X]

/-- Shifting a constant power series gives `0`. -/
@[simp]
theorem shift_C (a : R) : shift (C a) = 0 := by
  ext n; simp

/-- Shifting `1` gives `0`. -/
@[simp]
theorem shift_one : shift (1 : R⟦X⟧) = 0 := by
  ext n; simp

/-- Shifting `0` gives `0`. -/
@[simp]
theorem shift_zero : shift (0 : R⟦X⟧) = 0 := by
  ext n; simp

/-- Splitting a power series at its constant term via `PowerSeries.shift`:
`X * shift φ + C (constantCoeff φ) = φ`. -/
theorem X_mul_shift_add_C (φ : R⟦X⟧) : X * shift φ + C (constantCoeff φ) = φ :=
  (eq_X_mul_shift_add_const φ).symm

/-- When `constantCoeff φ = 0`, `X * shift φ = φ`. -/
theorem X_mul_shift_of_constantCoeff_zero {φ : R⟦X⟧} (h : constantCoeff φ = 0) :
    X * shift φ = φ := by
  conv_rhs => rw [← X_mul_shift_add_C φ, h, map_zero, add_zero]

/-- Left multiplication by `X` cancels under `PowerSeries.shift`. -/
@[simp]
theorem shift_X_mul (φ : R⟦X⟧) : shift (X * φ) = φ := by
  ext n; simp

/-- When `constantCoeff φ = 0`, `shift (φ * ψ) = shift φ * ψ`. -/
theorem shift_mul_of_constantCoeff_zero {φ : R⟦X⟧} (h : constantCoeff φ = 0) (ψ : R⟦X⟧) :
    shift (φ * ψ) = shift φ * ψ := by
  calc
    shift (φ * ψ) = shift ((X * shift φ) * ψ) := by rw [X_mul_shift_of_constantCoeff_zero h]
    _ = shift (X * (shift φ * ψ)) := by rw [mul_assoc]
    _ = shift φ * ψ := shift_X_mul _

/-- Applying a ring homomorphism to coefficients commutes with `PowerSeries.shift`. -/
@[simp]
theorem map_shift {S : Type*} [Semiring S] (f : R →+* S) (φ : R⟦X⟧) :
    (φ.map f).shift = φ.shift.map f := by
  ext n; simp

end Semiring

section Ring

variable [Ring R]

/-- `PowerSeries.shift` preserves negation. -/
@[simp]
theorem shift_neg (φ : R⟦X⟧) : shift (-φ) = -shift φ := by
  ext n; simp

/-- `PowerSeries.shift` preserves subtraction. -/
@[simp]
theorem shift_sub (φ ψ : R⟦X⟧) : shift (φ - ψ) = shift φ - shift ψ := by
  ext n; simp

/-- Over any ring, `shift φ` is a unit in `R⟦X⟧` if and only if the linear coefficient
`coeff 1 φ` is a unit in `R`. -/
theorem isUnit_shift_iff (φ : R⟦X⟧) : IsUnit (shift φ) ↔ IsUnit (coeff 1 φ) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_shift]

end Ring

end Shift

end PowerSeries

/-! ### 3. Proper Riordan Arrays and the Riordan Group -/

namespace Combinatorics

open scoped PowerSeries

/-- A proper Riordan array `(g, f)` over a commutative ring `R`, where `g ∈ R⟦X⟧` has unit
constant coefficient, `f ∈ R⟦X⟧` has zero constant coefficient, and `[X¹] f` is a unit in `R`. -/
@[ext]
structure RiordanArray (R : Type*) [CommRing R] where
  /-- Column-`0` generating series `g`. -/
  g : R⟦X⟧
  /-- Multiplier generating series `f` with `f(0) = 0`. -/
  f : R⟦X⟧
  /-- Invertibility of the constant coefficient `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (PowerSeries.constantCoeff g)
  /-- Vanishing of the constant coefficient `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of the linear coefficient `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

namespace RiordanArray

section Basic

variable {R : Type*} [CommRing R]

/-- A Riordan array `D = (g, f)` is normalized when `g(0) = 1`. -/
def IsNormalized (D : RiordanArray R) : Prop :=
  PowerSeries.constantCoeff D.g = 1

/-- Definitional unfolding of `Combinatorics.RiordanArray.IsNormalized`. -/
theorem isNormalized_def (D : RiordanArray R) :
    D.IsNormalized = (PowerSeries.constantCoeff D.g = 1) :=
  rfl

/-- Characterization of `Combinatorics.RiordanArray.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {D : RiordanArray R} :
    D.IsNormalized ↔ PowerSeries.constantCoeff D.g = 1 :=
  Iff.rfl

/-- Because `D.f` has zero constant term, it may be substituted into arbitrary power series. -/
theorem hasSubst_f (D : RiordanArray R) : PowerSeries.HasSubst D.f :=
  .of_constantCoeff_zero' D.constantCoeff_f

/-- The column-`0` series `D.g` of a proper Riordan array is a unit in `R⟦X⟧`. -/
theorem isUnit_g (D : RiordanArray R) : IsUnit D.g :=
  PowerSeries.isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_g

/-- The shifted multiplier series `PowerSeries.shift D.f` is a unit in `R⟦X⟧`. -/
theorem isUnit_shift_f (D : RiordanArray R) : IsUnit (PowerSeries.shift D.f) :=
  (PowerSeries.isUnit_shift_iff D.f).mpr D.isUnit_coeff_one_f

/-- The `(n, k)`-entry `D_{n, k} = [Xⁿ](D.g * D.f ^ k)` of a Riordan array. -/
noncomputable def entry (D : RiordanArray R) (n k : ℕ) : R :=
  PowerSeries.coeff n (D.g * D.f ^ k)

/-- Unfolding formula for `Combinatorics.RiordanArray.entry`. -/
theorem entry_def (D : RiordanArray R) (n k : ℕ) :
    D.entry n k = PowerSeries.coeff n (D.g * D.f ^ k) :=
  rfl

/-- The infinite `ℕ × ℕ` matrix representation `Matrix.of D.entry` of a Riordan array `D`. -/
noncomputable def toMatrix (D : RiordanArray R) : Matrix ℕ ℕ R :=
  Matrix.of D.entry

/-- Unfolding formula for `Combinatorics.RiordanArray.toMatrix`. -/
theorem toMatrix_def (D : RiordanArray R) : D.toMatrix = Matrix.of D.entry :=
  rfl

/-- Entry evaluation for `Combinatorics.RiordanArray.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply (D : RiordanArray R) (n k : ℕ) : D.toMatrix n k = D.entry n k :=
  rfl

/-- The `(n + 1) × (n + 1)` leading principal submatrix of a Riordan array `D`. -/
noncomputable def leadPrincipal (D : RiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  D.toMatrix.leadPrincipal n

/-- Unfolding formula for `Combinatorics.RiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (D : RiordanArray R) (n : ℕ) :
    D.leadPrincipal n = D.toMatrix.leadPrincipal n :=
  rfl

/-- Entry evaluation for `Combinatorics.RiordanArray.leadPrincipal`. -/
@[simp, grind =]
theorem leadPrincipal_apply (D : RiordanArray R) (n : ℕ) (i j : Fin (n + 1)) :
    D.leadPrincipal n i j = D.entry i.val j.val :=
  rfl

/-- Entries strictly above the main diagonal of a Riordan array vanish: `D.entry n k = 0`
whenever `n < k`. -/
theorem entry_eq_zero_of_lt (D : RiordanArray R) {n k : ℕ} (h : n < k) :
    D.entry n k = 0 := by
  rw [entry_def]
  refine PowerSeries.coeff_mul_of_lt_order ?_
  exact lt_of_lt_of_le (Nat.cast_lt.mpr h)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k D.constantCoeff_f)

/-- The infinite matrix `D.toMatrix` of a Riordan array is lower triangular. -/
theorem isLowerTriangular_toMatrix (D : RiordanArray R) : D.toMatrix.IsLowerTriangular :=
  fun _ _ hij ↦ D.entry_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

/-- The `n`-th diagonal entry of `D = (g, f)` equals `g(0) * ([X¹] f) ^ n`. -/
@[simp]
theorem entry_diag (D : RiordanArray R) (n : ℕ) :
    D.entry n n = PowerSeries.constantCoeff D.g * PowerSeries.coeff 1 D.f ^ n := by
  rw [entry_def]
  conv_lhs => rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f]
  have hmul :
      D.g * (PowerSeries.X * PowerSeries.shift D.f) ^ n =
        PowerSeries.X ^ n * (D.g * PowerSeries.shift D.f ^ n) := by
    rw [mul_pow]; ring
  have hsf : PowerSeries.constantCoeff (PowerSeries.shift D.f) = PowerSeries.coeff 1 D.f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift]
  rw [hmul, PowerSeries.coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, map_pow, hsf]

/-- Every diagonal entry of a proper Riordan array is a unit in `R`. -/
theorem isUnit_entry_diag (D : RiordanArray R) (n : ℕ) : IsUnit (D.entry n n) := by
  rw [D.entry_diag n]
  exact D.isUnit_constantCoeff_g.mul (D.isUnit_coeff_one_f.pow n)

/-- A proper Riordan array is uniquely determined by its infinite matrix representation. -/
theorem toMatrix_injective : Function.Injective (RiordanArray.toMatrix (R := R)) := by
  intro D₁ D₂ h
  have hg : D₁.g = D₂.g := by
    ext n
    have h0 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) h
    simpa [toMatrix_apply, entry_def] using h0
  have hgf : D₁.g * D₁.f = D₂.g * D₂.f := by
    ext n
    have h1 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1) h
    simpa [toMatrix_apply, entry_def] using h1
  have hf : D₁.f = D₂.f := by
    rw [hg] at hgf
    exact D₂.isUnit_g.mul_left_cancel hgf
  exact RiordanArray.ext hg hf

/-! #### Fundamental Theorem of Riordan Arrays (FTRA) -/

/-- Entrywise Fundamental Theorem of Riordan Arrays: for any `D = (g, f)` and `h ∈ R⟦X⟧`,
`∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k h = coeff n (D.g * h.subst D.f)`. -/
theorem ltMulVec_toMatrix_apply (D : RiordanArray R) (h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * PowerSeries.coeff k h =
      PowerSeries.coeff n (D.g * h.subst D.f) := by
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ m ≤ n,
      PowerSeries.coeff m (h.subst D.f) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k h * PowerSeries.coeff m (D.f ^ k) := by
    intro m hm
    rw [PowerSeries.coeff_subst_eq_sum_range h D.constantCoeff_f m]
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))
    · simp only [Finset.mem_range, not_lt] at hk2
      have hord : (m : ℕ∞) < (D.f ^ k).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk2))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k D.constantCoeff_f)
      rw [PowerSeries.coeff_of_lt_order m hord, smul_zero]
  have hcalc :
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 D.g * PowerSeries.coeff p.2 (h.subst D.f) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 D.g *
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k h * PowerSeries.coeff p.2 (D.f ^ k) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hsub p.2 hp2]
  rw [hcalc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [entry_def, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Matrix-vector Fundamental Theorem of Riordan Arrays: applying `D.toMatrix.ltMulVec` to the
coefficient sequence of `h ∈ R⟦X⟧` produces the coefficient sequence of `D.g * h.subst D.f`. -/
theorem ltMulVec_toMatrix (D : RiordanArray R) (h : R⟦X⟧) :
    D.toMatrix.ltMulVec (fun k ↦ PowerSeries.coeff k h) =
      fun n ↦ PowerSeries.coeff n (D.g * h.subst D.f) := by
  ext n
  simpa [Matrix.ltMulVec_apply] using D.ltMulVec_toMatrix_apply h n

/-- Generating-function form of the Fundamental Theorem of Riordan Arrays:
`PowerSeries.mk (D.toMatrix.ltMulVec (fun k ↦ PowerSeries.coeff k h)) = D.g * h.subst D.f`. -/
theorem mk_ltMulVec_toMatrix (D : RiordanArray R) (h : R⟦X⟧) :
    PowerSeries.mk (D.toMatrix.ltMulVec (fun k ↦ PowerSeries.coeff k h)) = D.g * h.subst D.f := by
  rw [D.ltMulVec_toMatrix h]
  ext n
  simp

end Basic

/-! #### Riordan Group Structure -/

section Group

variable {R : Type*} [CommRing R]

private theorem constantCoeff_subst_eq {φ ψ : R⟦X⟧} (hψ : PowerSeries.constantCoeff ψ = 0) :
    PowerSeries.constantCoeff (φ.subst ψ) = PowerSeries.constantCoeff φ := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hψ φ
  simpa [PowerSeries.constantCoeff_eq] using h

/-- For a proper Riordan array `D = (g, f)`, the constant coefficient of `g(f^{\langle -1
\rangle})` is `g(0)`, hence a unit in `R`. -/
theorem isUnit_constantCoeff_g_subst_inv (D : RiordanArray R) :
    IsUnit (PowerSeries.constantCoeff
      (D.g.subst (D.f.substInvOfIsUnit D.isUnit_coeff_one_f))) := by
  rw [constantCoeff_subst_eq (PowerSeries.constantCoeff_substInvOfIsUnit D.f _)]
  exact D.isUnit_constantCoeff_g

/-- Identity element `(1, X)` of the Riordan group `Combinatorics.RiordanArray R`. -/
noncomputable instance instOne : One (RiordanArray R) where
  one :=
    { g := 1
      f := PowerSeries.X
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := PowerSeries.constantCoeff_X
      isUnit_coeff_one_f := by simp }

/-- Inhabited instance on `Combinatorics.RiordanArray R`, given by the identity array `(1, X)`. -/
noncomputable instance instInhabited : Inhabited (RiordanArray R) := ⟨1⟩

/-- First generating series of the identity Riordan array `1`. -/
@[simp]
theorem one_g : (1 : RiordanArray R).g = 1 := rfl

/-- Second generating series of the identity Riordan array `1`. -/
@[simp]
theorem one_f : (1 : RiordanArray R).f = PowerSeries.X := rfl

/-- The infinite matrix of the identity Riordan array `1` is the identity matrix `1`. -/
@[simp]
theorem toMatrix_one : (1 : RiordanArray R).toMatrix = 1 := by
  ext i j
  simp [toMatrix_apply, entry_def, Matrix.one_apply]

/-- Multiplication `(g₁, f₁) * (g₂, f₂) = (g₁ · g₂(f₁), f₂(f₁))` on `Combinatorics.RiordanArray R`.
-/
noncomputable instance instMul : Mul (RiordanArray R) where
  mul D₁ D₂ :=
    { g := D₁.g * D₂.g.subst D₁.f
      f := D₂.f.subst D₁.f
      isUnit_constantCoeff_g := by
        rw [map_mul, constantCoeff_subst_eq D₁.constantCoeff_f]
        exact D₁.isUnit_constantCoeff_g.mul D₂.isUnit_constantCoeff_g
      constantCoeff_f :=
        PowerSeries.constantCoeff_subst_eq_zero D₁.constantCoeff_f D₂.f D₂.constantCoeff_f
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_one_subst D₁.constantCoeff_f D₂.f, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact D₂.isUnit_coeff_one_f.mul D₁.isUnit_coeff_one_f }

/-- First generating series of a Riordan group product `D₁ * D₂`. -/
@[simp]
theorem mul_g (D₁ D₂ : RiordanArray R) : (D₁ * D₂).g = D₁.g * D₂.g.subst D₁.f := rfl

/-- Second generating series of a Riordan group product `D₁ * D₂`. -/
@[simp]
theorem mul_f (D₁ D₂ : RiordanArray R) : (D₁ * D₂).f = D₂.f.subst D₁.f := rfl

/-- Riordan group multiplication corresponds to `Matrix.ltMul` on infinite matrix
representations: `(D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix`. -/
@[simp]
theorem toMatrix_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix := by
  ext n k
  rw [Matrix.ltMul_apply]
  simp only [toMatrix_apply]
  have hf := D₁.ltMulVec_toMatrix_apply (D₂.g * D₂.f ^ k) n
  simp only [entry_def] at hf ⊢
  rw [hf, PowerSeries.subst_mul D₁.hasSubst_f, PowerSeries.subst_pow D₁.hasSubst_f,
    mul_g, mul_f, mul_assoc]

/-- Group inverse `(g, f)⁻¹ = (g(f^{\langle -1 \rangle})⁻¹, f^{\langle -1 \rangle})` on
`Combinatorics.RiordanArray R`. -/
noncomputable instance instInv : Inv (RiordanArray R) where
  inv D :=
    { g := PowerSeries.invOfUnit (D.g.subst (D.f.substInvOfIsUnit D.isUnit_coeff_one_f))
        D.isUnit_constantCoeff_g_subst_inv.unit
      f := D.f.substInvOfIsUnit D.isUnit_coeff_one_f
      isUnit_constantCoeff_g := by
        rw [PowerSeries.constantCoeff_invOfUnit]
        exact Units.isUnit _
      constantCoeff_f := PowerSeries.constantCoeff_substInvOfIsUnit _ _
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_one_substInvOfIsUnit]
        exact Units.isUnit _ }

/-- Second generating series of the Riordan group inverse `D⁻¹`. -/
@[simp]
theorem inv_f (D : RiordanArray R) :
    (D⁻¹).f = D.f.substInvOfIsUnit D.isUnit_coeff_one_f := rfl

/-- First generating series of the Riordan group inverse `D⁻¹`. -/
theorem inv_g (D : RiordanArray R) :
    (D⁻¹).g = PowerSeries.invOfUnit (D.g.subst (D⁻¹).f)
      (D.isUnit_constantCoeff_g_subst_inv).unit :=
  rfl

/-- Inverse identity for the first generating series: `(D⁻¹).g * D.g.subst (D⁻¹).f = 1`. -/
theorem inv_g_mul_subst_inv (D : RiordanArray R) :
    (D⁻¹).g * D.g.subst (D⁻¹).f = 1 :=
  PowerSeries.invOfUnit_mul _ _ (IsUnit.unit_spec _).symm

/-- The Riordan group structure on proper Riordan arrays over a commutative ring `R`, with
identity `(1, X)`, multiplication `(g₁, f₁) * (g₂, f₂) = (g₁ · g₂(f₁), f₂(f₁))`, and inverse
`(g, f)⁻¹ = (g(f^{\langle -1 \rangle})⁻¹, f^{\langle -1 \rangle})`. -/
noncomputable instance instGroup : Group (RiordanArray R) where
  one_mul D := by
    ext : 1
    · simp [PowerSeries.X_subst]
    · simp [PowerSeries.X_subst]
  mul_one D := by
    ext : 1
    · rw [mul_g, one_g, ← PowerSeries.coe_substAlgHom D.hasSubst_f, map_one, mul_one]
    · rw [mul_f, one_f, PowerSeries.subst_X D.hasSubst_f]
  mul_assoc D₁ D₂ D₃ := by
    ext : 1
    · simp only [mul_g, mul_f]
      rw [PowerSeries.subst_mul D₁.hasSubst_f,
        PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f D₃.g, mul_assoc]
    · simp only [mul_f]
      rw [PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f D₃.f]
  inv_mul_cancel D := by
    ext : 1
    · rw [mul_g, inv_g_mul_subst_inv, one_g]
    · rw [mul_f, inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
        D.isUnit_coeff_one_f, one_f]

/-- Matrix inverse identity on the right: `D.toMatrix.ltMul (D⁻¹).toMatrix = 1`. -/
theorem toMatrix_mul_inv (D : RiordanArray R) :
    D.toMatrix.ltMul (D⁻¹).toMatrix = 1 := by
  rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- Matrix inverse identity on the left: `(D⁻¹).toMatrix.ltMul D.toMatrix = 1`. -/
theorem toMatrix_inv_mul (D : RiordanArray R) :
    (D⁻¹).toMatrix.ltMul D.toMatrix = 1 := by
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `1 : RiordanArray R` is `1`. -/
@[simp]
theorem leadPrincipal_one (n : ℕ) : (1 : RiordanArray R).leadPrincipal n = 1 := by
  rw [leadPrincipal_def, toMatrix_one, Matrix.leadPrincipal_one]

/-- Passing to `(n + 1) × (n + 1)` leading principal submatrices is multiplicative on
`RiordanArray R`. -/
@[simp]
theorem leadPrincipal_mul (D₁ D₂ : RiordanArray R) (n : ℕ) :
    (D₁ * D₂).leadPrincipal n = D₁.leadPrincipal n * D₂.leadPrincipal n := by
  rw [leadPrincipal_def, toMatrix_mul,
    D₁.isLowerTriangular_toMatrix.leadPrincipal_ltMul n]
  rfl

/-- Every leading principal submatrix of a Riordan array is lower triangular. -/
theorem leadPrincipal_isLowerTriangular (D : RiordanArray R) (n : ℕ) :
    (D.leadPrincipal n).IsLowerTriangular :=
  D.isLowerTriangular_toMatrix.leadPrincipal_isLowerTriangular n

/-- The identity Riordan array `1` is normalized. -/
theorem isNormalized_one : (1 : RiordanArray R).IsNormalized := by
  rw [isNormalized_iff, one_g, PowerSeries.constantCoeff_one]

/-- Normalized Riordan arrays are closed under multiplication. -/
theorem IsNormalized.mul {D₁ D₂ : RiordanArray R}
    (h₁ : D₁.IsNormalized) (h₂ : D₂.IsNormalized) : (D₁ * D₂).IsNormalized := by
  rw [isNormalized_iff, mul_g, map_mul, constantCoeff_subst_eq D₁.constantCoeff_f,
    isNormalized_iff.mp h₁, isNormalized_iff.mp h₂, mul_one]

/-- Normalized Riordan arrays are closed under inversion. -/
theorem IsNormalized.inv {D : RiordanArray R} (h : D.IsNormalized) : (D⁻¹).IsNormalized := by
  have h1 : PowerSeries.constantCoeff ((D⁻¹).g * D.g.subst (D⁻¹).f) = 1 := by
    rw [inv_g_mul_subst_inv, map_one]
  rw [map_mul, constantCoeff_subst_eq (D⁻¹).constantCoeff_f, isNormalized_iff.mp h, mul_one] at h1
  rwa [isNormalized_iff]

end Group

end RiordanArray

/-! ### 4. Canonical Examples and Non-Vacuity Witnesses -/

section Examples

/-- The formal geometric series `(1 - X)⁻¹ = ∑ n, Xⁿ` in `R⟦X⟧`. -/
def invOneSubX (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun _ ↦ 1

/-- Unfolding formula for `Combinatorics.invOneSubX`. -/
theorem invOneSubX_def (R : Type*) [CommRing R] :
    invOneSubX R = PowerSeries.mk fun _ ↦ 1 :=
  rfl

/-- Every coefficient of `Combinatorics.invOneSubX R` is `1`. -/
@[simp, grind =]
theorem coeff_invOneSubX (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (invOneSubX R) = 1 :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `Combinatorics.invOneSubX R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_invOneSubX (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (invOneSubX R) = 1 :=
  rfl

/-- Multiplicative inverse identity `(1 - X) * invOneSubX R = 1`. -/
@[simp]
theorem one_sub_X_mul_invOneSubX (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * invOneSubX R = 1 := by
  rw [invOneSubX_def, mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one R

/-- Multiplicative inverse identity `invOneSubX R * (1 - X) = 1`. -/
@[simp]
theorem invOneSubX_mul_one_sub_X (R : Type*) [CommRing R] :
    invOneSubX R * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm, one_sub_X_mul_invOneSubX]

/-- Powers of `invOneSubX R`: `(invOneSubX R) ^ (k + 1) = ∑ n, choose (n + k) k · Xⁿ`. -/
theorem invOneSubX_pow_succ (R : Type*) [CommRing R] (k : ℕ) :
    invOneSubX R ^ (k + 1) = PowerSeries.mk fun n ↦ ((n + k).choose k : R) := by
  rw [invOneSubX_def]
  change (PowerSeries.mk 1 : R⟦X⟧) ^ (k + 1) = _
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
  ext n
  simp [Nat.add_comm]

namespace RiordanArray

/-- Pascal's triangle `(1 / (1 - X), X / (1 - X))` as a proper Riordan array over `R`. -/
noncomputable def pascal (R : Type*) [CommRing R] : RiordanArray R where
  g := invOneSubX R
  f := PowerSeries.X * invOneSubX R
  isUnit_constantCoeff_g := by
    rw [constantCoeff_invOneSubX]
    exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_invOneSubX]
    exact isUnit_one

/-- First generating series of `Combinatorics.RiordanArray.pascal R`. -/
@[simp]
theorem pascal_g (R : Type*) [CommRing R] : (pascal R).g = invOneSubX R := rfl

/-- Second generating series of `Combinatorics.RiordanArray.pascal R`. -/
@[simp]
theorem pascal_f (R : Type*) [CommRing R] :
    (pascal R).f = PowerSeries.X * invOneSubX R := rfl

/-- Pascal's Riordan array is normalized. -/
theorem isNormalized_pascal (R : Type*) [CommRing R] : (pascal R).IsNormalized :=
  constantCoeff_invOneSubX R

/-- The `(n, k)`-entry of `Combinatorics.RiordanArray.pascal R` equals the binomial coefficient
`n.choose k` in `R`. -/
theorem pascal_entry (R : Type*) [CommRing R] (n k : ℕ) :
    (pascal R).entry n k = (n.choose k : R) := by
  rw [entry_def, pascal_g, pascal_f, mul_pow, ← mul_assoc, mul_comm (invOneSubX R) _,
    mul_assoc, ← pow_succ', PowerSeries.coeff_X_pow_mul', invOneSubX_pow_succ,
    PowerSeries.coeff_mk]
  split_ifs with h
  · rw [Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

private theorem one_add_X_mul_mk_neg_one_pow (R : Type*) [CommRing R] :
    (1 + PowerSeries.X) * (PowerSeries.mk fun n ↦ (-1 : R) ^ n) = 1 := by
  rw [mul_comm]
  exact PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R

private theorem pascal_f_subst_alt (R : Type*) [CommRing R] :
    (pascal R).f.subst (PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : R) ^ n) = PowerSeries.X := by
  let b : R⟦X⟧ := PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : R) ^ n
  have hb0 : PowerSeries.constantCoeff b = 0 := by simp [b]
  have hb : PowerSeries.HasSubst b := .of_constantCoeff_zero' hb0
  have hb_mul : (1 + PowerSeries.X) * b = PowerSeries.X := by
    dsimp [b]
    rw [mul_left_comm, one_add_X_mul_mk_neg_one_pow, mul_one]
  have h1b : (1 + PowerSeries.X) * (1 - b) = 1 := by
    rw [mul_sub, mul_one, hb_mul, add_sub_cancel_right]
  have hpf : (1 - PowerSeries.X) * (pascal R).f = PowerSeries.X := by
    rw [pascal_f, mul_left_comm, one_sub_X_mul_invOneSubX, mul_one]
  have hsub := congrArg (PowerSeries.subst b) hpf
  rw [PowerSeries.subst_mul hb, PowerSeries.subst_sub hb, PowerSeries.subst_one,
    PowerSeries.subst_X hb] at hsub
  have hmul := congrArg ((1 + PowerSeries.X) * ·) hsub
  rw [← mul_assoc, h1b, one_mul, hb_mul] at hmul
  exact hmul

/-- Explicit formula for the second generating series of `(pascal R)⁻¹`:
`((pascal R)⁻¹).f = X / (1 + X) = X * ∑ n, (-1)ⁿ Xⁿ`. -/
theorem inv_pascal_f (R : Type*) [CommRing R] :
    ((pascal R)⁻¹).f = PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : R) ^ n := by
  let b : R⟦X⟧ := PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : R) ^ n
  have hb : PowerSeries.HasSubst b := .of_constantCoeff_zero' (by simp [b])
  exact (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X (pascal R).f (pascal R).constantCoeff_f
    (pascal R).isUnit_coeff_one_f hb (pascal_f_subst_alt R)).symm

/-- Explicit formula for the first generating series of `(pascal R)⁻¹`:
`((pascal R)⁻¹).g = 1 / (1 + X) = ∑ n, (-1)ⁿ Xⁿ`. -/
theorem inv_pascal_g (R : Type*) [CommRing R] :
    ((pascal R)⁻¹).g = PowerSeries.mk fun n ↦ (-1 : R) ^ n := by
  let b : R⟦X⟧ := PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : R) ^ n
  have hb : PowerSeries.HasSubst b := .of_constantCoeff_zero' (by simp [b])
  have hpg : (1 - PowerSeries.X) * (pascal R).g = 1 := by
    rw [pascal_g, one_sub_X_mul_invOneSubX]
  have hsub := congrArg (PowerSeries.subst b) hpg
  rw [PowerSeries.subst_mul hb, PowerSeries.subst_sub hb, PowerSeries.subst_one,
    PowerSeries.subst_X hb] at hsub
  have h1b : (1 + PowerSeries.X) * (1 - b) = 1 := by
    have hb_mul : (1 + PowerSeries.X) * b = PowerSeries.X := by
      dsimp [b]
      rw [mul_left_comm, one_add_X_mul_mk_neg_one_pow, mul_one]
    rw [mul_sub, mul_one, hb_mul, add_sub_cancel_right]
  have hgb : (pascal R).g.subst b = 1 + PowerSeries.X := by
    have hmul := congrArg ((1 + PowerSeries.X) * ·) hsub
    rw [← mul_assoc, h1b, one_mul] at hmul
    simpa [mul_one] using hmul
  have hinv := (pascal R).inv_g_mul_subst_inv
  rw [inv_pascal_f, hgb] at hinv
  have hmul := congrArg (· * PowerSeries.mk fun n ↦ (-1 : R) ^ n) hinv
  rwa [mul_assoc, one_add_X_mul_mk_neg_one_pow, mul_one, one_mul] at hmul

/-- Explicit entry formula for `(pascal R)⁻¹`:
`((pascal R)⁻¹).entry n k = (-1) ^ (n - k) * (n.choose k : R)`. -/
theorem inv_pascal_entry (R : Type*) [CommRing R] (n k : ℕ) :
    ((pascal R)⁻¹).entry n k = (-1 : R) ^ (n - k) * (n.choose k : R) := by
  have hres : (PowerSeries.mk fun j ↦ (-1 : R) ^ j) =
      PowerSeries.rescale (-1 : R) (invOneSubX R) := by
    ext j
    simp [PowerSeries.coeff_rescale]
  rw [entry_def, inv_pascal_g, inv_pascal_f, hres, mul_pow, ← mul_assoc,
    mul_comm (PowerSeries.rescale (-1 : R) (invOneSubX R)) _, mul_assoc, ← pow_succ',
    ← map_pow, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_rescale, invOneSubX_pow_succ, PowerSeries.coeff_mk,
      Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero, mul_zero]

private theorem coeff_raneyCatalanSeries_pow (m j : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.coeff j (PowerSeries.raneyCatalanSeries m ^ r) =
      r * (m * j + r).choose j / (m * j + r) := by
  have hpos : 0 < m * j + r := by omega
  refine (Nat.div_eq_of_eq_mul_left hpos ?_).symm
  have hZ : (((PowerSeries.coeff j (PowerSeries.raneyCatalanSeries m ^ r) * (m * j + r) : ℕ) :
      ℤ)) = (((r * (m * j + r).choose j : ℕ) : ℤ)) := by
    let φ : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ m
    have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
    let G : ℤ⟦X⟧ := (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom ℤ)
    let T : ℤ⟦X⟧ := G - 1
    have hGeq : G = 1 + PowerSeries.X * G ^ m := by
      have h1 := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
        (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow m)
      simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] using h1
    have hG0 : PowerSeries.constantCoeff G = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_raneyCatalanSeries, map_one]
    have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, hG0]
    have hTs : PowerSeries.HasSubst T := .of_constantCoeff_zero' hT0
    have hGT : 1 + T = G := add_sub_cancel 1 G
    have hT_eq : T = PowerSeries.X * φ.subst T := by
      have hsubst : φ.subst T = G ^ m := by
        rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs, hGT]
      rw [hsubst]
      calc
        G - 1 = (1 + PowerSeries.X * G ^ m) - 1 := by nth_rw 1 [hGeq]
        _ = PowerSeries.X * G ^ m := add_sub_cancel_left 1 (PowerSeries.X * G ^ m)
    have hT_lag : T = PowerSeries.lagrangeSeries φ hφ :=
      (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hT0, hT_eq⟩
    have hGr : PowerSeries.coeff j (G ^ r) =
        ((PowerSeries.coeff j (PowerSeries.raneyCatalanSeries m ^ r) : ℕ) : ℤ) := by
      rw [← map_pow, PowerSeries.coeff_map, Nat.coe_castRingHom]
    cases j with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        PowerSeries.constantCoeff_raneyCatalanSeries, one_pow, mul_zero, zero_add, one_mul,
        Nat.choose_zero_right, mul_one]
    | succ j' =>
      have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ
        ((1 + PowerSeries.X : ℤ⟦X⟧) ^ r) hφ j'
      have hsubst_g :
          ((1 + PowerSeries.X : ℤ⟦X⟧) ^ r).subst (PowerSeries.lagrangeSeries φ hφ) = G ^ r := by
        rw [← hT_lag, ← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs, hGT]
      have hderiv : PowerSeries.derivative ((1 + PowerSeries.X : ℤ⟦X⟧) ^ r) =
          r • (1 + PowerSeries.X : ℤ⟦X⟧) ^ (r - 1) := by
        rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
          PowerSeries.derivative_X, zero_add, mul_one, nsmul_eq_mul]
      have hpow : (1 + PowerSeries.X : ℤ⟦X⟧) ^ (r - 1) * φ ^ (j' + 1) =
          (1 + PowerSeries.X) ^ (m * (j' + 1) + r - 1) := by
        dsimp [φ]
        rw [← pow_mul, ← pow_add, show r - 1 + m * (j' + 1) = m * (j' + 1) + r - 1 by omega]
      have hcoeff_one_add : ∀ N : ℕ,
          PowerSeries.coeff j' ((1 + PowerSeries.X : ℤ⟦X⟧) ^ N) = (N.choose j' : ℤ) := by
        intro N
        have hp : (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) : ℤ⟦X⟧) =
            (1 + PowerSeries.X : ℤ⟦X⟧) ^ N := by simp
        rw [← hp, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ),
          Polynomial.coeff_X_add_one_pow]
      rw [hsubst_g, hderiv, smul_mul_assoc, map_nsmul, hpow, hcoeff_one_add,
        nsmul_eq_mul, nsmul_eq_mul, hGr] at hlag
      have hN : 1 ≤ m * (j' + 1) + r := by omega
      have hch : (((m * (j' + 1) + r : ℕ) : ℤ) * ((m * (j' + 1) + r - 1).choose j' : ℤ)) =
          ((j' + 1 : ℕ) : ℤ) * ((m * (j' + 1) + r).choose (j' + 1) : ℤ) := by
        exact_mod_cast by
          have h1 := Nat.add_one_mul_choose_eq (m * (j' + 1) + r - 1) j'
          rw [Nat.sub_add_cancel hN] at h1
          linarith [h1]
      have hmul :
          ((j' + 1 : ℕ) : ℤ) *
            (((PowerSeries.coeff (j' + 1) (PowerSeries.raneyCatalanSeries m ^ r) : ℕ) : ℤ) *
              ((m * (j' + 1) + r : ℕ) : ℤ)) =
          ((j' + 1 : ℕ) : ℤ) *
            ((r : ℤ) * ((m * (j' + 1) + r).choose (j' + 1) : ℤ)) := by
        calc
          ((j' + 1 : ℕ) : ℤ) *
              (((PowerSeries.coeff (j' + 1) (PowerSeries.raneyCatalanSeries m ^ r) : ℕ) : ℤ) *
                ((m * (j' + 1) + r : ℕ) : ℤ))
            = ((m * (j' + 1) + r : ℕ) : ℤ) *
                (((j' + 1 : ℕ) : ℤ) *
                  ((PowerSeries.coeff (j' + 1)
                    (PowerSeries.raneyCatalanSeries m ^ r) : ℕ) : ℤ)) := by
              ring
          _ = ((m * (j' + 1) + r : ℕ) : ℤ) *
                ((r : ℤ) * ((m * (j' + 1) + r - 1).choose j' : ℤ)) := by rw [hlag]
          _ = (r : ℤ) * (((m * (j' + 1) + r : ℕ) : ℤ) *
                ((m * (j' + 1) + r - 1).choose j' : ℤ)) := by ring
          _ = ((j' + 1 : ℕ) : ℤ) * ((r : ℤ) *
                ((m * (j' + 1) + r).choose (j' + 1) : ℤ)) := by
              rw [hch]; ring
      have hres := mul_left_cancel₀ (by positivity) hmul
      push_cast
      exact hres
  exact (Nat.cast_injective hZ).symm

/-- The $m$-Fuss–Catalan Riordan array `(G_m, X · G_m)` over `R`, where `G_m` is the
generating series of the Raney $m$-Fuss–Catalan numbers `Nat.raneyCatalan m`. -/
noncomputable def fussCatalan (R : Type*) [CommRing R] (m : ℕ) : RiordanArray R where
  g := (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)
  f := PowerSeries.X * (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)
  isUnit_constantCoeff_g := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_raneyCatalanSeries, map_one]
    exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_raneyCatalanSeries, map_one]
    exact isUnit_one

/-- First generating series of `Combinatorics.RiordanArray.fussCatalan R m`. -/
@[simp]
theorem fussCatalan_g (R : Type*) [CommRing R] (m : ℕ) :
    (fussCatalan R m).g = (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R) :=
  rfl

/-- Second generating series of `Combinatorics.RiordanArray.fussCatalan R m`. -/
@[simp]
theorem fussCatalan_f (R : Type*) [CommRing R] (m : ℕ) :
    (fussCatalan R m).f =
      PowerSeries.X * (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R) :=
  rfl

/-- Every Fuss–Catalan Riordan array is normalized. -/
theorem isNormalized_fussCatalan (R : Type*) [CommRing R] (m : ℕ) :
    (fussCatalan R m).IsNormalized := by
  rw [isNormalized_iff, fussCatalan_g, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_raneyCatalanSeries, map_one]

/-- At `m = 1`, the Fuss–Catalan Riordan array coincides with Pascal's Riordan array. -/
@[simp]
theorem fussCatalan_one (R : Type*) [CommRing R] : fussCatalan R 1 = pascal R := by
  have hg : (PowerSeries.raneyCatalanSeries 1).map (Nat.castRingHom R) = invOneSubX R := by
    ext n
    simp [Nat.raneyCatalan_one_left]
  ext : 1
  · exact hg
  · simp [hg]

/-- Lower-triangular entry formula for `Combinatorics.RiordanArray.fussCatalan R m`: for
`k ≤ n`, `(fussCatalan R m).entry n k = ((k + 1) * choose (m * (n - k) + k + 1) (n - k) /
(m * (n - k) + k + 1) : R)`. -/
theorem fussCatalan_entry_of_le (R : Type*) [CommRing R] (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (fussCatalan R m).entry n k =
      (((k + 1) * (m * (n - k) + k + 1).choose (n - k) / (m * (n - k) + k + 1) : ℕ) : R) := by
  rw [entry_def, fussCatalan_g, fussCatalan_f, mul_pow, ← mul_assoc,
    mul_comm ((PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R)) _, mul_assoc,
    ← pow_succ', ← map_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left hk, PowerSeries.coeff_map,
    Nat.coe_castRingHom, coeff_raneyCatalanSeries_pow m (n - k) (Nat.succ_pos k), add_assoc]

/-- Exact `(n, k)`-entry formula for `Combinatorics.RiordanArray.fussCatalan R m`. -/
theorem fussCatalan_entry (R : Type*) [CommRing R] (m n k : ℕ) :
    (fussCatalan R m).entry n k =
      if k ≤ n then
        (((k + 1) * (m * (n - k) + k + 1).choose (n - k) / (m * (n - k) + k + 1) : ℕ) : R)
      else 0 := by
  split_ifs with hk
  · exact fussCatalan_entry_of_le R m hk
  · exact entry_eq_zero_of_lt _ (Nat.lt_of_not_ge hk)

/-- The Catalan Riordan array `(C(X), X · C(X))`, defined as `fussCatalan R 2`. -/
noncomputable def catalan (R : Type*) [CommRing R] : RiordanArray R :=
  fussCatalan R 2

/-- Unfolding formula for `Combinatorics.RiordanArray.catalan`. -/
theorem catalan_def (R : Type*) [CommRing R] : catalan R = fussCatalan R 2 := rfl

/-- The Catalan Riordan array is normalized. -/
theorem isNormalized_catalan (R : Type*) [CommRing R] : (catalan R).IsNormalized :=
  isNormalized_fussCatalan R 2

/-- The first generating series of `Combinatorics.RiordanArray.catalan R` is the cast of
`PowerSeries.catalanSeries`. -/
@[simp]
theorem catalan_g (R : Type*) [CommRing R] :
    (catalan R).g = PowerSeries.catalanSeries.map (Nat.castRingHom R) := by
  rw [catalan_def, fussCatalan_g, PowerSeries.raneyCatalanSeries_two]

/-- The second generating series of `Combinatorics.RiordanArray.catalan R` is `X` times the cast
of `PowerSeries.catalanSeries`. -/
@[simp]
theorem catalan_f (R : Type*) [CommRing R] :
    (catalan R).f = PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R) := by
  rw [catalan_def, fussCatalan_f, PowerSeries.raneyCatalanSeries_two]

/-- Lower-triangular entry formula for the Catalan Riordan array: for `k ≤ n`,
`(catalan R).entry n k = ((k + 1) * choose (2 * n - k + 1) (n - k) / (2 * n - k + 1) : R)`. -/
theorem catalan_entry_of_le (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    (catalan R).entry n k =
      (((k + 1) * (2 * n - k + 1).choose (n - k) / (2 * n - k + 1) : ℕ) : R) := by
  rw [catalan_def, fussCatalan_entry_of_le R 2 hk,
    show 2 * (n - k) + k + 1 = 2 * n - k + 1 by omega]

/-- Exact `(n, k)`-entry formula for the Catalan Riordan array. -/
theorem catalan_entry (R : Type*) [CommRing R] (n k : ℕ) :
    (catalan R).entry n k =
      if k ≤ n then
        (((k + 1) * (2 * n - k + 1).choose (n - k) / (2 * n - k + 1) : ℕ) : R)
      else 0 := by
  split_ifs with hk
  · exact catalan_entry_of_le R hk
  · exact entry_eq_zero_of_lt _ (Nat.lt_of_not_ge hk)

/-- Concrete witness for Pascal's Riordan array over `ℤ`: `(pascal ℤ).entry 4 2 = 6`. -/
theorem pascal_int_four_two : (pascal ℤ).entry 4 2 = 6 := by
  rw [pascal_entry]
  decide

/-- Non-commutativity witness for the Riordan group over `ℤ`. -/
theorem exists_mul_ne_mul_int : ∃ D₁ D₂ : RiordanArray ℤ, D₁ * D₂ ≠ D₂ * D₁ := by
  let D₁ : RiordanArray ℤ := ⟨1 + PowerSeries.X, PowerSeries.X, by simp, by simp, by simp⟩
  let D₂ : RiordanArray ℤ :=
    ⟨1, PowerSeries.X + PowerSeries.X ^ 2, by simp, by simp, by simp [PowerSeries.coeff_X_pow]⟩
  refine ⟨D₁, D₂, fun h ↦ ?_⟩
  have hg := congrArg (fun D : RiordanArray ℤ ↦ PowerSeries.coeff 2 D.g) h
  have h1 : (1 + PowerSeries.X : ℤ⟦X⟧).subst (PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    have hs : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧) :=
      .of_constantCoeff_zero' (by simp)
    rw [PowerSeries.subst_add hs, PowerSeries.subst_one, PowerSeries.subst_X hs, add_assoc]
  simp only [D₁, D₂, mul_g, PowerSeries.subst_one, mul_one, one_mul, h1, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hg
  norm_num at hg

end RiordanArray

end Examples

end Combinatorics

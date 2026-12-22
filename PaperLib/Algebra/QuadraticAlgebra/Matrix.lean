module

public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix

/-!
# Regular Matrix Representation, Invariants, and Power Recurrences of Quadratic Algebras

This file develops the computable regular matrix representation, period-matrix algebra upgrade,
matrix invariants, change-of-generator similarity, and universal quadratic power and
Cassini–Simson identities for `QuadraticAlgebra R a b` (`ω ^ 2 = a + b • ω`), building on
`Mathlib.RingTheory.QuadraticAlgebra` and `TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix`:

1. **Computable regular matrix representation and period-matrix algebra upgrade**:
   `leftMulMatrixAlgHom` sends `z = x + y ω` computably to `[[x, a * y], [y, x + b * y]]` over any
   commutative semiring `R`, agreeing over a commutative ring with `Algebra.leftMulMatrix`. We
   prove faithfulness, characterize its range (`mem_range_leftMulMatrixAlgHom_iff`), build the
   computable equivalence `leftMulMatrixAlgEquivRange`, prove base-change naturality, and upgrade
   TauCeti's `periodMulMatrixHom` to `periodMulMatrixAlgHom` via the reversal matrix `revMatrix`.
2. **Matrix invariants and change-of-generator similarity**:
   Trace, determinant, adjugate, characteristic polynomial, and invertibility of
   `leftMulMatrixAlgHom R a b z` (and `z.periodMulMatrix`) correspond to `trace z`, `norm z`,
   `star z`, `X ^ 2 - C (trace z) * X + C (norm z)`, and `IsUnit z`. The upper-triangular matrix
   `changeBasisMatrix u k` intertwines `leftMulMatrixAlgHom` under `changeGenerator` and yields
   explicit similarity conjugation for `changeGeneratorEquiv`.
3. **Quadratic power recurrences, Cassini–Simson identities, and concrete witnesses**:
   Universal second-order recurrences for `z ^ n`, `(z ^ n).re`, `(z ^ n).im`, `trace (z ^ n)`,
   and `ω ^ n`, together with the universal Cassini–Simson identity `cassini_pow`, generator
   specializations `cassini_omega_pow` and `a_mul_cassini_im_omega_pow`, Fibonacci coordinates and
   Cassini's identity on `QuadraticAlgebra ℤ 1 1`, and positive/negative matrix-range witnesses on
   `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `QuadraticAlgebra.leftMulMatrixAlgHom`, `QuadraticAlgebra.leftMulMatrixAlgHom_eq_leftMulMatrix`,
  `QuadraticAlgebra.leftMulMatrixAlgHom_injective`,
  `QuadraticAlgebra.mem_range_leftMulMatrixAlgHom_iff`,
  `QuadraticAlgebra.leftMulMatrixAlgEquivRange`: computable regular representation, agreement with
  `Algebra.leftMulMatrix`, faithfulness, range characterization, and computable equivalence onto
  the image subalgebra.
* `QuadraticAlgebra.revMatrix`, `QuadraticAlgebra.periodMulMatrixAlgHom`,
  `QuadraticAlgebra.periodMulMatrix_eq_submatrix_transpose_leftMulMatrixAlgHom`,
  `QuadraticAlgebra.periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix`: reversal matrix and
  algebra-homomorphism upgrade of `periodMulMatrixHom`.
* `QuadraticAlgebra.trace_leftMulMatrixAlgHom`, `QuadraticAlgebra.det_leftMulMatrixAlgHom`,
  `QuadraticAlgebra.adjugate_leftMulMatrixAlgHom`, `QuadraticAlgebra.charpoly_leftMulMatrixAlgHom`,
  `QuadraticAlgebra.isUnit_leftMulMatrixAlgHom_iff`,
  `QuadraticAlgebra.leftMulMatrixAlgHom_mapRingHom`: matrix invariants and base-change naturality.
* `QuadraticAlgebra.changeBasisMatrix`, `QuadraticAlgebra.leftMulMatrixAlgHom_changeGenerator_mul`,
  `QuadraticAlgebra.changeBasisMatrix_inv_mul_leftMulMatrixAlgHom_mul`: change-of-generator
  transition matrix, intertwining identity, and similarity conjugation.
* `QuadraticAlgebra.pow_add_two`, `QuadraticAlgebra.re_pow_add_two`,
  `QuadraticAlgebra.im_pow_add_two`, `QuadraticAlgebra.trace_pow_add_two`,
  `QuadraticAlgebra.omega_pow_add_two`, `QuadraticAlgebra.re_omega_pow_succ`,
  `QuadraticAlgebra.im_omega_pow_add_two`: universal quadratic and generator power recurrences.
* `QuadraticAlgebra.cassini_pow`, `QuadraticAlgebra.cassini_omega_pow`,
  `QuadraticAlgebra.im_omega_pow_fib`, `QuadraticAlgebra.fib_cassini_int`,
  `QuadraticAlgebra.exists_mem_and_not_mem_range_leftMulMatrixAlgHom_int`: Cassini–Simson
  identities and concrete integer witnesses.

## References

* Chris Busenhart, *Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$
  and $z$-Rings*, arXiv:2411.00649 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Polynomial

namespace QuadraticAlgebra

/-! ### 1. Computable regular matrix algebra representation -/

/-- The computable regular matrix algebra representation of `QuadraticAlgebra R a b` over a
commutative semiring `R`, sending `z = x + y ω` to the `2 × 2` matrix of left multiplication by `z`
in the basis `(1, ω)`. -/
def leftMulMatrixAlgHom (R : Type*) [CommSemiring R] (a b : R) :
    QuadraticAlgebra R a b →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun z := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => z.re
    | 0, 1 => a * z.im
    | 1, 0 => z.im
    | 1, 1 => z.re + b * z.im
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Explicit matrix formula for `QuadraticAlgebra.leftMulMatrixAlgHom` over a commutative
semiring `R`. -/
theorem leftMulMatrixAlgHom_def {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => z.re
      | 0, 1 => a * z.im
      | 1, 0 => z.im
      | 1, 1 => z.re + b * z.im := by
  rfl

/-- The `(0, 0)` entry of `leftMulMatrixAlgHom R a b z` is `z.re`. -/
@[simp, grind =]
theorem leftMulMatrixAlgHom_apply_zero_zero {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z 0 0 = z.re := by rfl

/-- The `(0, 1)` entry of `leftMulMatrixAlgHom R a b z` is `a * z.im`. -/
@[simp, grind =]
theorem leftMulMatrixAlgHom_apply_zero_one {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z 0 1 = a * z.im := by rfl

/-- The `(1, 0)` entry of `leftMulMatrixAlgHom R a b z` is `z.im`. -/
@[simp, grind =]
theorem leftMulMatrixAlgHom_apply_one_zero {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z 1 0 = z.im := by rfl

/-- The `(1, 1)` entry of `leftMulMatrixAlgHom R a b z` is `z.re + b * z.im`. -/
@[simp, grind =]
theorem leftMulMatrixAlgHom_apply_one_one {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z 1 1 = z.re + b * z.im := by rfl

/-- The regular matrix of the generator `ω` in `QuadraticAlgebra R a b` is the companion matrix of
the defining polynomial `X ^ 2 - b * X - a`. -/
theorem leftMulMatrixAlgHom_omega {a b : R} :
    leftMulMatrixAlgHom R a b (ω : QuadraticAlgebra R a b) = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => a
      | 1, 0 => 1
      | 1, 1 => b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Left-multiplying the coordinate vector `![w.re, w.im]` by `leftMulMatrixAlgHom R a b z`
computes the coordinates of `z * w`. -/
theorem leftMulMatrixAlgHom_mulVec {a b : R} (z w : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z *ᵥ ![w.re, w.im] = ![(z * w).re, (z * w).im] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The regular matrix representation `leftMulMatrixAlgHom R a b` is faithful over every
commutative semiring `R`. -/
theorem leftMulMatrixAlgHom_injective {a b : R} :
    Function.Injective (leftMulMatrixAlgHom R a b) := by
  intro z w h
  have hre : z.re = w.re := by simpa using congrArg (fun M ↦ M 0 0) h
  have him : z.im = w.im := by simpa using congrArg (fun M ↦ M 1 0) h
  exact QuadraticAlgebra.ext hre him

/-- A `2 × 2` matrix over a commutative semiring `R` lies in the range of
`leftMulMatrixAlgHom R a b` if and only if its second column is determined linearly by its first
column via `M 1 1 = M 0 0 + b * M 1 0` and `M 0 1 = a * M 1 0`. -/
@[grind =]
theorem mem_range_leftMulMatrixAlgHom_iff {a b : R} {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ (leftMulMatrixAlgHom R a b).range ↔
      M 1 1 = M 0 0 + b * M 1 0 ∧ M 0 1 = a * M 1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · rintro ⟨h11, h01⟩
    refine ⟨⟨M 0 0, M 1 0⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h01]

/-- Over any nontrivial commutative semiring `R`, the regular matrix representation
`leftMulMatrixAlgHom R a b` is never surjective: the elementary matrix `E₀₀` does not lie in its
range. -/
theorem not_surjective_leftMulMatrixAlgHom [Nontrivial R] (a b : R) :
    ¬ Function.Surjective (leftMulMatrixAlgHom R a b) := by
  intro hsurj
  let e00 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | _, _ => 0
  obtain ⟨z, hz⟩ := hsurj e00
  have h11 := (mem_range_leftMulMatrixAlgHom_iff.mp ⟨z, hz⟩).1
  simp [e00] at h11

end CommSemiring

/-- Computable `R`-algebra isomorphism between `QuadraticAlgebra R a b` and the range subalgebra of
`leftMulMatrixAlgHom R a b`, with explicit first-column inverse `M ↦ ⟨M.1 0 0, M.1 1 0⟩`. -/
def leftMulMatrixAlgEquivRange (R : Type*) [CommSemiring R] (a b : R) :
    QuadraticAlgebra R a b ≃ₐ[R] (leftMulMatrixAlgHom R a b).range where
  toFun z := ⟨leftMulMatrixAlgHom R a b z, z, rfl⟩
  invFun M := ⟨M.val 0 0, M.val 1 0⟩
  left_inv z := by ext <;> simp
  right_inv M := by
    ext i j
    obtain ⟨h11, h01⟩ := mem_range_leftMulMatrixAlgHom_iff.mp M.property
    fin_cases i <;> fin_cases j <;> simp [h11, h01]
  map_mul' z w := Subtype.ext ((leftMulMatrixAlgHom R a b).map_mul z w)
  map_add' z w := Subtype.ext ((leftMulMatrixAlgHom R a b).map_add z w)
  map_smul' r z := Subtype.ext (map_smul (leftMulMatrixAlgHom R a b) r z)

section CommSemiringEquiv

variable {R : Type*} [CommSemiring R]

/-- Formula for `QuadraticAlgebra.leftMulMatrixAlgEquivRange` as a subtype element of the image
subalgebra. -/
theorem leftMulMatrixAlgEquivRange_def {a b : R} (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgEquivRange R a b z = ⟨leftMulMatrixAlgHom R a b z, z, rfl⟩ := by rfl

/-- The underlying matrix of `leftMulMatrixAlgEquivRange R a b z` is
`leftMulMatrixAlgHom R a b z`. -/
@[simp, grind =]
theorem leftMulMatrixAlgEquivRange_apply {a b : R} (z : QuadraticAlgebra R a b) :
    (leftMulMatrixAlgEquivRange R a b z : Matrix (Fin 2) (Fin 2) R) =
      leftMulMatrixAlgHom R a b z := by rfl

/-- The inverse of `leftMulMatrixAlgEquivRange R a b` extracts the real and imaginary coordinates
from the first column of a matrix in the range. -/
@[simp, grind =]
theorem leftMulMatrixAlgEquivRange_symm_apply {a b : R}
    (M : (leftMulMatrixAlgHom R a b).range) :
    (leftMulMatrixAlgEquivRange R a b).symm M = ⟨M.val 0 0, M.val 1 0⟩ := by rfl

/-- Base-change naturality: `leftMulMatrixAlgHom` commutes with entrywise application of any ring
homomorphism `f : R →+* S` between commutative semirings. -/
@[simp]
theorem leftMulMatrixAlgHom_mapRingHom {S : Type*} [CommSemiring S] (f : R →+* S) {a b : R}
    (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom S (f a) (f b) (mapRingHom f a b z) =
      (leftMulMatrixAlgHom R a b z).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CommSemiringEquiv

/-! ### 2. Reversal matrix and period-matrix algebra upgrade -/

section ReversalMatrix

/-- The `2 × 2` anti-diagonal reversal (exchange) matrix `[[0, 1], [1, 0]]` over any type with `0`
and `1`. -/
def revMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

/-- Explicit entrywise definition of `QuadraticAlgebra.revMatrix`. -/
theorem revMatrix_def (R : Type*) [Zero R] [One R] :
    revMatrix R = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by rfl

/-- The `(i, j)`-entry of `revMatrix R` is `0` when `i = j` and `1` otherwise. -/
@[simp, grind =]
theorem revMatrix_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    revMatrix R i j = if i = j then 0 else 1 := by rfl

/-- `revMatrix R` is symmetric: its transpose equals itself. -/
@[simp]
theorem revMatrix_transpose (R : Type*) [Zero R] [One R] :
    (revMatrix R)ᵀ = revMatrix R := by
  ext i j
  simp [eq_comm]

/-- `revMatrix R` is an involution: `revMatrix R * revMatrix R = 1`. -/
@[simp]
theorem revMatrix_mul_revMatrix (R : Type*) [Semiring R] :
    revMatrix R * revMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating a `2 × 2` matrix over a semiring `R` by `revMatrix R` reverses both rows and
columns via `Fin.revPerm`. -/
theorem revMatrix_mul_mul_revMatrix {R : Type*} [Semiring R] (M : Matrix (Fin 2) (Fin 2) R) :
    revMatrix R * M * revMatrix R = M.submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant of `revMatrix R` over a commutative ring `R` is `-1`. -/
@[simp]
theorem det_revMatrix (R : Type*) [CommRing R] :
    (revMatrix R).det = -1 := by
  simp [Matrix.det_fin_two]

end ReversalMatrix

section PeriodMatrixRel

variable {R : Type*} [CommRing R] {a b : R}

/-- Over a commutative ring `R`, the computable representation `leftMulMatrixAlgHom R a b` agrees
with Mathlib's noncomputable `Algebra.leftMulMatrix (basis a b)`. -/
theorem leftMulMatrixAlgHom_eq_leftMulMatrix (z : QuadraticAlgebra R a b) :
    leftMulMatrixAlgHom R a b z = Algebra.leftMulMatrix (basis a b) z := by
  rw [Algebra.leftMulMatrix_quadraticAlgebra]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- TauCeti's period multiplication matrix is the transpose of `leftMulMatrixAlgHom R a b z` with
rows and columns reversed by `Fin.revPerm`. -/
theorem periodMulMatrix_eq_submatrix_transpose_leftMulMatrixAlgHom (z : QuadraticAlgebra R a b) :
    z.periodMulMatrix = (leftMulMatrixAlgHom R a b z).transpose.submatrix Fin.revPerm Fin.revPerm :=
  by
  rw [periodMulMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- TauCeti's period multiplication matrix is the conjugate of `(leftMulMatrixAlgHom R a b z)ᵀ` by
the reversal matrix `revMatrix R`. -/
theorem periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix (z : QuadraticAlgebra R a b) :
    z.periodMulMatrix = revMatrix R * (leftMulMatrixAlgHom R a b z).transpose * revMatrix R := by
  rw [revMatrix_mul_mul_revMatrix, periodMulMatrix_eq_submatrix_transpose_leftMulMatrixAlgHom]

end PeriodMatrixRel

/-- Upgrade of TauCeti's monoid homomorphism `periodMulMatrixHom` to an `R`-algebra homomorphism
`QuadraticAlgebra R a b →ₐ[R] Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def periodMulMatrixAlgHom (R : Type*) [CommRing R] (a b : R) :
    QuadraticAlgebra R a b →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun := periodMulMatrix
  map_one' := periodMulMatrix_one
  map_mul' := periodMulMatrix_mul
  map_zero' := by
    rw [periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix]
    simp
  map_add' z w := by
    simp only [periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix, map_add,
      Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, revMatrix_mul_revMatrix]

section PeriodMatrixUpgrade

variable {R : Type*} [CommRing R] {a b : R}

/-- The underlying function of `QuadraticAlgebra.periodMulMatrixAlgHom` is
`QuadraticAlgebra.periodMulMatrix`. -/
theorem periodMulMatrixAlgHom_def :
    (periodMulMatrixAlgHom R a b : QuadraticAlgebra R a b → Matrix (Fin 2) (Fin 2) R) =
      periodMulMatrix := by rfl

/-- Evaluating `periodMulMatrixAlgHom R a b` at `z` returns `z.periodMulMatrix`. -/
@[simp, grind =]
theorem periodMulMatrixAlgHom_apply (z : QuadraticAlgebra R a b) :
    periodMulMatrixAlgHom R a b z = z.periodMulMatrix := by rfl

/-- Restricting `periodMulMatrixAlgHom` to a monoid homomorphism recovers TauCeti's
`periodMulMatrixHom`. -/
theorem periodMulMatrixAlgHom_toMonoidHom :
    (periodMulMatrixAlgHom R a b).toMonoidHom = periodMulMatrixHom :=
  MonoidHom.ext fun z ↦ by
    change periodMulMatrixAlgHom R a b z = periodMulMatrixHom z
    rw [periodMulMatrixAlgHom_apply, periodMulMatrixHom_apply]

/-- The period-matrix algebra representation `periodMulMatrixAlgHom R a b` is faithful over every
commutative ring `R`. -/
theorem periodMulMatrixAlgHom_injective :
    Function.Injective (periodMulMatrixAlgHom R a b) :=
  periodMulMatrix_injective

/-- A `2 × 2` matrix over a commutative ring `R` lies in the range of `periodMulMatrixAlgHom R a b`
if and only if its top row is determined linearly by its bottom row via
`M 0 0 = M 1 1 + b * M 1 0` and `M 0 1 = a * M 1 0`. -/
@[grind =]
theorem mem_range_periodMulMatrixAlgHom_iff {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ (periodMulMatrixAlgHom R a b).range ↔
      M 0 0 = M 1 1 + b * M 1 0 ∧ M 0 1 = a * M 1 0 := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    rw [periodMulMatrixAlgHom_apply, periodMulMatrix_eq]
    simp
  · rintro ⟨h00, h01⟩
    refine ⟨⟨M 1 1, M 1 0⟩, ?_⟩
    rw [periodMulMatrixAlgHom_apply, periodMulMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01]

end PeriodMatrixUpgrade

/-! ### 3. Matrix invariants, adjugate-conjugation, and characteristic polynomial -/

section MatrixInvariants

variable {R : Type*} [CommRing R] {a b : R}

/-- The matrix trace of `leftMulMatrixAlgHom R a b z` equals the quadratic trace `trace z`. -/
@[simp]
theorem trace_leftMulMatrixAlgHom (z : QuadraticAlgebra R a b) :
    (leftMulMatrixAlgHom R a b z).trace = trace z := by
  rw [Matrix.trace_fin_two, trace_def]
  simp only [leftMulMatrixAlgHom_apply_zero_zero, leftMulMatrixAlgHom_apply_one_one]
  ring

/-- The determinant of `leftMulMatrixAlgHom R a b z` equals the quadratic norm `norm z`. -/
@[simp]
theorem det_leftMulMatrixAlgHom (z : QuadraticAlgebra R a b) :
    (leftMulMatrixAlgHom R a b z).det = norm z := by
  rw [Matrix.det_fin_two, norm_def]
  simp only [leftMulMatrixAlgHom_apply_zero_zero, leftMulMatrixAlgHom_apply_zero_one,
    leftMulMatrixAlgHom_apply_one_zero, leftMulMatrixAlgHom_apply_one_one]
  ring

/-- The adjugate of the regular multiplication matrix of `z` is the regular multiplication matrix
of its quadratic conjugate `star z`. -/
@[grind =]
theorem adjugate_leftMulMatrixAlgHom (z : QuadraticAlgebra R a b) :
    (leftMulMatrixAlgHom R a b z).adjugate = leftMulMatrixAlgHom R a b (star z) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The characteristic polynomial of `leftMulMatrixAlgHom R a b z` is
`X ^ 2 - C (trace z) * X + C (norm z)`. -/
@[simp]
theorem charpoly_leftMulMatrixAlgHom (z : QuadraticAlgebra R a b) :
    (leftMulMatrixAlgHom R a b z).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (trace z) * Polynomial.X + Polynomial.C (norm z) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, trace_def, norm_def]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    leftMulMatrixAlgHom_apply_zero_zero, leftMulMatrixAlgHom_apply_zero_one,
    leftMulMatrixAlgHom_apply_one_zero, leftMulMatrixAlgHom_apply_one_one,
    map_add, map_sub, map_mul, map_ofNat]
  ring

/-- A regular multiplication matrix `leftMulMatrixAlgHom R a b z` is invertible in `M₂(R)` if and
only if `z` is a unit in `QuadraticAlgebra R a b`. -/
@[simp]
theorem isUnit_leftMulMatrixAlgHom_iff (z : QuadraticAlgebra R a b) :
    IsUnit (leftMulMatrixAlgHom R a b z) ↔ IsUnit z := by
  rw [Matrix.isUnit_iff_isUnit_det, det_leftMulMatrixAlgHom, isUnit_iff_norm_isUnit]

/-- The matrix trace of the period multiplication matrix `z.periodMulMatrix` equals `trace z`. -/
@[simp]
theorem trace_periodMulMatrix (z : QuadraticAlgebra R a b) :
    z.periodMulMatrix.trace = trace z := by
  rw [periodMulMatrix_eq_revMatrix_mul_transpose_mul_revMatrix, Matrix.trace_mul_cycle,
    revMatrix_mul_revMatrix, one_mul, Matrix.trace_transpose, trace_leftMulMatrixAlgHom]

/-- The adjugate of the period multiplication matrix of `z` is the period multiplication matrix of
its quadratic conjugate `star z`. -/
@[grind =]
theorem adjugate_periodMulMatrix (z : QuadraticAlgebra R a b) :
    z.periodMulMatrix.adjugate = (star z).periodMulMatrix := by
  rw [Matrix.adjugate_fin_two, periodMulMatrix_eq, periodMulMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The characteristic polynomial of the period multiplication matrix `z.periodMulMatrix` is
`X ^ 2 - C (trace z) * X + C (norm z)`. -/
@[simp]
theorem charpoly_periodMulMatrix (z : QuadraticAlgebra R a b) :
    z.periodMulMatrix.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (trace z) * Polynomial.X + Polynomial.C (norm z) := by
  have hre : z.periodMulMatrix =
      Matrix.reindex Fin.revPerm Fin.revPerm (leftMulMatrixAlgHom R a b z).transpose := by
    rw [periodMulMatrix_eq_submatrix_transpose_leftMulMatrixAlgHom]
    rfl
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_transpose, charpoly_leftMulMatrixAlgHom]

end MatrixInvariants

/-! ### 4. Change-of-generator transition matrix and similarity -/

section ChangeBasisMatrix

/-- Upper-triangular transition matrix `[[1, k], [0, u]]` representing the change of generator
`ω' ↦ k + u • ω` in the standard basis `(1, ω)`. -/
def changeBasisMatrix {R : Type*} [Zero R] [One R] (u k : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => k
    | 1, 0 => 0
    | 1, 1 => u

/-- Explicit entrywise definition of `QuadraticAlgebra.changeBasisMatrix`. -/
theorem changeBasisMatrix_def {R : Type*} [Zero R] [One R] (u k : R) :
    changeBasisMatrix u k = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => k
      | 1, 0 => 0
      | 1, 1 => u := by rfl

/-- The `(0, 0)`-entry of `changeBasisMatrix u k` is `1`. -/
@[simp, grind =]
theorem changeBasisMatrix_apply_zero_zero {R : Type*} [Zero R] [One R] (u k : R) :
    changeBasisMatrix u k 0 0 = 1 := by rfl

/-- The `(0, 1)`-entry of `changeBasisMatrix u k` is `k`. -/
@[simp, grind =]
theorem changeBasisMatrix_apply_zero_one {R : Type*} [Zero R] [One R] (u k : R) :
    changeBasisMatrix u k 0 1 = k := by rfl

/-- The `(1, 0)`-entry of `changeBasisMatrix u k` is `0`. -/
@[simp, grind =]
theorem changeBasisMatrix_apply_one_zero {R : Type*} [Zero R] [One R] (u k : R) :
    changeBasisMatrix u k 1 0 = 0 := by rfl

/-- The `(1, 1)`-entry of `changeBasisMatrix u k` is `u`. -/
@[simp, grind =]
theorem changeBasisMatrix_apply_one_one {R : Type*} [Zero R] [One R] (u k : R) :
    changeBasisMatrix u k 1 1 = u := by rfl

/-- The transition matrix `changeBasisMatrix 1 0` is the identity matrix. -/
@[simp]
theorem changeBasisMatrix_one_zero {R : Type*} [Semiring R] :
    changeBasisMatrix (1 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Composition law for upper-triangular transition matrices `changeBasisMatrix`. -/
@[simp]
theorem changeBasisMatrix_mul {R : Type*} [Semiring R] (u₁ k₁ u₂ k₂ : R) :
    changeBasisMatrix u₁ k₁ * changeBasisMatrix u₂ k₂ =
      changeBasisMatrix (u₁ * u₂) (k₂ + k₁ * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Mapping entries of `changeBasisMatrix u k` by a ring homomorphism `f` gives
`changeBasisMatrix (f u) (f k)`. -/
@[simp]
theorem changeBasisMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (u k : R) :
    (changeBasisMatrix u k).map f = changeBasisMatrix (f u) (f k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section CommRing

variable {R : Type*} [CommRing R]

/-- The determinant of the upper-triangular transition matrix `changeBasisMatrix u k` is `u`. -/
@[simp]
theorem det_changeBasisMatrix (u k : R) :
    (changeBasisMatrix u k).det = u := by
  simp [Matrix.det_fin_two]

/-- The transition matrix `changeBasisMatrix u k` is invertible in `M₂(R)` if and only if `u` is a
unit in `R`. -/
@[simp]
theorem isUnit_changeBasisMatrix_iff (u k : R) :
    IsUnit (changeBasisMatrix u k) ↔ IsUnit u := by
  rw [Matrix.isUnit_iff_isUnit_det, det_changeBasisMatrix]

/-- Left inverse formula for `changeBasisMatrix u k` when `u : Rˣ` is a unit. -/
theorem changeBasisMatrix_inv_mul (u : Rˣ) (k : R) :
    changeBasisMatrix ((u⁻¹ : Rˣ) : R) (-(u⁻¹ : Rˣ) * k) * changeBasisMatrix (u : R) k = 1 := by
  rw [changeBasisMatrix_mul]
  have h1 : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by simp
  have h2 : k + -((u⁻¹ : Rˣ) : R) * k * (u : R) = 0 := by
    calc
      k + -((u⁻¹ : Rˣ) : R) * k * (u : R) = k - (((u⁻¹ : Rˣ) : R) * (u : R)) * k := by ring
      _ = 0 := by rw [h1, one_mul, sub_self]
  rw [h1, h2, changeBasisMatrix_one_zero]

/-- Right inverse formula for `changeBasisMatrix u k` when `u : Rˣ` is a unit. -/
theorem changeBasisMatrix_mul_inv (u : Rˣ) (k : R) :
    changeBasisMatrix (u : R) k * changeBasisMatrix ((u⁻¹ : Rˣ) : R) (-(u⁻¹ : Rˣ) * k) = 1 := by
  rw [changeBasisMatrix_mul]
  have h1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
  have h2 : -((u⁻¹ : Rˣ) : R) * k + k * ((u⁻¹ : Rˣ) : R) = 0 := by ring
  rw [h1, h2, changeBasisMatrix_one_zero]

/-- The matrix of `changeGenerator a b u k ha hb` in the standard bases `(1, ω')` and `(1, ω)` is
`changeBasisMatrix u k`. -/
theorem toMatrix_changeGenerator {a b a' b' : R} (u k : R)
    (ha : a' = u ^ 2 * a - u * b * k - k ^ 2) (hb : b' = u * b + 2 * k) :
    (changeGenerator a b u k ha hb).toLinearMap.toMatrix (basis a' b') (basis a b) =
      changeBasisMatrix u k := by
  rw [toMatrix_algHom]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Intertwining identity for `leftMulMatrixAlgHom` under an arbitrary change of generator
`ω' ↦ u • ω + k` over a commutative ring `R` (without requiring `u` to be a unit). -/
theorem leftMulMatrixAlgHom_changeGenerator_mul {a b a' b' u k : R}
    (ha : a' = u ^ 2 * a - u * b * k - k ^ 2) (hb : b' = u * b + 2 * k)
    (z : QuadraticAlgebra R a' b') :
    leftMulMatrixAlgHom R a b (changeGenerator a b u k ha hb z) * changeBasisMatrix u k =
      changeBasisMatrix u k * leftMulMatrixAlgHom R a' b' z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;> ring

/-- Explicit matrix similarity under a unit change of generator `changeGeneratorEquiv`: conjugating
`leftMulMatrixAlgHom R a b (changeGeneratorEquiv a b u k ha hb z)` by `changeBasisMatrix u k`
recovers `leftMulMatrixAlgHom R a' b' z`. -/
theorem changeBasisMatrix_inv_mul_leftMulMatrixAlgHom_mul
    {a b a' b' : R} {u : Rˣ} {k : R}
    (ha : a' = (u : R) ^ 2 * a - (u : R) * b * k - k ^ 2)
    (hb : b' = (u : R) * b + 2 * k) (z : QuadraticAlgebra R a' b') :
    changeBasisMatrix ((u⁻¹ : Rˣ) : R) (-(u⁻¹ : Rˣ) * k) *
        leftMulMatrixAlgHom R a b (changeGeneratorEquiv a b u k ha hb z) *
        changeBasisMatrix (u : R) k =
      leftMulMatrixAlgHom R a' b' z := by
  rw [changeGeneratorEquiv_apply, Matrix.mul_assoc,
    leftMulMatrixAlgHom_changeGenerator_mul ha hb z, ← Matrix.mul_assoc,
    changeBasisMatrix_inv_mul, one_mul]

/-- Reverse similarity form under `changeGeneratorEquiv`: conjugating
`leftMulMatrixAlgHom R a' b' z` by `changeBasisMatrix u k` produces
`leftMulMatrixAlgHom R a b (changeGeneratorEquiv a b u k ha hb z)`. -/
theorem changeBasisMatrix_mul_leftMulMatrixAlgHom_mul_inv
    {a b a' b' : R} {u : Rˣ} {k : R}
    (ha : a' = (u : R) ^ 2 * a - (u : R) * b * k - k ^ 2)
    (hb : b' = (u : R) * b + 2 * k) (z : QuadraticAlgebra R a' b') :
    changeBasisMatrix (u : R) k * leftMulMatrixAlgHom R a' b' z *
        changeBasisMatrix ((u⁻¹ : Rˣ) : R) (-(u⁻¹ : Rˣ) * k) =
      leftMulMatrixAlgHom R a b (changeGeneratorEquiv a b u k ha hb z) := by
  rw [changeGeneratorEquiv_apply, ← leftMulMatrixAlgHom_changeGenerator_mul ha hb z,
    Matrix.mul_assoc, changeBasisMatrix_mul_inv, mul_one]

end CommRing

end ChangeBasisMatrix

/-! ### 5. Quadratic powers, generalized Lucas recurrences, and Cassini–Simson identities -/

section GeneratorPowerRecurrence

variable {R : Type*} [CommSemiring R] {a b : R}

/-- Second-order linear recurrence for powers of the canonical generator `ω` over any commutative
semiring `R`: `ω ^ (n + 2) = b • ω ^ (n + 1) + a • ω ^ n`. -/
theorem omega_pow_add_two (n : ℕ) :
    (ω : QuadraticAlgebra R a b) ^ (n + 2) = b • ω ^ (n + 1) + a • ω ^ n := by
  calc
    (ω : QuadraticAlgebra R a b) ^ (n + 2) = ω ^ 2 * ω ^ n := by rw [pow_add, mul_comm]
    _ = (a • (1 : QuadraticAlgebra R a b) + b • ω) * ω ^ n := by rw [omega_pow_two_eq_add]
    _ = b • (ω * ω ^ n) + a • ω ^ n := by
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, add_comm]
    _ = b • ω ^ (n + 1) + a • ω ^ n := by rw [pow_succ']

/-- The real part of `ω ^ (n + 1)` is `a` times the imaginary part of `ω ^ n`. -/
theorem re_omega_pow_succ (n : ℕ) :
    ((ω : QuadraticAlgebra R a b) ^ (n + 1)).re = a * ((ω : QuadraticAlgebra R a b) ^ n).im := by
  rw [pow_succ', re_mul, re_omega, im_omega, zero_mul, zero_add, mul_one]

/-- The imaginary part of `ω ^ (n + 1)` equals `(ω ^ n).re + b * (ω ^ n).im`. -/
theorem im_omega_pow_succ (n : ℕ) :
    ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im =
      ((ω : QuadraticAlgebra R a b) ^ n).re + b * ((ω : QuadraticAlgebra R a b) ^ n).im := by
  rw [pow_succ', im_mul, re_omega, im_omega, zero_mul, zero_add, one_mul, mul_one]

/-- Second-order generalized Lucas recurrence for the real parts of `ω ^ n`. -/
theorem re_omega_pow_add_two (n : ℕ) :
    ((ω : QuadraticAlgebra R a b) ^ (n + 2)).re =
      b * ((ω : QuadraticAlgebra R a b) ^ (n + 1)).re +
        a * ((ω : QuadraticAlgebra R a b) ^ n).re := by
  simpa using congrArg re (omega_pow_add_two (R := R) (a := a) (b := b) n)

/-- Second-order generalized Lucas recurrence for the imaginary parts of `ω ^ n`. -/
theorem im_omega_pow_add_two (n : ℕ) :
    ((ω : QuadraticAlgebra R a b) ^ (n + 2)).im =
      b * ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im +
        a * ((ω : QuadraticAlgebra R a b) ^ n).im := by
  simpa using congrArg im (omega_pow_add_two (R := R) (a := a) (b := b) n)

end GeneratorPowerRecurrence

section PowerRecurrenceAndCassini

variable {R : Type*} [CommRing R] {a b : R}

/-- Universal second-order linear recurrence for powers of any element `z : QuadraticAlgebra R a b`
over a commutative ring `R`: `z ^ (n + 2) = trace z • z ^ (n + 1) - norm z • z ^ n`. -/
theorem pow_add_two (z : QuadraticAlgebra R a b) (n : ℕ) :
    z ^ (n + 2) = trace z • z ^ (n + 1) - norm z • z ^ n := by
  calc
    z ^ (n + 2) = z ^ 2 * z ^ n := by rw [pow_add, mul_comm]
    _ = (trace z • z - algebraMap R _ (norm z)) * z ^ n := by rw [sq_eq_trace_smul_sub_norm]
    _ = trace z • (z * z ^ n) - norm z • z ^ n := by
      rw [sub_mul, smul_mul_assoc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    _ = trace z • z ^ (n + 1) - norm z • z ^ n := by rw [pow_succ']

/-- Second-order linear recurrence for the real parts of `z ^ n`. -/
theorem re_pow_add_two (z : QuadraticAlgebra R a b) (n : ℕ) :
    (z ^ (n + 2)).re = trace z * (z ^ (n + 1)).re - norm z * (z ^ n).re := by
  simpa using congrArg re (pow_add_two z n)

/-- Second-order linear recurrence for the imaginary parts of `z ^ n`. -/
theorem im_pow_add_two (z : QuadraticAlgebra R a b) (n : ℕ) :
    (z ^ (n + 2)).im = trace z * (z ^ (n + 1)).im - norm z * (z ^ n).im := by
  simpa using congrArg im (pow_add_two z n)

/-- Second-order linear recurrence for the quadratic traces `trace (z ^ n)`. -/
theorem trace_pow_add_two (z : QuadraticAlgebra R a b) (n : ℕ) :
    trace (z ^ (n + 2)) = trace z * trace (z ^ (n + 1)) - norm z * trace (z ^ n) := by
  simpa using congrArg trace (pow_add_two z n)

/-- Algebraic `2 × 2` determinant identity for the coordinate pair `(w, w * z)` in
`QuadraticAlgebra R a b`: `w.re * (w * z).im - w.im * (w * z).re = z.im * norm w`. -/
theorem re_mul_im_mul_sub_im_mul_re_mul (w z : QuadraticAlgebra R a b) :
    w.re * (w * z).im - w.im * (w * z).re = z.im * norm w := by
  simp only [re_mul, im_mul, norm_def]
  ring

/-- Generalized d'Ocagne-type determinant identity for arbitrary powers `z ^ m` and `z ^ (m + k)` in
`QuadraticAlgebra R a b`. -/
theorem cassini_pow_add (z : QuadraticAlgebra R a b) (m k : ℕ) :
    (z ^ m).re * (z ^ (m + k)).im - (z ^ m).im * (z ^ (m + k)).re =
      (z ^ k).im * norm z ^ m := by
  rw [pow_add, re_mul_im_mul_sub_im_mul_re_mul, map_pow]

/-- Universal Cassini–Simson determinant identity for consecutive powers `z ^ n` and `z ^ (n + 1)`
in `QuadraticAlgebra R a b` over any commutative ring `R`. -/
theorem cassini_pow (z : QuadraticAlgebra R a b) (n : ℕ) :
    (z ^ n).re * (z ^ (n + 1)).im - (z ^ n).im * (z ^ (n + 1)).re = z.im * norm z ^ n := by
  simpa only [pow_one] using cassini_pow_add z n 1

/-- Generator specialization of the Cassini–Simson determinant identity: consecutive powers of `ω`
satisfy `(ω ^ n).re * (ω ^ (n + 1)).im - (ω ^ n).im * (ω ^ (n + 1)).re = (-a) ^ n`. -/
theorem cassini_omega_pow (n : ℕ) :
    ((ω : QuadraticAlgebra R a b) ^ n).re * ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im -
        ((ω : QuadraticAlgebra R a b) ^ n).im * ((ω : QuadraticAlgebra R a b) ^ (n + 1)).re =
      (-a) ^ n := by
  have hnorm : norm (ω : QuadraticAlgebra R a b) = -a := by simp [norm_def]
  simpa [hnorm] using cassini_pow (ω : QuadraticAlgebra R a b) n

/-- Imaginary-coordinate Cassini–Simson identity for powers of `ω` in `QuadraticAlgebra R a b`:
`a * ((ω ^ n).im * (ω ^ (n + 2)).im - (ω ^ (n + 1)).im ^ 2) = (-a) ^ (n + 1)`. -/
theorem a_mul_cassini_im_omega_pow (n : ℕ) :
    a * (((ω : QuadraticAlgebra R a b) ^ n).im * ((ω : QuadraticAlgebra R a b) ^ (n + 2)).im -
        ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im ^ 2) =
      (-a) ^ (n + 1) := by
  have h := cassini_omega_pow (R := R) (a := a) (b := b) (n + 1)
  rw [re_omega_pow_succ n, re_omega_pow_succ (n + 1)] at h
  calc
    a * (((ω : QuadraticAlgebra R a b) ^ n).im * ((ω : QuadraticAlgebra R a b) ^ (n + 2)).im -
        ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im ^ 2) =
      a * ((ω : QuadraticAlgebra R a b) ^ n).im * ((ω : QuadraticAlgebra R a b) ^ (n + 2)).im -
        ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im *
          (a * ((ω : QuadraticAlgebra R a b) ^ (n + 1)).im) := by ring
    _ = (-a) ^ (n + 1) := h

end PowerRecurrenceAndCassini

/-! ### 6. Concrete integer witnesses (Fibonacci quadratic algebra and matrix range) -/

section ConcreteWitnesses

/-- In the Fibonacci quadratic algebra `QuadraticAlgebra ℤ 1 1` (`ω ^ 2 = 1 + ω`), the imaginary
part of `ω ^ n` is the `n`-th Fibonacci number `Nat.fib n`. -/
theorem im_omega_pow_fib : ∀ n : ℕ,
    ((ω : QuadraticAlgebra ℤ 1 1) ^ n).im = (Nat.fib n : ℤ)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [im_omega_pow_add_two, one_mul, one_mul, im_omega_pow_fib (n + 1), im_omega_pow_fib n,
      Nat.fib_add_two, Nat.cast_add, add_comm]

/-- In `QuadraticAlgebra ℤ 1 1`, the real part of `ω ^ (n + 1)` is `Nat.fib n`. -/
theorem re_omega_pow_succ_fib (n : ℕ) :
    ((ω : QuadraticAlgebra ℤ 1 1) ^ (n + 1)).re = (Nat.fib n : ℤ) := by
  rw [re_omega_pow_succ, one_mul, im_omega_pow_fib]

/-- Cassini's identity for Fibonacci numbers, obtained by specializing `a_mul_cassini_im_omega_pow`
and `im_omega_pow_fib` in `QuadraticAlgebra ℤ 1 1`. -/
theorem fib_cassini_int (n : ℕ) :
    (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 1) := by
  have h := a_mul_cassini_im_omega_pow (R := ℤ) (a := 1) (b := 1) n
  simpa only [one_mul, im_omega_pow_fib] using h

/-- Concrete non-tautology witness on `Matrix (Fin 2) (Fin 2) ℤ`: there exist both a matrix in the
range of `leftMulMatrixAlgHom ℤ 1 1` (the Fibonacci companion matrix) and a matrix outside the
range (the elementary matrix `E₀₀`). -/
theorem exists_mem_and_not_mem_range_leftMulMatrixAlgHom_int :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, M ∈ (leftMulMatrixAlgHom ℤ 1 1).range) ∧
      ∃ N : Matrix (Fin 2) (Fin 2) ℤ, N ∉ (leftMulMatrixAlgHom ℤ 1 1).range := by
  refine ⟨⟨leftMulMatrixAlgHom ℤ 1 1 ω, ω, rfl⟩,
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | _, _ => 0, ?_⟩⟩
  rw [mem_range_leftMulMatrixAlgHom_iff]
  simp

end ConcreteWitnesses

end QuadraticAlgebra

module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Symmetrized Smoothers, Petrov–Galerkin Two-Grid Spectra, and Matrix Kaczmarz Relaxation

Algebraic, Hermitian/positive-definite, spectral, and global-convergence theory for symmetrized
relaxation smoothers, pre- and post-smoothed Petrov–Galerkin two-grid operators, and matrix Kaczmarz
normal-equation splittings:

1. **Left- and right-symmetrized smoothers (`Matrix.leftSymmSmoother`, `Matrix.rightSymmSmoother`)
   and Petrov–Galerkin two-grid error propagator (`Matrix.petrovGalerkinTwoGrid`)**:
   - Conjugate-transpose symmetries `(leftSymmSmoother A M)ᴴ = leftSymmSmoother Aᴴ M`,
     `(rightSymmSmoother A M)ᴴ = rightSymmSmoother Aᴴ M`, and duality
     `leftSymmSmoother A Mᴴ = rightSymmSmoother A M`.
   - Over any commutative star-ring, when `M` and `Mᴴ + M - A` are units, explicit inverse formulas,
     non-Hermitian multiplicative error-propagator factorizations
     `1 - (leftSymmSmoother A M)⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A)` and
     `1 - (rightSymmSmoother A M)⁻¹ * A = (1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A)`, coincidence when
     `M.IsHermitian`, and specialization of `(rightSymmSmoother A (D - L))⁻¹` to the symmetric
     Gauss–Seidel preconditioner `(D - U)⁻¹ * D * (D - L)⁻¹`.
2. **Hermiticity, completion of squares, positive definiteness, generalized eigenvalue bound, and
   Gram-orthonormality converse**:
   - When `A.IsHermitian`, both symmetrized smoothers are Hermitian and satisfy the
     completion-of-squares identities
     `leftSymmSmoother A M - A = (M - A) * (Mᴴ + M - A)⁻¹ * (M - A)ᴴ` and
     `rightSymmSmoother A M - A = (M - A)ᴴ * (Mᴴ + M - A)⁻¹ * (M - A)` whenever `Mᴴ + M - A` is a
     unit.
   - Over `[RCLike 𝕜]`, `(Mᴴ + M - A).PosDef` yields positive semidefiniteness of
     `leftSymmSmoother A M - A` and `rightSymmSmoother A M - A`, positive definiteness of both
     smoothers when `IsUnit M`, the generalized eigenvalue bound `lam ≤ 1` for nonzero generalized
     eigenvectors `A *ᵥ v = (algebraMap ℝ 𝕜 lam) • (M_sym *ᵥ v)`, and the full Gram-orthonormality
     converse from `Vᴴ * leftSymmSmoother A M * V = 1` (and its right-symmetrized counterpart).
3. **Cyclic two-grid spectral invariance**:
   - Characteristic-polynomial, spectrum, and spectral-radius equality between the pre- and
     post-smoothed Petrov–Galerkin operator `petrovGalerkinTwoGrid R_op A M P` and the consolidated
     single-smoother operator `amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)`,
     together with a concrete `Fin 2` → `Fin 1` positive-definite witness.
4. **Matrix Kaczmarz normal-equation splitting (`Matrix.kaczmarzFactor`, `Matrix.kaczmarzPrecond`)
   and unconditional global convergence**:
   - Normal-equation positivity `Matrix.posDef_mul_conjTranspose_self_of_isUnit`, invertibility of
     `kaczmarzFactor A` and `kaczmarzPrecond A` for nonsingular `A`, valid splitting structure,
     normal-equation equivalence `Matrix.mul_conjTranspose_self_mulVec_eq_iff`, and exact step
     intertwining between forward Gauss–Seidel on `(A * Aᴴ) *ᵥ y = b` and Kaczmarz on `A *ᵥ x = b`.
   - Similarity `1 - (kaczmarzPrecond A)⁻¹ * A = Aᴴ * gaussSeidelMatrix (A * Aᴴ) * (Aᴴ)⁻¹`,
     spectrum invariance, unconditional contraction
     `spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1`, global iterate convergence to
     `A⁻¹ *ᵥ b` over `ℂ`, and the invertible non-Hermitian zero-diagonal `Fin 2` witness
     `A = of ![![0, 1], ![2, 0]]` where direct Jacobi and Gauss–Seidel preconditioners are singular
     yet Kaczmarz converges globally.

## Main declarations

- `Matrix.leftSymmSmoother`, `Matrix.leftSymmSmoother_def`, `Matrix.conjTranspose_leftSymmSmoother`,
  `Matrix.rightSymmSmoother`, `Matrix.rightSymmSmoother_def`,
  `Matrix.conjTranspose_rightSymmSmoother`, `Matrix.leftSymmSmoother_conjTranspose`,
  `Matrix.petrovGalerkinTwoGrid`, `Matrix.petrovGalerkinTwoGrid_def`.
- `Matrix.isUnit_leftSymmSmoother`, `Matrix.isUnit_rightSymmSmoother`,
  `Matrix.inv_leftSymmSmoother`, `Matrix.inv_leftSymmSmoother_eq_add_sub`,
  `Matrix.inv_rightSymmSmoother`, `Matrix.inv_rightSymmSmoother_eq_add_sub`,
  `Matrix.one_sub_inv_leftSymmSmoother_mul`, `Matrix.one_sub_inv_rightSymmSmoother_mul`,
  `Matrix.leftSymmSmoother_eq_rightSymmSmoother_of_isHermitian`,
  `Matrix.IsHermitian.inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart`,
  `Matrix.inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart`.
- `Matrix.isHermitian_leftSymmSmoother`, `Matrix.isHermitian_rightSymmSmoother`,
  `Matrix.leftSymmSmoother_sub`, `Matrix.rightSymmSmoother_sub`,
  `Matrix.posSemidef_leftSymmSmoother_sub`, `Matrix.posSemidef_rightSymmSmoother_sub`,
  `Matrix.posDef_leftSymmSmoother`, `Matrix.posDef_rightSymmSmoother`,
  `Matrix.le_one_of_mulVec_eq_smul_leftSymmSmoother`,
  `Matrix.le_one_of_mulVec_eq_smul_rightSymmSmoother`,
  `Matrix.posDef_of_conjTranspose_mul_leftSymmSmoother_mul_eq_one`,
  `Matrix.posDef_of_conjTranspose_mul_rightSymmSmoother_mul_eq_one`.
- `Matrix.charpoly_petrovGalerkinTwoGrid_eq`, `Matrix.spectrum_petrovGalerkinTwoGrid_eq`,
  `Matrix.spectralRadius_petrovGalerkinTwoGrid_eq`,
  `Matrix.exists_leftSymmSmoother_petrovGalerkinTwoGrid_fin_two`.
- `Matrix.kaczmarzFactor`, `Matrix.kaczmarzFactor_def`, `Matrix.kaczmarzPrecond`,
  `Matrix.kaczmarzPrecond_def`, `Matrix.posDef_mul_conjTranspose_self_of_isUnit`,
  `Matrix.isUnit_kaczmarzFactor`, `Matrix.isUnit_kaczmarzPrecond`, `Matrix.inv_kaczmarzPrecond`,
  `Matrix.isMatrixSplitting_kaczmarzPrecond`, `Matrix.splittingIterMatrix_kaczmarzPrecond`,
  `Matrix.splittingStep_kaczmarzPrecond`, `Matrix.mul_conjTranspose_self_mulVec_eq_iff`,
  `Matrix.conjTranspose_mulVec_splittingStep_kaczmarzFactor`,
  `Matrix.conjTranspose_mulVec_splittingStep_kaczmarzFactor_eq_splittingStep`,
  `Matrix.one_sub_inv_kaczmarzPrecond_mul`, `Matrix.spectrum_one_sub_inv_kaczmarzPrecond_mul`,
  `Matrix.spectralRadius_one_sub_inv_kaczmarzPrecond_mul_lt_one`,
  `Matrix.tendsto_splittingStep_kaczmarzPrecond_iterate`,
  `Matrix.kaczmarz_zero_diag_nonHermitian_fin_two`,
  `Matrix.exists_kaczmarz_zero_diag_nonHermitian_fin_two`.

## References

* Ahsan Ali, James Brannick, Karsten Kahl, Oliver A. Krzysik, Jacob B. Schroder, et al.,
  *Generalized Optimal AMG Convergence Theory for Nonsymmetric and Indefinite Problems*,
  arXiv:2401.11146 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped Topology ComplexOrder

namespace Matrix

/-! ### Symmetrized smoothers and Petrov–Galerkin two-grid error propagator -/

section SymmetrizedSmootherDefs
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [StarRing R]

/-- The left-symmetrized smoother `Mᴴ * (Mᴴ + M - A)⁻¹ * M` associated with `(A, M)`. -/
noncomputable def leftSymmSmoother (A M : Matrix I I R) : Matrix I I R :=
  Mᴴ * (Mᴴ + M - A)⁻¹ * M

/-- Definitional expansion of `Matrix.leftSymmSmoother`. -/
theorem leftSymmSmoother_def (A M : Matrix I I R) :
    leftSymmSmoother A M = Mᴴ * (Mᴴ + M - A)⁻¹ * M := by rfl

/-- Evaluating `Matrix.leftSymmSmoother` at `M = 0` yields `0`. -/
@[simp, grind =] theorem leftSymmSmoother_zero_right (A : Matrix I I R) :
    leftSymmSmoother A 0 = 0 := by simp [leftSymmSmoother_def]

/-- For `(A, M) = (1, 1)`, `Matrix.leftSymmSmoother` equals `1`. -/
@[simp, grind =] theorem leftSymmSmoother_one :
    leftSymmSmoother (1 : Matrix I I R) 1 = 1 := by simp [leftSymmSmoother_def]

/-- Conjugate transposition maps `leftSymmSmoother A M` to `leftSymmSmoother Aᴴ M`. -/
@[simp, grind =] theorem conjTranspose_leftSymmSmoother (A M : Matrix I I R) :
    (leftSymmSmoother A M)ᴴ = leftSymmSmoother Aᴴ M := by
  rw [leftSymmSmoother_def, leftSymmSmoother_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm M Mᴴ, Matrix.mul_assoc]

/-- The right-symmetrized smoother `M * (Mᴴ + M - A)⁻¹ * Mᴴ` associated with `(A, M)`. -/
noncomputable def rightSymmSmoother (A M : Matrix I I R) : Matrix I I R :=
  M * (Mᴴ + M - A)⁻¹ * Mᴴ

/-- Definitional expansion of `Matrix.rightSymmSmoother`. -/
theorem rightSymmSmoother_def (A M : Matrix I I R) :
    rightSymmSmoother A M = M * (Mᴴ + M - A)⁻¹ * Mᴴ := by rfl

/-- Evaluating `Matrix.rightSymmSmoother` at `M = 0` yields `0`. -/
@[simp, grind =] theorem rightSymmSmoother_zero_right (A : Matrix I I R) :
    rightSymmSmoother A 0 = 0 := by simp [rightSymmSmoother_def]

/-- For `(A, M) = (1, 1)`, `Matrix.rightSymmSmoother` equals `1`. -/
@[simp, grind =] theorem rightSymmSmoother_one :
    rightSymmSmoother (1 : Matrix I I R) 1 = 1 := by simp [rightSymmSmoother_def]

/-- Conjugate transposition maps `rightSymmSmoother A M` to `rightSymmSmoother Aᴴ M`. -/
@[simp, grind =] theorem conjTranspose_rightSymmSmoother (A M : Matrix I I R) :
    (rightSymmSmoother A M)ᴴ = rightSymmSmoother Aᴴ M := by
  rw [rightSymmSmoother_def, rightSymmSmoother_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_sub, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm M Mᴴ, Matrix.mul_assoc]

/-- Exchanging `M` with `Mᴴ` swaps `leftSymmSmoother` into `rightSymmSmoother`. -/
@[simp, grind =] theorem leftSymmSmoother_conjTranspose (A M : Matrix I I R) :
    leftSymmSmoother A Mᴴ = rightSymmSmoother A M := by
  rw [leftSymmSmoother_def, rightSymmSmoother_def, conjTranspose_conjTranspose, add_comm M Mᴴ]

/-- Exchanging `M` with `Mᴴ` swaps `rightSymmSmoother` into `leftSymmSmoother`. -/
@[simp, grind =] theorem rightSymmSmoother_conjTranspose (A M : Matrix I I R) :
    rightSymmSmoother A Mᴴ = leftSymmSmoother A M := by
  rw [rightSymmSmoother_def, leftSymmSmoother_def, conjTranspose_conjTranspose, add_comm M Mᴴ]

end SymmetrizedSmootherDefs

section PetrovGalerkinTwoGridDefs
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [StarRing R]

/-- The pre- and post-smoothed Petrov–Galerkin two-grid error propagation operator
`(1 - (Mᴴ)⁻¹ * A) * amgErrorPropagation R_op A P * (1 - M⁻¹ * A)`. -/
noncomputable def petrovGalerkinTwoGrid (R_op : Matrix J I R) (A M : Matrix I I R)
    (P : Matrix I J R) : Matrix I I R :=
  (1 - (Mᴴ)⁻¹ * A) * amgErrorPropagation R_op A P * (1 - M⁻¹ * A)

/-- Definitional expansion of `Matrix.petrovGalerkinTwoGrid`. -/
theorem petrovGalerkinTwoGrid_def (R_op : Matrix J I R) (A M : Matrix I I R) (P : Matrix I J R) :
    petrovGalerkinTwoGrid R_op A M P =
      (1 - (Mᴴ)⁻¹ * A) * amgErrorPropagation R_op A P * (1 - M⁻¹ * A) := by rfl

/-- With zero prolongation `P = 0`, `petrovGalerkinTwoGrid` reduces to pure pre- and post-smoothing
`(1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A)`. -/
@[simp, grind =] theorem petrovGalerkinTwoGrid_zero_prolongation (R_op : Matrix J I R)
    (A M : Matrix I I R) :
    petrovGalerkinTwoGrid R_op A M (0 : Matrix I J R) = (1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A) := by
  simp [petrovGalerkinTwoGrid_def]

/-- With zero restriction `R_op = 0`, `petrovGalerkinTwoGrid` reduces to pure pre- and
post-smoothing `(1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A)`. -/
@[simp, grind =] theorem petrovGalerkinTwoGrid_zero_restriction (A M : Matrix I I R)
    (P : Matrix I J R) :
    petrovGalerkinTwoGrid (0 : Matrix J I R) A M P = (1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A) := by
  simp [petrovGalerkinTwoGrid_def]

/-- When the fine-grid operator vanishes (`A = 0`), `petrovGalerkinTwoGrid` equals `1`. -/
@[simp, grind =] theorem petrovGalerkinTwoGrid_zero_matrix (R_op : Matrix J I R)
    (M : Matrix I I R) (P : Matrix I J R) :
    petrovGalerkinTwoGrid R_op (0 : Matrix I I R) M P = 1 := by
  simp [petrovGalerkinTwoGrid_def]

end PetrovGalerkinTwoGridDefs

/-! ### Algebraic factorizations, symmetric Gauss–Seidel bridge, and completion of squares -/

section AlgebraicFactorizations
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [StarRing R]

private lemma isUnit_conjTranspose_of_isUnit {M : Matrix I I R} (hM : IsUnit M) : IsUnit Mᴴ := by
  rw [← star_eq_conjTranspose]; exact hM.star

/-- **Invertibility of `leftSymmSmoother`**: if `M` and `Mᴴ + M - A` are units, then
`leftSymmSmoother A M` is a unit. -/
theorem isUnit_leftSymmSmoother {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) : IsUnit (leftSymmSmoother A M) := by
  rw [leftSymmSmoother_def]
  exact ((isUnit_conjTranspose_of_isUnit hM).mul (isUnit_nonsing_inv_iff.mpr hS)).mul hM

/-- **Invertibility of `rightSymmSmoother`**: if `M` and `Mᴴ + M - A` are units, then
`rightSymmSmoother A M` is a unit. -/
theorem isUnit_rightSymmSmoother {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) : IsUnit (rightSymmSmoother A M) := by
  rw [← leftSymmSmoother_conjTranspose]
  refine isUnit_leftSymmSmoother (isUnit_conjTranspose_of_isUnit hM) ?_
  rwa [conjTranspose_conjTranspose, add_comm M Mᴴ]

/-- **Factored inverse of `leftSymmSmoother`**: when `M` and `Mᴴ + M - A` are units,
`(leftSymmSmoother A M)⁻¹ = M⁻¹ * (Mᴴ + M - A) * (Mᴴ)⁻¹`. -/
theorem inv_leftSymmSmoother {A M : Matrix I I R} (hM : IsUnit M) (hS : IsUnit (Mᴴ + M - A)) :
    (leftSymmSmoother A M)⁻¹ = M⁻¹ * (Mᴴ + M - A) * (Mᴴ)⁻¹ := by
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hdetMh : IsUnit Mᴴ.det := Mᴴ.isUnit_iff_isUnit_det.mp (isUnit_conjTranspose_of_isUnit hM)
  have hdetS : IsUnit (Mᴴ + M - A).det := (Mᴴ + M - A).isUnit_iff_isUnit_det.mp hS
  refine Matrix.inv_eq_right_inv ?_
  rw [leftSymmSmoother_def]
  calc
    Mᴴ * (Mᴴ + M - A)⁻¹ * M * (M⁻¹ * (Mᴴ + M - A) * (Mᴴ)⁻¹)
      = Mᴴ * (Mᴴ + M - A)⁻¹ * (M * M⁻¹) * (Mᴴ + M - A) * (Mᴴ)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Mᴴ * ((Mᴴ + M - A)⁻¹ * (Mᴴ + M - A)) * (Mᴴ)⁻¹ := by
          rw [mul_nonsing_inv M hdetM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Mᴴ * (Mᴴ)⁻¹ := by rw [nonsing_inv_mul _ hdetS, Matrix.mul_one]
    _ = 1 := mul_nonsing_inv Mᴴ hdetMh

/-- **Expanded inverse of `leftSymmSmoother`**: when `M` and `Mᴴ + M - A` are units,
`(leftSymmSmoother A M)⁻¹ = M⁻¹ + (Mᴴ)⁻¹ - M⁻¹ * A * (Mᴴ)⁻¹`. -/
theorem inv_leftSymmSmoother_eq_add_sub {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) :
    (leftSymmSmoother A M)⁻¹ = M⁻¹ + (Mᴴ)⁻¹ - M⁻¹ * A * (Mᴴ)⁻¹ := by
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hdetMh : IsUnit Mᴴ.det := Mᴴ.isUnit_iff_isUnit_det.mp (isUnit_conjTranspose_of_isUnit hM)
  rw [inv_leftSymmSmoother hM hS]
  calc
    M⁻¹ * (Mᴴ + M - A) * (Mᴴ)⁻¹
      = M⁻¹ * (Mᴴ * (Mᴴ)⁻¹) + (M⁻¹ * M) * (Mᴴ)⁻¹ - M⁻¹ * A * (Mᴴ)⁻¹ := by noncomm_ring
    _ = M⁻¹ + (Mᴴ)⁻¹ - M⁻¹ * A * (Mᴴ)⁻¹ := by
          rw [mul_nonsing_inv Mᴴ hdetMh, Matrix.mul_one, nonsing_inv_mul M hdetM, Matrix.one_mul]

/-- **Factored inverse of `rightSymmSmoother`**: when `M` and `Mᴴ + M - A` are units,
`(rightSymmSmoother A M)⁻¹ = (Mᴴ)⁻¹ * (Mᴴ + M - A) * M⁻¹`. -/
theorem inv_rightSymmSmoother {A M : Matrix I I R} (hM : IsUnit M) (hS : IsUnit (Mᴴ + M - A)) :
    (rightSymmSmoother A M)⁻¹ = (Mᴴ)⁻¹ * (Mᴴ + M - A) * M⁻¹ := by
  have hS' : IsUnit ((Mᴴ)ᴴ + Mᴴ - A) := by rwa [conjTranspose_conjTranspose, add_comm M Mᴴ]
  rw [← leftSymmSmoother_conjTranspose,
    inv_leftSymmSmoother (isUnit_conjTranspose_of_isUnit hM) hS',
    conjTranspose_conjTranspose, add_comm M Mᴴ]

/-- **Expanded inverse of `rightSymmSmoother`**: when `M` and `Mᴴ + M - A` are units,
`(rightSymmSmoother A M)⁻¹ = M⁻¹ + (Mᴴ)⁻¹ - (Mᴴ)⁻¹ * A * M⁻¹`. -/
theorem inv_rightSymmSmoother_eq_add_sub {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) :
    (rightSymmSmoother A M)⁻¹ = M⁻¹ + (Mᴴ)⁻¹ - (Mᴴ)⁻¹ * A * M⁻¹ := by
  have hS' : IsUnit ((Mᴴ)ᴴ + Mᴴ - A) := by rwa [conjTranspose_conjTranspose, add_comm M Mᴴ]
  rw [← leftSymmSmoother_conjTranspose,
    inv_leftSymmSmoother_eq_add_sub (isUnit_conjTranspose_of_isUnit hM) hS',
    conjTranspose_conjTranspose, add_comm (Mᴴ)⁻¹ M⁻¹]

/-- **Multiplicative error-propagator factorization for `leftSymmSmoother`**: over any commutative
star-ring (without assuming `A` is Hermitian), if `M` and `Mᴴ + M - A` are units, then
`1 - (leftSymmSmoother A M)⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A)`. -/
theorem one_sub_inv_leftSymmSmoother_mul {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) :
    1 - (leftSymmSmoother A M)⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A) := by
  rw [inv_leftSymmSmoother_eq_add_sub hM hS]; noncomm_ring

/-- **Multiplicative error-propagator factorization for `rightSymmSmoother`**: over any commutative
star-ring (without assuming `A` is Hermitian), if `M` and `Mᴴ + M - A` are units, then
`1 - (rightSymmSmoother A M)⁻¹ * A = (1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A)`. -/
theorem one_sub_inv_rightSymmSmoother_mul {A M : Matrix I I R} (hM : IsUnit M)
    (hS : IsUnit (Mᴴ + M - A)) :
    1 - (rightSymmSmoother A M)⁻¹ * A = (1 - (Mᴴ)⁻¹ * A) * (1 - M⁻¹ * A) := by
  rw [inv_rightSymmSmoother_eq_add_sub hM hS]; noncomm_ring

/-- If the smoother `M` is Hermitian, `leftSymmSmoother A M` equals `rightSymmSmoother A M`. -/
theorem leftSymmSmoother_eq_rightSymmSmoother_of_isHermitian (A : Matrix I I R)
    {M : Matrix I I R} (hM : M.IsHermitian) :
    leftSymmSmoother A M = rightSymmSmoother A M := by
  rw [← leftSymmSmoother_conjTranspose, hM.eq]

/-- **Hermiticity of `leftSymmSmoother`**: if `A` is Hermitian, then `leftSymmSmoother A M` is
Hermitian for every `M`. -/
theorem isHermitian_leftSymmSmoother {A : Matrix I I R} (hA : A.IsHermitian) (M : Matrix I I R) :
    (leftSymmSmoother A M).IsHermitian := by
  rw [IsHermitian, conjTranspose_leftSymmSmoother, hA.eq]

/-- **Hermiticity of `rightSymmSmoother`**: if `A` is Hermitian, then `rightSymmSmoother A M` is
Hermitian for every `M`. -/
theorem isHermitian_rightSymmSmoother {A : Matrix I I R} (hA : A.IsHermitian) (M : Matrix I I R) :
    (rightSymmSmoother A M).IsHermitian := by
  rw [IsHermitian, conjTranspose_rightSymmSmoother, hA.eq]

/-- **Completion of squares for `leftSymmSmoother`**: when `A` is Hermitian and `Mᴴ + M - A` is a
unit, `leftSymmSmoother A M - A = (M - A) * (Mᴴ + M - A)⁻¹ * (M - A)ᴴ`. -/
theorem leftSymmSmoother_sub {A M : Matrix I I R} (hA : A.IsHermitian)
    (hS : IsUnit (Mᴴ + M - A)) :
    leftSymmSmoother A M - A = (M - A) * (Mᴴ + M - A)⁻¹ * (M - A)ᴴ := by
  set S : Matrix I I R := Mᴴ + M - A
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hMA : M - A = S - Mᴴ := by simp only [S]; abel
  have hMAh : (M - A)ᴴ = S - M := by rw [conjTranspose_sub, hA.eq]; simp only [S]; abel
  rw [hMAh, hMA, leftSymmSmoother_def]
  calc
    Mᴴ * S⁻¹ * M - A
      = S - M - Mᴴ + Mᴴ * S⁻¹ * M := by simp only [S]; abel
    _ = (S * S⁻¹) * S - (S * S⁻¹) * M - Mᴴ * (S⁻¹ * S) + Mᴴ * S⁻¹ * M := by
          rw [mul_nonsing_inv S hdetS, nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one]
    _ = (S - Mᴴ) * S⁻¹ * (S - M) := by noncomm_ring

/-- **Completion of squares for `rightSymmSmoother`**: when `A` is Hermitian and `Mᴴ + M - A` is a
unit, `rightSymmSmoother A M - A = (M - A)ᴴ * (Mᴴ + M - A)⁻¹ * (M - A)`. -/
theorem rightSymmSmoother_sub {A M : Matrix I I R} (hA : A.IsHermitian)
    (hS : IsUnit (Mᴴ + M - A)) :
    rightSymmSmoother A M - A = (M - A)ᴴ * (Mᴴ + M - A)⁻¹ * (M - A) := by
  have hS' : IsUnit ((Mᴴ)ᴴ + Mᴴ - A) := by rwa [conjTranspose_conjTranspose, add_comm M Mᴴ]
  have h := leftSymmSmoother_sub hA hS'
  rw [leftSymmSmoother_conjTranspose, conjTranspose_conjTranspose, add_comm M Mᴴ,
    show Mᴴ - A = (M - A)ᴴ by rw [conjTranspose_sub, hA.eq], conjTranspose_conjTranspose] at h
  exact h

end AlgebraicFactorizations

section SymmetricGaussSeidelBridge
variable {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R] [StarRing R]

/-- **Hermitian symmetric Gauss–Seidel bridge**: on a finite linearly ordered index set, if `A` is
Hermitian and both `diagPart A - strictLowerNegPart A` and `diagPart A` are units, then
`(rightSymmSmoother A (diagPart A - strictLowerNegPart A))⁻¹` equals
`(diagPart A - strictUpperNegPart A)⁻¹ * diagPart A * (diagPart A - strictLowerNegPart A)⁻¹`. -/
theorem IsHermitian.inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart {A : Matrix I I R}
    (hA : A.IsHermitian) (hDL : IsUnit (A.diagPart - A.strictLowerNegPart))
    (hD : IsUnit A.diagPart) :
    (rightSymmSmoother A (A.diagPart - A.strictLowerNegPart))⁻¹ =
      (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
        (A.diagPart - A.strictLowerNegPart)⁻¹ := by
  have hDLh : (A.diagPart - A.strictLowerNegPart)ᴴ = A.diagPart - A.strictUpperNegPart := by
    rw [conjTranspose_sub, ← diagPart_conjTranspose, ← strictUpperNegPart_conjTranspose, hA.eq]
  have hsum : (A.diagPart - A.strictLowerNegPart)ᴴ + (A.diagPart - A.strictLowerNegPart) - A =
      A.diagPart := by
    rw [hDLh]
    conv_lhs => rhs; rw [eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
    abel
  have hS : IsUnit ((A.diagPart - A.strictLowerNegPart)ᴴ +
      (A.diagPart - A.strictLowerNegPart) - A) := by
    rw [hsum]; exact hD
  rw [inv_rightSymmSmoother hDL hS, hsum, hDLh]

/-- **Symmetric Gauss–Seidel preconditioner bridge**: over a commutative ring with trivial
involution on a finite linearly ordered index set, if `A` is symmetric and both
`diagPart A - strictLowerNegPart A` and `diagPart A` are units, then
`(rightSymmSmoother A (diagPart A - strictLowerNegPart A))⁻¹` equals
`(diagPart A - strictUpperNegPart A)⁻¹ * diagPart A * (diagPart A - strictLowerNegPart A)⁻¹`. -/
theorem inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart [TrivialStar R] {A : Matrix I I R}
    (hA : A.IsSymm) (hDL : IsUnit (A.diagPart - A.strictLowerNegPart))
    (hD : IsUnit A.diagPart) :
    (rightSymmSmoother A (A.diagPart - A.strictLowerNegPart))⁻¹ =
      (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
        (A.diagPart - A.strictLowerNegPart)⁻¹ :=
  (isHermitian_iff_isSymm.mpr hA).inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart hDL hD

end SymmetricGaussSeidelBridge

/-! ### Positive definiteness, generalized eigenvalue bound, and Gram-orthonormality converse -/

section PosDefAndEigenvalueBound
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Positive semidefiniteness of `leftSymmSmoother A M - A`**: over `[RCLike 𝕜]`, if `A` is
Hermitian and `Mᴴ + M - A` is positive definite, then `leftSymmSmoother A M - A` is positive
semidefinite. -/
theorem posSemidef_leftSymmSmoother_sub {A M : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hS : (Mᴴ + M - A).PosDef) : (leftSymmSmoother A M - A).PosSemidef := by
  rw [leftSymmSmoother_sub hA hS.isUnit]
  exact hS.inv.posSemidef.mul_mul_conjTranspose_same (M - A)

/-- **Positive semidefiniteness of `rightSymmSmoother A M - A`**: over `[RCLike 𝕜]`, if `A` is
Hermitian and `Mᴴ + M - A` is positive definite, then `rightSymmSmoother A M - A` is positive
semidefinite. -/
theorem posSemidef_rightSymmSmoother_sub {A M : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hS : (Mᴴ + M - A).PosDef) : (rightSymmSmoother A M - A).PosSemidef := by
  rw [rightSymmSmoother_sub hA hS.isUnit]
  exact hS.inv.posSemidef.conjTranspose_mul_mul_same (M - A)

/-- **Positive definiteness of `leftSymmSmoother`**: over `[RCLike 𝕜]`, if `Mᴴ + M - A` is positive
definite and `M` is a unit, then `leftSymmSmoother A M` is positive definite. -/
theorem posDef_leftSymmSmoother {A M : Matrix I I 𝕜} (hS : (Mᴴ + M - A).PosDef) (hM : IsUnit M) :
    (leftSymmSmoother A M).PosDef := by
  rw [leftSymmSmoother_def, ← star_eq_conjTranspose,
    Matrix.IsUnit.posDef_star_left_conjugate_iff hM, posDef_inv_iff]
  exact hS

/-- **Positive definiteness of `rightSymmSmoother`**: over `[RCLike 𝕜]`, if `Mᴴ + M - A` is positive
definite and `M` is a unit, then `rightSymmSmoother A M` is positive definite. -/
theorem posDef_rightSymmSmoother {A M : Matrix I I 𝕜} (hS : (Mᴴ + M - A).PosDef) (hM : IsUnit M) :
    (rightSymmSmoother A M).PosDef := by
  rw [rightSymmSmoother_def, ← star_eq_conjTranspose,
    Matrix.IsUnit.posDef_star_right_conjugate_iff hM, posDef_inv_iff]
  exact hS

/-- **Generalized eigenvalue upper bound for `leftSymmSmoother`**: if `A` is Hermitian,
`Mᴴ + M - A` is positive definite, `M` is a unit, `v ≠ 0`, and
`A *ᵥ v = (algebraMap ℝ 𝕜 lam) • (leftSymmSmoother A M *ᵥ v)`, then `lam ≤ 1`. -/
theorem le_one_of_mulVec_eq_smul_leftSymmSmoother {A M : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hS : (Mᴴ + M - A).PosDef) (hM : IsUnit M) {lam : ℝ} {v : I → 𝕜} (hv : v ≠ 0)
    (heig : A *ᵥ v = (algebraMap ℝ 𝕜 lam) • (leftSymmSmoother A M *ᵥ v)) : lam ≤ 1 := by
  have hM_pos : 0 < RCLike.re (star v ⬝ᵥ (leftSymmSmoother A M *ᵥ v)) :=
    (posDef_leftSymmSmoother hS hM).re_dotProduct_pos hv
  have hsub_nn : 0 ≤ RCLike.re (star v ⬝ᵥ ((leftSymmSmoother A M - A) *ᵥ v)) :=
    (posSemidef_leftSymmSmoother_sub hA hS).re_dotProduct_nonneg v
  have hquad : star v ⬝ᵥ ((leftSymmSmoother A M - A) *ᵥ v) =
      ((1 - lam : ℝ) : 𝕜) * (star v ⬝ᵥ (leftSymmSmoother A M *ᵥ v)) := by
    rw [sub_mulVec, heig, RCLike.algebraMap_eq_ofReal, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    push_cast; ring
  rw [hquad, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at hsub_nn
  linarith [nonneg_of_mul_nonneg_left hsub_nn hM_pos]

/-- **Generalized eigenvalue upper bound for `rightSymmSmoother`**: if `A` is Hermitian,
`Mᴴ + M - A` is positive definite, `M` is a unit, `v ≠ 0`, and
`A *ᵥ v = (algebraMap ℝ 𝕜 lam) • (rightSymmSmoother A M *ᵥ v)`, then `lam ≤ 1`. -/
theorem le_one_of_mulVec_eq_smul_rightSymmSmoother {A M : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hS : (Mᴴ + M - A).PosDef) (hM : IsUnit M) {lam : ℝ} {v : I → 𝕜} (hv : v ≠ 0)
    (heig : A *ᵥ v = (algebraMap ℝ 𝕜 lam) • (rightSymmSmoother A M *ᵥ v)) : lam ≤ 1 := by
  have hS' : ((Mᴴ)ᴴ + Mᴴ - A).PosDef := by rwa [conjTranspose_conjTranspose, add_comm M Mᴴ]
  rw [← leftSymmSmoother_conjTranspose] at heig
  exact le_one_of_mulVec_eq_smul_leftSymmSmoother hA hS' (isUnit_conjTranspose_of_isUnit hM) hv heig

/-- **Gram-orthonormality converse for `leftSymmSmoother`**: over `[RCLike 𝕜]`, if `A` is Hermitian
and `V : Matrix I I 𝕜` satisfies `Vᴴ * leftSymmSmoother A M * V = 1`, then `V`, `M`, and
`Mᴴ + M - A` are units, both `leftSymmSmoother A M` and `Mᴴ + M - A` are positive definite, and
`leftSymmSmoother A M - A` is positive semidefinite. -/
theorem posDef_of_conjTranspose_mul_leftSymmSmoother_mul_eq_one {A M V : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hV : Vᴴ * leftSymmSmoother A M * V = 1) :
    IsUnit V ∧ IsUnit M ∧ IsUnit (Mᴴ + M - A) ∧
      (leftSymmSmoother A M).PosDef ∧ (Mᴴ + M - A).PosDef ∧
      (leftSymmSmoother A M - A).PosSemidef := by
  by_cases hI : Nonempty I
  · have hdet1 : (Vᴴ * (Mᴴ * (Mᴴ + M - A)⁻¹ * M) * V).det ≠ 0 := by
      rw [← leftSymmSmoother_def, hV, det_one]; exact one_ne_zero
    rw [det_mul, det_mul, det_mul, det_mul, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff,
      mul_ne_zero_iff] at hdet1
    have hV_unit : IsUnit V := V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet1.2)
    have hM_unit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet1.1.2.2)
    have hSinv_unit : IsUnit (Mᴴ + M - A)⁻¹ :=
      (Mᴴ + M - A)⁻¹.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet1.1.2.1.2)
    have hS_unit : IsUnit (Mᴴ + M - A) := isUnit_nonsing_inv_iff.mp hSinv_unit
    have hL_pd : (leftSymmSmoother A M).PosDef := by
      rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hV_unit, star_eq_conjTranspose, hV]
      exact PosDef.one
    have hS_pd : (Mᴴ + M - A).PosDef := by
      have hL' := hL_pd
      rwa [leftSymmSmoother_def, ← star_eq_conjTranspose,
        Matrix.IsUnit.posDef_star_left_conjugate_iff hM_unit, posDef_inv_iff] at hL'
    exact ⟨hV_unit, hM_unit, hS_unit, hL_pd, hS_pd, posSemidef_leftSymmSmoother_sub hA hS_pd⟩
  · have hE : IsEmpty I := not_nonempty_iff.mp hI
    have hV_unit : IsUnit V := Subsingleton.elim V 1 ▸ isUnit_one
    have hM_unit : IsUnit M := Subsingleton.elim M 1 ▸ isUnit_one
    have hS_unit : IsUnit (Mᴴ + M - A) := Subsingleton.elim (Mᴴ + M - A) 1 ▸ isUnit_one
    have hS_pd : (Mᴴ + M - A).PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
      rw [IsHermitian, conjTranspose_sub, conjTranspose_add, conjTranspose_conjTranspose,
        add_comm M Mᴴ, hA.eq]
    exact ⟨hV_unit, hM_unit, hS_unit, posDef_leftSymmSmoother hS_pd hM_unit, hS_pd,
      posSemidef_leftSymmSmoother_sub hA hS_pd⟩

/-- **Gram-orthonormality converse for `rightSymmSmoother`**: over `[RCLike 𝕜]`, if `A` is Hermitian
and `V : Matrix I I 𝕜` satisfies `Vᴴ * rightSymmSmoother A M * V = 1`, then `V`, `M`, and
`Mᴴ + M - A` are units, both `rightSymmSmoother A M` and `Mᴴ + M - A` are positive definite, and
`rightSymmSmoother A M - A` is positive semidefinite. -/
theorem posDef_of_conjTranspose_mul_rightSymmSmoother_mul_eq_one {A M V : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hV : Vᴴ * rightSymmSmoother A M * V = 1) :
    IsUnit V ∧ IsUnit M ∧ IsUnit (Mᴴ + M - A) ∧
      (rightSymmSmoother A M).PosDef ∧ (Mᴴ + M - A).PosDef ∧
      (rightSymmSmoother A M - A).PosSemidef := by
  rw [← leftSymmSmoother_conjTranspose] at hV
  obtain ⟨hV_u, hMh_u, hS'_u, hL_pd, hS'_pd, -⟩ :=
    posDef_of_conjTranspose_mul_leftSymmSmoother_mul_eq_one hA hV
  rw [leftSymmSmoother_conjTranspose] at hL_pd
  rw [conjTranspose_conjTranspose, add_comm M Mᴴ] at hS'_u hS'_pd
  have hM_u : IsUnit M := by
    simpa only [conjTranspose_conjTranspose] using isUnit_conjTranspose_of_isUnit hMh_u
  exact ⟨hV_u, hM_u, hS'_u, hL_pd, hS'_pd, posSemidef_rightSymmSmoother_sub hA hS'_pd⟩

end PosDefAndEigenvalueBound

/-! ### Cyclic two-grid spectral invariance -/

section CyclicTwoGridSpectrum

section CommRing
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [StarRing R]

/-- **Cyclic two-grid characteristic-polynomial invariance**: whenever `M` and `Mᴴ + M - A` are
units over a commutative star-ring, the pre- and post-smoothed Petrov–Galerkin operator
`petrovGalerkinTwoGrid R_op A M P` has the same characteristic polynomial as the consolidated
single-smoother operator `amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)`. -/
theorem charpoly_petrovGalerkinTwoGrid_eq (R_op : Matrix J I R) {A M : Matrix I I R}
    (hM : IsUnit M) (hS : IsUnit (Mᴴ + M - A)) (P : Matrix I J R) :
    (petrovGalerkinTwoGrid R_op A M P).charpoly =
      (amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)).charpoly := by
  rw [petrovGalerkinTwoGrid_def, Matrix.mul_assoc,
    charpoly_mul_comm (1 - (Mᴴ)⁻¹ * A) (amgErrorPropagation R_op A P * (1 - M⁻¹ * A)),
    Matrix.mul_assoc, ← one_sub_inv_leftSymmSmoother_mul hM hS]

end CommRing

section Field
variable {I J 𝔽 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field 𝔽] [StarRing 𝔽]

/-- **Cyclic two-grid spectrum invariance**: over any star-field `𝔽`, whenever `M` and `Mᴴ + M - A`
are units, `petrovGalerkinTwoGrid R_op A M P` and
`amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)` share the same spectrum. -/
theorem spectrum_petrovGalerkinTwoGrid_eq (R_op : Matrix J I 𝔽) {A M : Matrix I I 𝔽}
    (hM : IsUnit M) (hS : IsUnit (Mᴴ + M - A)) (P : Matrix I J 𝔽) :
    spectrum 𝔽 (petrovGalerkinTwoGrid R_op A M P) =
      spectrum 𝔽 (amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)) := by
  ext μ
  simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_petrovGalerkinTwoGrid_eq R_op hM hS P]

end Field

section RCLike
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- **Cyclic two-grid spectral-radius invariance**: over `[RCLike 𝕜]`, whenever `M` and
`Mᴴ + M - A` are units, `petrovGalerkinTwoGrid R_op A M P` and
`amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)` share equal spectral radii. -/
theorem spectralRadius_petrovGalerkinTwoGrid_eq (R_op : Matrix J I 𝕜) {A M : Matrix I I 𝕜}
    (hM : IsUnit M) (hS : IsUnit (Mᴴ + M - A)) (P : Matrix I J 𝕜) :
    spectralRadius 𝕜 (petrovGalerkinTwoGrid R_op A M P) =
      spectralRadius 𝕜 (amgErrorPropagation R_op A P * (1 - (leftSymmSmoother A M)⁻¹ * A)) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_petrovGalerkinTwoGrid_eq R_op hM hS P]

/-- **Nontrivial `Fin 2` → `Fin 1` witness for symmetrized smoothing and Petrov–Galerkin two-grid
invariance**: over `ℝ`, with `A = 1`, `M = 2 • 1`, and constant prolongation `P = (1, 1)ᵀ`, both
`(Mᴴ + M - A).PosDef` and `(leftSymmSmoother A M).PosDef` hold, `leftSymmSmoother A M - A` is
nonzero positive semidefinite, and `petrovGalerkinTwoGrid Pᴴ A M P` is a nonzero operator sharing
the spectrum of `amgErrorPropagation Pᴴ A P * (1 - (leftSymmSmoother A M)⁻¹ * A)`. -/
theorem exists_leftSymmSmoother_petrovGalerkinTwoGrid_fin_two :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ IsUnit M ∧ (Mᴴ + M - A).PosDef ∧
        (leftSymmSmoother A M).PosDef ∧ (leftSymmSmoother A M - A).PosSemidef ∧
        leftSymmSmoother A M - A ≠ 0 ∧ petrovGalerkinTwoGrid Pᴴ A M P ≠ 0 ∧
        spectrum ℝ (petrovGalerkinTwoGrid Pᴴ A M P) =
          spectrum ℝ (amgErrorPropagation Pᴴ A P * (1 - (leftSymmSmoother A M)⁻¹ * A)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hA : A.PosDef := PosDef.one
  have hMinv_mul : M * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    simp only [M, smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hM : IsUnit M := isUnit_iff_exists_inv.mpr ⟨(2⁻¹ : ℝ) • 1, hMinv_mul⟩
  have hMinv : M⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.inv_eq_right_inv hMinv_mul
  have hMh : Mᴴ = M := by simp [M]
  have hS_eq : Mᴴ + M - A = diagonal (fun _ : Fin 2 ↦ (3 : ℝ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M, A]; norm_num
    · simp [M, A, hij]
  have hS_pd : (Mᴴ + M - A).PosDef := by
    rw [hS_eq]; exact PosDef.diagonal fun _ ↦ by norm_num
  have hS_inv : (Mᴴ + M - A)⁻¹ = diagonal (fun _ : Fin 2 ↦ (3⁻¹ : ℝ)) :=
    Matrix.inv_eq_right_inv <| by
      rw [hS_eq, diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have hsub_ne : leftSymmSmoother A M - A ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [leftSymmSmoother_def, hS_inv, hMh] at h00
    simp only [M, A, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, diagonal_apply_eq,
      smul_eq_mul] at h00
    norm_num at h00
  have hAc_inv : (amgCoarseMatrix Pᴴ A P)⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j
      simp [amgCoarseMatrix_def, A, P, Matrix.mul_apply]
  have hPG_ne : petrovGalerkinTwoGrid Pᴴ A M P ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [petrovGalerkinTwoGrid_def, hMh, hMinv, amgErrorPropagation_def, amgCoarseCorrection_def,
      hAc_inv] at h00
    simp only [A, P, Matrix.mul_one, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.of_apply, star_trivial,
      smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one] at h00
    norm_num at h00
  exact ⟨A, M, P, hA, hM, hS_pd, posDef_leftSymmSmoother hS_pd hM,
    posSemidef_leftSymmSmoother_sub hA.isHermitian hS_pd, hsub_ne, hPG_ne,
    spectrum_petrovGalerkinTwoGrid_eq Pᴴ hM hS_pd.isUnit P⟩

end RCLike

end CyclicTwoGridSpectrum

/-! ### Kaczmarz normal-equation splitting and unconditional global convergence -/

section KaczmarzDefs
variable {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R] [StarRing R]

/-- The Kaczmarz normal-equation Gauss–Seidel factor
`diagPart (A * Aᴴ) - strictLowerNegPart (A * Aᴴ)` of `A`. -/
def kaczmarzFactor (A : Matrix I I R) : Matrix I I R :=
  diagPart (A * Aᴴ) - strictLowerNegPart (A * Aᴴ)

/-- Definitional expansion of `Matrix.kaczmarzFactor`. -/
theorem kaczmarzFactor_def (A : Matrix I I R) :
    kaczmarzFactor A = diagPart (A * Aᴴ) - strictLowerNegPart (A * Aᴴ) := by rfl

/-- Evaluating `Matrix.kaczmarzFactor` at `0` yields `0`. -/
@[simp, grind =] theorem kaczmarzFactor_zero : kaczmarzFactor (0 : Matrix I I R) = 0 := by
  simp [kaczmarzFactor_def]

/-- Evaluating `Matrix.kaczmarzFactor` at `1` yields `1`. -/
@[simp, grind =] theorem kaczmarzFactor_one : kaczmarzFactor (1 : Matrix I I R) = 1 := by
  ext i j
  by_cases hij : j < i
  · simp [kaczmarzFactor_def, hij, hij.ne']
  · simp [kaczmarzFactor_def, hij]

/-- `Matrix.kaczmarzFactor A` is always lower triangular. -/
theorem isLowerTriangular_kaczmarzFactor (A : Matrix I I R) :
    (kaczmarzFactor A).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij; simp [kaczmarzFactor_def, hij.ne, not_lt_of_gt hij]

/-- The Kaczmarz splitting preconditioner `kaczmarzFactor A * (Aᴴ)⁻¹`. -/
noncomputable def kaczmarzPrecond (A : Matrix I I R) : Matrix I I R :=
  kaczmarzFactor A * (Aᴴ)⁻¹

/-- Definitional expansion of `Matrix.kaczmarzPrecond`. -/
theorem kaczmarzPrecond_def (A : Matrix I I R) :
    kaczmarzPrecond A = kaczmarzFactor A * (Aᴴ)⁻¹ := by rfl

/-- Evaluating `Matrix.kaczmarzPrecond` at `0` yields `0`. -/
@[simp, grind =] theorem kaczmarzPrecond_zero : kaczmarzPrecond (0 : Matrix I I R) = 0 := by
  simp [kaczmarzPrecond_def]

/-- Evaluating `Matrix.kaczmarzPrecond` at `1` yields `1`. -/
@[simp, grind =] theorem kaczmarzPrecond_one : kaczmarzPrecond (1 : Matrix I I R) = 1 := by
  simp [kaczmarzPrecond_def]

end KaczmarzDefs

section NormalEquationAction
variable {I R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- **Normal-equation associative solution equivalence**: `(A * Aᴴ) *ᵥ y = b` if and only if
`A *ᵥ (Aᴴ *ᵥ y) = b`. -/
theorem mul_conjTranspose_self_mulVec_eq_iff (A : Matrix I I R) (b y : I → R) :
    (A * Aᴴ) *ᵥ y = b ↔ A *ᵥ (Aᴴ *ᵥ y) = b := by rw [mulVec_mulVec]

end NormalEquationAction

section NormalEquationPosDef
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Normal-equation positive definiteness**: for every invertible square matrix `A` over
`[RCLike 𝕜]`, the normal-equation matrix `A * Aᴴ` is Hermitian positive definite. -/
theorem posDef_mul_conjTranspose_self_of_isUnit {A : Matrix I I 𝕜} (hA : IsUnit A) :
    (A * Aᴴ).PosDef :=
  PosDef.mul_conjTranspose_self A (vecMul_injective_iff_isUnit.mpr hA)

end NormalEquationPosDef

section KaczmarzTheory
variable {I 𝕜 : Type*} [LinearOrder I] [Fintype I] [RCLike 𝕜]

/-- **Invertibility of `kaczmarzFactor`**: when `A` is invertible over `[RCLike 𝕜]`,
`kaczmarzFactor A` is invertible. -/
theorem isUnit_kaczmarzFactor {A : Matrix I I 𝕜} (hA : IsUnit A) : IsUnit (kaczmarzFactor A) := by
  have hPD : (A * Aᴴ).PosDef := posDef_mul_conjTranspose_self_of_isUnit hA
  rw [kaczmarzFactor_def]
  exact (isMatrixSplitting_gaussSeidel (fun i ↦ (hPD.diag_pos (i := i)).ne')).isUnit

/-- **Invertibility of `kaczmarzPrecond`**: when `A` is invertible over `[RCLike 𝕜]`,
`kaczmarzPrecond A` is invertible. -/
theorem isUnit_kaczmarzPrecond {A : Matrix I I 𝕜} (hA : IsUnit A) :
    IsUnit (kaczmarzPrecond A) := by
  rw [kaczmarzPrecond_def]
  exact (isUnit_kaczmarzFactor hA).mul
    (isUnit_nonsing_inv_iff.mpr (isUnit_conjTranspose_of_isUnit hA))

/-- **Explicit inverse of `kaczmarzPrecond`**: when `A` is invertible over `[RCLike 𝕜]`,
`(kaczmarzPrecond A)⁻¹ = Aᴴ * (kaczmarzFactor A)⁻¹`. -/
theorem inv_kaczmarzPrecond {A : Matrix I I 𝕜} (hA : IsUnit A) :
    (kaczmarzPrecond A)⁻¹ = Aᴴ * (kaczmarzFactor A)⁻¹ := by
  have hdetAh : IsUnit Aᴴ.det := Aᴴ.isUnit_iff_isUnit_det.mp (isUnit_conjTranspose_of_isUnit hA)
  have hdetN : IsUnit (kaczmarzFactor A).det :=
    (kaczmarzFactor A).isUnit_iff_isUnit_det.mp (isUnit_kaczmarzFactor hA)
  refine Matrix.inv_eq_right_inv ?_
  rw [kaczmarzPrecond_def]
  calc
    kaczmarzFactor A * (Aᴴ)⁻¹ * (Aᴴ * (kaczmarzFactor A)⁻¹)
      = kaczmarzFactor A * ((Aᴴ)⁻¹ * Aᴴ) * (kaczmarzFactor A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = kaczmarzFactor A * (kaczmarzFactor A)⁻¹ := by rw [nonsing_inv_mul Aᴴ hdetAh, Matrix.mul_one]
    _ = 1 := mul_nonsing_inv (kaczmarzFactor A) hdetN

/-- **Kaczmarz nonsingular matrix splitting**: when `A` is invertible over `[RCLike 𝕜]`,
`(kaczmarzPrecond A, kaczmarzPrecond A - A)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_kaczmarzPrecond {A : Matrix I I 𝕜} (hA : IsUnit A) :
    A.IsMatrixSplitting (kaczmarzPrecond A) (kaczmarzPrecond A - A) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_kaczmarzPrecond hA, (sub_sub_cancel _ _).symm⟩

/-- **Kaczmarz iteration matrix identity**: when `A` is invertible, the iteration matrix of the
Kaczmarz splitting equals `1 - (kaczmarzPrecond A)⁻¹ * A`. -/
theorem splittingIterMatrix_kaczmarzPrecond {A : Matrix I I 𝕜} (hA : IsUnit A) :
    splittingIterMatrix (kaczmarzPrecond A) (kaczmarzPrecond A - A) =
      1 - (kaczmarzPrecond A)⁻¹ * A := by
  rw [← one_sub_splittingIterMatrix (isMatrixSplitting_kaczmarzPrecond hA), sub_sub_cancel]

/-- **Residual-preconditioning step for Kaczmarz**: when `A` is invertible, one Kaczmarz step equals
`x + (kaczmarzPrecond A)⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem splittingStep_kaczmarzPrecond {A : Matrix I I 𝕜} (hA : IsUnit A) (b x : I → 𝕜) :
    splittingStep (kaczmarzPrecond A) (kaczmarzPrecond A - A) b x =
      x + (kaczmarzPrecond A)⁻¹ *ᵥ (b - A *ᵥ x) :=
  splittingStep_eq_add_inv_mulVec_sub (isMatrixSplitting_kaczmarzPrecond hA) b x

/-- **Kaczmarz normal-equation Gauss–Seidel residual intertwining**: mapping one forward
Gauss–Seidel step on `(A * Aᴴ) *ᵥ y = b` by `Aᴴ` yields
`Aᴴ *ᵥ y + (kaczmarzPrecond A)⁻¹ *ᵥ (b - A *ᵥ (Aᴴ *ᵥ y))`. -/
theorem conjTranspose_mulVec_splittingStep_kaczmarzFactor {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b y : I → 𝕜) :
    Aᴴ *ᵥ splittingStep (kaczmarzFactor A) (strictUpperNegPart (A * Aᴴ)) b y =
      Aᴴ *ᵥ y + (kaczmarzPrecond A)⁻¹ *ᵥ (b - A *ᵥ (Aᴴ *ᵥ y)) := by
  have hPD : (A * Aᴴ).PosDef := posDef_mul_conjTranspose_self_of_isUnit hA
  have hGS := splittingStep_gaussSeidel (A := A * Aᴴ) (fun i ↦ (hPD.diag_pos (i := i)).ne') b y
  rw [← kaczmarzFactor_def] at hGS
  rw [hGS, mulVec_add, mulVec_mulVec, ← inv_kaczmarzPrecond hA, mulVec_mulVec]

/-- **Kaczmarz step intertwining**: mapping one forward Gauss–Seidel step on `(A * Aᴴ) *ᵥ y = b` by
`Aᴴ` produces one stationary Kaczmarz step at `x = Aᴴ *ᵥ y`. -/
theorem conjTranspose_mulVec_splittingStep_kaczmarzFactor_eq_splittingStep {A : Matrix I I 𝕜}
    (hA : IsUnit A) (b y : I → 𝕜) :
    Aᴴ *ᵥ splittingStep (kaczmarzFactor A) (strictUpperNegPart (A * Aᴴ)) b y =
      splittingStep (kaczmarzPrecond A) (kaczmarzPrecond A - A) b (Aᴴ *ᵥ y) := by
  rw [conjTranspose_mulVec_splittingStep_kaczmarzFactor hA b y,
    splittingStep_kaczmarzPrecond hA b (Aᴴ *ᵥ y)]

/-- **Similarity of Kaczmarz error propagator to normal-equation Gauss–Seidel**: when `A` is
invertible over `[RCLike 𝕜]`,
`1 - (kaczmarzPrecond A)⁻¹ * A = Aᴴ * gaussSeidelMatrix (A * Aᴴ) * (Aᴴ)⁻¹`. -/
theorem one_sub_inv_kaczmarzPrecond_mul {A : Matrix I I 𝕜} (hA : IsUnit A) :
    1 - (kaczmarzPrecond A)⁻¹ * A = Aᴴ * gaussSeidelMatrix (A * Aᴴ) * (Aᴴ)⁻¹ := by
  have hPD : (A * Aᴴ).PosDef := posDef_mul_conjTranspose_self_of_isUnit hA
  have hdetAh : IsUnit Aᴴ.det := Aᴴ.isUnit_iff_isUnit_det.mp (isUnit_conjTranspose_of_isUnit hA)
  have hGS_split := isMatrixSplitting_gaussSeidel (A := A * Aᴴ)
    (fun i ↦ (hPD.diag_pos (i := i)).ne')
  have hGS_one := one_sub_splittingIterMatrix hGS_split
  rw [← gaussSeidelMatrix_eq_splittingIterMatrix, ← kaczmarzFactor_def] at hGS_one
  have hGS_eq : gaussSeidelMatrix (A * Aᴴ) = 1 - (kaczmarzFactor A)⁻¹ * (A * Aᴴ) := by
    rw [← hGS_one, sub_sub_cancel]
  rw [hGS_eq, inv_kaczmarzPrecond hA]
  calc
    1 - Aᴴ * (kaczmarzFactor A)⁻¹ * A
      = Aᴴ * (Aᴴ)⁻¹ - Aᴴ * (kaczmarzFactor A)⁻¹ * A * (Aᴴ * (Aᴴ)⁻¹) := by
          rw [mul_nonsing_inv Aᴴ hdetAh, Matrix.mul_one]
    _ = Aᴴ * (1 - (kaczmarzFactor A)⁻¹ * (A * Aᴴ)) * (Aᴴ)⁻¹ := by noncomm_ring

/-- **Spectrum equality between Kaczmarz and normal-equation Gauss–Seidel**: when `A` is invertible
over `[RCLike 𝕜]`, `1 - (kaczmarzPrecond A)⁻¹ * A` and `gaussSeidelMatrix (A * Aᴴ)` have the same
spectrum over `𝕜`. -/
theorem spectrum_one_sub_inv_kaczmarzPrecond_mul {A : Matrix I I 𝕜} (hA : IsUnit A) :
    spectrum 𝕜 (1 - (kaczmarzPrecond A)⁻¹ * A) = spectrum 𝕜 (gaussSeidelMatrix (A * Aᴴ)) := by
  have hdetAh : IsUnit Aᴴ.det := Aᴴ.isUnit_iff_isUnit_det.mp (isUnit_conjTranspose_of_isUnit hA)
  have hchar : (1 - (kaczmarzPrecond A)⁻¹ * A).charpoly =
      (gaussSeidelMatrix (A * Aᴴ)).charpoly := by
    rw [one_sub_inv_kaczmarzPrecond_mul hA,
      charpoly_mul_comm (Aᴴ * gaussSeidelMatrix (A * Aᴴ)) (Aᴴ)⁻¹,
      ← Matrix.mul_assoc, nonsing_inv_mul Aᴴ hdetAh, Matrix.one_mul]
  ext μ
  simp only [mem_spectrum_iff_isRoot_charpoly, hchar]

end KaczmarzTheory

section KaczmarzComplexConvergence
variable {I : Type*} [LinearOrder I] [Fintype I]

/-- **Unconditional spectral-radius contraction of Kaczmarz relaxation**: for every invertible
matrix `A : Matrix I I ℂ`, `spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1`. -/
theorem spectralRadius_one_sub_inv_kaczmarzPrecond_mul_lt_one {A : Matrix I I ℂ} (hA : IsUnit A) :
    spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1 := by
  have hPD : (A * Aᴴ).PosDef := posDef_mul_conjTranspose_self_of_isUnit hA
  rw [spectralRadius_eq_of_unital, spectrum_one_sub_inv_kaczmarzPrecond_mul hA,
    ← spectralRadius_eq_of_unital]
  exact (hPD.isHermitian.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef
    (fun i ↦ hPD.diag_pos)).mpr hPD

/-- **Unconditional global convergence of matrix Kaczmarz relaxation**: for every invertible matrix
`A : Matrix I I ℂ`, right-hand side `b : I → ℂ`, and initial vector `x₀ : I → ℂ`, the stationary
Kaczmarz iterates converge to the exact solution `A⁻¹ *ᵥ b`. -/
theorem tendsto_splittingStep_kaczmarzPrecond_iterate {A : Matrix I I ℂ} (hA : IsUnit A)
    (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (kaczmarzPrecond A) (kaczmarzPrecond A - A) b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b)) := by
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_kaczmarzPrecond hA) hA).mpr ?_ b x₀
  rw [splittingIterMatrix_kaczmarzPrecond hA]
  exact spectralRadius_one_sub_inv_kaczmarzPrecond_mul_lt_one hA

/-- **Zero-diagonal non-Hermitian separation witness on `Fin 2` over `ℂ`**: for the explicit matrix
`A = Matrix.of ![![0, 1], ![2, 0]]`, `A` is invertible and non-Hermitian, both its Jacobi
preconditioner `diagPart A` and its forward Gauss–Seidel preconditioner
`diagPart A - strictLowerNegPart A` are singular, yet `kaczmarzPrecond A` forms a valid splitting of
`A` with `spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1`. -/
theorem kaczmarz_zero_diag_nonHermitian_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![2, 0]]
    IsUnit A ∧ ¬ A.IsHermitian ∧ ¬ IsUnit (diagPart A) ∧
      ¬ IsUnit (diagPart A - strictLowerNegPart A) ∧
      A.IsMatrixSplitting (kaczmarzPrecond A) (kaczmarzPrecond A - A) ∧
      spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![2, 0]]
  have hA : IsUnit A := isUnit_iff_exists_inv.mpr ⟨Matrix.of ![![0, (2 : ℂ)⁻¹], ![1, 0]], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hnotH : ¬ A.IsHermitian := fun hH ↦ by
    have h01 := congr_fun (congr_fun hH.eq 0) 1
    simp [A] at h01
  have hnotD : ¬ IsUnit (diagPart A) := by
    rw [isUnit_diagPart_iff]; push Not; exact ⟨0, by simp [A]⟩
  have hnotGS : ¬ IsUnit (diagPart A - strictLowerNegPart A) := fun hGS ↦ by
    have hdet_u : IsUnit (diagPart A - strictLowerNegPart A).det :=
      (diagPart A - strictLowerNegPart A).isUnit_iff_isUnit_det.mp hGS
    have hlow : (diagPart A - strictLowerNegPart A).IsLowerTriangular := fun i j hij ↦ by
      change i < j at hij; simp [hij.ne, not_lt_of_gt hij]
    have hdet0 : (diagPart A - strictLowerNegPart A).det = 0 := by
      rw [det_of_isLowerTriangular _ hlow]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [A])
    rw [hdet0] at hdet_u
    exact not_isUnit_zero hdet_u
  exact ⟨hA, hnotH, hnotD, hnotGS, isMatrixSplitting_kaczmarzPrecond hA,
    spectralRadius_one_sub_inv_kaczmarzPrecond_mul_lt_one hA⟩

/-- Existential form of `Matrix.kaczmarz_zero_diag_nonHermitian_fin_two`. -/
theorem exists_kaczmarz_zero_diag_nonHermitian_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit A ∧ ¬ A.IsHermitian ∧ ¬ IsUnit (diagPart A) ∧
        ¬ IsUnit (diagPart A - strictLowerNegPart A) ∧
        A.IsMatrixSplitting (kaczmarzPrecond A) (kaczmarzPrecond A - A) ∧
        spectralRadius ℂ (1 - (kaczmarzPrecond A)⁻¹ * A) < 1 :=
  ⟨Matrix.of ![![0, 1], ![2, 0]], kaczmarz_zero_diag_nonHermitian_fin_two⟩

end KaczmarzComplexConvergence

end Matrix

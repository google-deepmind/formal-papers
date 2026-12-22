module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Monotone Matrices, Discrete Maximum Principles, and the Strang–Fix Cotangent Criterion

This module develops reusable matrix-theoretic, functional-analytic, and trigonometric foundations
for discrete maximum principles (DMPs) in Galerkin finite element discretizations:

1. **Monotone matrices and M-matrix / Stieltjes bridges (`Matrix.IsMonotone`)**: inverse
   nonnegativity (`IsUnit A ∧ A⁻¹.IsEntrywiseNonneg`), closure under transposition, multiplication,
   and simultaneous permutation, equivalence with inverse monotonicity (`0 ≤ A *ᵥ x → 0 ≤ x` and
   `A *ᵥ y ≤ 0 → y ≤ 0`), inclusion of Stieltjes matrices and real nonsingular M-matrices
   (`Matrix.IsStieltjes.isMonotone`, `Matrix.IsStieltjes.isNonsingularMMatrix`,
   `Matrix.IsNonsingularMMatrix.isMonotone`), and the Ostrowski–Varga characterization
   `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isMonotone`.
2. **Abstract finite element discrete maximum principles (`FiniteElement`)**: equivalence between
   the discrete Galerkin weak formulation on `Submodule.span ℝ (Set.range Φ)` and the linear system
   `Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i)`, unique solvability for invertible and
   positive definite stiffness matrices, pointwise and supremum nonpositivity / nonnegativity
   preservation for linear combinations of nonnegative basis functions, measure-theoretic load
   vector sign preservation (`∫ x in s, f x * φ i x ∂μ`), and end-to-end Galerkin DMPs.
3. **Strang–Fix trigonometric cotangent-sum sign criterion (`Real`)**: the identity
   `Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β)` on `(0, π)` and exact
   equivalences relating the signs of `Real.cot α + Real.cot β`,
   `-(1 / 2) * (Real.cot α + Real.cot β)`, and `-(1 / 6) * (ℓ * Real.cot α + ℓ * Real.cot β)` to
   the angle-sum inequalities `α + β ≤ π`, `α + β < π`, and `α + β = π`.
4. **Non-vacuity and sharpness witnesses**: concrete `2 × 2` Stieltjes/monotone/M-matrix and
   positive-definite non-Z-matrix counterexample witnesses, obtuse-angle Strang–Fix witnesses, and
   a concrete two-node Galerkin DMP witness.

## Main declarations

* `Matrix.IsMonotone`, `Matrix.isMonotone_def`, `Matrix.isMonotone_iff`,
  `Matrix.IsMonotone.isUnit`, `Matrix.IsMonotone.inv_isEntrywiseNonneg`,
  `Matrix.IsMonotone.inv_apply_nonneg`, `Matrix.IsMonotone.det_ne_zero`,
  `Matrix.IsMonotone.mulVec_injective`, `Matrix.IsMonotone.existsUnique_mulVec_eq`,
  `Matrix.isMonotone_one`, `Matrix.IsMonotone.transpose`, `Matrix.isMonotone_transpose_iff`,
  `Matrix.IsMonotone.mul`, `Matrix.isMonotone_submatrix_equiv_iff`.
* `Matrix.IsMonotone.nonneg_of_mulVec_nonneg`, `Matrix.IsMonotone.nonpos_of_mulVec_nonpos`,
  `Matrix.IsMonotone.le_of_mulVec_le`, `Matrix.IsMonotone.nonpos_of_mulVec_eq`,
  `Matrix.IsMonotone.nonneg_of_mulVec_eq`, `Matrix.isMonotone_iff_forall_mulVec_nonneg`,
  `Matrix.isMonotone_iff_forall_mulVec_nonpos`.
* `Matrix.IsStieltjes.isMonotone`, `Matrix.IsStieltjes.nonpos_of_mulVec_nonpos`,
  `Matrix.IsStieltjes.nonpos_of_mulVec_eq`, `Matrix.IsStieltjes.isNonsingularMMatrix`,
  `Matrix.IsNonsingularMMatrix.isMonotone`,
  `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isMonotone`.
* `FiniteElement.galerkin_weak_iff_mulVec_eq`,
  `FiniteElement.existsUnique_galerkin_solution_of_isUnit`,
  `FiniteElement.existsUnique_galerkin_solution_of_posDef`.
* `FiniteElement.nodal_nonpos_of_isMonotone`, `FiniteElement.femApprox_nonpos_of_isMonotone`,
  `FiniteElement.sSup_femApprox_nonpos_of_isMonotone`,
  `FiniteElement.femApprox_nonneg_of_isMonotone`,
  `FiniteElement.sInf_femApprox_nonneg_of_isMonotone`,
  `FiniteElement.femApprox_le_of_isMonotone`,
  `FiniteElement.femApprox_nonpos_of_isStieltjes`,
  `FiniteElement.sSup_femApprox_nonpos_of_isStieltjes`,
  `FiniteElement.femApprox_nonneg_of_isStieltjes`,
  `FiniteElement.sInf_femApprox_nonneg_of_isStieltjes`,
  `FiniteElement.femApprox_nonpos_of_posDef_of_isZMatrix`,
  `FiniteElement.sSup_femApprox_nonpos_of_posDef_of_isZMatrix`.
* `FiniteElement.loadVec_nonpos_of_ae_restrict`, `FiniteElement.loadVec_nonpos_of_nonpos`,
  `FiniteElement.loadVec_nonneg_of_ae_restrict`, `FiniteElement.loadVec_nonneg_of_nonneg`,
  `FiniteElement.dmp_of_isMonotone_integral`, `FiniteElement.dmp_of_isStieltjes_integral`,
  `FiniteElement.dmp_of_isStieltjes_integral_ae`,
  `FiniteElement.dmp_of_posDef_isZMatrix_integral`,
  `FiniteElement.dmp_of_galerkin_isZMatrix`,
  `FiniteElement.dmp_of_galerkin_coercive_isZMatrix`.
* `Real.cot_add_cot_eq_of_sin_ne_zero`, `Real.cot_add_cot_eq`, `Real.cot_add_cot_nonneg_iff`,
  `Real.cot_add_cot_pos_iff`, `Real.cot_add_cot_eq_zero_iff`,
  `Real.neg_mul_cot_add_cot_nonpos_iff`, `Real.neg_mul_cot_add_cot_neg_iff`,
  `Real.neg_half_cot_add_cot_nonpos_iff`, `Real.neg_half_cot_add_cot_neg_iff`,
  `Real.neg_sixth_mul_cot_add_nonpos_iff`, `Real.neg_sixth_mul_cot_add_neg_iff`.
* `Matrix.exists_isStieltjes_isMonotone_isNonsingularMMatrix_twoByTwo`,
  `Matrix.exists_posDef_not_isZMatrix_not_isMonotone_twoByTwo`,
  `Real.exists_obtuse_cot_add_cot_neg_witness`, `Real.exists_obtuse_cot_add_cot_pos_witness`,
  `FiniteElement.exists_galerkin_dmp_witness`.

## References

* Leonid Berezansky, Elena Braverman, *Exponential stability of systems of vector delay
  differential equations with applications to second order equations*, arXiv:2101.04732 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Monotone Matrices, Stieltjes Matrices, and Nonsingular M-Matrices -/

namespace Matrix

section MonotoneDefs

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A finite square matrix `A : Matrix ι ι R` is **monotone** (in the sense of Collatz and Varga)
if `A` is invertible (`IsUnit A`) and its inverse `A⁻¹` is entrywise nonnegative. -/
def IsMonotone [LE R] (A : Matrix ι ι R) : Prop :=
  IsUnit A ∧ A⁻¹.IsEntrywiseNonneg

/-- Definitional expansion of `Matrix.IsMonotone`. -/
theorem isMonotone_def [LE R] (A : Matrix ι ι R) :
    A.IsMonotone ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  Iff.rfl

/-- `A.IsMonotone` holds if and only if `A` is a unit and `A⁻¹` is entrywise nonnegative. -/
@[simp, grind =]
theorem isMonotone_iff [LE R] {A : Matrix ι ι R} :
    A.IsMonotone ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  Iff.rfl

/-- Every monotone matrix is a unit in `Matrix ι ι R`. -/
theorem IsMonotone.isUnit [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone) : IsUnit A :=
  hA.1

/-- The inverse of a monotone matrix is entrywise nonnegative. -/
theorem IsMonotone.inv_isEntrywiseNonneg [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone) :
    A⁻¹.IsEntrywiseNonneg :=
  hA.2

/-- Every entry `(A⁻¹) i j` of the inverse of a monotone matrix is nonnegative. -/
theorem IsMonotone.inv_apply_nonneg [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone) (i j : ι) :
    0 ≤ A⁻¹ i j :=
  hA.2.apply i j

/-- Every monotone matrix over a nontrivial commutative ring has nonzero determinant. -/
theorem IsMonotone.det_ne_zero [LE R] [Nontrivial R] {A : Matrix ι ι R} (hA : A.IsMonotone) :
    A.det ≠ 0 :=
  ((isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero

/-- Multiplication of vectors by a monotone matrix is injective. -/
theorem IsMonotone.mulVec_injective [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone) :
    Function.Injective A.mulVec := fun x y hxy ↦ by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  calc
    x = (A⁻¹ * A) *ᵥ x := by rw [nonsing_inv_mul A hdet, one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ x) := by rw [mulVec_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [hxy]
    _ = (A⁻¹ * A) *ᵥ y := by rw [mulVec_mulVec]
    _ = y := by rw [nonsing_inv_mul A hdet, one_mulVec]

/-- For every monotone matrix `A` and right-hand side `f`, the linear system `A *ᵥ y = f` has a
unique solution `y = A⁻¹ *ᵥ f`. -/
theorem IsMonotone.existsUnique_mulVec_eq [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone)
    (f : ι → R) : ∃! y : ι → R, A *ᵥ y = f := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨A⁻¹ *ᵥ f, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  · exact hA.mulVec_injective (by rw [hy, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec])

/-- The identity matrix is monotone whenever `0 ≤ 1`. -/
theorem isMonotone_one [PartialOrder R] [ZeroLEOneClass R] :
    (1 : Matrix ι ι R).IsMonotone := by
  refine ⟨isUnit_one, ?_⟩
  rw [inv_one]
  exact isEntrywiseNonneg_one

/-- Transposition preserves `Matrix.IsMonotone`. -/
theorem IsMonotone.transpose [LE R] {A : Matrix ι ι R} (hA : A.IsMonotone) : Aᵀ.IsMonotone := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_transpose]
    exact (isUnit_iff_isUnit_det A).mp hA.isUnit
  · rw [← transpose_nonsing_inv]
    exact hA.inv_isEntrywiseNonneg.transpose

/-- A square matrix is monotone if and only if its transpose is monotone. -/
theorem isMonotone_transpose_iff [LE R] {A : Matrix ι ι R} : Aᵀ.IsMonotone ↔ A.IsMonotone :=
  ⟨fun h ↦ by simpa using h.transpose, IsMonotone.transpose⟩

/-- The product of two monotone matrices over an ordered commutative ring is monotone. -/
theorem IsMonotone.mul [PartialOrder R] [IsOrderedRing R] {A B : Matrix ι ι R}
    (hA : A.IsMonotone) (hB : B.IsMonotone) : (A * B).IsMonotone := by
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have hinv : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [mul_nonsing_inv B hdetB]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := mul_nonsing_inv A hdetA
  refine ⟨hA.isUnit.mul hB.isUnit, ?_⟩
  rw [hinv]
  exact hB.inv_isEntrywiseNonneg.mul hA.inv_isEntrywiseNonneg

/-- Simultaneous reindexing along a bijection preserves and reflects `Matrix.IsMonotone`. -/
theorem isMonotone_submatrix_equiv_iff [Fintype κ] [DecidableEq κ] [LE R]
    {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsMonotone ↔ A.IsMonotone := by
  have hunit : IsUnit (A.submatrix e e) ↔ IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  have hinv : (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
    by_cases hu : IsUnit A.det
    · refine Matrix.inv_eq_right_inv ?_
      rw [submatrix_mul_equiv, mul_nonsing_inv A hu, submatrix_one_equiv]
    · have hu' : ¬ IsUnit (A.submatrix e e).det := by
        rwa [det_submatrix_equiv_self]
      simp [nonsing_inv_apply_not_isUnit _ hu, nonsing_inv_apply_not_isUnit _ hu']
  rw [isMonotone_iff, isMonotone_iff, hunit, hinv]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j ↦ h.apply (e i) (e j)⟩
  simpa using h.apply (e.symm i) (e.symm j)

end MonotoneDefs

section MonotoneOrder

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- **Inverse monotonicity (nonnegativity)**: if `A` is monotone and `0 ≤ A *ᵥ x`, then `0 ≤ x`. -/
theorem IsMonotone.nonneg_of_mulVec_nonneg {A : Matrix ι ι R} (hA : A.IsMonotone) {x : ι → R}
    (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hx_eq : x = A⁻¹ *ᵥ (A *ᵥ x) := by
    rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
  intro i
  rw [hx_eq]
  exact hA.inv_isEntrywiseNonneg.mulVec_nonneg hx i

/-- **Inverse monotonicity (nonpositivity)**: if `A` is monotone and `A *ᵥ y ≤ 0`, then `y ≤ 0`. -/
theorem IsMonotone.nonpos_of_mulVec_nonpos {A : Matrix ι ι R} (hA : A.IsMonotone) {y : ι → R}
    (hy : A *ᵥ y ≤ 0) : y ≤ 0 := by
  have hnn : 0 ≤ A *ᵥ (-y) := by
    rw [mulVec_neg]
    intro i
    exact neg_nonneg.mpr (hy i)
  have hneg := hA.nonneg_of_mulVec_nonneg hnn
  intro i
  exact neg_nonneg.mp (hneg i)

/-- **Comparison monotonicity**: if `A` is monotone and `A *ᵥ x ≤ A *ᵥ y`, then `x ≤ y`. -/
theorem IsMonotone.le_of_mulVec_le {A : Matrix ι ι R} (hA : A.IsMonotone) {x y : ι → R}
    (hxy : A *ᵥ x ≤ A *ᵥ y) : x ≤ y := by
  have hnn : 0 ≤ A *ᵥ (y - x) := by
    rw [mulVec_sub]
    intro i
    exact sub_nonneg.mpr (hxy i)
  intro i
  exact sub_nonneg.mp (hA.nonneg_of_mulVec_nonneg hnn i)

/-- Entrywise nonpositivity of solutions to `A *ᵥ y = f` for a monotone matrix `A` and
nonpositive right-hand side `f`. -/
theorem IsMonotone.nonpos_of_mulVec_eq {A : Matrix ι ι R} (hA : A.IsMonotone) {y f : ι → R}
    (hsys : A *ᵥ y = f) (hf : ∀ i, f i ≤ 0) : ∀ i, y i ≤ 0 :=
  hA.nonpos_of_mulVec_nonpos (hsys.symm ▸ hf)

/-- Entrywise nonnegativity of solutions to `A *ᵥ y = f` for a monotone matrix `A` and
nonnegative right-hand side `f`. -/
theorem IsMonotone.nonneg_of_mulVec_eq {A : Matrix ι ι R} (hA : A.IsMonotone) {y f : ι → R}
    (hsys : A *ᵥ y = f) (hf : ∀ i, 0 ≤ f i) : ∀ i, 0 ≤ y i :=
  hA.nonneg_of_mulVec_nonneg (hsys.symm ▸ hf)

/-- **Collatz–Varga inverse-monotonicity characterization**: a square matrix `A` over an ordered
commutative ring is monotone if and only if `A` is invertible and `0 ≤ A *ᵥ x` implies `0 ≤ x` for
every vector `x`. -/
theorem isMonotone_iff_forall_mulVec_nonneg {A : Matrix ι ι R} :
    A.IsMonotone ↔ IsUnit A ∧ ∀ x : ι → R, 0 ≤ A *ᵥ x → 0 ≤ x := by
  refine ⟨fun hA ↦ ⟨hA.isUnit, fun _ hx ↦ hA.nonneg_of_mulVec_nonneg hx⟩, fun ⟨hunit, hmono⟩ ↦ ?_⟩
  refine ⟨hunit, fun i j ↦ ?_⟩
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
  let x : ι → R := A⁻¹ *ᵥ Pi.single j (1 : R)
  have hAx : A *ᵥ x = Pi.single j (1 : R) := by
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hnn : 0 ≤ A *ᵥ x := by
    rw [hAx]
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hx : 0 ≤ x := hmono x hnn
  simpa [x, Matrix.mulVec_single_one] using hx i

/-- Dual inverse-monotonicity characterization: `A` is monotone if and only if `A` is invertible
and `A *ᵥ y ≤ 0` implies `y ≤ 0` for every vector `y`. -/
theorem isMonotone_iff_forall_mulVec_nonpos {A : Matrix ι ι R} :
    A.IsMonotone ↔ IsUnit A ∧ ∀ y : ι → R, A *ᵥ y ≤ 0 → y ≤ 0 := by
  rw [isMonotone_iff_forall_mulVec_nonneg]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hnn : 0 ≤ A *ᵥ (-y) := by
      rw [mulVec_neg]
      intro i
      exact neg_nonneg.mpr (hy i)
    intro i
    exact neg_nonneg.mp (h (-y) hnn i)
  · have hnp : A *ᵥ (-x) ≤ 0 := by
      rw [mulVec_neg]
      intro i
      exact neg_nonpos.mpr (hx i)
    intro i
    exact neg_nonpos.mp (h (-x) hnp i)

end MonotoneOrder

section StieltjesAndMMatrix

/-- Nonpositivity preservation for Stieltjes matrices over any linearly ordered commutative ring:
`M *ᵥ y ≤ 0` implies `y ≤ 0`. -/
theorem IsStieltjes.nonpos_of_mulVec_nonpos {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : Matrix ι ι R} (hM : M.IsStieltjes) {y : ι → R}
    (hy : M *ᵥ y ≤ 0) : y ≤ 0 := by
  have hnn : 0 ≤ M *ᵥ (-y) := by
    rw [mulVec_neg]
    intro i
    exact neg_nonneg.mpr (hy i)
  intro i
  exact neg_nonneg.mp (hM.nonneg_of_mulVec_nonneg hnn i)

/-- Entrywise nonpositivity of solutions to `M *ᵥ y = f` for a Stieltjes matrix `M` and
nonpositive right-hand side `f`. -/
theorem IsStieltjes.nonpos_of_mulVec_eq {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : Matrix ι ι R} (hM : M.IsStieltjes) {y f : ι → R}
    (hsys : M *ᵥ y = f) (hf : ∀ i, f i ≤ 0) : ∀ i, y i ≤ 0 :=
  hM.nonpos_of_mulVec_nonpos (hsys.symm ▸ hf)

/-- Every Stieltjes matrix over a linearly ordered field is monotone. -/
theorem IsStieltjes.isMonotone {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : Matrix ι ι K} (hM : M.IsStieltjes) : M.IsMonotone :=
  ⟨hM.isUnit, fun i j ↦ hM.inv_apply_nonneg i j⟩

/-- Every real Stieltjes matrix is a nonsingular M-matrix. -/
theorem IsStieltjes.isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsStieltjes) : M.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hM.isZMatrix, isPMatrix_of_posDef hM.posDef⟩

/-- Every real nonsingular M-matrix is monotone (via its nonnegative Neumann series resolvent). -/
theorem IsNonsingularMMatrix.isMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) : A.IsMonotone := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
  exact ⟨isUnit_smul_one_sub_of_perronRoot_lt hρ,
    fun i j ↦ inv_smul_one_sub_nonneg_of_perronRoot_lt hN hρ i j⟩

/-- **Ostrowski–Varga characterization of nonsingular M-matrices**: a real square matrix `A` is a
nonsingular M-matrix if and only if `A` is both a Z-matrix and a monotone matrix. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_isMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ A.IsMonotone := by
  refine ⟨fun hA ↦ ⟨hA.isZMatrix, hA.isMonotone⟩, fun ⟨hZ, hM⟩ ↦ ?_⟩
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ, ?_⟩
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hM.isUnit
  let v : ι → ℝ := A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hAv : A *ᵥ v = fun _ ↦ (1 : ℝ) := by
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    have hv_nonneg : 0 ≤ v i := hM.inv_isEntrywiseNonneg.mulVec_nonneg (fun _ ↦ zero_le_one) i
    refine lt_of_le_of_ne hv_nonneg fun h0 ↦ ?_
    have hsum0 : ∑ j : ι, A⁻¹ i j = 0 := by
      simpa [v, mulVec, dotProduct] using h0.symm
    have hrow0 : ∀ j : ι, A⁻¹ i j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hM.inv_apply_nonneg i k).mp hsum0 j
        (Finset.mem_univ j)
    have h1 : (A⁻¹ * A) i i = 1 := by rw [nonsing_inv_mul A hdet, one_apply_eq]
    have h0' : (A⁻¹ * A) i i = 0 := by
      simp [Matrix.mul_apply, hrow0]
    linarith
  let B : Matrix ι ι ℝ := A * diagonal v
  have hB_apply : ∀ i j, B i j = A i j * v j := fun i j ↦ by simp [B]
  have hB_rowSum : ∀ i, ∑ j : ι, B i j = 1 := fun i ↦ by
    have h1 := congrFun hAv i
    simpa [B, mulVec, dotProduct, hB_apply] using h1
  have hB_off : ∀ i, B.offDiagRowSum i = B i i - 1 := fun i ↦ by
    rw [offDiagRowSum_def]
    have hneg : ∑ j ∈ Finset.univ.erase i, ‖B i j‖ = - ∑ j ∈ Finset.univ.erase i, B i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hBij : B i j ≤ 0 := by
        rw [hB_apply]
        exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (hv_pos j).le
      rw [Real.norm_eq_abs, abs_of_nonpos hBij]
    have hsplit : B i i + ∑ j ∈ Finset.univ.erase i, B i j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hB_rowSum i]
    linarith
  have hB_diag : ∀ i, 0 < B i i := fun i ↦ by
    have hoff_nn : 0 ≤ B.offDiagRowSum i := by
      rw [offDiagRowSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [hB_off i]
  have hB_dom : B.IsStrictlyRowDiagDominant := fun i ↦ by
    rw [hB_off i, Real.norm_eq_abs, abs_of_pos (hB_diag i)]
    linarith
  have hBP : B.IsPMatrix := isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hB_dom hB_diag
  exact (isPMatrix_mul_diagonal_iff hv_pos).mp hBP

end StieltjesAndMMatrix

end Matrix

/-! ### 2. Abstract Finite Element Discrete Maximum Principle -/

namespace FiniteElement

section GalerkinSystem

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

/-- **Discrete Galerkin weak-formulation equivalence**: a coefficient vector `y : I → ℝ` satisfies
the Galerkin variational equation `a (∑ j, y j • Φ j) v = L v` for all
`v ∈ Submodule.span ℝ (Set.range Φ)` if and only if `y` solves the stiffness linear system
`Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i)`. -/
theorem galerkin_weak_iff_mulVec_eq (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (Φ : I → V)
    (y : I → ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v) ↔
      Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i) := by
  constructor
  · intro hweak
    funext i
    rw [Matrix.mulVec_galerkinStiffness_apply]
    exact hweak (Φ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hsys v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      have hi := congrFun hsys i
      rwa [Matrix.mulVec_galerkinStiffness_apply] at hi
    · simp
    · intro x z _ _ hx hz
      rw [map_add, map_add, hx, hz]
    · intro c x _ hx
      rw [map_smul, map_smul, hx]

/-- Unique solvability of the discrete Galerkin problem when `Matrix.galerkinStiffness a Φ` is a
unit. -/
theorem existsUnique_galerkin_solution_of_isUnit [DecidableEq I] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {Φ : I → V} (hu : IsUnit (Matrix.galerkinStiffness a Φ)) (L : V →ₗ[ℝ] ℝ) :
    ∃! y : I → ℝ, ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v := by
  have hdet : IsUnit (Matrix.galerkinStiffness a Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨(Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ fun i ↦ L (Φ i), ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [galerkin_weak_iff_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  · have hsys := (galerkin_weak_iff_mulVec_eq a L Φ y).mp hy
    calc
      y = ((Matrix.galerkinStiffness a Φ)⁻¹ * Matrix.galerkinStiffness a Φ) *ᵥ y := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ (Matrix.galerkinStiffness a Φ *ᵥ y) := by
        rw [Matrix.mulVec_mulVec]
      _ = (Matrix.galerkinStiffness a Φ)⁻¹ *ᵥ fun i ↦ L (Φ i) := by rw [hsys]

/-- Unique solvability of the discrete Galerkin problem when `Matrix.galerkinStiffness a Φ` is
symmetric positive definite. -/
theorem existsUnique_galerkin_solution_of_posDef {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hpd : (Matrix.galerkinStiffness a Φ).PosDef) (L : V →ₗ[ℝ] ℝ) :
    ∃! y : I → ℝ, ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v := by
  classical
  have hu : IsUnit (Matrix.galerkinStiffness a Φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hpd.det_pos.ne'.isUnit
  exact existsUnique_galerkin_solution_of_isUnit hu L

end GalerkinSystem

section PointwiseDMP

variable {I X : Type*} [Fintype I]

/-- Nonpositivity of nodal coefficients `y` for a monotone stiffness matrix `A` solving `A *ᵥ y = F`
with `F ≤ 0`. -/
theorem nodal_nonpos_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) : ∀ i, y i ≤ 0 :=
  hA.nonpos_of_mulVec_eq hsys hF

/-- Pointwise nonpositivity of a finite element expansion `∑ i, y i * φ i x` whenever the stiffness
matrix `A` is monotone, `A *ᵥ y = F ≤ 0`, and the basis functions `φ i` are nonnegative. -/
theorem femApprox_nonpos_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) (x : X) : ∑ i, y i * φ i x ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hA.nonpos_of_mulVec_eq hsys hF i)
    (hφ i x)

/-- **Supremum discrete maximum principle for monotone matrices**: on any nonempty set `s : Set X`,
`sSup ((fun x ↦ ∑ i, y i * φ i x) '' s) ≤ 0`. -/
theorem sSup_femApprox_nonpos_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) {s : Set X} (hs : s.Nonempty) :
    sSup ((fun x ↦ ∑ i, y i * φ i x) '' s) ≤ 0 :=
  csSup_le (hs.image _) <| by
    rintro _ ⟨x, _, rfl⟩
    exact femApprox_nonpos_of_isMonotone hA hsys hF hφ x

/-- Dual pointwise nonnegativity preservation for a monotone stiffness matrix `A` with `0 ≤ F`
and nonnegative basis functions `φ`. -/
theorem femApprox_nonneg_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, 0 ≤ F i) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) (x : X) : 0 ≤ ∑ i, y i * φ i x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.nonneg_of_mulVec_eq hsys hF i) (hφ i x)

/-- **Infimum discrete minimum principle for monotone matrices**: on any nonempty set `s : Set X`,
`0 ≤ sInf ((fun x ↦ ∑ i, y i * φ i x) '' s)`. -/
theorem sInf_femApprox_nonneg_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, 0 ≤ F i) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) {s : Set X} (hs : s.Nonempty) :
    0 ≤ sInf ((fun x ↦ ∑ i, y i * φ i x) '' s) :=
  le_csInf (hs.image _) <| by
    rintro _ ⟨x, _, rfl⟩
    exact femApprox_nonneg_of_isMonotone hA hsys hF hφ x

/-- **Discrete comparison principle for monotone matrices**: if `A *ᵥ y₁ = F₁`, `A *ᵥ y₂ = F₂`,
`F₁ ≤ F₂`, and `0 ≤ φ`, then `∑ i, y₁ i * φ i x ≤ ∑ i, y₂ i * φ i x` for every `x`. -/
theorem femApprox_le_of_isMonotone [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {y₁ y₂ F₁ F₂ : I → ℝ} (h₁ : A *ᵥ y₁ = F₁) (h₂ : A *ᵥ y₂ = F₂) (hF : ∀ i, F₁ i ≤ F₂ i)
    {φ : I → X → ℝ} (hφ : ∀ i x, 0 ≤ φ i x) (x : X) :
    ∑ i, y₁ i * φ i x ≤ ∑ i, y₂ i * φ i x := by
  have hy : y₁ ≤ y₂ := hA.le_of_mulVec_le (by rw [h₁, h₂]; exact hF)
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hy i) (hφ i x)

/-- Pointwise nonpositivity preservation for a Stieltjes stiffness matrix `A`. -/
theorem femApprox_nonpos_of_isStieltjes {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) (x : X) : ∑ i, y i * φ i x ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hA.nonpos_of_mulVec_eq hsys hF i)
    (hφ i x)

/-- Supremum discrete maximum principle for a Stieltjes stiffness matrix `A`. -/
theorem sSup_femApprox_nonpos_of_isStieltjes {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) {s : Set X} (hs : s.Nonempty) :
    sSup ((fun x ↦ ∑ i, y i * φ i x) '' s) ≤ 0 :=
  csSup_le (hs.image _) <| by
    rintro _ ⟨x, _, rfl⟩
    exact femApprox_nonpos_of_isStieltjes hA hsys hF hφ x

/-- Dual pointwise nonnegativity preservation for a Stieltjes stiffness matrix `A`. -/
theorem femApprox_nonneg_of_isStieltjes {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, 0 ≤ F i) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) (x : X) : 0 ≤ ∑ i, y i * φ i x := by
  have hy : 0 ≤ y := hA.nonneg_of_mulVec_nonneg (hsys.symm ▸ hF)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hφ i x)

/-- Infimum discrete minimum principle for a Stieltjes stiffness matrix `A`. -/
theorem sInf_femApprox_nonneg_of_isStieltjes {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, 0 ≤ F i) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) {s : Set X} (hs : s.Nonempty) :
    0 ≤ sInf ((fun x ↦ ∑ i, y i * φ i x) '' s) :=
  le_csInf (hs.image _) <| by
    rintro _ ⟨x, _, rfl⟩
    exact femApprox_nonneg_of_isStieltjes hA hsys hF hφ x

/-- Pointwise nonpositivity preservation for a symmetric positive definite Z-matrix `A`. -/
theorem femApprox_nonpos_of_posDef_of_isZMatrix {A : Matrix I I ℝ} (hpd : A.PosDef)
    (hZ : A.IsZMatrix) {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) (x : X) : ∑ i, y i * φ i x ≤ 0 :=
  femApprox_nonpos_of_isStieltjes (Matrix.isStieltjes_iff_posDef.mpr ⟨hZ, hpd⟩) hsys hF hφ x

/-- Supremum discrete maximum principle for a symmetric positive definite Z-matrix `A`. -/
theorem sSup_femApprox_nonpos_of_posDef_of_isZMatrix {A : Matrix I I ℝ} (hpd : A.PosDef)
    (hZ : A.IsZMatrix) {y F : I → ℝ} (hsys : A *ᵥ y = F) (hF : ∀ i, F i ≤ 0) {φ : I → X → ℝ}
    (hφ : ∀ i x, 0 ≤ φ i x) {s : Set X} (hs : s.Nonempty) :
    sSup ((fun x ↦ ∑ i, y i * φ i x) '' s) ≤ 0 :=
  sSup_femApprox_nonpos_of_isStieltjes (Matrix.isStieltjes_iff_posDef.mpr ⟨hZ, hpd⟩) hsys hF hφ hs

end PointwiseDMP

section MeasureLoadDMP

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

/-- If `f ≤ 0` almost everywhere on `s` (with respect to `μ.restrict s`) and every basis function
`φ i` is nonnegative, then every Bochner load-vector entry `∫ x in s, f x * φ i x ∂μ` is
nonpositive. -/
theorem loadVec_nonpos_of_ae_restrict {s : Set Ω} {f : Ω → ℝ} {φ : I → Ω → ℝ}
    (hf : ∀ᵐ x ∂μ.restrict s, f x ≤ 0) (hφ : ∀ i x, 0 ≤ φ i x) (i : I) :
    ∫ x in s, f x * φ i x ∂μ ≤ 0 :=
  MeasureTheory.setIntegral_nonpos_of_ae_restrict <|
    hf.mono fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg hx (hφ i x)

/-- If `s` is measurable, `f x ≤ 0` for all `x ∈ s`, and every basis function `φ i` is nonnegative,
then every Bochner load-vector entry `∫ x in s, f x * φ i x ∂μ` is nonpositive. -/
theorem loadVec_nonpos_of_nonpos {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ} {φ : I → Ω → ℝ}
    (hf : ∀ x ∈ s, f x ≤ 0) (hφ : ∀ i x, 0 ≤ φ i x) (i : I) :
    ∫ x in s, f x * φ i x ∂μ ≤ 0 :=
  MeasureTheory.setIntegral_nonpos hs fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (hf x hx) (hφ i x)

/-- Dual nonnegativity of Bochner load-vector entries when `0 ≤ f` almost everywhere on `s`. -/
theorem loadVec_nonneg_of_ae_restrict {s : Set Ω} {f : Ω → ℝ} {φ : I → Ω → ℝ}
    (hf : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x) (hφ : ∀ i x, 0 ≤ φ i x) (i : I) :
    0 ≤ ∫ x in s, f x * φ i x ∂μ :=
  MeasureTheory.setIntegral_nonneg_of_ae_restrict <|
    hf.mono fun x hx ↦ mul_nonneg hx (hφ i x)

/-- Dual nonnegativity of Bochner load-vector entries when `s` is measurable and `0 ≤ f` on `s`. -/
theorem loadVec_nonneg_of_nonneg {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ} {φ : I → Ω → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hφ : ∀ i x, 0 ≤ φ i x) (i : I) :
    0 ≤ ∫ x in s, f x * φ i x ∂μ :=
  MeasureTheory.setIntegral_nonneg hs fun x hx ↦ mul_nonneg (hf x hx) (hφ i x)

section FintypeLoadDMP

variable [Fintype I]

/-- **Measure-theoretic discrete maximum principle for monotone stiffness matrices**: if `A` is
monotone, `A *ᵥ y = fun i ↦ ∫ x in s, f x * φ i x ∂μ`, `s` is measurable with `f ≤ 0` on `s`,
and `0 ≤ φ`, then `y ≤ 0`, `∑ i, y i * φ i x ≤ 0` everywhere, and the supremum over any nonempty
subset `K` is nonpositive. -/
theorem dmp_of_isMonotone_integral [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsMonotone)
    {s K : Set Ω} (hs : MeasurableSet s) (hK : K.Nonempty) {f : Ω → ℝ} {φ : I → Ω → ℝ}
    {y : I → ℝ} (hsys : A *ᵥ y = fun i ↦ ∫ x in s, f x * φ i x ∂μ)
    (hφ : ∀ i x, 0 ≤ φ i x) (hf : ∀ x ∈ s, f x ≤ 0) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 := by
  have hF : ∀ i, ∫ x in s, f x * φ i x ∂μ ≤ 0 := loadVec_nonpos_of_nonpos hs hf hφ
  exact ⟨nodal_nonpos_of_isMonotone hA hsys hF,
    femApprox_nonpos_of_isMonotone hA hsys hF hφ,
    sSup_femApprox_nonpos_of_isMonotone hA hsys hF hφ hK⟩

/-- **Measure-theoretic discrete maximum principle for Stieltjes stiffness matrices** under
pointwise nonpositivity `∀ x ∈ s, f x ≤ 0` on a measurable domain `s`. -/
theorem dmp_of_isStieltjes_integral {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {s K : Set Ω} (hs : MeasurableSet s) (hK : K.Nonempty) {f : Ω → ℝ} {φ : I → Ω → ℝ}
    {y : I → ℝ} (hsys : A *ᵥ y = fun i ↦ ∫ x in s, f x * φ i x ∂μ)
    (hφ : ∀ i x, 0 ≤ φ i x) (hf : ∀ x ∈ s, f x ≤ 0) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 := by
  have hF : ∀ i, ∫ x in s, f x * φ i x ∂μ ≤ 0 := loadVec_nonpos_of_nonpos hs hf hφ
  exact ⟨hA.nonpos_of_mulVec_eq hsys hF,
    femApprox_nonpos_of_isStieltjes hA hsys hF hφ,
    sSup_femApprox_nonpos_of_isStieltjes hA hsys hF hφ hK⟩

/-- **Measure-theoretic discrete maximum principle for Stieltjes stiffness matrices** under
almost-everywhere nonpositivity `∀ᵐ x ∂μ.restrict s, f x ≤ 0` (requiring no measurability of `s`).
-/
theorem dmp_of_isStieltjes_integral_ae {A : Matrix I I ℝ} (hA : A.IsStieltjes)
    {s K : Set Ω} (hK : K.Nonempty) {f : Ω → ℝ} {φ : I → Ω → ℝ} {y : I → ℝ}
    (hsys : A *ᵥ y = fun i ↦ ∫ x in s, f x * φ i x ∂μ)
    (hφ : ∀ i x, 0 ≤ φ i x) (hf : ∀ᵐ x ∂μ.restrict s, f x ≤ 0) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 := by
  have hF : ∀ i, ∫ x in s, f x * φ i x ∂μ ≤ 0 := loadVec_nonpos_of_ae_restrict hf hφ
  exact ⟨hA.nonpos_of_mulVec_eq hsys hF,
    femApprox_nonpos_of_isStieltjes hA hsys hF hφ,
    sSup_femApprox_nonpos_of_isStieltjes hA hsys hF hφ hK⟩

/-- **Measure-theoretic discrete maximum principle for symmetric positive definite Z-matrices**.
-/
theorem dmp_of_posDef_isZMatrix_integral {A : Matrix I I ℝ} (hpd : A.PosDef) (hZ : A.IsZMatrix)
    {s K : Set Ω} (hs : MeasurableSet s) (hK : K.Nonempty) {f : Ω → ℝ} {φ : I → Ω → ℝ}
    {y : I → ℝ} (hsys : A *ᵥ y = fun i ↦ ∫ x in s, f x * φ i x ∂μ)
    (hφ : ∀ i x, 0 ≤ φ i x) (hf : ∀ x ∈ s, f x ≤ 0) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 :=
  dmp_of_isStieltjes_integral (Matrix.isStieltjes_iff_posDef.mpr ⟨hZ, hpd⟩) hs hK hsys hφ hf

end FintypeLoadDMP

end MeasureLoadDMP

section GalerkinDMP

variable {I V X : Type*} [Fintype I]

/-- **End-to-end Galerkin discrete maximum principle**: if the stiffness matrix
`Matrix.galerkinStiffness a Φ` is symmetric positive definite and a Z-matrix, `y` solves the
discrete weak formulation on `Submodule.span ℝ (Set.range Φ)` with `∀ i, L (Φ i) ≤ 0`, and the
pointwise basis functions `φ : I → X → ℝ` are nonnegative, then `y ≤ 0`,
`∑ i, y i * φ i x ≤ 0` everywhere, and the supremum over any nonempty `K : Set X` is at most `0`. -/
theorem dmp_of_galerkin_isZMatrix [AddCommGroup V] [Module ℝ V] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {L : V →ₗ[ℝ] ℝ} {Φ : I → V} {φ : I → X → ℝ} {y : I → ℝ} {K : Set X}
    (hpd : (Matrix.galerkinStiffness a Φ).PosDef)
    (hZ : (Matrix.galerkinStiffness a Φ).IsZMatrix)
    (hweak : ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v)
    (hL : ∀ i, L (Φ i) ≤ 0) (hφ : ∀ i x, 0 ≤ φ i x) (hK : K.Nonempty) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 := by
  have hS : (Matrix.galerkinStiffness a Φ).IsStieltjes :=
    Matrix.isStieltjes_iff_posDef.mpr ⟨hZ, hpd⟩
  have hsys : Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i) :=
    (galerkin_weak_iff_mulVec_eq a L Φ y).mp hweak
  exact ⟨hS.nonpos_of_mulVec_eq hsys hL,
    femApprox_nonpos_of_isStieltjes hS hsys hL hφ,
    sSup_femApprox_nonpos_of_isStieltjes hS hsys hL hφ hK⟩

/-- **Coercive Galerkin discrete maximum principle**: combining `Matrix.posDef_galerkinStiffness`
with the off-diagonal Z-matrix condition on a normed space `V`. -/
theorem dmp_of_galerkin_coercive_isZMatrix [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {L : V →ₗ[ℝ] ℝ} {Φ : I → V} {φ : I → X → ℝ} {y : I → ℝ} {K : Set X}
    (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    (hZ : (Matrix.galerkinStiffness a Φ).IsZMatrix)
    (hweak : ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v)
    (hL : ∀ i, L (Φ i) ≤ 0) (hφ : ∀ i x, 0 ≤ φ i x) (hK : K.Nonempty) :
    (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * φ i x) '' K) ≤ 0 :=
  dmp_of_galerkin_isZMatrix (Matrix.posDef_galerkinStiffness hli hsym hα hcoer) hZ hweak hL hφ hK

end GalerkinDMP

end FiniteElement

/-! ### 3. Strang–Fix Cotangent-Sum Identity and Sign Criteria -/

namespace Real

/-- Trigonometric addition identity for cotangents whenever `Real.sin α ≠ 0` and `Real.sin β ≠ 0`:
`Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β)`. -/
theorem cot_add_cot_eq_of_sin_ne_zero {α β : ℝ} (hα : Real.sin α ≠ 0) (hβ : Real.sin β ≠ 0) :
    Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_add_div _ _ hα hβ, Real.sin_add]
  ring

/-- **Strang–Fix cotangent-sum identity** on `(0, π)`:
`Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β)`. -/
theorem cot_add_cot_eq {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β) :=
  cot_add_cot_eq_of_sin_ne_zero (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ).ne'
    (Real.sin_pos_of_pos_of_lt_pi hβ₀ hβπ).ne'

private lemma sin_neg_of_pi_lt_of_lt_two_pi {θ : ℝ} (hπ : Real.pi < θ) (h2π : θ < 2 * Real.pi) :
    Real.sin θ < 0 := by
  have hpos : 0 < Real.sin (θ - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hshift : Real.sin θ = -Real.sin (θ - Real.pi) := by
    have h := Real.sin_add_pi (θ - Real.pi)
    rw [sub_add_cancel] at h
    exact h
  linarith

/-- For angles `α, β ∈ (0, π)`, `0 ≤ Real.cot α + Real.cot β ↔ α + β ≤ Real.pi`. -/
theorem cot_add_cot_nonneg_iff {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    0 ≤ Real.cot α + Real.cot β ↔ α + β ≤ Real.pi := by
  have hden : 0 < Real.sin α * Real.sin β :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ) (Real.sin_pos_of_pos_of_lt_pi hβ₀ hβπ)
  rw [cot_add_cot_eq hα₀ hαπ hβ₀ hβπ, div_nonneg_iff]
  constructor
  · rintro (⟨hsin, _⟩ | ⟨_, hden'⟩)
    · by_contra hgt
      push Not at hgt
      exact (sin_neg_of_pi_lt_of_lt_two_pi hgt (by linarith)).not_ge hsin
    · linarith
  · intro hle
    exact Or.inl ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle, hden.le⟩

/-- For angles `α, β ∈ (0, π)`, `0 < Real.cot α + Real.cot β ↔ α + β < Real.pi`. -/
theorem cot_add_cot_pos_iff {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    0 < Real.cot α + Real.cot β ↔ α + β < Real.pi := by
  have hden : 0 < Real.sin α * Real.sin β :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ) (Real.sin_pos_of_pos_of_lt_pi hβ₀ hβπ)
  rw [cot_add_cot_eq hα₀ hαπ hβ₀ hβπ, div_pos_iff_of_pos_right hden]
  constructor
  · intro hsin
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, Real.sin_pi] at hsin
      exact lt_irrefl 0 hsin
    · exact (sin_neg_of_pi_lt_of_lt_two_pi hgt (by linarith)).not_gt hsin
  · intro hlt
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt

/-- For angles `α, β ∈ (0, π)`, `Real.cot α + Real.cot β = 0 ↔ α + β = Real.pi`. -/
theorem cot_add_cot_eq_zero_iff {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    Real.cot α + Real.cot β = 0 ↔ α + β = Real.pi := by
  have hden : 0 < Real.sin α * Real.sin β :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ) (Real.sin_pos_of_pos_of_lt_pi hβ₀ hβπ)
  rw [cot_add_cot_eq hα₀ hαπ hβ₀ hβπ, div_eq_zero_iff]
  constructor
  · rintro (hsin | hden0)
    · rcases lt_trichotomy (α + β) Real.pi with hlt | heq | hgt
      · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt).ne'
      · exact heq
      · exact absurd hsin (sin_neg_of_pi_lt_of_lt_two_pi hgt (by linarith)).ne
    · exact absurd hden0 hden.ne'
  · intro heq
    exact Or.inl (by rw [heq, Real.sin_pi])

/-- Positive-weight sign criterion: for `c > 0` and `α, β ∈ (0, π)`,
`-c * (Real.cot α + Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi`. -/
theorem neg_mul_cot_add_cot_nonpos_iff {c α β : ℝ} (hc : 0 < c)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -c * (Real.cot α + Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi := by
  rw [neg_mul, neg_nonpos, mul_nonneg_iff_of_pos_left hc]
  exact cot_add_cot_nonneg_iff hα₀ hαπ hβ₀ hβπ

/-- Strict positive-weight sign criterion: for `c > 0` and `α, β ∈ (0, π)`,
`-c * (Real.cot α + Real.cot β) < 0 ↔ α + β < Real.pi`. -/
theorem neg_mul_cot_add_cot_neg_iff {c α β : ℝ} (hc : 0 < c)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -c * (Real.cot α + Real.cot β) < 0 ↔ α + β < Real.pi := by
  rw [neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hc]
  exact cot_add_cot_pos_iff hα₀ hαπ hβ₀ hβπ

/-- **Strang–Fix 2D stiffness-entry nonpositivity criterion**: for angles `α, β ∈ (0, π)`,
`-(1 / 2) * (Real.cot α + Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi`. -/
theorem neg_half_cot_add_cot_nonpos_iff {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -(1 / 2 : ℝ) * (Real.cot α + Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi :=
  neg_mul_cot_add_cot_nonpos_iff (by norm_num) hα₀ hαπ hβ₀ hβπ

/-- **Strang–Fix 2D strict negativity criterion**: for angles `α, β ∈ (0, π)`,
`-(1 / 2) * (Real.cot α + Real.cot β) < 0 ↔ α + β < Real.pi`. -/
theorem neg_half_cot_add_cot_neg_iff {α β : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -(1 / 2 : ℝ) * (Real.cot α + Real.cot β) < 0 ↔ α + β < Real.pi :=
  neg_mul_cot_add_cot_neg_iff (by norm_num) hα₀ hαπ hβ₀ hβπ

/-- **3D equal-edge tetrahedral pair nonpositivity criterion**: for opposite edge length `ℓ > 0`
and dihedral angles `α, β ∈ (0, π)`,
`-(1 / 6) * (ℓ * Real.cot α + ℓ * Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi`. -/
theorem neg_sixth_mul_cot_add_nonpos_iff {ℓ α β : ℝ} (hℓ : 0 < ℓ)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -(1 / 6 : ℝ) * (ℓ * Real.cot α + ℓ * Real.cot β) ≤ 0 ↔ α + β ≤ Real.pi := by
  have heq : -(1 / 6 : ℝ) * (ℓ * Real.cot α + ℓ * Real.cot β) =
      -(ℓ / 6) * (Real.cot α + Real.cot β) := by ring
  rw [heq]
  exact neg_mul_cot_add_cot_nonpos_iff (by positivity) hα₀ hαπ hβ₀ hβπ

/-- **3D equal-edge tetrahedral pair strict negativity criterion**: for opposite edge length `ℓ > 0`
and dihedral angles `α, β ∈ (0, π)`,
`-(1 / 6) * (ℓ * Real.cot α + ℓ * Real.cot β) < 0 ↔ α + β < Real.pi`. -/
theorem neg_sixth_mul_cot_add_neg_iff {ℓ α β : ℝ} (hℓ : 0 < ℓ)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) (hβ₀ : 0 < β) (hβπ : β < Real.pi) :
    -(1 / 6 : ℝ) * (ℓ * Real.cot α + ℓ * Real.cot β) < 0 ↔ α + β < Real.pi := by
  have heq : -(1 / 6 : ℝ) * (ℓ * Real.cot α + ℓ * Real.cot β) =
      -(ℓ / 6) * (Real.cot α + Real.cot β) := by ring
  rw [heq]
  exact neg_mul_cot_add_cot_neg_iff (by positivity) hα₀ hαπ hβ₀ hβπ

end Real

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: the 1D discrete Laplacian stiffness matrix
`Matrix.of ![![2, -1], ![-1, 2]]` is simultaneously a Stieltjes matrix, a monotone matrix, and a
nonsingular M-matrix. -/
theorem exists_isStieltjes_isMonotone_isNonsingularMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsStieltjes ∧ A.IsMonotone ∧ A.IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hS : A.IsStieltjes := by
    rw [isStieltjes_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    · rw [isZMatrix_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro x hx
      have hquad : x ⬝ᵥ A *ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
        simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hquad]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth])
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1)]
  exact ⟨A, hS, hS.isMonotone, hS.isNonsingularMMatrix⟩

/-- Sharpness witness for the Z-matrix condition in the discrete maximum principle:
`Matrix.of ![![2, 1], ![1, 2]]` is symmetric positive definite yet neither a Z-matrix nor monotone,
and admits a nonpositive right-hand side `f = ![-3, 0]` whose solution `y = ![-2, 1]` has a
strictly positive entry `y 1 = 1 > 0`. -/
theorem exists_posDef_not_isZMatrix_not_isMonotone_twoByTwo :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (y f : Fin 2 → ℝ),
      B.PosDef ∧ ¬ B.IsZMatrix ∧ ¬ B.IsMonotone ∧
        B *ᵥ y = f ∧ (∀ i, f i ≤ 0) ∧ 0 < y 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let y : Fin 2 → ℝ := ![-2, 1]
  let f : Fin 2 → ℝ := ![-3, 0]
  have hpd : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr <| by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B])
      fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ B *ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
  have hnotZ : ¬ B.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [B] at h01
  have hsys : B *ᵥ y = f := by
    ext i; fin_cases i <;> norm_num [B, y, f, mulVec, dotProduct, Fin.sum_univ_two]
  have hf : ∀ i : Fin 2, f i ≤ 0 := fun i ↦ by fin_cases i <;> norm_num [f]
  have hy1 : 0 < y 1 := by norm_num [y]
  have hnotM : ¬ B.IsMonotone := fun hM ↦
    not_lt_of_ge (hM.nonpos_of_mulVec_eq hsys hf 1) hy1
  exact ⟨B, y, f, hpd, hnotZ, hnotM, hsys, hf, hy1⟩

end Matrix

namespace Real

/-- Non-vacuity witness showing that the Strang–Fix condition admits obtuse angles:
`α = 2π / 3 > π / 2` and `β = π / 6` satisfy `α + β < π` and
`-(1 / 2) * (Real.cot α + Real.cot β) < 0`. -/
theorem exists_obtuse_cot_add_cot_neg_witness :
    ∃ α β : ℝ, Real.pi / 2 < α ∧ α < Real.pi ∧ 0 < β ∧ β < Real.pi ∧
      α + β < Real.pi ∧ -(1 / 2 : ℝ) * (Real.cot α + Real.cot β) < 0 := by
  refine ⟨2 * Real.pi / 3, Real.pi / 6, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  exact (neg_half_cot_add_cot_neg_iff (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos])

/-- Sharpness witness for the Strang–Fix condition: `α = 2π / 3` and `β = π / 2` violate
`α + β ≤ π` and produce a strictly positive off-diagonal stiffness contribution
`0 < -(1 / 2) * (Real.cot α + Real.cot β)`. -/
theorem exists_obtuse_cot_add_cot_pos_witness :
    ∃ α β : ℝ, 0 < α ∧ α < Real.pi ∧ 0 < β ∧ β < Real.pi ∧
      Real.pi < α + β ∧ 0 < -(1 / 2 : ℝ) * (Real.cot α + Real.cot β) := by
  refine ⟨2 * Real.pi / 3, Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  by_contra hle
  push Not at hle
  have hsum := (neg_half_cot_add_cot_nonpos_iff (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hle
  linarith [Real.pi_pos]

end Real

namespace FiniteElement

/-- Non-vacuity witness for the abstract Galerkin discrete maximum principle on `Fin 2 → ℝ` with
the discrete 1D Laplacian bilinear form `a(u, v) = 2 u₀ v₀ - u₀ v₁ - u₁ v₀ + 2 u₁ v₁`,
nonnegative nodal basis functions, and nonpositive load `L(v) = -3 v₀`. -/
theorem exists_galerkin_dmp_witness :
    ∃ (a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (Φ : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ),
      (Matrix.galerkinStiffness a Φ).IsStieltjes ∧
      (∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v) ∧
      (∀ i, L (Φ i) ≤ 0) ∧ (∀ i x, 0 ≤ Φ i x) ∧
      (∀ i, y i ≤ 0) ∧ (∀ x, ∑ i, y i * Φ i x ≤ 0) ∧
      sSup ((fun x ↦ ∑ i, y i * Φ i x) '' Set.univ) ≤ 0 := by
  let a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ 2 * u 0 * v 0 - u 0 * v 1 - u 1 * v 0 + 2 * u 1 * v 1)
      (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
      (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ -3 * v 0
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Φ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let y : Fin 2 → ℝ := ![-2, -1]
  have hK_eq : Matrix.galerkinStiffness a Φ = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.galerkinStiffness_apply, a, Φ]
  have hS : (Matrix.galerkinStiffness a Φ).IsStieltjes := by
    rw [hK_eq, Matrix.isStieltjes_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · rw [Matrix.isZMatrix_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro x hx
      have hquad : x ⬝ᵥ (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]) *ᵥ x =
          (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hquad]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth])
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1)]
  have hsys : Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i) := by
    rw [hK_eq]
    ext i; fin_cases i <;> norm_num [L, Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hweak : ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, y j • Φ j) v = L v :=
    (galerkin_weak_iff_mulVec_eq a L Φ y).mpr hsys
  have hL : ∀ i : Fin 2, L (Φ i) ≤ 0 := fun i ↦ by fin_cases i <;> norm_num [L, Φ]
  have hφ : ∀ i x : Fin 2, 0 ≤ Φ i x := fun i x ↦ by
    fin_cases i <;> fin_cases x <;> norm_num [Φ]
  have hdmp := dmp_of_galerkin_isZMatrix hS.posDef hS.isZMatrix hweak hL hφ Set.univ_nonempty
  exact ⟨a, L, Φ, y, hS, hweak, hL, hφ, hdmp.1, hdmp.2.1, hdmp.2.2⟩

end FiniteElement

module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Linear Differential Systems, Fundamental Matrices, Gauge Transforms, and Companion Operators

This module develops the algebraic theory of homogeneous first-order matrix differential systems
$D(y) = A y$, fundamental solution matrices in $\mathrm{GL}_n(R)$, the Abel--Liouville trace
formula, constant-ratio rigidity, gauge transformations, dimension bounds over differential fields,
and companion-matrix equivalence for monic $n$-th order scalar linear differential operators.

Following `TauCeti.RingTheory.Derivation.Wronskian.Basic`, definitions are parameterized over any
scalar semiring or ring $C$ killed by $D$ (`D : Derivation C R R`), with explicit constant
exhaustion `∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r` and `[FaithfulSMul C R]` where
constants are recovered.

## Main declarations

- `Derivation.mapVec`, `Derivation.mapVec_smul_ring`, `Derivation.mapVec_mulVec`: entrywise
  action of a derivation on vectors $y : \iota \to R$ and its Leibniz rules.
- `Derivation.IsVecSolution`, `Derivation.solutionSubmodule`, `Derivation.IsMatrixSolution`,
  `Derivation.isMatrixSolution_iff_cols`, `Derivation.IsFundamentalMatrix`: vector and matrix
  solutions and fundamental solution matrices in $\mathrm{GL}_\iota(R)$.
- `Derivation.leibniz_det_of_isMatrixSolution`, `Derivation.map_generalLinearGroup_inv`,
  `Derivation.IsFundamentalMatrix.map_inv`,
  `Derivation.IsFundamentalMatrix.det_eq_zero_iff_trace_eq_zero`: Abel--Liouville determinant
  identity $D(\det Z) = \mathrm{tr}(A) \det Z$ and inverse matrix derivative formula.
- `Derivation.IsFundamentalMatrix.solutionLinearEquiv`,
  `Derivation.IsFundamentalMatrix.free_solutionSubmodule`,
  `Derivation.IsFundamentalMatrix.finite_solutionSubmodule`,
  `Derivation.IsFundamentalMatrix.finrank_solutionSubmodule`,
  `Derivation.IsFundamentalMatrix.existsUnique_const_matrix_mul_eq`,
  `Derivation.IsFundamentalMatrix.existsUnique_const_gl_mul_eq`: solution module isomorphism
  $(\iota \to C) \simeq_C \mathrm{Sol}_D(A, R)$ and constant-ratio rigidity.
- `Derivation.gaugeTransform`, `Derivation.gaugeTransform_one`, `Derivation.gaugeTransform_mul`,
  `Derivation.gaugeSolutionLinearEquiv`, `Derivation.isFundamentalMatrix_gaugeTransform_iff`:
  gauge transform $A^{[P]} = P^{-1} A P - P^{-1} D(P)$, cocycle laws, and covariance.
- `Derivation.linearIndependent_of_solutionSubmodule`,
  `Derivation.finiteDimensional_solutionSubmodule`, `Derivation.finrank_solutionSubmodule_le`,
  `Derivation.finrank_solutionSubmodule_eq_iff_exists_isFundamentalMatrix`: linear disjointness
  and sharp dimension bound $\dim_C \mathrm{Sol}_D(A, E) \le |\iota|$ over differential fields.
- `Derivation.scalarDiffOp`, `Derivation.jetVec`, `Derivation.diffCompanion`,
  `Derivation.trace_diffCompanion`, `Derivation.jetSolutionLinearEquiv`,
  `Derivation.isMatrixSolution_wronskianMatrix_of_mem_ker_scalarDiffOp`,
  `Derivation.apply_wronskian_of_mem_ker_scalarDiffOp`: scalar $n$-th order differential operators,
  companion-matrix equivalence, and scalar Wronskian Abel--Liouville identity.
- `Derivation.nilpotentCoeffMat`, `Derivation.nilpotentFundMat`,
  `Derivation.isFundamentalMatrix_nilpotentFundMat`, `Derivation.solutionSubmodule_one_eq_bot`,
  `Derivation.not_exists_isFundamentalMatrix_one`: concrete $2 \times 2$ witnesses over
  $\mathbb{Q}[X]$.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Derivation

/-! ### Entrywise derivative on vectors -/

section MapVecSemiring
variable {C R ι κ : Type*} [CommSemiring C] [CommSemiring R] [Algebra C R]

/-- Entrywise application of a derivation `D : Derivation C R R` to a vector `y : ι → R`. -/
def mapVec (D : Derivation C R R) (y : ι → R) : ι → R := fun i ↦ D (y i)

/-- Definitional formula for `D.mapVec y`. -/
theorem mapVec_def (D : Derivation C R R) (y : ι → R) : D.mapVec y = fun i ↦ D (y i) := rfl

/-- Entry `i` of `D.mapVec y` equals `D (y i)`. -/
@[simp, grind =] theorem mapVec_apply (D : Derivation C R R) (y : ι → R) (i : ι) :
    D.mapVec y i = D (y i) := rfl

/-- Applying `D.mapVec` to the zero vector yields `0`. -/
@[simp] theorem mapVec_zero (D : Derivation C R R) : D.mapVec (0 : ι → R) = 0 := by ext i; simp

/-- Additivity of `D.mapVec`. -/
@[simp] theorem mapVec_add (D : Derivation C R R) (x y : ι → R) :
    D.mapVec (x + y) = D.mapVec x + D.mapVec y := by ext i; simp

/-- `C`-linearity of `D.mapVec` with respect to constant scalar multiplication. -/
@[simp] theorem mapVec_smul (D : Derivation C R R) (c : C) (y : ι → R) :
    D.mapVec (c • y) = c • D.mapVec y := by ext i; simp

/-- Leibniz rule for scaling a vector `y : ι → R` by a ring scalar `r : R`. -/
theorem mapVec_smul_ring (D : Derivation C R R) (r : R) (y : ι → R) :
    D.mapVec (r • y) = D r • y + r • D.mapVec y := by
  ext i; simp only [mapVec_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  rw [mul_comm (y i) (D r), add_comm]

/-- Leibniz rule for matrix-vector multiplication `M *ᵥ y`. -/
theorem mapVec_mulVec [Fintype κ] (D : Derivation C R R) (M : Matrix ι κ R) (y : κ → R) :
    D.mapVec (M *ᵥ y) = M.map D *ᵥ y + M *ᵥ D.mapVec y := by
  ext i
  simp only [mapVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply,
    map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (y j), add_comm]

end MapVecSemiring

section MapVecRing
variable {C R ι : Type*} [CommSemiring C] [CommRing R] [Algebra C R]

/-- `D.mapVec` preserves negation. -/
@[simp] theorem mapVec_neg (D : Derivation C R R) (y : ι → R) : D.mapVec (-y) = -D.mapVec y := by
  ext i; simp

/-- `D.mapVec` preserves subtraction. -/
@[simp] theorem mapVec_sub (D : Derivation C R R) (x y : ι → R) :
    D.mapVec (x - y) = D.mapVec x - D.mapVec y := by ext i; simp

private theorem map_one_matrix [DecidableEq ι] (D : Derivation C R R) :
    (1 : Matrix ι ι R).map D = 0 := by ext i j; by_cases hij : i = j <;> simp [hij]

end MapVecRing

/-! ### Vector solutions, matrix solutions, and fundamental matrices -/

section Systems
variable {C R ι : Type*} [CommSemiring C] [CommRing R] [Algebra C R] [Fintype ι]

/-- Predicate asserting that `y : ι → R` satisfies `D.mapVec y = A *ᵥ y`. -/
def IsVecSolution (D : Derivation C R R) (A : Matrix ι ι R) (y : ι → R) : Prop :=
  D.mapVec y = A *ᵥ y

/-- Unfolding characterization of `D.IsVecSolution A y`. -/
@[simp, grind =] theorem isVecSolution_iff {D : Derivation C R R} {A : Matrix ι ι R} {y : ι → R} :
    D.IsVecSolution A y ↔ D.mapVec y = A *ᵥ y := Iff.rfl

/-- Coordinatewise characterization of vector solutions `D (y i) = ∑ j, A i j * y j`. -/
theorem isVecSolution_iff_forall (D : Derivation C R R) (A : Matrix ι ι R) (y : ι → R) :
    D.IsVecSolution A y ↔ ∀ i : ι, D (y i) = ∑ j : ι, A i j * y j := by
  simp [IsVecSolution, funext_iff, Matrix.mulVec, dotProduct]

/-- The `C`-submodule of `(ι → R)` consisting of vector solutions to `D.mapVec y = A *ᵥ y`. -/
def solutionSubmodule (D : Derivation C R R) (A : Matrix ι ι R) : Submodule C (ι → R) where
  carrier := {y | D.IsVecSolution A y}
  zero_mem' := by simp [IsVecSolution]
  add_mem' {x y} hx hy := by
    change D.mapVec (x + y) = A *ᵥ (x + y); rw [mapVec_add, hx, hy, Matrix.mulVec_add]
  smul_mem' c y hy := by
    change D.mapVec (c • y) = A *ᵥ (c • y); rw [mapVec_smul, hy, Matrix.mulVec_smul]

/-- Membership characterization for `D.solutionSubmodule A`. -/
@[simp, grind =] theorem mem_solutionSubmodule_iff {D : Derivation C R R} {A : Matrix ι ι R}
    {y : ι → R} : y ∈ D.solutionSubmodule A ↔ D.IsVecSolution A y := Iff.rfl

/-- Predicate asserting that a square matrix `Z : Matrix ι ι R` satisfies `Z.map D = A * Z`. -/
def IsMatrixSolution (D : Derivation C R R) (A Z : Matrix ι ι R) : Prop := Z.map D = A * Z

/-- Unfolding characterization of `D.IsMatrixSolution A Z`. -/
@[simp, grind =] theorem isMatrixSolution_iff {D : Derivation C R R} {A Z : Matrix ι ι R} :
    D.IsMatrixSolution A Z ↔ Z.map D = A * Z := Iff.rfl

/-- A square matrix `Z` solves `Z.map D = A * Z` if and only if each column of `Z` lies in
`D.solutionSubmodule A`. -/
theorem isMatrixSolution_iff_cols (D : Derivation C R R) (A Z : Matrix ι ι R) :
    D.IsMatrixSolution A Z ↔ ∀ j : ι, (fun i ↦ Z i j) ∈ D.solutionSubmodule A := by
  simp only [isMatrixSolution_iff, ← Matrix.ext_iff, Matrix.map_apply, Matrix.mul_apply,
    mem_solutionSubmodule_iff, isVecSolution_iff_forall]
  exact forall_comm

/-- Predicate asserting that an invertible matrix `Z : Matrix.GeneralLinearGroup ι R` is a
fundamental solution matrix for `A`, i.e., `(Z : Matrix ι ι R).map D = A * (Z : Matrix ι ι R)`. -/
def IsFundamentalMatrix [DecidableEq ι] (D : Derivation C R R) (A : Matrix ι ι R)
    (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  D.IsMatrixSolution A (Z : Matrix ι ι R)

/-- Unfolding characterization of `D.IsFundamentalMatrix A Z`. -/
@[simp, grind =] theorem isFundamentalMatrix_iff [DecidableEq ι] {D : Derivation C R R}
    {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} :
    D.IsFundamentalMatrix A Z ↔ D.IsMatrixSolution A (Z : Matrix ι ι R) := Iff.rfl

/-! ### Abel--Liouville determinant formula and inverse matrix derivative -/

/-- **Abel--Liouville formula**: for any square matrix solution `Z` of `Z.map D = A * Z`,
the derivative of `Z.det` equals `A.trace * Z.det`. -/
theorem leibniz_det_of_isMatrixSolution [DecidableEq ι] (D : Derivation C R R)
    {A Z : Matrix ι ι R} (hZ : D.IsMatrixSolution A Z) :
    D Z.det = A.trace * Z.det := by
  rw [D.leibniz_det, isMatrixSolution_iff.mp hZ, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle Z.adjugate A Z, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Entrywise derivative of the inverse of an invertible matrix `Z ∈ GL ι R`:
`(Z⁻¹).map D = -Z⁻¹ * Z.map D * Z⁻¹`. -/
theorem map_generalLinearGroup_inv [DecidableEq ι] (D : Derivation C R R)
    (Z : Matrix.GeneralLinearGroup ι R) :
    (↑Z⁻¹ : Matrix ι ι R).map D =
      -(↑Z⁻¹ : Matrix ι ι R) * (Z : Matrix ι ι R).map D * (↑Z⁻¹ : Matrix ι ι R) := by
  have h1 : ((↑Z⁻¹ : Matrix ι ι R) * (Z : Matrix ι ι R)).map D = 0 := by
    rw [Units.inv_mul, map_one_matrix]
  rw [D.map_matrix_mul] at h1
  have h2 : (↑Z⁻¹ : Matrix ι ι R).map D * (Z : Matrix ι ι R) =
      -(↑Z⁻¹ : Matrix ι ι R) * (Z : Matrix ι ι R).map D := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left h1
  calc
    (↑Z⁻¹ : Matrix ι ι R).map D =
        ((↑Z⁻¹ : Matrix ι ι R).map D * (Z : Matrix ι ι R)) * (↑Z⁻¹ : Matrix ι ι R) := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = -(↑Z⁻¹ : Matrix ι ι R) * (Z : Matrix ι ι R).map D * (↑Z⁻¹ : Matrix ι ι R) := by rw [h2]

/-- If `Z ∈ GL ι R` is a fundamental solution matrix for `A`, then `(Z⁻¹).map D = -Z⁻¹ * A`. -/
theorem IsFundamentalMatrix.map_inv [DecidableEq ι] {D : Derivation C R R}
    {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} (hZ : D.IsFundamentalMatrix A Z) :
    (↑Z⁻¹ : Matrix ι ι R).map D = -(↑Z⁻¹ : Matrix ι ι R) * A := by
  rw [D.map_generalLinearGroup_inv Z, isMatrixSolution_iff.mp hZ]
  calc
    -(↑Z⁻¹ : Matrix ι ι R) * (A * (Z : Matrix ι ι R)) * (↑Z⁻¹ : Matrix ι ι R) =
        -(↑Z⁻¹ : Matrix ι ι R) * A * ((Z : Matrix ι ι R) * (↑Z⁻¹ : Matrix ι ι R)) := by
      simp [Matrix.mul_assoc]
    _ = -(↑Z⁻¹ : Matrix ι ι R) * A := by rw [Units.mul_inv, Matrix.mul_one]

/-- For a fundamental solution matrix `Z ∈ GL ι R` of `A`, `D (det Z) = 0` holds if and only if
`A.trace = 0`. -/
theorem IsFundamentalMatrix.det_eq_zero_iff_trace_eq_zero [DecidableEq ι]
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z) : D (Z : Matrix ι ι R).det = 0 ↔ A.trace = 0 := by
  rw [D.leibniz_det_of_isMatrixSolution hZ]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp Z.isUnit).mul_left_eq_zero

/-! ### Fundamental matrix parameterization and constant-ratio rigidity -/

/-- Multiplying a fundamental solution matrix `Z` on the right by any `C`-constant vector yields
a vector solution in `D.solutionSubmodule A`. -/
theorem IsFundamentalMatrix.mulVec_algebraMap_mem_solutionSubmodule [DecidableEq ι]
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z) (c : ι → C) :
    (Z : Matrix ι ι R) *ᵥ (algebraMap C R ∘ c) ∈ D.solutionSubmodule A := by
  rw [mem_solutionSubmodule_iff, isVecSolution_iff, mapVec_mulVec, isMatrixSolution_iff.mp hZ]
  have hmap : D.mapVec (algebraMap C R ∘ c) = 0 := by ext i; simp
  rw [hmap, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]

/-- Left multiplication by `Z⁻¹` sends every vector solution `y ∈ D.solutionSubmodule A` to a
vector with vanishing entrywise derivative. -/
theorem IsFundamentalMatrix.mapVec_inv_mulVec_eq_zero [DecidableEq ι]
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z) {y : ι → R} (hy : y ∈ D.solutionSubmodule A) :
    D.mapVec ((↑Z⁻¹ : Matrix ι ι R) *ᵥ y) = 0 := by
  rw [mapVec_mulVec, hZ.map_inv, mem_solutionSubmodule_iff.mp hy, Matrix.mulVec_mulVec]
  simp [Matrix.neg_mulVec]

/-- Given a fundamental solution matrix `Z` for `A`, a square matrix `W` solves `W.map D = A * W`
if and only if `(Z⁻¹ * W).map D = 0`. -/
theorem IsFundamentalMatrix.isMatrixSolution_iff_inv_mul_map_eq_zero [DecidableEq ι]
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z) (W : Matrix ι ι R) :
    D.IsMatrixSolution A W ↔ ((↑Z⁻¹ : Matrix ι ι R) * W).map D = 0 := by
  rw [D.map_matrix_mul, hZ.map_inv, isMatrixSolution_iff]
  constructor
  · intro hW; rw [hW]; simp [Matrix.mul_assoc]
  · intro h0
    have h0' : -((↑Z⁻¹ : Matrix ι ι R) * (A * W)) + (↑Z⁻¹ : Matrix ι ι R) * W.map D = 0 := by
      simpa [Matrix.neg_mul, Matrix.mul_assoc] using h0
    have h1 := (eq_of_neg_add_eq_zero h0').symm
    calc
      W.map D = (Z : Matrix ι ι R) * ((↑Z⁻¹ : Matrix ι ι R) * W.map D) := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      _ = A * W := by rw [h1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end Systems

section Parameterization
variable {C R ι : Type*} [CommSemiring C] [CommRing R] [Algebra C R] [FaithfulSMul C R]
  [Fintype ι] [DecidableEq ι]

/-- When `C` acts faithfully on `R` and exhausts all constants of `D`, right multiplication
`c ↦ Z *ᵥ (algebraMap C R ∘ c)` defines a `C`-linear isomorphism
`(ι → C) ≃ₗ[C] D.solutionSubmodule A`. -/
noncomputable def IsFundamentalMatrix.solutionLinearEquiv
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r) :
    (ι → C) ≃ₗ[C] D.solutionSubmodule A where
  toFun c := ⟨(Z : Matrix ι ι R) *ᵥ (algebraMap C R ∘ c),
    hZ.mulVec_algebraMap_mem_solutionSubmodule c⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    have hcomp : (algebraMap C R ∘ (c₁ + c₂)) =
        (algebraMap C R ∘ c₁) + (algebraMap C R ∘ c₂) := by ext i; simp
    simp [hcomp, Matrix.mulVec_add]
  map_smul' a c := by
    apply Subtype.ext
    have hcomp : (algebraMap C R ∘ (a • c)) = a • (algebraMap C R ∘ c) := by
      ext i; simp [Algebra.smul_def]
    simp [hcomp, Matrix.mulVec_smul]
  invFun y := fun i ↦ (hconst (((↑Z⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R)) i)
    (congrFun (hZ.mapVec_inv_mulVec_eq_zero y.property) i)).choose
  left_inv c := by
    ext i
    apply FaithfulSMul.algebraMap_injective C R
    have hspec := (hconst (((↑Z⁻¹ : Matrix ι ι R) *ᵥ
        ((Z : Matrix ι ι R) *ᵥ (algebraMap C R ∘ c))) i)
      (congrFun (hZ.mapVec_inv_mulVec_eq_zero
        (hZ.mulVec_algebraMap_mem_solutionSubmodule c)) i)).choose_spec
    rw [hspec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Function.comp_apply]
  right_inv y := by
    apply Subtype.ext
    have hcomp : (algebraMap C R ∘ fun i ↦ (hconst (((↑Z⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R)) i)
        (congrFun (hZ.mapVec_inv_mulVec_eq_zero y.property) i)).choose) =
        (↑Z⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R) :=
      funext fun i ↦ (hconst _ (congrFun (hZ.mapVec_inv_mulVec_eq_zero y.property) i)).choose_spec
    change (Z : Matrix ι ι R) *ᵥ _ = (y : ι → R)
    rw [hcomp, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- Forward evaluation of `hZ.solutionLinearEquiv hconst` coerced to `ι → R`. -/
@[simp, grind =] theorem IsFundamentalMatrix.solutionLinearEquiv_apply_coe
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r) (c : ι → C) :
    (hZ.solutionLinearEquiv hconst c : ι → R) = (Z : Matrix ι ι R) *ᵥ (algebraMap C R ∘ c) := rfl

/-- Applying `algebraMap C R` to the inverse of `hZ.solutionLinearEquiv hconst` yields
`Z⁻¹ *ᵥ y`. -/
@[simp, grind =] theorem IsFundamentalMatrix.algebraMap_solutionLinearEquiv_symm_apply
    {D : Derivation C R R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r)
    (y : D.solutionSubmodule A) (i : ι) :
    algebraMap C R ((hZ.solutionLinearEquiv hconst).symm y i) =
      ((↑Z⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R)) i :=
  (hconst _ (congrFun (hZ.mapVec_inv_mulVec_eq_zero y.property) i)).choose_spec

/-- Existence of a fundamental solution matrix makes `D.solutionSubmodule A` a free `C`-module
when `C` acts faithfully and exhausts the constants of `D`. -/
theorem IsFundamentalMatrix.free_solutionSubmodule {D : Derivation C R R} {A : Matrix ι ι R}
    {Z : Matrix.GeneralLinearGroup ι R} (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r) :
    Module.Free C (D.solutionSubmodule A) := Module.Free.of_equiv (hZ.solutionLinearEquiv hconst)

/-- Existence of a fundamental solution matrix makes `D.solutionSubmodule A` a finitely generated
`C`-module when `C` acts faithfully and exhausts the constants of `D`. -/
theorem IsFundamentalMatrix.finite_solutionSubmodule {D : Derivation C R R} {A : Matrix ι ι R}
    {Z : Matrix.GeneralLinearGroup ι R} (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r) :
    Module.Finite C (D.solutionSubmodule A) := Module.Finite.equiv (hZ.solutionLinearEquiv hconst)

/-- When `C` is nontrivial, acts faithfully on `R`, and exhausts the constants of `D`, the
existence of a fundamental solution matrix forces
`Module.finrank C (D.solutionSubmodule A) = Fintype.card ι`. -/
theorem IsFundamentalMatrix.finrank_solutionSubmodule [Nontrivial C] {D : Derivation C R R}
    {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r) :
    Module.finrank C (D.solutionSubmodule A) = Fintype.card ι := by
  rw [← (hZ.solutionLinearEquiv hconst).finrank_eq, Module.finrank_pi]

/-- **Constant-ratio rigidity for matrix solutions**: if `Z ∈ GL ι R` is a fundamental solution
matrix for `A` and `W` solves `W.map D = A * W`, there exists a unique constant matrix
`M : Matrix ι ι C` such that `W = Z * M.map (algebraMap C R)`. -/
theorem IsFundamentalMatrix.existsUnique_const_matrix_mul_eq
    {D : Derivation C R R} {A W : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r)
    (hW : D.IsMatrixSolution A W) :
    ∃! M : Matrix ι ι C, W = (Z : Matrix ι ι R) * M.map (algebraMap C R) := by
  have hzero : ((↑Z⁻¹ : Matrix ι ι R) * W).map D = 0 :=
    (hZ.isMatrixSolution_iff_inv_mul_map_eq_zero W).mp hW
  have hentry (i j : ι) : D (((↑Z⁻¹ : Matrix ι ι R) * W) i j) = 0 := by
    simpa using congrFun (congrFun hzero i) j
  let M₀ : Matrix ι ι C := Matrix.of fun i j ↦ (hconst _ (hentry i j)).choose
  have hM₀_map : M₀.map (algebraMap C R) = (↑Z⁻¹ : Matrix ι ι R) * W :=
    Matrix.ext fun i j ↦ (hconst _ (hentry i j)).choose_spec
  refine ⟨M₀, ?_, fun M hM ↦ ?_⟩
  · dsimp only; rw [hM₀_map, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · ext i j
    apply FaithfulSMul.algebraMap_injective C R
    have h1 : M.map (algebraMap C R) = (↑Z⁻¹ : Matrix ι ι R) * W := by
      rw [hM, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simpa using congrFun (congrFun (h1.trans hM₀_map.symm) i) j

end Parameterization

section ParameterizationGL
variable {C R ι : Type*} [CommRing C] [CommRing R] [Algebra C R] [FaithfulSMul C R]
  [Fintype ι] [DecidableEq ι]

private theorem mul_map_algebraMap_eq_one
    {Z W : Matrix.GeneralLinearGroup ι R} {M₁ M₂ : Matrix ι ι C}
    (h₁ : (W : Matrix ι ι R) = (Z : Matrix ι ι R) * M₁.map (algebraMap C R))
    (h₂ : (Z : Matrix ι ι R) = (W : Matrix ι ι R) * M₂.map (algebraMap C R)) :
    M₁ * M₂ = 1 := by
  apply Matrix.map_injective (FaithfulSMul.algebraMap_injective C R)
  change RingHom.mapMatrix (algebraMap C R) (M₁ * M₂) = RingHom.mapMatrix (algebraMap C R) 1
  rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  have hZ_eq : (Z : Matrix ι ι R) =
      (Z : Matrix ι ι R) * (M₁.map (algebraMap C R) * M₂.map (algebraMap C R)) := by
    rw [← Matrix.mul_assoc, ← h₁, ← h₂]
  calc
    M₁.map (algebraMap C R) * M₂.map (algebraMap C R) =
        (↑Z⁻¹ : Matrix ι ι R) * ((Z : Matrix ι ι R) *
          (M₁.map (algebraMap C R) * M₂.map (algebraMap C R))) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = 1 := by rw [← hZ_eq, Units.inv_mul]

/-- **Invertible constant-ratio rigidity**: for any two fundamental solution matrices
`Z, W ∈ GL ι R` of `A`, when `C` is a commutative ring acting faithfully on `R` and exhausting all
constants of `D`, there exists a unique invertible constant matrix
`M : Matrix.GeneralLinearGroup ι C` such that
`(W : Matrix ι ι R) = (Z : Matrix ι ι R) * (M : Matrix ι ι C).map (algebraMap C R)`. -/
theorem IsFundamentalMatrix.existsUnique_const_gl_mul_eq
    {D : Derivation C R R} {A : Matrix ι ι R} {Z W : Matrix.GeneralLinearGroup ι R}
    (hZ : D.IsFundamentalMatrix A Z)
    (hconst : ∀ r : R, D r = 0 → ∃ c : C, algebraMap C R c = r)
    (hW : D.IsFundamentalMatrix A W) :
    ∃! M : Matrix.GeneralLinearGroup ι C,
      (W : Matrix ι ι R) = (Z : Matrix ι ι R) * (M : Matrix ι ι C).map (algebraMap C R) := by
  obtain ⟨M₁, hM₁, hM₁_uniq⟩ := hZ.existsUnique_const_matrix_mul_eq hconst hW
  obtain ⟨M₂, hM₂, _⟩ := hW.existsUnique_const_matrix_mul_eq hconst hZ
  exact ⟨⟨M₁, M₂, mul_map_algebraMap_eq_one hM₁ hM₂, mul_map_algebraMap_eq_one hM₂ hM₁⟩, hM₁,
    fun g' hg' ↦ Units.ext (hM₁_uniq (g' : Matrix ι ι C) hg')⟩

end ParameterizationGL

/-! ### Gauge transformations -/

section Gauge
variable {C R ι : Type*} [CommSemiring C] [CommRing R] [Algebra C R] [Fintype ι] [DecidableEq ι]

/-- Gauge transform `A^{[P]} := P⁻¹ * A * P - P⁻¹ * P.map D` of a coefficient matrix `A` by
`P : Matrix.GeneralLinearGroup ι R`. -/
def gaugeTransform (D : Derivation C R R) (P : Matrix.GeneralLinearGroup ι R)
    (A : Matrix ι ι R) : Matrix ι ι R :=
  (↑P⁻¹ : Matrix ι ι R) * A * (P : Matrix ι ι R) -
    (↑P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R).map D

/-- Definitional formula for `D.gaugeTransform P A`. -/
theorem gaugeTransform_def (D : Derivation C R R) (P : Matrix.GeneralLinearGroup ι R)
    (A : Matrix ι ι R) :
    D.gaugeTransform P A =
      (↑P⁻¹ : Matrix ι ι R) * A * (P : Matrix ι ι R) -
        (↑P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R).map D := rfl

/-- Gauge transforming `A` by the identity matrix `1` leaves `A` unchanged. -/
@[simp] theorem gaugeTransform_one (D : Derivation C R R) (A : Matrix ι ι R) :
    D.gaugeTransform 1 A = A := by simp [gaugeTransform_def]

/-- Right-action cocycle law for gauge transformations:
`D.gaugeTransform (P * Q) A = D.gaugeTransform Q (D.gaugeTransform P A)`. -/
theorem gaugeTransform_mul (D : Derivation C R R) (P Q : Matrix.GeneralLinearGroup ι R)
    (A : Matrix ι ι R) :
    D.gaugeTransform (P * Q) A = D.gaugeTransform Q (D.gaugeTransform P A) := by
  rw [gaugeTransform_def, gaugeTransform_def, gaugeTransform_def, mul_inv_rev,
    Units.val_mul, Units.val_mul, D.map_matrix_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hcancel : (↑P⁻¹ : Matrix ι ι R) * ((P : Matrix ι ι R) * (Q : Matrix ι ι R).map D) =
      (Q : Matrix ι ι R).map D := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hcancel]
  abel

/-- A vector `w` solves the gauge-transformed system `D.gaugeTransform P A` if and only if
`P *ᵥ w` solves the original system `A`. -/
theorem isVecSolution_gaugeTransform_iff (D : Derivation C R R)
    (P : Matrix.GeneralLinearGroup ι R) (A : Matrix ι ι R) (w : ι → R) :
    D.IsVecSolution (D.gaugeTransform P A) w ↔
      D.IsVecSolution A ((P : Matrix ι ι R) *ᵥ w) := by
  rw [isVecSolution_iff, isVecSolution_iff, mapVec_mulVec, gaugeTransform_def, Matrix.sub_mulVec]
  constructor
  · intro hw
    rw [hw, Matrix.mulVec_sub]
    have h1 : (P : Matrix ι ι R) *ᵥ (((↑P⁻¹ : Matrix ι ι R) * A * (P : Matrix ι ι R)) *ᵥ w) =
        A *ᵥ ((P : Matrix ι ι R) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have h2 : (P : Matrix ι ι R) *ᵥ (((↑P⁻¹ : Matrix ι ι R) * (P : Matrix ι ι R).map D) *ᵥ w) =
        (P : Matrix ι ι R).map D *ᵥ w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [h1, h2]
    abel
  · intro hPw
    have h1 := congrArg ((↑P⁻¹ : Matrix ι ι R) *ᵥ ·) hPw
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    exact eq_sub_of_add_eq' h1

/-- Left multiplication `w ↦ P *ᵥ w` defines a `C`-linear isomorphism between the solution
submodule of `D.gaugeTransform P A` and `D.solutionSubmodule A`. -/
def gaugeSolutionLinearEquiv (D : Derivation C R R) (P : Matrix.GeneralLinearGroup ι R)
    (A : Matrix ι ι R) :
    D.solutionSubmodule (D.gaugeTransform P A) ≃ₗ[C] D.solutionSubmodule A where
  toFun w := ⟨(P : Matrix ι ι R) *ᵥ (w : ι → R),
    (D.isVecSolution_gaugeTransform_iff P A w).mp w.property⟩
  map_add' w₁ w₂ := Subtype.ext (Matrix.mulVec_add (P : Matrix ι ι R) w₁ w₂)
  map_smul' c w := Subtype.ext (Matrix.mulVec_smul (P : Matrix ι ι R) c w)
  invFun y := ⟨(↑P⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R), by
    rw [mem_solutionSubmodule_iff, isVecSolution_gaugeTransform_iff,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    exact y.property⟩
  left_inv w := Subtype.ext (by
    change (↑P⁻¹ : Matrix ι ι R) *ᵥ ((P : Matrix ι ι R) *ᵥ (w : ι → R)) = w
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
  right_inv y := Subtype.ext (by
    change (P : Matrix ι ι R) *ᵥ ((↑P⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R)) = y
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])

/-- Forward evaluation of `D.gaugeSolutionLinearEquiv P A` coerced to `ι → R`. -/
@[simp, grind =] theorem gaugeSolutionLinearEquiv_apply_coe (D : Derivation C R R)
    (P : Matrix.GeneralLinearGroup ι R) (A : Matrix ι ι R)
    (w : D.solutionSubmodule (D.gaugeTransform P A)) :
    (D.gaugeSolutionLinearEquiv P A w : ι → R) = (P : Matrix ι ι R) *ᵥ (w : ι → R) := rfl

/-- Inverse evaluation of `D.gaugeSolutionLinearEquiv P A` coerced to `ι → R`. -/
@[simp, grind =] theorem gaugeSolutionLinearEquiv_symm_apply_coe (D : Derivation C R R)
    (P : Matrix.GeneralLinearGroup ι R) (A : Matrix ι ι R)
    (y : D.solutionSubmodule A) :
    ((D.gaugeSolutionLinearEquiv P A).symm y : ι → R) =
      (↑P⁻¹ : Matrix ι ι R) *ᵥ (y : ι → R) := rfl

/-- Covariance of square matrix solutions under gauge transformations: `W` solves
`D.gaugeTransform P A` if and only if `P * W` solves `A`. -/
theorem isMatrixSolution_gaugeTransform_iff (D : Derivation C R R)
    (P : Matrix.GeneralLinearGroup ι R) (A W : Matrix ι ι R) :
    D.IsMatrixSolution (D.gaugeTransform P A) W ↔
      D.IsMatrixSolution A ((P : Matrix ι ι R) * W) := by
  rw [isMatrixSolution_iff_cols, isMatrixSolution_iff_cols]
  refine forall_congr' fun j ↦ ?_
  rw [mem_solutionSubmodule_iff, mem_solutionSubmodule_iff, isVecSolution_gaugeTransform_iff]
  rfl

/-- Covariance of fundamental solution matrices under gauge transformations: `P⁻¹ * Z` is a
fundamental solution matrix for `D.gaugeTransform P A` if and only if `Z` is a fundamental
solution matrix for `A`. -/
theorem isFundamentalMatrix_gaugeTransform_iff (D : Derivation C R R)
    (P Z : Matrix.GeneralLinearGroup ι R) (A : Matrix ι ι R) :
    D.IsFundamentalMatrix (D.gaugeTransform P A) (P⁻¹ * Z) ↔
      D.IsFundamentalMatrix A Z := by
  rw [isFundamentalMatrix_iff, isFundamentalMatrix_iff, isMatrixSolution_gaugeTransform_iff,
    Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end Gauge

/-! ### Linear independence and dimension bound over differential fields -/

section DifferentialField
variable {C E ι : Type*} [Field C] [Field E] [Algebra C E] [Fintype ι]

private theorem linearIndependent_fin_of_solutionSubmodule
    (D : Derivation C E E)
    (hconst : ∀ x : E, D x = 0 → ∃ c : C, algebraMap C E c = x)
    {A : Matrix ι ι E} :
    ∀ {m : ℕ} (v : Fin m → D.solutionSubmodule A),
      LinearIndependent C v → LinearIndependent E (fun j ↦ (v j : ι → E))
  | 0, _, _ => linearIndependent_empty_type
  | m + 1, v, hv => by
    classical
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnotall
    push Not at hnotall
    obtain ⟨j₀, hj₀⟩ := hnotall
    let f : Fin (m + 1) → E := fun j ↦ g j / g j₀
    have hfj₀ : f j₀ = 1 := div_self hj₀
    have hsum : ∑ j : Fin (m + 1), f j • (v j : ι → E) = 0 := by
      have hscale := congrArg ((g j₀)⁻¹ • ·) hg
      simp only [Finset.smul_sum, smul_smul, smul_zero] at hscale
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hscale
      dsimp only [f]; rw [div_eq_mul_inv, mul_comm]
    have hdiff : D.mapVec (∑ j : Fin (m + 1), f j • (v j : ι → E)) -
        A *ᵥ (∑ j : Fin (m + 1), f j • (v j : ι → E)) = 0 := by
      rw [hsum, mapVec_zero, Matrix.mulVec_zero, sub_self]
    have hterm (j : Fin (m + 1)) :
        D.mapVec (f j • (v j : ι → E)) - A *ᵥ (f j • (v j : ι → E)) =
          D (f j) • (v j : ι → E) := by
      rw [mapVec_smul_ring, (v j).property, Matrix.mulVec_smul, add_sub_cancel_right]
    have hsumD : ∑ j : Fin (m + 1), D (f j) • (v j : ι → E) = 0 := by
      have hmap_sum : D.mapVec (∑ j : Fin (m + 1), f j • (v j : ι → E)) =
          ∑ j : Fin (m + 1), D.mapVec (f j • (v j : ι → E)) := by ext i; simp
      have hmul_sum : A *ᵥ (∑ j : Fin (m + 1), f j • (v j : ι → E)) =
          ∑ j : Fin (m + 1), A *ᵥ (f j • (v j : ι → E)) :=
        map_sum (Matrix.mulVecLin A) (fun j ↦ f j • (v j : ι → E)) Finset.univ
      rw [hmap_sum, hmul_sum, ← Finset.sum_sub_distrib] at hdiff
      simpa only [hterm] using hdiff
    have hDj₀ : D (f j₀) = 0 := by rw [hfj₀, Derivation.map_one_eq_zero]
    let emb : Fin m ↪ Fin (m + 1) := j₀.succAboveEmb
    have hsumD' : ∑ k : Fin m, D (f (emb k)) • (v (emb k) : ι → E) = 0 := by
      have hsplit := Fin.sum_univ_succAbove (fun j ↦ D (f j) • (v j : ι → E)) j₀
      rw [hDj₀, zero_smul, zero_add] at hsplit
      exact hsplit.symm.trans hsumD
    have hv' : LinearIndependent C (fun k : Fin m ↦ v (emb k)) := hv.comp emb emb.injective
    have ih := linearIndependent_fin_of_solutionSubmodule D hconst (fun k ↦ v (emb k)) hv'
    have hDf_zero : ∀ k : Fin m, D (f (emb k)) = 0 :=
      Fintype.linearIndependent_iff.mp ih (fun k ↦ D (f (emb k))) hsumD'
    have hDf_all (j : Fin (m + 1)) : D (f j) = 0 := by
      rcases eq_or_ne j j₀ with rfl | hne
      · exact hDj₀
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hDf_zero k
    choose c hc using fun j ↦ hconst (f j) (hDf_all j)
    have hcsum : ∑ j : Fin (m + 1), c j • v j = 0 := by
      apply Subtype.ext; push_cast
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
      ext i; simp [Algebra.smul_def, hc j]
    have hc_zero := Fintype.linearIndependent_iff.mp hv c hcsum j₀
    exact one_ne_zero (by rw [← hfj₀, ← hc j₀, hc_zero, map_zero])

/-- Over a differential field `E` whose constants come from `C`, every `C`-linearly independent
family of vector solutions in `D.solutionSubmodule A` remains `E`-linearly independent in
`ι → E`. -/
theorem linearIndependent_of_solutionSubmodule {Λ : Type*} (D : Derivation C E E)
    (hconst : ∀ x : E, D x = 0 → ∃ c : C, algebraMap C E c = x)
    {A : Matrix ι ι E} {v : Λ → D.solutionSubmodule A} (hv : LinearIndependent C v) :
    LinearIndependent E (fun l ↦ (v l : ι → E)) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hfin : LinearIndependent C (fun k : Fin (Fintype.card s) ↦ v (e k)) :=
    hv.comp (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  have hE := linearIndependent_fin_of_solutionSubmodule D hconst
    (fun k : Fin (Fintype.card s) ↦ v (e k)) hfin
  exact (linearIndependent_equiv e).mp hE

/-- Over a differential field `E` whose constants come from `C`, `D.solutionSubmodule A` is
finite-dimensional over `C`. -/
theorem finiteDimensional_solutionSubmodule (D : Derivation C E E)
    (hconst : ∀ x : E, D x = 0 → ∃ c : C, algebraMap C E c = x) (A : Matrix ι ι E) :
    FiniteDimensional C (D.solutionSubmodule A) := by
  let b := Module.Basis.ofVectorSpace C (D.solutionSubmodule A)
  have hbE : LinearIndependent E (fun i ↦ ((b i : D.solutionSubmodule A) : ι → E)) :=
    D.linearIndependent_of_solutionSubmodule hconst b.linearIndependent
  have : Finite (Module.Basis.ofVectorSpaceIndex C (D.solutionSubmodule A)) := hbE.finite
  exact b.finiteDimensional_of_finite

/-- Over a differential field `E` whose constants come from `C`, the `C`-dimension of
`D.solutionSubmodule A` is at most `Fintype.card ι`. -/
theorem finrank_solutionSubmodule_le (D : Derivation C E E)
    (hconst : ∀ x : E, D x = 0 → ∃ c : C, algebraMap C E c = x) (A : Matrix ι ι E) :
    Module.finrank C (D.solutionSubmodule A) ≤ Fintype.card ι := by
  classical
  have : FiniteDimensional C (D.solutionSubmodule A) :=
    D.finiteDimensional_solutionSubmodule hconst A
  let b := Module.finBasis C (D.solutionSubmodule A)
  have hbE : LinearIndependent E (fun k ↦ ((b k : D.solutionSubmodule A) : ι → E)) :=
    D.linearIndependent_of_solutionSubmodule hconst b.linearIndependent
  simpa [Module.finrank_pi E] using hbE.fintype_card_le_finrank

/-- Over a differential field `E` whose constants come from `C`, `D.solutionSubmodule A` achieves
maximal dimension `Fintype.card ι` if and only if `A` admits a fundamental solution matrix
`Z : Matrix.GeneralLinearGroup ι E`. -/
theorem finrank_solutionSubmodule_eq_iff_exists_isFundamentalMatrix [DecidableEq ι]
    (D : Derivation C E E) (hconst : ∀ x : E, D x = 0 → ∃ c : C, algebraMap C E c = x)
    (A : Matrix ι ι E) :
    Module.finrank C (D.solutionSubmodule A) = Fintype.card ι ↔
      ∃ Z : Matrix.GeneralLinearGroup ι E, D.IsFundamentalMatrix A Z := by
  constructor
  · intro hdim
    have : FiniteDimensional C (D.solutionSubmodule A) :=
      D.finiteDimensional_solutionSubmodule hconst A
    let b : Module.Basis ι C (D.solutionSubmodule A) :=
      (Module.finBasisOfFinrankEq C (D.solutionSubmodule A) hdim).reindex
        (Fintype.equivFin ι).symm
    let M : Matrix ι ι E := Matrix.of fun i j ↦ (b j : ι → E) i
    have hcols_indep : LinearIndependent E M.col := by
      change LinearIndependent E (fun j ↦ (b j : ι → E))
      exact D.linearIndependent_of_solutionSubmodule hconst b.linearIndependent
    have hunit : IsUnit M := Matrix.linearIndependent_col_iff_isUnit.mp hcols_indep
    have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet,
      isFundamentalMatrix_iff.mpr ((isMatrixSolution_iff_cols _ _ _).mpr fun j ↦ (b j).property)⟩
  · exact fun ⟨_, hZ⟩ ↦ hZ.finrank_solutionSubmodule hconst

end DifferentialField

/-! ### Scalar $n$-th order differential operators and companion matrix equivalence -/

section Companion
variable {C R : Type*} [CommSemiring C] [CommRing R] [Algebra C R]

/-- The monic `n`-th order homogeneous scalar linear differential operator
`L_a(u) = D^[n] u - ∑ j : Fin n, a j * D^[j] u`, bundled as a `C`-linear map `R →ₗ[C] R`. -/
def scalarDiffOp (D : Derivation C R R) {n : ℕ} (a : Fin n → R) : R →ₗ[C] R where
  toFun u := (D : R → R)^[n] u - ∑ j : Fin n, a j * (D : R → R)^[j.val] u
  map_add' u v := by
    have hpow (k : ℕ) (x y : R) :
        (D : R → R)^[k] (x + y) = (D : R → R)^[k] x + (D : R → R)^[k] y := by
      simpa only [_root_.pow_apply_eq_iterate, coeFn_coe] using (D.toLinearMap ^ k).map_add x y
    simp only [hpow, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    have hpow (k : ℕ) (x : R) :
        (D : R → R)^[k] (c • x) = c • (D : R → R)^[k] x := by
      simpa only [_root_.pow_apply_eq_iterate, coeFn_coe] using (D.toLinearMap ^ k).map_smul c x
    simp only [hpow, RingHom.id_apply, smul_sub, Finset.smul_sum, mul_smul_comm]

/-- Evaluation formula for `D.scalarDiffOp a u`. -/
@[simp, grind =] theorem scalarDiffOp_apply (D : Derivation C R R) {n : ℕ} (a : Fin n → R)
    (u : R) : D.scalarDiffOp a u = (D : R → R)^[n] u - ∑ j : Fin n, a j * (D : R → R)^[j.val] u :=
  rfl

/-- The order-`n` jet vector map sending `u : R` to `(i ↦ D^[i] u) : Fin n → R`, bundled as a
`C`-linear map. -/
def jetVec (D : Derivation C R R) (n : ℕ) : R →ₗ[C] (Fin n → R) where
  toFun u i := (D : R → R)^[i.val] u
  map_add' u v := by
    ext i
    simpa only [_root_.pow_apply_eq_iterate, coeFn_coe, Pi.add_apply] using
      (D.toLinearMap ^ i.val).map_add u v
  map_smul' c u := by
    ext i
    simpa only [_root_.pow_apply_eq_iterate, coeFn_coe, Pi.smul_apply, RingHom.id_apply] using
      (D.toLinearMap ^ i.val).map_smul c u

/-- Definitional formula for `D.jetVec n u`. -/
theorem jetVec_def (D : Derivation C R R) (n : ℕ) (u : R) :
    D.jetVec n u = fun i : Fin n ↦ (D : R → R)^[i.val] u := rfl

/-- Coordinate `i` of `D.jetVec n u` equals `D^[i] u`. -/
@[simp, grind =] theorem jetVec_apply (D : Derivation C R R) (n : ℕ) (u : R) (i : Fin n) :
    D.jetVec n u i = (D : R → R)^[i.val] u := rfl

/-- Differential companion matrix associated to scalar operator coefficients `a : Fin n → R`,
having superdiagonal ones in rows `i + 1 < n` and bottom row `a`. -/
def diffCompanion {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else a j

/-- Definitional formula for `diffCompanion a`. -/
theorem diffCompanion_def {n : ℕ} (a : Fin n → R) :
    diffCompanion a = Matrix.of fun i j : Fin n ↦
      if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else a j := rfl

/-- Entry `(i, j)` of `diffCompanion a` on non-bottom rows `i + 1 < n`. -/
@[simp, grind =] theorem diffCompanion_apply_of_lt {n : ℕ} (a : Fin n → R) {i : Fin n} (j : Fin n)
    (hi : i.val + 1 < n) :
    diffCompanion a i j = if j.val = i.val + 1 then 1 else 0 := by simp [diffCompanion_def, hi]

/-- Entry `(i, j)` of `diffCompanion a` on the bottom row `¬ i + 1 < n`. -/
@[simp, grind =] theorem diffCompanion_apply_of_not_lt {n : ℕ} (a : Fin n → R) {i : Fin n}
    (j : Fin n) (hi : ¬ i.val + 1 < n) :
    diffCompanion a i j = a j := by simp [diffCompanion_def, hi]

/-- The trace of an `(n + 1) × (n + 1)` differential companion matrix `diffCompanion a` equals
its top-order coefficient `a (Fin.last n)`. -/
theorem trace_diffCompanion {n : ℕ} (a : Fin (n + 1) → R) :
    (diffCompanion a).trace = a (Fin.last n) := by
  rw [Matrix.trace, Fin.sum_univ_castSucc]
  have hcast : ∑ i : Fin n, (diffCompanion a).diag i.castSucc = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.diag_apply, diffCompanion_apply_of_lt,
      Fin.val_castSucc]
  have hlast : (diffCompanion a).diag (Fin.last n) = a (Fin.last n) := by
    simp [Matrix.diag_apply, diffCompanion_apply_of_not_lt]
  rw [hcast, hlast, zero_add]

/-- Every scalar solution `u ∈ LinearMap.ker (D.scalarDiffOp a)` maps under `D.jetVec (n + 1)` into
the companion solution submodule `D.solutionSubmodule (diffCompanion a)`. -/
theorem jetVec_mem_solutionSubmodule_diffCompanion
    (D : Derivation C R R) {n : ℕ} {a : Fin (n + 1) → R}
    (u : LinearMap.ker (D.scalarDiffOp a)) :
    D.jetVec (n + 1) u.val ∈ D.solutionSubmodule (diffCompanion a) := by
  rw [mem_solutionSubmodule_iff, isVecSolution_iff_forall]
  intro i
  by_cases hi : i.val + 1 < n + 1
  · have hj (j : Fin (n + 1)) :
        diffCompanion a i j * D.jetVec (n + 1) u.val j =
          if j = ⟨i.val + 1, hi⟩ then D.jetVec (n + 1) u.val ⟨i.val + 1, hi⟩ else 0 := by
      rw [diffCompanion_apply_of_lt a j hi]
      by_cases hjeq : j = ⟨i.val + 1, hi⟩
      · subst hjeq; simp
      · have hval : j.val ≠ i.val + 1 := fun hv ↦ hjeq (Fin.ext hv)
        simp [hjeq, hval]
    simp_rw [hj]
    simp [jetVec_apply, Function.iterate_succ_apply']
  · have hilast : i = Fin.last n := by ext; simp only [Fin.val_last]; omega
    subst hilast
    have hsum : ∑ j : Fin (n + 1),
          diffCompanion a (Fin.last n) j * D.jetVec (n + 1) u.val j =
        ∑ j : Fin (n + 1), a j * (D : R → R)^[j.val] u.val :=
      Finset.sum_congr rfl fun j _ ↦ by rw [diffCompanion_apply_of_not_lt a j hi, jetVec_apply]
    rw [hsum, jetVec_apply, Fin.val_last, ← Function.iterate_succ_apply' (D : R → R) n u.val]
    exact sub_eq_zero.mp u.property

/-- Every vector solution `y` of the companion system `diffCompanion a` satisfies
`y i = D^[i] (y 0)` for all `i : Fin (n + 1)`. -/
theorem apply_eq_iterate_of_isVecSolution_diffCompanion
    (D : Derivation C R R) {n : ℕ} {a : Fin (n + 1) → R} {y : Fin (n + 1) → R}
    (hy : D.IsVecSolution (diffCompanion a) y) (i : Fin (n + 1)) :
    y i = (D : R → R)^[i.val] (y 0) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hstep := (isVecSolution_iff_forall D (diffCompanion a) y).mp hy ⟨k, hk'⟩
    have hj (j : Fin (n + 1)) :
        diffCompanion a ⟨k, hk'⟩ j * y j =
          if j = ⟨k + 1, hk⟩ then y ⟨k + 1, hk⟩ else 0 := by
      rw [diffCompanion_apply_of_lt a j hk]
      by_cases hjeq : j = ⟨k + 1, hk⟩
      · subst hjeq; simp
      · have hval : j.val ≠ k + 1 := fun hv ↦ hjeq (Fin.ext hv)
        simp [hjeq, hval]
    simp_rw [hj] at hstep
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hstep
    rw [← hstep, ih hk', ← Function.iterate_succ_apply' (D : R → R) k (y 0)]

/-- Coordinate `0` of any companion vector solution `y ∈ D.solutionSubmodule (diffCompanion a)`
lies in `LinearMap.ker (D.scalarDiffOp a)`. -/
theorem eval_zero_mem_ker_scalarDiffOp
    (D : Derivation C R R) {n : ℕ} {a : Fin (n + 1) → R}
    (y : D.solutionSubmodule (diffCompanion a)) :
    (y : Fin (n + 1) → R) 0 ∈ LinearMap.ker (D.scalarDiffOp a) := by
  rw [LinearMap.mem_ker, scalarDiffOp_apply]
  have hrec := D.apply_eq_iterate_of_isVecSolution_diffCompanion y.property
  have hlast := (isVecSolution_iff_forall D (diffCompanion a) y).mp y.property (Fin.last n)
  have hnotlt : ¬ (Fin.last n).val + 1 < n + 1 := by simp
  have hsum : ∑ j : Fin (n + 1), diffCompanion a (Fin.last n) j * (y : Fin (n + 1) → R) j =
      ∑ j : Fin (n + 1), a j * (D : R → R)^[j.val] ((y : Fin (n + 1) → R) 0) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [diffCompanion_apply_of_not_lt a j hnotlt, hrec j]
  have hdlast : D ((y : Fin (n + 1) → R) (Fin.last n)) =
      (D : R → R)^[n + 1] ((y : Fin (n + 1) → R) 0) := by
    rw [hrec (Fin.last n), Fin.val_last,
      ← Function.iterate_succ_apply' (D : R → R) n ((y : Fin (n + 1) → R) 0)]
  rw [← hdlast, hlast, hsum, sub_self]

/-- The jet map `D.jetVec (n + 1)` restricts to a `C`-linear isomorphism from
`LinearMap.ker (D.scalarDiffOp a)` onto `D.solutionSubmodule (diffCompanion a)`, with inverse
given by evaluating coordinate `0`. -/
def jetSolutionLinearEquiv (D : Derivation C R R) {n : ℕ} (a : Fin (n + 1) → R) :
    LinearMap.ker (D.scalarDiffOp a) ≃ₗ[C] D.solutionSubmodule (diffCompanion a) where
  toFun u := ⟨D.jetVec (n + 1) u.val, D.jetVec_mem_solutionSubmodule_diffCompanion u⟩
  map_add' u v := Subtype.ext ((D.jetVec (n + 1)).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((D.jetVec (n + 1)).map_smul c u.val)
  invFun y := ⟨(y : Fin (n + 1) → R) 0, D.eval_zero_mem_ker_scalarDiffOp y⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := Subtype.ext (funext fun i ↦
    (D.apply_eq_iterate_of_isVecSolution_diffCompanion y.property i).symm)

/-- Forward evaluation of `D.jetSolutionLinearEquiv a` coerced to `Fin (n + 1) → R`. -/
@[simp, grind =] theorem jetSolutionLinearEquiv_apply_coe (D : Derivation C R R) {n : ℕ}
    (a : Fin (n + 1) → R) (u : LinearMap.ker (D.scalarDiffOp a)) :
    (D.jetSolutionLinearEquiv a u : Fin (n + 1) → R) = D.jetVec (n + 1) u.val := rfl

/-- Inverse evaluation of `D.jetSolutionLinearEquiv a` coerced to `R`. -/
@[simp, grind =] theorem jetSolutionLinearEquiv_symm_apply_coe (D : Derivation C R R) {n : ℕ}
    (a : Fin (n + 1) → R) (y : D.solutionSubmodule (diffCompanion a)) :
    ((D.jetSolutionLinearEquiv a).symm y : R) = (y : Fin (n + 1) → R) 0 := rfl

/-- For any family `u : Fin (n + 1) → R` of scalar solutions in `LinearMap.ker (D.scalarDiffOp a)`,
the Wronskian matrix `(i, j) ↦ D^[i] (u j)` solves the companion matrix system `diffCompanion a`. -/
theorem isMatrixSolution_wronskianMatrix_of_mem_ker_scalarDiffOp
    (D : Derivation C R R) {n : ℕ} {a : Fin (n + 1) → R} {u : Fin (n + 1) → R}
    (hu : ∀ j : Fin (n + 1), u j ∈ LinearMap.ker (D.scalarDiffOp a)) :
    D.IsMatrixSolution (diffCompanion a)
      (Matrix.of fun i j : Fin (n + 1) ↦ (D : R → R)^[i.val] (u j)) :=
  (isMatrixSolution_iff_cols _ _ _).mpr fun j ↦ (D.jetSolutionLinearEquiv a ⟨u j, hu j⟩).property

/-- **Scalar Abel--Liouville Wronskian identity**: if `u : Fin (n + 1) → R` consists of solutions
to `D.scalarDiffOp a u_j = 0`, then `D (D.wronskian u) = a (Fin.last n) * D.wronskian u`. -/
theorem apply_wronskian_of_mem_ker_scalarDiffOp
    (D : Derivation C R R) {n : ℕ} {a : Fin (n + 1) → R} {u : Fin (n + 1) → R}
    (hu : ∀ j : Fin (n + 1), u j ∈ LinearMap.ker (D.scalarDiffOp a)) :
    D (D.wronskian u) = a (Fin.last n) * D.wronskian u := by
  rw [D.wronskian_def, D.leibniz_det_of_isMatrixSolution
    (D.isMatrixSolution_wronskianMatrix_of_mem_ker_scalarDiffOp hu), trace_diffCompanion]

end Companion

/-! ### Concrete $2 \times 2$ witnesses over $\mathbb{Q}[X]$ -/

section Witnesses

/-- Nilpotent $2 \times 2$ matrix over `ℚ[X]` with `(0, 1)` entry `1` and `0` elsewhere. -/
noncomputable def nilpotentCoeffMat : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  Matrix.single (0 : Fin 2) 1 1

/-- Entry `(i, j)` of `nilpotentCoeffMat`. -/
@[simp, grind =] theorem nilpotentCoeffMat_apply (i j : Fin 2) :
    nilpotentCoeffMat i j = if i = 0 ∧ j = 1 then (1 : ℚ[X]) else 0 := by
  simp [nilpotentCoeffMat, Matrix.single_apply, eq_comm]

/-- Unipotent fundamental matrix in `GL (Fin 2) ℚ[X]` with `(0, 1)` entry `X` for
`Derivation.nilpotentCoeffMat`. -/
noncomputable def nilpotentFundMat : Matrix.GeneralLinearGroup (Fin 2) ℚ[X] :=
  TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (Polynomial.X : ℚ[X])

/-- Entry `(i, j)` of `nilpotentFundMat`. -/
@[simp, grind =] theorem nilpotentFundMat_apply (i j : Fin 2) :
    (nilpotentFundMat : Matrix (Fin 2) (Fin 2) ℚ[X]) i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nilpotentFundMat, Matrix.transvection]

/-- Positive `[Nontrivial]` witness: `Derivation.nilpotentFundMat` is a fundamental matrix for
`Derivation.nilpotentCoeffMat` over `(ℚ[X], d/dX)`. -/
theorem isFundamentalMatrix_nilpotentFundMat :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).IsFundamentalMatrix
      nilpotentCoeffMat nilpotentFundMat :=
  isFundamentalMatrix_iff.mpr <| isMatrixSolution_iff.mpr <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over `(ℚ[X], d/dX)`, the $2 \times 2$ identity system `D(y) = y` has only the zero polynomial
vector solution. -/
theorem solutionSubmodule_one_eq_bot :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).solutionSubmodule
      (1 : Matrix (Fin 2) (Fin 2) ℚ[X]) = ⊥ := by
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
  have hy0 : Polynomial.derivative (y 0) = y 0 := by
    simpa using congrFun (isVecSolution_iff.mp hy) 0
  have hy1 : Polynomial.derivative (y 1) = y 1 := by
    simpa using congrFun (isVecSolution_iff.mp hy) 1
  have hzero (p : ℚ[X]) (hp : Polynomial.derivative p = p) : p = 0 := by
    by_contra hp0; exact lt_irrefl _ (hp ▸ Polynomial.degree_derivative_lt hp0)
  funext i; fin_cases i
  · exact hzero (y 0) hy0
  · exact hzero (y 1) hy1

/-- Negative `[Nontrivial]` witness: the $2 \times 2$ identity matrix `1` admits no fundamental
solution matrix in `GL (Fin 2) ℚ[X]` under `Polynomial.derivative'`. -/
theorem not_exists_isFundamentalMatrix_one :
    ¬ ∃ Z : Matrix.GeneralLinearGroup (Fin 2) ℚ[X],
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).IsFundamentalMatrix 1 Z := by
  rintro ⟨Z, hZ⟩
  have hcols := (isMatrixSolution_iff_cols _ _ _).mp hZ
  have hZ0 : (Z : Matrix (Fin 2) (Fin 2) ℚ[X]) = 0 := Matrix.ext fun i j ↦ by
    have hj := hcols j; rw [solutionSubmodule_one_eq_bot, Submodule.mem_bot] at hj
    exact congrFun hj i
  exact not_isUnit_zero (hZ0 ▸ Z.isUnit)

end Witnesses

end Derivation

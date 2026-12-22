module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Splittings, Stationary Linear Iterations, and Ostrowski–Reich Theory

Convergence and contraction theory for stationary linear iterations `A = M - N`:
1. `Matrix.IsMatrixSplitting`, `Matrix.IsPRegularSplitting` (`2 × 2` witnesses),
   `Matrix.splittingIterMatrix`, `Matrix.splittingStep`, `Matrix.richardsonStep`,
   `Matrix.diagPart`, `Matrix.strictLowerNegPart`, `Matrix.strictUpperNegPart`,
   `Matrix.jacobiMatrix`, `Matrix.gaussSeidelMatrix`, `Matrix.sorM`, `Matrix.sorN`, and
   `Matrix.sorMatrix`.
2. Oldenburger–Householder theory: exact error recurrence, Householder extremal `ℓ₂` norm, four-way
   `List.TFAE` for `T ^ k → 0` on `Matrix I I ℂ`, and global convergence iff `spectralRadius < 1`.
3. Optimal Hermitian Richardson contraction (`ω_* = 2 / (μ + L)`, `(A.l2CondNumber - 1) /
   (A.l2CondNumber + 1)`) and `‖A.gaussSeidelMatrix‖ ≤ ‖A.jacobiMatrix‖ < 1` under
   `Matrix.IsStrictlyRowDiagDominant`.
4. Kahan SOR determinant/barrier `0 < ω ∧ ω < 2`, Stein–Lyapunov identity, Householder–John
   `P`-regularity `A.PosDef ↔ spectralRadius ℂ G < 1`, and Ostrowski–Reich SOR/Gauss–Seidel.

## Main declarations

- `Matrix.IsMatrixSplitting`, `Matrix.IsPRegularSplitting`, `Matrix.splittingIterMatrix`,
  `Matrix.splittingStep`, `Matrix.richardsonStep`, `Matrix.diagPart`, `Matrix.strictLowerNegPart`,
  `Matrix.strictUpperNegPart`, `Matrix.jacobiMatrix`, `Matrix.gaussSeidelMatrix`, `Matrix.sorM`,
  `Matrix.sorN`, `Matrix.sorMatrix`, `Matrix.splittingStep_iterate_sub_inv_mulVec`.
- `Matrix.exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum`,
  `Matrix.exists_isUnit_l2_opNNNorm_conj_le_spectralRadius_add`,
  `Matrix.tendsto_pow_atTop_nhds_zero_tfae`,
  `Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one`.
- `Matrix.PosDef.l2_opNorm_one_sub_smul_lt_one`, `Matrix.PosDef.l2_opNorm_one_sub_optimal_smul_eq`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_jacobiMatrix_eq`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_gaussSeidelMatrix_le`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_gaussSeidelMatrix_lt_one`.
- `Matrix.det_sorMatrix`, `Matrix.nnnorm_sub_one_le_spectralRadius_sorMatrix`,
  `Matrix.mem_Ioo_zero_two_of_spectralRadius_sorMatrix_lt_one`,
  `Matrix.IsHermitian.stein_lyapunov_splittingIterMatrix`,
  `Matrix.IsHermitian.posDef_iff_spectralRadius_splittingIterMatrix_lt_one`,
  `Matrix.IsHermitian.spectralRadius_sorMatrix_lt_one_iff_posDef`,
  `Matrix.IsHermitian.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef`.

## References

* Sergey P. Shary, Behnam Moradi, *Solving interval linear least squares problems by
  PPS-methods*, arXiv:2001.07146 (2020) (source licensed under CC0 1.0).
-/

public section
open Filter Polynomial
open scoped NNReal ENNReal Topology ComplexOrder
namespace Matrix

/-! ### Matrix splittings, stationary iterations, and standard `D - L - U` schemes -/
section GeneralSplitting
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
/-- A pair `(M, N)` is a nonsingular matrix splitting of `A` if `IsUnit M` and `A = M - N`. -/
def IsMatrixSplitting (A M N : Matrix I I R) : Prop := IsUnit M ∧ A = M - N

/-- Definitional unfolding of `Matrix.IsMatrixSplitting`. -/
theorem isMatrixSplitting_def (A M N : Matrix I I R) :
    A.IsMatrixSplitting M N ↔ IsUnit M ∧ A = M - N := by rfl

/-- Simplification characterization of `Matrix.IsMatrixSplitting`. -/
@[simp, grind =] theorem isMatrixSplitting_iff {A M N : Matrix I I R} :
    A.IsMatrixSplitting M N ↔ IsUnit M ∧ A = M - N := by rfl

/-- The preconditioner `M` in a matrix splitting `(M, N)` of `A` is a unit. -/
theorem IsMatrixSplitting.isUnit {A M N : Matrix I I R} (h : A.IsMatrixSplitting M N) :
    IsUnit M := by exact h.1

/-- A matrix splitting `(M, N)` of `A` satisfies `A = M - N`. -/
theorem IsMatrixSplitting.eq_sub {A M N : Matrix I I R} (h : A.IsMatrixSplitting M N) :
    A = M - N := by exact h.2

/-- Rearranged splitting identity `M - A = N`. -/
theorem IsMatrixSplitting.sub_eq {A M N : Matrix I I R} (h : A.IsMatrixSplitting M N) :
    M - A = N := by rw [h.eq_sub, sub_sub_cancel]

/-- The stationary iteration matrix `M⁻¹ * N` associated with `(M, N)`. -/
noncomputable def splittingIterMatrix (M N : Matrix I I R) : Matrix I I R := M⁻¹ * N

/-- Definitional formula for `Matrix.splittingIterMatrix`. -/
theorem splittingIterMatrix_def (M N : Matrix I I R) : splittingIterMatrix M N = M⁻¹ * N := by rfl

/-- The iteration matrix with zero remainder `N = 0` is `0`. -/
@[simp, grind =] theorem splittingIterMatrix_zero_right (M : Matrix I I R) :
    splittingIterMatrix M 0 = 0 := by simp [splittingIterMatrix_def]

/-- The iteration matrix with identity preconditioner `M = 1` equals `N`. -/
@[simp, grind =] theorem splittingIterMatrix_one_left (N : Matrix I I R) :
    splittingIterMatrix 1 N = N := by simp [splittingIterMatrix_def]

/-- Residual operator identity `1 - splittingIterMatrix M N = M⁻¹ * A` for a splitting of `A`. -/
theorem one_sub_splittingIterMatrix {A M N : Matrix I I R} (h : A.IsMatrixSplitting M N) :
    1 - splittingIterMatrix M N = M⁻¹ * A := by
  rw [h.eq_sub, Matrix.mul_sub, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp h.isUnit),
    splittingIterMatrix_def]

/-- One step `x ↦ M⁻¹ *ᵥ (N *ᵥ x + b)` of the stationary linear iteration for `A *ᵥ x = b`. -/
noncomputable def splittingStep (M N : Matrix I I R) (b x : I → R) : I → R := M⁻¹ *ᵥ (N *ᵥ x + b)

/-- Definitional formula for `Matrix.splittingStep`. -/
theorem splittingStep_def (M N : Matrix I I R) (b x : I → R) :
    splittingStep M N b x = M⁻¹ *ᵥ (N *ᵥ x + b) := by rfl

/-- Evaluating `Matrix.splittingStep` at `x = 0` yields `M⁻¹ *ᵥ b`. -/
@[simp, grind =] theorem splittingStep_zero_vec (M N : Matrix I I R) (b : I → R) :
    splittingStep M N b 0 = M⁻¹ *ᵥ b := by simp [splittingStep_def]

/-- Affine form of `Matrix.splittingStep` in terms of `Matrix.splittingIterMatrix`. -/
theorem splittingStep_eq_splittingIterMatrix_mulVec_add (M N : Matrix I I R) (b x : I → R) :
    splittingStep M N b x = splittingIterMatrix M N *ᵥ x + M⁻¹ *ᵥ b := by
  rw [splittingStep_def, mulVec_add, mulVec_mulVec, splittingIterMatrix_def]

/-- Fixed points of `Matrix.splittingStep M N b` coincide with solutions of `A *ᵥ x = b`. -/
theorem splittingStep_fixed_iff {A M N : Matrix I I R} (h : A.IsMatrixSplitting M N)
    (b x : I → R) : splittingStep M N b x = x ↔ A *ᵥ x = b := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp h.isUnit
  refine ⟨fun hfix ↦ ?_, fun hAx ↦ ?_⟩
  · have hMx := (congr_arg (M *ᵥ ·) hfix.symm).trans
      (by rw [splittingStep_def, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec])
    rw [h.eq_sub, sub_mulVec, hMx, add_sub_cancel_left]
  · rw [splittingStep_def, show N *ᵥ x + b = M *ᵥ x by rw [← hAx, h.eq_sub, sub_mulVec,
      add_sub_cancel], mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
end GeneralSplitting
section RichardsonStep
variable {I R : Type*} [Fintype I] [CommRing R]
/-- One step `x ↦ x + ω • (b - A *ᵥ x)` of the stationary Richardson iteration. -/
def richardsonStep (A : Matrix I I R) (ω : R) (b x : I → R) : I → R := x + ω • (b - A *ᵥ x)

/-- Definitional formula for `Matrix.richardsonStep`. -/
theorem richardsonStep_def (A : Matrix I I R) (ω : R) (b x : I → R) :
    A.richardsonStep ω b x = x + ω • (b - A *ᵥ x) := by rfl

/-- At step size `ω = 0`, `Matrix.richardsonStep` leaves `x` unchanged. -/
@[simp, grind =] theorem richardsonStep_zero_omega (A : Matrix I I R) (b x : I → R) :
    A.richardsonStep 0 b x = x := by simp [richardsonStep_def]

/-- Evaluating `Matrix.richardsonStep` at `x = 0` yields `ω • b`. -/
@[simp, grind =] theorem richardsonStep_zero_vec (A : Matrix I I R) (ω : R) (b : I → R) :
    A.richardsonStep ω b 0 = ω • b := by simp [richardsonStep_def]

/-- Affine form `A.richardsonStep ω b x = (1 - ω • A) *ᵥ x + ω • b`. -/
theorem richardsonStep_eq_one_sub_smul_mulVec_add [DecidableEq I] (A : Matrix I I R) (ω : R)
    (b x : I → R) : A.richardsonStep ω b x = (1 - ω • A) *ᵥ x + ω • b := by
  ext i; simp only [richardsonStep_def, sub_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
end RichardsonStep
section PRegularSplitting
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
/-- `(M, N)` is `P`-regular for `A` if `A.IsMatrixSplitting M N` and `(Mᴴ + N).PosDef`. -/
def IsPRegularSplitting (A M N : Matrix I I 𝕜) : Prop := A.IsMatrixSplitting M N ∧ (Mᴴ + N).PosDef

/-- Definitional unfolding of `Matrix.IsPRegularSplitting`. -/
theorem isPRegularSplitting_def (A M N : Matrix I I 𝕜) :
    A.IsPRegularSplitting M N ↔ A.IsMatrixSplitting M N ∧ (Mᴴ + N).PosDef := by rfl

/-- Simplification characterization of `Matrix.IsPRegularSplitting`. -/
@[simp, grind =] theorem isPRegularSplitting_iff {A M N : Matrix I I 𝕜} :
    A.IsPRegularSplitting M N ↔ A.IsMatrixSplitting M N ∧ (Mᴴ + N).PosDef := by rfl

/-- Every `P`-regular splitting of `A` is a nonsingular matrix splitting of `A`. -/
theorem IsPRegularSplitting.isMatrixSplitting {A M N : Matrix I I 𝕜}
    (h : A.IsPRegularSplitting M N) : A.IsMatrixSplitting M N := by exact h.1

/-- In a `P`-regular splitting `(M, N)`, the matrix `Mᴴ + N` is positive definite. -/
theorem IsPRegularSplitting.posDef {A M N : Matrix I I 𝕜}
    (h : A.IsPRegularSplitting M N) : (Mᴴ + N).PosDef := by exact h.2

/-- Non-vacuity positive witness on `Fin 2`: `(2 • 1, 1)` is a `P`-regular splitting of `1`. -/
theorem exists_isPRegularSplitting_fin_two :
    ∃ A M N : Matrix (Fin 2) (Fin 2) 𝕜, A.IsPRegularSplitting M N := by
  refine ⟨1, (2 : 𝕜) • 1, 1, ⟨isUnit_iff_exists_inv.mpr ⟨(2 : 𝕜)⁻¹ • 1, ?_⟩, ?_⟩, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.one_mul]
  · ext i j; simp; ring
  · rw [show ((2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))ᴴ + 1 = diagonal (fun _ ↦ (3 : 𝕜)) by
      ext i j; by_cases hij : i = j; · simp [hij]; norm_num
      · simp [hij]]
    exact PosDef.diagonal fun _ ↦ by norm_num

/-- Negative witness on `Fin 2`: `((-1) • 1, (-2) • 1)` splits `1` without `P`-regularity. -/
theorem exists_isMatrixSplitting_and_not_isPRegularSplitting_fin_two :
    ∃ A M N : Matrix (Fin 2) (Fin 2) 𝕜, A.IsMatrixSplitting M N ∧ ¬ A.IsPRegularSplitting M N := by
  refine ⟨1, (-1 : 𝕜) • 1, (-2 : 𝕜) • 1, ⟨isUnit_iff_exists_inv.mpr ⟨(-1 : 𝕜) • 1, ?_⟩, ?_⟩,
    fun hP ↦ ?_⟩
  · rw [smul_mul_smul_comm]; norm_num
  · ext i j; simp; ring
  · have hdiag := hP.posDef.diag_pos (i := (0 : Fin 2))
    rw [show (((-1 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))ᴴ + (-2 : 𝕜) • 1) 0 0 = (-3 : 𝕜) by
      simp; norm_num, RCLike.pos_iff] at hdiag; norm_num at hdiag

/-- Non-tautology witness on `Fin 2`: there exist `2 × 2` matrices failing `IsPRegularSplitting`. -/
theorem exists_not_isPRegularSplitting_fin_two :
    ∃ A M N : Matrix (Fin 2) (Fin 2) 𝕜, ¬ A.IsPRegularSplitting M N :=
  let ⟨A, M, N, _, hnot⟩ := exists_isMatrixSplitting_and_not_isPRegularSplitting_fin_two (𝕜 := 𝕜)
  ⟨A, M, N, hnot⟩

/-- Non-tautology witness on `Fin 2`: `(0, 0)` is not a nonsingular matrix splitting of `1`. -/
theorem exists_not_isMatrixSplitting_fin_two :
    ∃ A M N : Matrix (Fin 2) (Fin 2) 𝕜, ¬ A.IsMatrixSplitting M N :=
  ⟨1, 0, 0, fun h ↦ not_isUnit_zero h.isUnit⟩
end PRegularSplitting
section RichardsonBridge
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
private lemma inv_smul_matrix {c : K} (hc : c ≠ 0) (X : Matrix I I K) : (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul])
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by by_contra hne; exact hnotX (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit X hnotX, nonsing_inv_apply_not_isUnit (c • X)
      (by rw [det_smul, hdet0, mul_zero]; exact not_isUnit_zero), smul_zero]

/-- For `ω ≠ 0`, `(ω⁻¹ • 1, ω⁻¹ • 1 - A)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_richardson (A : Matrix I I K) {ω : K} (hω : ω ≠ 0) :
    A.IsMatrixSplitting (ω⁻¹ • 1) (ω⁻¹ • 1 - A) :=
  ⟨isUnit_iff_exists_inv.mpr ⟨ω • 1, by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hω, one_smul, Matrix.one_mul]⟩,
    (sub_sub_cancel _ _).symm⟩

/-- For `ω ≠ 0`, the Richardson splitting has iteration matrix `1 - ω • A`. -/
theorem splittingIterMatrix_richardson (A : Matrix I I K) {ω : K} (hω : ω ≠ 0) :
    splittingIterMatrix (ω⁻¹ • (1 : Matrix I I K)) (ω⁻¹ • 1 - A) = 1 - ω • A := by
  rw [splittingIterMatrix_def, inv_smul_matrix (inv_ne_zero hω), inv_inv, inv_one, smul_one_mul,
    smul_sub, smul_smul, mul_inv_cancel₀ hω, one_smul]

/-- For `ω ≠ 0`, `splittingStep` for `(ω⁻¹ • 1, ω⁻¹ • 1 - A)` agrees with `A.richardsonStep ω`. -/
theorem splittingStep_richardson (A : Matrix I I K) {ω : K} (hω : ω ≠ 0) (b x : I → K) :
    splittingStep (ω⁻¹ • (1 : Matrix I I K)) (ω⁻¹ • 1 - A) b x = A.richardsonStep ω b x := by
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_richardson A hω,
    inv_smul_matrix (inv_ne_zero hω), inv_inv, inv_one, smul_mulVec, one_mulVec,
    richardsonStep_eq_one_sub_smul_mulVec_add]
end RichardsonBridge
section DiagAndJacobi
variable {I : Type*} [DecidableEq I]
section Zero
variable {R : Type*} [Zero R]
/-- The diagonal part `D` of `A`, with `(diagPart A) i i = A i i` and `0` off the diagonal. -/
def diagPart (A : Matrix I I R) : Matrix I I R := diagonal A.diag

/-- Definitional formula for `Matrix.diagPart`. -/
theorem diagPart_def (A : Matrix I I R) : A.diagPart = diagonal A.diag := by rfl

/-- Diagonal entries of `Matrix.diagPart A` agree with those of `A`. -/
@[simp, grind =] theorem diagPart_apply_eq (A : Matrix I I R) (i : I) :
    A.diagPart i i = A i i := by simp [diagPart_def]

/-- Off-diagonal entries of `Matrix.diagPart A` vanish. -/
@[simp, grind =] theorem diagPart_apply_ne (A : Matrix I I R) {i j : I} (hij : i ≠ j) :
    A.diagPart i j = 0 := by simp [diagPart_def, hij]

/-- The diagonal part of the zero matrix is `0`. -/
@[simp, grind =] theorem diagPart_zero : (0 : Matrix I I R).diagPart = 0 := by simp [diagPart_def]

/-- The diagonal part of the identity matrix is `1`. -/
@[simp, grind =] theorem diagPart_one [One R] : (1 : Matrix I I R).diagPart = 1 := by
  simp [diagPart_def]
end Zero

/-- Taking the diagonal part commutes with conjugate transposition. -/
@[simp, grind =] theorem diagPart_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (A : Matrix I I R) : Aᴴ.diagPart = (A.diagPart)ᴴ := by
  ext i j; by_cases h : i = j
  · subst h; simp [diagPart_def]
  · simp [diagPart_def, h, Ne.symm h]
section Fintype
variable [Fintype I]

/-- The determinant of `A.diagPart` is the product of the diagonal entries of `A`. -/
@[simp, grind =] theorem det_diagPart {R : Type*} [CommRing R] (A : Matrix I I R) :
    A.diagPart.det = ∏ i : I, A i i := by simp [diagPart_def]

/-- Over a field, `A.diagPart` is a unit if and only if every diagonal entry of `A` is nonzero. -/
@[simp, grind =] theorem isUnit_diagPart_iff {K : Type*} [Field K] {A : Matrix I I K} :
    IsUnit A.diagPart ↔ ∀ i : I, A i i ≠ 0 := by
  rw [A.diagPart.isUnit_iff_isUnit_det, det_diagPart, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- The Jacobi iteration matrix `D⁻¹ * (D - A)` of a square matrix `A`. -/
noncomputable def jacobiMatrix {R : Type*} [CommRing R] (A : Matrix I I R) : Matrix I I R :=
  A.diagPart⁻¹ * (A.diagPart - A)

/-- Definitional formula for `Matrix.jacobiMatrix`. -/
theorem jacobiMatrix_def {R : Type*} [CommRing R] (A : Matrix I I R) :
    A.jacobiMatrix = A.diagPart⁻¹ * (A.diagPart - A) := by rfl

/-- The Jacobi iteration matrix of the zero matrix is `0`. -/
@[simp, grind =] theorem jacobiMatrix_zero {R : Type*} [CommRing R] :
    (0 : Matrix I I R).jacobiMatrix = 0 := by simp [jacobiMatrix_def]

/-- When `∀ i, A i i ≠ 0`, `(A.diagPart, A.diagPart - A)` is a nonsingular splitting of `A`. -/
theorem isMatrixSplitting_jacobi {K : Type*} [Field K] {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) : A.IsMatrixSplitting A.diagPart (A.diagPart - A) :=
  ⟨isUnit_diagPart_iff.mpr hdiag, (sub_sub_cancel _ _).symm⟩
end Fintype
end DiagAndJacobi
section TriangularSplittingSchemes
variable {I : Type*} [LinearOrder I]
section NegZero
variable {R : Type*} [Neg R] [Zero R]
/-- The negated strictly lower-triangular part `L` of `A` (`L i j = -A i j` for `j < i`). -/
def strictLowerNegPart (A : Matrix I I R) : Matrix I I R := of fun i j ↦ if j < i then -A i j else 0

/-- Definitional formula for `Matrix.strictLowerNegPart`. -/
theorem strictLowerNegPart_def (A : Matrix I I R) :
    A.strictLowerNegPart = of fun i j ↦ if j < i then -A i j else 0 := by rfl

/-- Entrywise formula for `Matrix.strictLowerNegPart`. -/
@[simp, grind =] theorem strictLowerNegPart_apply (A : Matrix I I R) (i j : I) :
    A.strictLowerNegPart i j = if j < i then -A i j else 0 := by rfl

/-- `Matrix.strictLowerNegPart A` is lower triangular. -/
theorem isLowerTriangular_strictLowerNegPart (A : Matrix I I R) :
    A.strictLowerNegPart.IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij; simp [not_lt_of_gt hij]

/-- The negated strictly upper-triangular part `U` of `A` (`U i j = -A i j` for `i < j`). -/
def strictUpperNegPart (A : Matrix I I R) : Matrix I I R := of fun i j ↦ if i < j then -A i j else 0

/-- Definitional formula for `Matrix.strictUpperNegPart`. -/
theorem strictUpperNegPart_def (A : Matrix I I R) :
    A.strictUpperNegPart = of fun i j ↦ if i < j then -A i j else 0 := by rfl

/-- Entrywise formula for `Matrix.strictUpperNegPart`. -/
@[simp, grind =] theorem strictUpperNegPart_apply (A : Matrix I I R) (i j : I) :
    A.strictUpperNegPart i j = if i < j then -A i j else 0 := by rfl

/-- `Matrix.strictUpperNegPart A` is upper triangular. -/
theorem isUpperTriangular_strictUpperNegPart (A : Matrix I I R) :
    A.strictUpperNegPart.IsUpperTriangular := fun i j hji ↦ by
  change j < i at hji; simp [not_lt_of_gt hji]
end NegZero

/-- The negated strictly lower-triangular part of `0` is `0`. -/
@[simp, grind =] theorem strictLowerNegPart_zero {R : Type*} [AddGroup R] :
    (0 : Matrix I I R).strictLowerNegPart = 0 := by ext i j; simp

/-- The negated strictly upper-triangular part of `0` is `0`. -/
@[simp, grind =] theorem strictUpperNegPart_zero {R : Type*} [AddGroup R] :
    (0 : Matrix I I R).strictUpperNegPart = 0 := by ext i j; simp

/-- The negated strictly lower-triangular part of `Aᴴ` is `(A.strictUpperNegPart)ᴴ`. -/
@[simp, grind =] theorem strictLowerNegPart_conjTranspose {R : Type*} [AddGroup R] [StarAddMonoid R]
    (A : Matrix I I R) : Aᴴ.strictLowerNegPart = (A.strictUpperNegPart)ᴴ := by
  ext i j; by_cases h : j < i <;> simp [conjTranspose_apply, h]

/-- The negated strictly upper-triangular part of `Aᴴ` is `(A.strictLowerNegPart)ᴴ`. -/
@[simp, grind =] theorem strictUpperNegPart_conjTranspose {R : Type*} [AddGroup R] [StarAddMonoid R]
    (A : Matrix I I R) : Aᴴ.strictUpperNegPart = (A.strictLowerNegPart)ᴴ := by
  ext i j; by_cases h : i < j <;> simp [conjTranspose_apply, h]

/-- Standard `D - L - U` decomposition `A = A.diagPart - A.strictLowerNegPart -
A.strictUpperNegPart`. -/
theorem eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart {R : Type*} [AddCommGroup R]
    (A : Matrix I I R) : A = A.diagPart - A.strictLowerNegPart - A.strictUpperNegPart := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_lt_of_gt hij]
  · simp
  · simp [hji, hji.ne', not_lt_of_gt hji]

/-- The off-diagonal remainder `D - A` equals `L + U`. -/
theorem diagPart_sub_self_eq_add {R : Type*} [AddCommGroup R] (A : Matrix I I R) :
    A.diagPart - A = A.strictLowerNegPart + A.strictUpperNegPart := by
  nth_rw 2 [eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]; abel

/-- The SOR preconditioner `M_ω = ω⁻¹ • D - L`. -/
def sorM {K : Type*} [Field K] (A : Matrix I I K) (ω : K) : Matrix I I K :=
  ω⁻¹ • A.diagPart - A.strictLowerNegPart

/-- Definitional formula for `Matrix.sorM`. -/
theorem sorM_def {K : Type*} [Field K] (A : Matrix I I K) (ω : K) :
    A.sorM ω = ω⁻¹ • A.diagPart - A.strictLowerNegPart := by rfl

/-- At `ω = 1`, `A.sorM 1` reduces to the Gauss–Seidel preconditioner `D - L`. -/
@[simp, grind =] theorem sorM_one {K : Type*} [Field K] (A : Matrix I I K) :
    A.sorM 1 = A.diagPart - A.strictLowerNegPart := by simp [sorM_def]

/-- The SOR remainder matrix `N_ω = (ω⁻¹ - 1) • D + U`. -/
def sorN {K : Type*} [Field K] (A : Matrix I I K) (ω : K) : Matrix I I K :=
  (ω⁻¹ - 1) • A.diagPart + A.strictUpperNegPart

/-- Definitional formula for `Matrix.sorN`. -/
theorem sorN_def {K : Type*} [Field K] (A : Matrix I I K) (ω : K) :
    A.sorN ω = (ω⁻¹ - 1) • A.diagPart + A.strictUpperNegPart := by rfl

/-- At `ω = 1`, `A.sorN 1` reduces to `U = A.strictUpperNegPart`. -/
@[simp, grind =] theorem sorN_one {K : Type*} [Field K] (A : Matrix I I K) :
    A.sorN 1 = A.strictUpperNegPart := by simp [sorN_def]
section CommRing
variable [Fintype I] {R : Type*} [CommRing R]

/-- Expansion of `Matrix.jacobiMatrix` in terms of `D`, `L`, and `U`: `D⁻¹ * (L + U)`. -/
theorem jacobiMatrix_eq_diagPart_inv_mul_add (A : Matrix I I R) :
    A.jacobiMatrix = A.diagPart⁻¹ * (A.strictLowerNegPart + A.strictUpperNegPart) := by
  rw [jacobiMatrix_def, diagPart_sub_self_eq_add]

/-- The forward Gauss–Seidel iteration matrix `(D - L)⁻¹ * U` of `A`. -/
noncomputable def gaussSeidelMatrix (A : Matrix I I R) : Matrix I I R :=
  (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart

/-- Definitional formula for `Matrix.gaussSeidelMatrix`. -/
theorem gaussSeidelMatrix_def (A : Matrix I I R) :
    A.gaussSeidelMatrix = (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart := by rfl

/-- `Matrix.gaussSeidelMatrix` is the iteration matrix of the splitting `(D - L, U)`. -/
theorem gaussSeidelMatrix_eq_splittingIterMatrix (A : Matrix I I R) : A.gaussSeidelMatrix =
    splittingIterMatrix (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart := by rfl

/-- The forward Gauss–Seidel iteration matrix of `0` is `0`. -/
@[simp, grind =] theorem gaussSeidelMatrix_zero : (0 : Matrix I I R).gaussSeidelMatrix = 0 := by
  simp [gaussSeidelMatrix_def]

/-- The SOR iteration matrix `(D - ω • L)⁻¹ * ((1 - ω) • D + ω • U)`. -/
noncomputable def sorMatrix (A : Matrix I I R) (ω : R) : Matrix I I R :=
  (A.diagPart - ω • A.strictLowerNegPart)⁻¹ * ((1 - ω) • A.diagPart + ω • A.strictUpperNegPart)

/-- Definitional formula for `Matrix.sorMatrix`. -/
theorem sorMatrix_def (A : Matrix I I R) (ω : R) :
    A.sorMatrix ω = (A.diagPart - ω • A.strictLowerNegPart)⁻¹ *
      ((1 - ω) • A.diagPart + ω • A.strictUpperNegPart) := by rfl

/-- At `ω = 1`, `A.sorMatrix 1` specializes to `A.gaussSeidelMatrix`. -/
@[simp, grind =] theorem sorMatrix_one (A : Matrix I I R) :
    A.sorMatrix 1 = A.gaussSeidelMatrix := by simp [sorMatrix_def, gaussSeidelMatrix_def]
end CommRing
section Field
variable [Fintype I] {K : Type*} [Field K]
/-- For `ω ≠ 0`, `splittingIterMatrix (A.sorM ω) (A.sorN ω)` equals `A.sorMatrix ω`. -/
theorem splittingIterMatrix_sor (A : Matrix I I K) {ω : K} (hω : ω ≠ 0) :
    splittingIterMatrix (A.sorM ω) (A.sorN ω) = A.sorMatrix ω := by
  rw [splittingIterMatrix_def, show A.sorM ω = ω⁻¹ • (A.diagPart - ω • A.strictLowerNegPart) by
    rw [sorM_def, smul_sub, smul_smul, inv_mul_cancel₀ hω, one_smul],
    inv_smul_matrix (inv_ne_zero hω), inv_inv, smul_mul_assoc, ← mul_smul_comm,
    show ω • A.sorN ω = (1 - ω) • A.diagPart + ω • A.strictUpperNegPart by
      rw [sorN_def, smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hω, mul_one], sorMatrix_def]

/-- Jacobi splitting in `D - L - U` form: when `∀ i, A i i ≠ 0`, `(D, L + U)` splits `A`. -/
theorem isMatrixSplitting_jacobi_strictParts {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    A.IsMatrixSplitting A.diagPart (A.strictLowerNegPart + A.strictUpperNegPart) := by
  rw [← diagPart_sub_self_eq_add]; exact isMatrixSplitting_jacobi hdiag

/-- Forward Gauss–Seidel splitting: when `∀ i, A i i ≠ 0`, `(D - L, U)` splits `A`. -/
theorem isMatrixSplitting_gaussSeidel {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    A.IsMatrixSplitting (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart := by
  refine ⟨(A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mpr ?_,
    eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A⟩
  rw [det_of_isLowerTriangular _ fun i j hij ↦ by
    change i < j at hij; simp [hij.ne, not_lt_of_gt hij]]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa using hdiag i)

/-- SOR splitting: when `∀ i, A i i ≠ 0` and `ω ≠ 0`, `(A.sorM ω, A.sorN ω)` splits `A`. -/
theorem isMatrixSplitting_sor {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) {ω : K}
    (hω : ω ≠ 0) : A.IsMatrixSplitting (A.sorM ω) (A.sorN ω) := by
  refine ⟨(A.sorM ω).isUnit_iff_isUnit_det.mpr ?_, ?_⟩
  · rw [det_of_isLowerTriangular _ fun i j hij ↦ by
      change i < j at hij; simp [sorM_def, hij.ne, not_lt_of_gt hij]]
    exact isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [sorM_def, hω, hdiag i])
  · conv_lhs => rw [eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
    rw [show A.diagPart = ω⁻¹ • A.diagPart - (ω⁻¹ - 1) • A.diagPart by rw [← sub_smul]; simp,
      sorM_def, sorN_def]; abel
end Field
end TriangularSplittingSchemes

/-! ### Oldenburger–Householder spectral-radius convergence equivalence -/
section ErrorRecurrence
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
/-- The exact solution `A⁻¹ *ᵥ b` is a fixed point of `splittingStep M N b`. -/
theorem splittingStep_inv_mulVec {A M N : Matrix I I R} (hsplit : A.IsMatrixSplitting M N)
    (hA : IsUnit A) (b : I → R) : splittingStep M N b (A⁻¹ *ᵥ b) = A⁻¹ *ᵥ b :=
  (splittingStep_fixed_iff hsplit b (A⁻¹ *ᵥ b)).mpr
    (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec])

/-- **Exact stationary splitting error recurrence**: `(splittingStep M N b)^[k] x₀ - A⁻¹ *ᵥ b =
(splittingIterMatrix M N) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b)`. -/
theorem splittingStep_iterate_sub_inv_mulVec {A M N : Matrix I I R}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) (b x₀ : I → R) (k : ℕ) :
    (splittingStep M N b)^[k] x₀ - A⁻¹ *ᵥ b = (splittingIterMatrix M N) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih]
    conv_lhs => rw [← splittingStep_inv_mulVec hsplit hA b]
    rw [splittingStep_eq_splittingIterMatrix_mulVec_add,
      splittingStep_eq_splittingIterMatrix_mulVec_add, add_sub_add_right_eq_sub, ← mulVec_sub]
end ErrorRecurrence
section OldenburgerHouseholder
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma l2_opNorm_le_sum_norm (E : Matrix I I ℂ) : ‖E‖ ≤ ∑ i : I, ∑ j : I, ‖E i j‖ := by
  set M : ℝ := ∑ i : I, ∑ j : I, ‖E i j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  let y : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (E *ᵥ x.ofLp); change ‖y‖ ≤ M * ‖x‖
  have hrow : ∀ i : I, ‖(E *ᵥ x.ofLp) i‖ ≤ (∑ j : I, ‖E i j‖) * ‖x‖ := fun i ↦ by
    rw [mulVec, dotProduct, Finset.sum_mul]; refine (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
  have hnn : ∀ i : I, 0 ≤ ∑ j : I, ‖E i j‖ := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_sq : ∑ i : I, (∑ j : I, ‖E i j‖) ^ 2 ≤ M ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, sq])
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i)) (hnn i)
  have hy_sq : ‖y‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2).trans ?_
    have hmul : (∑ i : I, ((∑ j : I, ‖E i j‖) * ‖x‖) ^ 2) =
        (∑ i : I, (∑ j : I, ‖E i j‖) ^ 2) * ‖x‖ ^ 2 := by simp_rw [mul_pow]; rw [← Finset.sum_mul]
    exact hmul.trans_le ((mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)).trans_eq
      (mul_pow M ‖x‖ 2).symm)
  nlinarith [norm_nonneg y, mul_nonneg hM (norm_nonneg x)]

private lemma exists_mem_spectrum_eq_spectralRadius [Nonempty I] (T : Matrix I I ℂ) :
    ∃ μ₀ ∈ spectrum ℂ T, (‖μ₀‖₊ : ℝ≥0∞) = spectralRadius ℂ T ∧ ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ ‖μ₀‖ := by
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (charpoly_monic T).ne_zero, charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty
    ⟨μ₁, mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
  refine ⟨μ₀, hμ₀_mem, hμ₀_eq, fun μ hμ ↦ ?_⟩
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
    rw [← eNorm_eq_nnNorm μ, ← eNorm_eq_nnNorm μ₀, hμ₀_eq, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ ‖k‖ₑ) μ hμ
  exact_mod_cast hle

/-- **Householder extremal norm theorem (real bound form)**: if `0 ≤ r` bounds `‖μ‖` on
`spectrum ℂ T` and `0 < ε`, there exists `IsUnit S` with `‖S * T * S⁻¹‖ ≤ r + ε`. -/
theorem exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum (T : Matrix I I ℂ) {r ε : ℝ}
    (hr : 0 ≤ r) (hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ r) (hε : 0 < ε) :
    ∃ S : Matrix I I ℂ, IsUnit S ∧ ‖S * T * S⁻¹‖ ≤ r + ε := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact ⟨1, isUnit_one, by rw [Subsingleton.elim (1 * T * 1⁻¹) 0, norm_zero]; linarith⟩
  · let e := Fintype.equivFin I; let lo : LinearOrder I := LinearOrder.lift' e e.injective
    obtain ⟨U, hU_raw, hR_tri_raw⟩ := @exists_mem_unitaryGroup_isUpperTriangular I _ lo T
    have hroots_raw := @roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular
      ℂ I _ _ lo T U hU_raw hR_tri_raw
    have hU : U ∈ unitaryGroup I ℂ := by convert hU_raw
    have hR_roots : T.charpoly.roots = Finset.univ.val.map (fun i : I ↦ (star U * T * U) i i) := by
      convert hroots_raw
    let R : Matrix I I ℂ := star U * T * U; have hR_diag_le : ∀ i : I, ‖R i i‖ ≤ r := fun i ↦
      hspec (R i i) (mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (charpoly_monic T).ne_zero).mp
          (hR_roots ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩)))
    let M : ℝ := ∑ i : I, ∑ j : I, ‖R i j‖
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    let δ : ℝ := min 1 (ε / (M + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    have hδM_le : δ * M ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))).trans_eq
        (div_mul_cancel₀ ε (by linarith)))
    have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    let D : Matrix I I ℂ := diagonal fun i : I ↦ (δ : ℂ) ^ (e i : ℕ)
    let Dinv : Matrix I I ℂ := diagonal fun i : I ↦ ((δ : ℂ) ^ (e i : ℕ))⁻¹
    have hDinvD : Dinv * D = 1 := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (pow_ne_zero (e i : ℕ) hδ_ne)]
      · simp [hij]
    let S : Matrix I I ℂ := Dinv * star U
    have hS_mul : S * (U * D) = 1 := by
      dsimp only [S]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U D,
        Unitary.star_mul_self_of_mem hU, Matrix.one_mul, hDinvD]
    let E : Matrix I I ℂ :=
      of fun i j ↦ if (e i : ℕ) < (e j : ℕ) then (δ : ℂ) ^ ((e j : ℕ) - (e i : ℕ)) * R i j else 0
    have hDRD : Dinv * R * D = diagonal (fun i ↦ R i i) + E := by
      ext i j
      rw [show (Dinv * R * D) i j = ((δ : ℂ) ^ (e i : ℕ))⁻¹ * R i j * (δ : ℂ) ^ (e j : ℕ) by
        simp [Dinv, D], show (diagonal (fun k ↦ R k k) + E) i j =
          diagonal (fun k ↦ R k k) i j + E i j from rfl]
      rcases lt_trichotomy (e i : ℕ) (e j : ℕ) with hij | heq | hji
      · rw [diagonal_apply_ne _ (fun h ↦ by subst h; exact lt_irrefl _ hij), zero_add]
        simp only [E, of_apply, hij, ↓reduceIte]
        rw [show ((δ : ℂ) ^ (e i : ℕ))⁻¹ * R i j * (δ : ℂ) ^ (e j : ℕ) =
          (((δ : ℂ) ^ (e i : ℕ))⁻¹ * (δ : ℂ) ^ ((e i : ℕ) + ((e j : ℕ) - (e i : ℕ)))) * R i j by
          rw [show (e i : ℕ) + ((e j : ℕ) - (e i : ℕ)) = (e j : ℕ) by omega]; ring,
          pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (e i : ℕ) hδ_ne), one_mul]
      · obtain rfl : i = j := e.injective (Fin.ext heq)
        simp only [diagonal_apply_eq, E, of_apply, lt_irrefl, ↓reduceIte, add_zero]
        rw [show ((δ : ℂ) ^ (e i : ℕ))⁻¹ * R i i * (δ : ℂ) ^ (e i : ℕ) =
          (((δ : ℂ) ^ (e i : ℕ))⁻¹ * (δ : ℂ) ^ (e i : ℕ)) * R i i by ring,
          inv_mul_cancel₀ (pow_ne_zero (e i : ℕ) hδ_ne), one_mul]
      · have hR0 : R i j = 0 := hR_tri_raw (Fin.lt_def.mpr hji)
        rw [hR0, mul_zero, zero_mul,
          diagonal_apply_ne _ (fun h ↦ by subst h; exact lt_irrefl _ hji), zero_add]
        simp only [E, of_apply, not_lt_of_gt hji, ↓reduceIte]
    have hnorm_E : ‖E‖ ≤ ε := by
      refine (l2_opNorm_le_sum_norm E).trans (le_trans ?_ hδM_le)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : (e i : ℕ) < (e j : ℕ)
      · simp only [E, of_apply, hij, ↓reduceIte, norm_mul, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le]
        exact mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_of_le_one hδ_pos.le (min_le_left _ _) (by omega :
            1 ≤ (e j : ℕ) - (e i : ℕ))) (norm_nonneg _)
      · simp only [E, of_apply, hij, ↓reduceIte, norm_zero]
        exact mul_nonneg hδ_pos.le (norm_nonneg _)
    refine ⟨S, isUnit_iff_exists_inv.mpr ⟨U * D, hS_mul⟩, ?_⟩
    rw [Matrix.inv_eq_right_inv hS_mul, show S * T * (U * D) = Dinv * R * D by
      simp only [S, R, Matrix.mul_assoc], hDRD]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hr).mpr hR_diag_le) hnorm_E)

/-- **Householder extremal norm theorem (`spectralRadius` form)**: for every `T : Matrix I I ℂ` and
`0 < ε`, there exists `IsUnit S` with `((‖S * T * S⁻¹‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ T +
ENNReal.ofReal ε`. -/
theorem exists_isUnit_l2_opNNNorm_conj_le_spectralRadius_add (T : Matrix I I ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : Matrix I I ℂ, IsUnit S ∧
      ((‖S * T * S⁻¹‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ T + ENNReal.ofReal ε := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact ⟨1, isUnit_one, by
      rw [Subsingleton.elim (1 * T * 1⁻¹) 0, nnNorm_zero, ENNReal.coe_zero]; exact bot_le⟩
  · obtain ⟨μ₀, _, hμ₀_eq, hspec⟩ := exists_mem_spectrum_eq_spectralRadius T
    obtain ⟨S, hS_unit, hS_norm⟩ :=
      exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum T (norm_nonneg μ₀) hspec hε
    refine ⟨S, hS_unit, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact (ENNReal.ofReal_le_ofReal hS_norm).trans_eq (by
      rw [ENNReal.ofReal_add (norm_nonneg μ₀) hε.le, ← coe_nnNorm μ₀, ENNReal.ofReal_coe_nnreal,
        hμ₀_eq])

private lemma exists_eigenvector_of_mem_spectrum {T : Matrix I I ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : ∃ v : I → ℂ, v ≠ 0 ∧ T *ᵥ v = μ • v := by
  have hroot : T.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [eval_charpoly, show scalar I μ - T = -(T - μ • 1) by
    ext i j; by_cases hij : i = j <;> simp [hij], det_neg, mul_eq_zero] at hroot
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

/-- **Oldenburger–Householder four-way convergence equivalence (`List.TFAE`)**: for any
`T : Matrix I I ℂ`, `T ^ k → 0`, `∀ v, (T ^ k) *ᵥ v → 0`, `spectralRadius ℂ T < 1`, and
`∃ S, IsUnit S ∧ ‖S * T * S⁻¹‖ < 1` are equivalent. -/
theorem tendsto_pow_atTop_nhds_zero_tfae (T : Matrix I I ℂ) :
    List.TFAE [Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0),
      ∀ v : I → ℂ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0), spectralRadius ℂ T < 1,
      ∃ S : Matrix I I ℂ, IsUnit S ∧ ‖S * T * S⁻¹‖ < 1] := by
  tfae_have 1 → 2 := fun hT v ↦ by
    have hcont : Continuous (fun M : Matrix I I ℂ ↦ M *ᵥ v) := by
      refine continuous_pi fun i ↦ ?_; simp only [mulVec, dotProduct]; fun_prop
    simpa only [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hT
  tfae_have 2 → 3 := fun hv_all ↦ by
    rcases isEmpty_or_nonempty I with hEmpty | hNonempty
    · simp [spectralRadius_of_subsingleton]
    · obtain ⟨μ, hμ_mem, hμ_eq, -⟩ := exists_mem_spectrum_eq_spectralRadius T
      obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum hμ_mem
      have hpow_v : ∀ k : ℕ, (T ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hTv, smul_smul, pow_succ', mul_comm]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hcoord : Tendsto (fun k : ℕ ↦ μ ^ k * v i₀) atTop (nhds 0) := by
        simpa [Function.comp_def, hpow_v] using
          ((continuous_apply i₀).tendsto (0 : I → ℂ)).comp (hv_all v)
      have hpow_μ : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (nhds 0) := by
        simpa [mul_assoc, mul_inv_cancel₀ hi₀] using hcoord.mul_const (v i₀)⁻¹
      rw [← hμ_eq]; exact_mod_cast tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow_μ
  tfae_have 3 → 4 := fun hrho ↦ by
    rcases isEmpty_or_nonempty I with hEmpty | hNonempty
    · exact ⟨1, isUnit_one, by rw [Subsingleton.elim (1 * T * 1⁻¹) 0, norm_zero]; exact zero_lt_one⟩
    · obtain ⟨μ₀, _, hμ₀_eq, hspec⟩ := exists_mem_spectrum_eq_spectralRadius T
      have hμ₀_lt : ‖μ₀‖ < 1 := by rw [← hμ₀_eq] at hrho; exact_mod_cast hrho
      obtain ⟨S, hS_unit, hS_le⟩ := exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum T
        (norm_nonneg μ₀) hspec (ε := (1 - ‖μ₀‖) / 2) (by linarith)
      exact ⟨S, hS_unit, by linarith⟩
  tfae_have 4 → 1 := by
    rintro ⟨S, hS_unit, hq_lt⟩
    have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    set B : Matrix I I ℂ := S * T * S⁻¹
    have hB_pow : ∀ m : ℕ, B ^ m = S * T ^ m * S⁻¹ := fun m ↦ by
      induction m with
      | zero => simp [mul_nonsing_inv S hdetS]
      | succ m ih =>
        rw [pow_succ, ih, pow_succ, show (S * T ^ m * S⁻¹) * (S * T * S⁻¹) =
          S * T ^ m * (S⁻¹ * S) * T * S⁻¹ by simp only [Matrix.mul_assoc],
          nonsing_inv_mul S hdetS, Matrix.mul_one, Matrix.mul_assoc S (T ^ m) T]
    have hpow_conj : ∀ m : ℕ, T ^ m = S⁻¹ * B ^ m * S := fun m ↦ by
      rw [hB_pow m]; exact (show T ^ m = (S⁻¹ * S) * T ^ m * (S⁻¹ * S) by
        rw [nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]).trans
          (by simp only [Matrix.mul_assoc])
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
    have hupper : ∀ m : ℕ, ‖T ^ (m + 1)‖ ≤ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (m + 1) := fun m ↦ by
      rw [hpow_conj (m + 1)]
      refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))).trans ?_
      have hb : (‖S⁻¹‖ * ‖B ^ (m + 1)‖) * ‖S‖ ≤ (‖S⁻¹‖ * ‖B‖ ^ (m + 1)) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_pow_le' B (Nat.succ_pos m)) (norm_nonneg _)) (norm_nonneg _)
      exact hb.trans_eq (by ring)
    have hzero_rhs : Tendsto (fun m : ℕ ↦ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (m + 1)) atTop (nhds 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hq_lt)).const_mul (‖S⁻¹‖ * ‖S‖)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_rhs
      (fun _ ↦ norm_nonneg _) hupper
  tfae_finish

/-- Matrix-power convergence `T ^ k → 0` is equivalent to `(T ^ k) *ᵥ v → 0` for all `v`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_forall_mulVec (T : Matrix I I ℂ) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) ↔
      ∀ v : I → ℂ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_tfae T).out 1 2

/-- **Oldenburger theorem**: `T ^ k → 0` as `k → ∞` iff `spectralRadius ℂ T < 1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one (T : Matrix I I ℂ) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) ↔ spectralRadius ℂ T < 1 :=
  (tendsto_pow_atTop_nhds_zero_tfae T).out 1 3

/-- `T ^ k → 0` as `k → ∞` iff there exists a nonsingular `S` with `‖S * T * S⁻¹‖ < 1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one (T : Matrix I I ℂ) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) ↔ ∃ S : Matrix I I ℂ, IsUnit S ∧ ‖S * T * S⁻¹‖ < 1 :=
  (tendsto_pow_atTop_nhds_zero_tfae T).out 1 4

/-- `(T ^ k) *ᵥ v → 0` for all `v : I → ℂ` iff `spectralRadius ℂ T < 1`. -/
theorem forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one (T : Matrix I I ℂ) :
    (∀ v : I → ℂ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0)) ↔ spectralRadius ℂ T < 1 :=
  (tendsto_pow_atTop_nhds_zero_tfae T).out 2 3

/-- **Stationary splitting global convergence equivalence**: `(splittingStep M N b)^[k] x₀ →
A⁻¹ *ᵥ b` for all `b, x₀ : I → ℂ` iff `spectralRadius ℂ (splittingIterMatrix M N) < 1`. -/
theorem forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one {A M N : Matrix I I ℂ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) : (∀ b x₀ : I → ℂ,
      Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (splittingIterMatrix M N) < 1 := by
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun hconv v ↦ ?_, fun hpow b x₀ ↦ ?_⟩
  · have h0 := hconv 0 v; simp only [mulVec_zero] at h0
    have herr := fun k ↦ splittingStep_iterate_sub_inv_mulVec hsplit hA 0 v k
    simp only [mulVec_zero, sub_zero] at herr; simpa [herr] using h0
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [splittingStep_iterate_sub_inv_mulVec hsplit hA b x₀]; exact hpow (x₀ - A⁻¹ *ᵥ b)
end OldenburgerHouseholder

/-! ### Optimal Hermitian Richardson contraction and strict diagonal dominance bounds -/
section OptimalRichardson
open scoped Matrix.Norms.L2Operator
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
/-- For a Hermitian matrix `A : Matrix I I 𝕜` whose real spectrum lies in `Set.Icc μ L`, every real
step `ω` satisfies `‖1 - (ω : 𝕜) • A‖ ≤ max |1 - ω * μ| |1 - ω * L|`. -/
theorem IsHermitian.l2_opNorm_one_sub_smul_le {A : Matrix I I 𝕜} (hA : A.IsHermitian) {μ L : ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc μ L) (ω : ℝ) :
    ‖(1 : Matrix I I 𝕜) - (ω : 𝕜) • A‖ ≤ max |1 - ω * μ| |1 - ω * L| := by
  rw [hA.one_sub_smul_eq_conjStarAlgAut_diagonal (ω : 𝕜), Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun j ↦ ?_
  have hj : hA.eigenvalues j ∈ Set.Icc μ L := hspec (hA.eigenvalues_mem_spectrum_real j)
  rw [show (1 : 𝕜) - (ω : 𝕜) * (hA.eigenvalues j : 𝕜) =
    ((1 - ω * hA.eigenvalues j : ℝ) : 𝕜) by push_cast; ring, RCLike.norm_ofReal, abs_le]
  rcases le_or_gt 0 ω with hω | hω
  · exact ⟨by nlinarith [hj.2, neg_abs_le (1 - ω * L), le_max_right |1 - ω * μ| |1 - ω * L|],
      by nlinarith [hj.1, le_abs_self (1 - ω * μ), le_max_left |1 - ω * μ| |1 - ω * L|]⟩
  · exact ⟨by nlinarith [hj.1, hj.2, neg_abs_le (1 - ω * μ), le_max_left |1 - ω * μ| |1 - ω * L|],
      by nlinarith [hj.1, hj.2, le_abs_self (1 - ω * L), le_max_right |1 - ω * μ| |1 - ω * L|]⟩

/-- Positive-definite specialization of `IsHermitian.l2_opNorm_one_sub_smul_le`. -/
theorem PosDef.l2_opNorm_one_sub_smul_le {A : Matrix I I 𝕜} (hA : A.PosDef) {μ L : ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc μ L) (ω : ℝ) :
    ‖(1 : Matrix I I 𝕜) - (ω : 𝕜) • A‖ ≤ max |1 - ω * μ| |1 - ω * L| :=
  hA.isHermitian.l2_opNorm_one_sub_smul_le hspec ω

/-- **Hermitian positive-definite Richardson contraction**: if `A.PosDef`, `0 < μ ≤ L`,
`spectrum ℝ A ⊆ Set.Icc μ L`, and `ω ∈ Set.Ioo 0 (2 / L)`, then
`‖1 - (ω : 𝕜) • A‖ ≤ max |1 - ω * μ| |1 - ω * L| < 1`. -/
theorem PosDef.l2_opNorm_one_sub_smul_lt_one {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hspec : spectrum ℝ A ⊆ Set.Icc μ L)
    {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (2 / L)) :
    ‖(1 : Matrix I I 𝕜) - (ω : 𝕜) • A‖ ≤ max |1 - ω * μ| |1 - ω * L| ∧
      max |1 - ω * μ| |1 - ω * L| < 1 ∧ ‖(1 : Matrix I I 𝕜) - (ω : 𝕜) • A‖ < 1 := by
  have hle := hA.l2_opNorm_one_sub_smul_le hspec ω; have hL_pos : 0 < L := hμ.trans_le hμL
  have hωL_lt : ω * L < 2 := (lt_div_iff₀ hL_pos).mp hω.2
  have hωμ_lt : ω * μ < 2 := (mul_le_mul_of_nonneg_left hμL hω.1.le).trans_lt hωL_lt
  have hmax_lt : max |1 - ω * μ| |1 - ω * L| < 1 :=
    max_lt (abs_lt.mpr ⟨by linarith, by nlinarith [hω.1, hμ]⟩)
      (abs_lt.mpr ⟨by linarith, by nlinarith [hω.1, hL_pos]⟩)
  exact ⟨hle, hmax_lt, hle.trans_lt hmax_lt⟩

/-- **Optimal Hermitian Richardson step bound**: at `ω_* = 2 / (μ + L)` for `0 < μ ≤ L` and
`spectrum ℝ A ⊆ Set.Icc μ L`, `‖1 - ((2 / (μ + L) : ℝ) : 𝕜) • A‖ ≤ (L - μ) / (L + μ)`. -/
theorem PosDef.l2_opNorm_one_sub_optimal_smul_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hspec : spectrum ℝ A ⊆ Set.Icc μ L) :
    ‖(1 : Matrix I I 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) • A‖ ≤ (L - μ) / (L + μ) := by
  have hs1 : μ + L ≠ 0 := by linarith
  have hs2 : L + μ ≠ 0 := by linarith
  refine (hA.l2_opNorm_one_sub_smul_le hspec (2 / (μ + L))).trans ?_
  rw [show 1 - (2 / (μ + L)) * μ = (L - μ) / (L + μ) by
      rw [div_mul_eq_mul_div, sub_div' hs1, div_eq_div_iff hs1 hs2]; ring,
    show 1 - (2 / (μ + L)) * L = -((L - μ) / (L + μ)) by
      rw [div_mul_eq_mul_div, sub_div' hs1, ← neg_div, div_eq_div_iff hs1 hs2]; ring,
    abs_neg, max_self, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]

/-- For `A.PosDef` with minimum eigenvalue `μ` and maximum eigenvalue `L`, `A.l2CondNumber =
L / μ`. -/
theorem PosDef.l2CondNumber_eq_div_of_isLeast_isGreatest {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hmin : IsLeast (spectrum ℝ A) μ) (hmax : IsGreatest (spectrum ℝ A) L) :
    A.l2CondNumber = L / μ := by
  have hrange := hA.isHermitian.spectrum_real_eq_range_eigenvalues
  obtain ⟨i_min, hi_min⟩ := hrange ▸ hmin.1; obtain ⟨i_max, hi_max⟩ := hrange ▸ hmax.1
  have hμ_pos : 0 < μ := hi_min ▸ hA.eigenvalues_pos i_min
  have hmin_all : ∀ i : I, μ ≤ hA.isHermitian.eigenvalues i := fun i ↦
    hmin.2 (hA.isHermitian.eigenvalues_mem_spectrum_real i)
  have hmax_all : ∀ i : I, hA.isHermitian.eigenvalues i ≤ L := fun i ↦
    hmax.2 (hA.isHermitian.eigenvalues_mem_spectrum_real i)
  have hL_pos : 0 < L := hμ_pos.trans_le ((hmin_all i_max).trans_eq hi_max)
  have hnorm_A : ‖A‖ = L := by
    rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hL_pos.le).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hA.posSemidef.eigenvalues_nonneg i)]; exact hmax_all i
    · simpa [hi_max, Real.norm_of_nonneg hL_pos.le] using
        norm_le_pi_norm hA.isHermitian.eigenvalues i_max
  let U := hA.isHermitian.eigenvectorUnitary
  let dinv : I → 𝕜 := fun i ↦ ((hA.isHermitian.eigenvalues i)⁻¹ : 𝕜)
  have hAinv_eq : A⁻¹ = (U : Matrix I I 𝕜) * diagonal dinv * star (U : Matrix I I 𝕜) := by
    refine Matrix.inv_eq_right_inv ?_
    have hd_mul : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * diagonal dinv = 1 := by
      rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, one_apply_eq, dinv, Function.comp_apply]
        exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne')
      · simp [hij]
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp only [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix I I 𝕜)) (U : Matrix I I 𝕜),
      Unitary.star_mul_self_of_mem U.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _) (diagonal dinv), hd_mul, Matrix.one_mul,
      Unitary.mul_star_self_of_mem U.prop]
  have hnorm_Ainv : ‖A⁻¹‖ = μ⁻¹ := by
    rw [hAinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ_pos.le)).mpr fun i ↦ ?_) ?_
    · change ‖((hA.isHermitian.eigenvalues i : 𝕜))⁻¹‖ ≤ μ⁻¹
      rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hA.posSemidef.eigenvalues_nonneg i)]
      exact inv_anti₀ hμ_pos (hmin_all i)
    · have hle := norm_le_pi_norm dinv i_min
      change ‖((hA.isHermitian.eigenvalues i_min : 𝕜))⁻¹‖ ≤ ‖dinv‖ at hle
      rwa [hi_min, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hμ_pos.le] at hle
  rw [l2CondNumber_def, hnorm_A, hnorm_Ainv, div_eq_mul_inv]

/-- **Exact optimal Richardson contraction rate**: at `ω_* = 2 / (μ + L)` for extremal eigenvalues
`μ` and `L` of `A.PosDef`, `‖1 - (ω_* : 𝕜) • A‖ = (L - μ) / (L + μ) =
(A.l2CondNumber - 1) / (A.l2CondNumber + 1)`. -/
theorem PosDef.l2_opNorm_one_sub_optimal_smul_eq {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hmin : IsLeast (spectrum ℝ A) μ) (hmax : IsGreatest (spectrum ℝ A) L) :
    ‖(1 : Matrix I I 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) • A‖ = (L - μ) / (L + μ) ∧
      ‖(1 : Matrix I I 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) • A‖ =
        (A.l2CondNumber - 1) / (A.l2CondNumber + 1) := by
  obtain ⟨i_min, hi_min⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  have hμ_pos : 0 < μ := hi_min ▸ hA.eigenvalues_pos i_min; have hμL : μ ≤ L := hmin.2 hmax.1
  have hs1 : μ + L ≠ 0 := by linarith
  have hs2 : L + μ ≠ 0 := by linarith
  have hub := hA.l2_opNorm_one_sub_optimal_smul_le hμ_pos hμL fun x hx ↦ ⟨hmin.2 hx, hmax.2 hx⟩
  have hlb : (L - μ) / (L + μ) ≤ ‖(1 : Matrix I I 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) • A‖ := by
    rw [hA.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal ((2 / (μ + L) : ℝ) : 𝕜),
      Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    have hle := norm_le_pi_norm
      (fun j : I ↦ (1 : 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) * (hA.isHermitian.eigenvalues j : 𝕜)) i_min
    have hval : (1 : 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) * (hA.isHermitian.eigenvalues i_min : 𝕜) =
        (((L - μ) / (L + μ) : ℝ) : 𝕜) := by
      rw [hi_min]; exact_mod_cast (by
        rw [div_mul_eq_mul_div, sub_div' hs1, div_eq_div_iff hs1 hs2]; ring :
          1 - (2 / (μ + L)) * μ = (L - μ) / (L + μ))
    change ‖(1 : 𝕜) - ((2 / (μ + L) : ℝ) : 𝕜) * (hA.isHermitian.eigenvalues i_min : 𝕜)‖ ≤ _ at hle
    rwa [hval, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (by linarith) (by linarith))] at hle
  have heq1 := le_antisymm hub hlb; have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  exact ⟨heq1, by rw [heq1, hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax,
    div_sub_one hμ_ne, div_add_one hμ_ne, div_div_div_cancel_right₀ hμ_ne]⟩
end OptimalRichardson
section DiagDominantContraction
open scoped Matrix.Norms.Operator
private lemma linfty_opNorm_eq_sup'_sum {I K : Type*} [Fintype I] [Nonempty I]
    [SeminormedAddCommGroup K] (M : Matrix I I K) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ∑ j : I, ‖M i j‖) := by
  rw [linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal fun _ _ ↦ rfl).trans
    (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by simp [NNReal.coe_sum])

/-- **Jacobi `ℓ_∞` operator norm formula under strict row diagonal dominance**. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_jacobiMatrix_eq {I K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [NormedField K] {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) : ‖A.jacobiMatrix‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ‖A i i‖⁻¹ * A.offDiagRowSum i) := by
  have hinv : A.diagPart⁻¹ = diagonal (fun i : I ↦ (A i i)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hA.diag_ne_zero i)]
    · simp [hij])
  rw [linfty_opNorm_eq_sup'_sum]; refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  have hmul : ∀ j : I, A.jacobiMatrix i j = (A i i)⁻¹ * (A.diagPart i j - A i j) := fun j ↦ by
    rw [jacobiMatrix_def, hinv]; exact Matrix.diagonal_mul _ _ i j
  simp_rw [hmul]; rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖(A i i)⁻¹ * (A.diagPart i j - A i j)‖) (Finset.mem_univ i)]
  simp only [diagPart_apply_eq, sub_self, mul_zero, norm_zero, zero_add]
  rw [offDiagRowSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [diagPart_apply_ne A (Finset.ne_of_mem_erase hj).symm, zero_sub, norm_mul, norm_inv, norm_neg]

/-- **Jacobi `ℓ_∞` strict contraction**: on `[Nonempty I]`, strict row diagonal dominance implies
`‖A.jacobiMatrix‖ < 1`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_jacobiMatrix_lt_one {I K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [NormedField K] {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) : ‖A.jacobiMatrix‖ < 1 := by
  rw [hA.linfty_opNorm_jacobiMatrix_eq, Finset.sup'_lt_iff]; intro i _
  exact (inv_mul_lt_iff₀ (hA.norm_diag_pos i)).mpr
    (by simpa using isStrictlyRowDiagDominant_iff.mp hA i)

/-- **Stein–Rosenberg / Gauss–Seidel `ℓ_∞` domination**: under strict row diagonal dominance on a
finite linearly ordered index set, `‖A.gaussSeidelMatrix‖ ≤ ‖A.jacobiMatrix‖`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_gaussSeidelMatrix_le {I K : Type*}
    [Fintype I] [LinearOrder I] [NormedField K] {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) : ‖A.gaussSeidelMatrix‖ ≤ ‖A.jacobiMatrix‖ := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [Subsingleton.elim A.gaussSeidelMatrix 0, Subsingleton.elim A.jacobiMatrix 0]
  · let G : Matrix I I K := A.gaussSeidelMatrix
    have hDL_mul : (A.diagPart - A.strictLowerNegPart) * G = A.strictUpperNegPart := by
      change (A.diagPart - A.strictLowerNegPart) * A.gaussSeidelMatrix = A.strictUpperNegPart
      rw [gaussSeidelMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv _
        ((A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mp
          (isMatrixSplitting_gaussSeidel hA.diag_ne_zero).isUnit), Matrix.one_mul]
    have hrow_G : ∀ i : I, ∑ k : I, ‖G i k‖ ≤ ‖A i i‖⁻¹ * A.offDiagRowSum i := fun i ↦
      @WellFounded.induction I (· < ·) (Finite.wellFounded_of_trans_of_irrefl (· < ·))
        (fun x ↦ ∑ k : I, ‖G x k‖ ≤ ‖A x x‖⁻¹ * A.offDiagRowSum x) i fun x ih ↦ by
          have hentry : ∀ k : I, A x x * G x k = A.strictUpperNegPart x k -
              ∑ j ∈ Finset.univ.filter (· < x), A x j * G j k := fun k ↦ by
            have hk := congr_fun (congr_fun hDL_mul x) k
            rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
              show (A.diagPart - A.strictLowerNegPart) x x * G x k = A x x * G x k by simp] at hk
            have herase : (∑ j ∈ Finset.univ.erase x,
                (A.diagPart - A.strictLowerNegPart) x j * G j k) =
                ∑ j ∈ Finset.univ.filter (· < x), A x j * G j k := by
              rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ
                (fun j ↦ if j < x then A x j * G j k else 0) (Finset.mem_univ x)]
              simp only [lt_irrefl, ↓reduceIte, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
              by_cases hlt : j < x <;> simp [(Finset.ne_of_mem_erase hj).symm, hlt]
            rw [herase] at hk; exact eq_sub_of_add_eq hk
          have hsum_mul : ‖A x x‖ * (∑ k : I, ‖G x k‖) ≤ A.offDiagRowSum x := by
            have h1 : ‖A x x‖ * (∑ k : I, ‖G x k‖) ≤ ∑ k : I, (‖A.strictUpperNegPart x k‖ +
                ∑ j ∈ Finset.univ.filter (· < x), ‖A x j‖ * ‖G j k‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [← norm_mul, hentry k]; refine (norm_sub_le _ _).trans ?_; gcongr
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq (norm_mul _ _))
            refine h1.trans ?_; rw [Finset.sum_add_distrib, Finset.sum_comm]
            have hlt_sum : (∑ j ∈ Finset.univ.filter (· < x), ∑ k : I, ‖A x j‖ * ‖G j k‖) ≤
                ∑ j ∈ Finset.univ.filter (· < x), ‖A x j‖ := Finset.sum_le_sum fun j hj ↦ by
              rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (norm_nonneg _)
                ((ih j (Finset.mem_filter.mp hj).2).trans
                  ((inv_mul_lt_iff₀ (hA.norm_diag_pos j)).mpr
                    (by simpa using isStrictlyRowDiagDominant_iff.mp hA j)).le)
            refine (add_le_add_right hlt_sum _).trans_eq ?_
            rw [show (∑ k : I, ‖A.strictUpperNegPart x k‖) =
                ∑ j ∈ Finset.univ.filter (x < ·), ‖A x j‖ by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ ↦ by by_cases hxj : x < j <;> simp [hxj],
              offDiagRowSum_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
              ← Finset.add_sum_erase Finset.univ
                (fun j ↦ (if x < j then ‖A x j‖ else 0) + (if j < x then ‖A x j‖ else 0))
                (Finset.mem_univ x)]
            simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp [hgt, not_lt_of_gt hgt]
          exact (le_inv_mul_iff₀ (hA.norm_diag_pos x)).mpr (by simpa [mul_comm] using hsum_mul)
    rw [hA.linfty_opNorm_jacobiMatrix_eq, linfty_opNorm_eq_sup'_sum]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      (hrow_G i).trans (Finset.le_sup' (fun j : I ↦ ‖A j j‖⁻¹ * A.offDiagRowSum j)
        (Finset.mem_univ i))

/-- **Gauss–Seidel `ℓ_∞` strict contraction**: on `[Nonempty I]` with a linear order, strict row
diagonal dominance implies `‖A.gaussSeidelMatrix‖ < 1`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_gaussSeidelMatrix_lt_one {I K : Type*}
    [Fintype I] [LinearOrder I] [Nonempty I] [NormedField K] {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) : ‖A.gaussSeidelMatrix‖ < 1 :=
  hA.linfty_opNorm_gaussSeidelMatrix_le.trans_lt hA.linfty_opNorm_jacobiMatrix_lt_one
end DiagDominantContraction

/-! ### Kahan relaxation barrier, Householder–John `P`-regularity, and Ostrowski–Reich -/
section KahanBarrier
/-- **Kahan SOR determinant identity**: over any field, if `∀ i, A i i ≠ 0`, then
`(A.sorMatrix ω).det = (1 - ω) ^ Fintype.card I`. -/
theorem det_sorMatrix {I K : Type*} [Fintype I] [LinearOrder I] [Field K] {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : K) : (A.sorMatrix ω).det = (1 - ω) ^ Fintype.card I := by
  have hdet_M : (A.diagPart - ω • A.strictLowerNegPart).det = ∏ i : I, A i i := by
    rw [det_of_isLowerTriangular _ fun i j hij ↦ by
      change i < j at hij; simp [hij.ne, not_lt_of_gt hij]]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hdet_N : ((1 - ω) • A.diagPart + ω • A.strictUpperNegPart).det =
      (1 - ω) ^ Fintype.card I * ∏ i : I, A i i := by
    rw [det_of_isUpperTriangular fun i j hji ↦ by
      change j < i at hji; simp [hji.ne', not_lt_of_gt hji]]
    have hdiag_N : ∀ i : I, ((1 - ω) • A.diagPart + ω • A.strictUpperNegPart) i i =
        (1 - ω) * A i i := fun i ↦ by simp
    simp_rw [hdiag_N, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [sorMatrix_def, det_mul, det_nonsing_inv, hdet_M, hdet_N, Ring.inverse_eq_inv',
    mul_comm ((1 - ω) ^ Fintype.card I),
    inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)]

/-- **Kahan SOR spectral-radius lower bound (`nnnorm` form)**: on `[Nonempty I]` with a linear
order, if `∀ i, A i i ≠ 0`, then `(‖ω - 1‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.sorMatrix ω)`. -/
theorem nnnorm_sub_one_le_spectralRadius_sorMatrix {I : Type*} [Fintype I] [LinearOrder I]
    [Nonempty I] {A : Matrix I I ℂ} (hdiag : ∀ i : I, A i i ≠ 0) (ω : ℂ) :
    (‖ω - 1‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.sorMatrix ω) := by
  set L := A.sorMatrix ω; let n := Fintype.card I
  have hcard_roots : L.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits L.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have hprod_det : ((‖L.det‖₊ : ℝ≥0) : ℝ≥0∞) =
      (L.charpoly.roots.map (fun μ : ℂ ↦ (‖μ‖₊ : ℝ≥0∞))).prod := by
    rw [det_eq_prod_roots_charpoly L]; induction L.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [nnNorm_mul, ENNReal.coe_mul, ih]
  have hbound : (L.charpoly.roots.map (fun μ : ℂ ↦ (‖μ‖₊ : ℝ≥0∞))).prod ≤
      (spectralRadius ℂ L) ^ n := by
    rw [← hcard_roots, ← Multiset.card_map (fun μ : ℂ ↦ (‖μ‖₊ : ℝ≥0∞)) L.charpoly.roots]
    refine Multiset.prod_le_pow_card _ _ fun x hx ↦ ?_
    obtain ⟨μ, hμ_roots, rfl⟩ := Multiset.mem_map.mp hx; rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ L) ↦ (‖k‖₊ : ℝ≥0∞)) μ
      (mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (charpoly_monic L).ne_zero).mp hμ_roots))
  have hlhs : (‖ω - 1‖₊ : ℝ≥0∞) ^ n = ((‖L.det‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [det_sorMatrix hdiag ω, nnNorm_pow, ENNReal.coe_pow,
      show ‖1 - ω‖₊ = ‖ω - 1‖₊ from NNReal.eq (norm_sub_rev 1 ω)]
  exact (ENNReal.pow_le_pow_left_iff Fintype.card_pos.ne').mp (hlhs ▸ hprod_det ▸ hbound)

/-- `ENNReal.ofReal` form of Kahan SOR spectral-radius lower bound. -/
theorem ofReal_norm_sub_one_le_spectralRadius_sorMatrix {I : Type*} [Fintype I] [LinearOrder I]
    [Nonempty I] {A : Matrix I I ℂ} (hdiag : ∀ i : I, A i i ≠ 0) (ω : ℂ) :
    ENNReal.ofReal ‖ω - 1‖ ≤ spectralRadius ℂ (A.sorMatrix ω) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact nnnorm_sub_one_le_spectralRadius_sorMatrix hdiag ω

/-- **Kahan real relaxation barrier**: on `[Nonempty I]` with a linear order, if `∀ i, A i i ≠ 0`
and `spectralRadius ℂ (A.sorMatrix (ω : ℂ)) < 1` for `ω : ℝ`, then `0 < ω ∧ ω < 2`. -/
theorem mem_Ioo_zero_two_of_spectralRadius_sorMatrix_lt_one {I : Type*} [Fintype I] [LinearOrder I]
    [Nonempty I] {A : Matrix I I ℂ} (hdiag : ∀ i : I, A i i ≠ 0) {ω : ℝ}
    (hrho : spectralRadius ℂ (A.sorMatrix (ω : ℂ)) < 1) : 0 < ω ∧ ω < 2 := by
  have hnorm : ‖(ω : ℂ) - 1‖ < 1 := by
    exact_mod_cast (nnnorm_sub_one_le_spectralRadius_sorMatrix hdiag (ω : ℂ)).trans_lt hrho
  rw [show (ω : ℂ) - 1 = ((ω - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_lt] at hnorm
  exact ⟨by linarith, by linarith⟩
end KahanBarrier
section HouseholderJohnAndOstrowskiReich
open scoped Matrix.Norms.L2Operator
/-- **Stein–Lyapunov identity for Hermitian matrix splittings**: `A - Gᴴ * A * G =
(1 - G)ᴴ * (Mᴴ + N) * (1 - G)` for `G := splittingIterMatrix M N`. -/
theorem IsHermitian.stein_lyapunov_splittingIterMatrix {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [StarRing R] {A M N : Matrix I I R} (hA : A.IsHermitian)
    (hsplit : A.IsMatrixSplitting M N) :
    let G := splittingIterMatrix M N
    A - Gᴴ * A * G = (1 - G)ᴴ * (Mᴴ + N) * (1 - G) := by
  dsimp only; set G := splittingIterMatrix M N; set H := 1 - G
  have hMH : M * H = A := by
    rw [show H = M⁻¹ * A from one_sub_splittingIterMatrix hsplit, ← Matrix.mul_assoc,
      mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hsplit.isUnit), Matrix.one_mul]
  have hHM_star : Hᴴ * Mᴴ = A := by rw [← conjTranspose_mul, hMH, hA.eq]
  have hstep1 : A - Gᴴ * A * G = A * H + Hᴴ * A - Hᴴ * A * H := by
    rw [show G = 1 - H from (sub_sub_cancel 1 G).symm, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have hstep2 : A * H + Hᴴ * A - Hᴴ * A * H = Hᴴ * (Mᴴ + M - A) * H := by
    have ht1 : A * H = Hᴴ * Mᴴ * H := by rw [hHM_star]
    have ht2 : Hᴴ * A = Hᴴ * (M * H) := by rw [hMH]
    calc
      A * H + Hᴴ * A - Hᴴ * A * H = Hᴴ * Mᴴ * H + Hᴴ * (M * H) - Hᴴ * A * H := by rw [ht1, ht2]
      _ = Hᴴ * (Mᴴ + M - A) * H := by noncomm_ring
  rw [hstep1, hstep2, ← hsplit.sub_eq, add_sub_assoc]

private lemma quad_conjTranspose_mul_mul {I : Type*} [Fintype I] (P X : Matrix I I ℂ)
    (u : I → ℂ) : star u ⬝ᵥ ((Xᴴ * P * X) *ᵥ u) = star (X *ᵥ u) ⬝ᵥ (P *ᵥ (X *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
    star_star]

/-- **Householder–John `P`-regular splitting theorem**: for Hermitian `A : Matrix I I ℂ` and
`A.IsPRegularSplitting M N`, `A.PosDef ↔ spectralRadius ℂ (splittingIterMatrix M N) < 1`. -/
theorem IsHermitian.posDef_iff_spectralRadius_splittingIterMatrix_lt_one {I : Type*}
    [Fintype I] [DecidableEq I] {A M N : Matrix I I ℂ} (hA : A.IsHermitian)
    (hP : A.IsPRegularSplitting M N) :
    A.PosDef ↔ spectralRadius ℂ (splittingIterMatrix M N) < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact ⟨fun _ ↦ by simp [spectralRadius_of_subsingleton],
      fun _ ↦ ⟨hA, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩⟩
  · set G := splittingIterMatrix M N
    have hSL : A - Gᴴ * A * G = (1 - G)ᴴ * (Mᴴ + N) * (1 - G) :=
      hA.stein_lyapunov_splittingIterMatrix hP.isMatrixSplitting
    refine ⟨fun hA_pos ↦ ?_, fun hrho ↦ ?_⟩
    · obtain ⟨μ, hμ_mem, hμ_eq, -⟩ := exists_mem_spectrum_eq_spectralRadius G
      obtain ⟨v, hv_ne, hGv⟩ := exists_eigenvector_of_mem_spectrum hμ_mem
      have h1G_v : (1 - G) *ᵥ v = (1 - μ) • v := by
        rw [sub_mulVec, one_mulVec, hGv, sub_smul, one_smul]
      have h1μ_ne : 1 - μ ≠ 0 := fun h0 ↦ by
        have hker : (1 - G) *ᵥ v = 0 := by rw [h1G_v, h0, zero_smul]
        have h1G_unit : IsUnit (1 - G) := by
          rw [show 1 - G = M⁻¹ * A from one_sub_splittingIterMatrix hP.isMatrixSplitting]
          exact (isUnit_iff_exists_inv.mpr
            ⟨M, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hP.isMatrixSplitting.isUnit)⟩).mul
            hA_pos.isUnit
        exact hv_ne (mulVec_injective_iff_isUnit.mpr h1G_unit (hker.trans (mulVec_zero _).symm))
      have hrhs_pos : 0 < Complex.re (star v ⬝ᵥ ((1 - G)ᴴ * (Mᴴ + N) * (1 - G)) *ᵥ v) := by
        rw [quad_conjTranspose_mul_mul]; exact hP.posDef.re_dotProduct_pos
          (by rw [h1G_v]; exact smul_ne_zero h1μ_ne hv_ne)
      have hlhs_eq : Complex.re (star v ⬝ᵥ (A - Gᴴ * A * G) *ᵥ v) =
          (1 - ‖μ‖ ^ 2) * Complex.re (star v ⬝ᵥ (A *ᵥ v)) := by
        have hnorm_sq : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hquad : star v ⬝ᵥ (A - Gᴴ * A * G) *ᵥ v =
            ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) := by
          rw [sub_mulVec, dotProduct_sub, quad_conjTranspose_mul_mul, hGv, star_smul, mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            show star v ⬝ᵥ (A *ᵥ v) - star μ * (μ * (star v ⬝ᵥ (A *ᵥ v))) =
              (1 - star μ * μ) * (star v ⬝ᵥ (A *ᵥ v)) by ring, hnorm_sq]; push_cast; ring
        rw [hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← hSL, hlhs_eq] at hrhs_pos; have h1_norm : 0 < 1 - ‖μ‖ ^ 2 :=
        pos_of_mul_pos_left hrhs_pos (hA_pos.re_dotProduct_pos hv_ne).le
      rw [← hμ_eq]; exact_mod_cast (show ‖μ‖ < 1 by nlinarith [norm_nonneg μ])
    · have h1G_unit : IsUnit (1 - G) := by
        simpa [resolventSet, spectrum, Algebra.algebraMap_eq_smul_one] using
          (spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho) :
            (1 : ℂ) ∈ resolventSet ℂ G)
      set Q := (1 - G)ᴴ * (Mᴴ + N) * (1 - G); have hQ_pos : Q.PosDef :=
        hP.posDef.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr h1G_unit)
      have htele : ∀ m : ℕ, A - (G ^ m)ᴴ * A * G ^ m =
          ∑ k ∈ Finset.range m, (G ^ k)ᴴ * Q * G ^ k := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih, ← hSL, pow_succ' G m, conjTranspose_mul]; noncomm_ring
      refine PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
      have hstep : ∀ n : ℕ, Complex.re (star x ⬝ᵥ (Q *ᵥ x)) ≤ Complex.re (star x ⬝ᵥ (A *ᵥ x)) -
            Complex.re (star (G ^ (n + 1) *ᵥ x) ⬝ᵥ (A *ᵥ (G ^ (n + 1) *ᵥ x))) := fun n ↦ by
        have hid := congr_arg (fun M : Matrix I I ℂ ↦ Complex.re (star x ⬝ᵥ (M *ᵥ x)))
          (htele (n + 1))
        change Complex.re (star x ⬝ᵥ ((A - (G ^ (n + 1))ᴴ * A * G ^ (n + 1)) *ᵥ x)) =
          Complex.re (star x ⬝ᵥ ((∑ k ∈ Finset.range (n + 1), (G ^ k)ᴴ * Q * G ^ k) *ᵥ x)) at hid
        rw [sub_mulVec, dotProduct_sub, Complex.sub_re, quad_conjTranspose_mul_mul,
          Finset.sum_range_succ', pow_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
          add_mulVec, dotProduct_add, Complex.add_re] at hid
        have hnn : 0 ≤ Complex.re (star x ⬝ᵥ
            ((∑ k ∈ Finset.range n, (G ^ (k + 1))ᴴ * Q * G ^ (k + 1)) *ᵥ x)) :=
          (posSemidef_sum _ fun k _ ↦
            hQ_pos.posSemidef.conjTranspose_mul_mul_same (G ^ (k + 1))).re_dotProduct_nonneg x
        linarith
      have hGx_zero : Tendsto (fun n : ℕ ↦ G ^ (n + 1) *ᵥ x) atTop (nhds 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr
          ((forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one G).mpr hrho x)
      have hquad_cont : Continuous (fun w : I → ℂ ↦ Complex.re (star w ⬝ᵥ (A *ᵥ w))) := by
        simp only [dotProduct, mulVec]; fun_prop
      have hquad_zero : Tendsto
          (fun n : ℕ ↦ Complex.re (star (G ^ (n + 1) *ᵥ x) ⬝ᵥ (A *ᵥ (G ^ (n + 1) *ᵥ x))))
          atTop (nhds 0) := by simpa [Function.comp_def] using (hquad_cont.tendsto 0).comp hGx_zero
      have hle_re : Complex.re (star x ⬝ᵥ (Q *ᵥ x)) ≤ Complex.re (star x ⬝ᵥ (A *ᵥ x)) := by
        simpa using ge_of_tendsto (tendsto_const_nhds.sub hquad_zero) (Eventually.of_forall hstep)
      exact RCLike.pos_iff.mpr ⟨(hQ_pos.re_dotProduct_pos hx).trans_le hle_re,
        RCLike.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)⟩

/-- **P-regularity of Hermitian SOR splittings**: if `A : Matrix I I ℂ` is Hermitian with
`∀ i, 0 < A i i` and `ω ∈ Set.Ioo (0 : ℝ) 2`, `(A.sorM (ω : ℂ), A.sorN (ω : ℂ))` is `P`-regular. -/
theorem IsHermitian.isPRegularSplitting_sor {I : Type*} [Fintype I] [LinearOrder I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) (hdiag : ∀ i : I, 0 < A i i) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) : A.IsPRegularSplitting (A.sorM (ω : ℂ)) (A.sorN (ω : ℂ)) := by
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.1.ne'
  refine ⟨isMatrixSplitting_sor (fun i ↦ (hdiag i).ne') hω_ne, ?_⟩
  have hscalar : (ω : ℂ)⁻¹ + ((ω : ℂ)⁻¹ - 1) = (((2 - ω) / ω : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have hsum : (A.sorM (ω : ℂ))ᴴ + A.sorN (ω : ℂ) =
      diagonal (fun i : I ↦ (((2 - ω) / ω : ℝ) : ℂ) * A i i) := by
    rw [sorM_def, sorN_def, conjTranspose_sub, conjTranspose_smul, ← diagPart_conjTranspose,
      ← strictUpperNegPart_conjTranspose, hA.eq, show star ((ω : ℂ)⁻¹) = (ω : ℂ)⁻¹ by simp,
      show ((ω : ℂ)⁻¹ • A.diagPart - A.strictUpperNegPart) +
        (((ω : ℂ)⁻¹ - 1) • A.diagPart + A.strictUpperNegPart) =
        ((ω : ℂ)⁻¹ + ((ω : ℂ)⁻¹ - 1)) • A.diagPart by rw [add_smul]; abel, hscalar, diagPart_def]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsum]; refine PosDef.diagonal fun i ↦ ?_
  exact mul_pos (RCLike.pos_iff.mpr ⟨by simpa using div_pos (by linarith [hω.2]) hω.1, by simp⟩)
    (hdiag i)

/-- **Ostrowski–Reich SOR theorem**: for Hermitian `A : Matrix I I ℂ` with `∀ i, 0 < A i i` and
`ω ∈ Set.Ioo (0 : ℝ) 2`, `spectralRadius ℂ (A.sorMatrix (ω : ℂ)) < 1 ↔ A.PosDef`. -/
theorem IsHermitian.spectralRadius_sorMatrix_lt_one_iff_posDef {I : Type*} [Fintype I]
    [LinearOrder I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (hdiag : ∀ i : I, 0 < A i i)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    spectralRadius ℂ (A.sorMatrix (ω : ℂ)) < 1 ↔ A.PosDef := by
  rw [← splittingIterMatrix_sor A (Complex.ofReal_ne_zero.mpr hω.1.ne')]
  exact (hA.posDef_iff_spectralRadius_splittingIterMatrix_lt_one
    (hA.isPRegularSplitting_sor hdiag hω)).symm

/-- Real-part diagonal form of Ostrowski–Reich (`∀ i, 0 < (A i i).re`). -/
theorem IsHermitian.spectralRadius_sorMatrix_lt_one_iff_posDef_of_re_pos {I : Type*} [Fintype I]
    [LinearOrder I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (hdiag : ∀ i : I, 0 < (A i i).re)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) : spectralRadius ℂ (A.sorMatrix (ω : ℂ)) < 1 ↔ A.PosDef :=
  hA.spectralRadius_sorMatrix_lt_one_iff_posDef
    (fun i ↦ RCLike.pos_iff.mpr ⟨hdiag i, RCLike.conj_eq_iff_im.mp (hA.apply i i)⟩) hω

/-- **Ostrowski–Reich Gauss–Seidel corollary (`ω = 1`)**: for Hermitian `A : Matrix I I ℂ` with
`∀ i, 0 < A i i`, `spectralRadius ℂ A.gaussSeidelMatrix < 1 ↔ A.PosDef`. -/
theorem IsHermitian.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef {I : Type*} [Fintype I]
    [LinearOrder I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (hdiag : ∀ i : I, 0 < A i i) :
    spectralRadius ℂ A.gaussSeidelMatrix < 1 ↔ A.PosDef := by
  simpa using hA.spectralRadius_sorMatrix_lt_one_iff_posDef hdiag ⟨zero_lt_one, one_lt_two⟩
end HouseholderJohnAndOstrowskiReich

end Matrix

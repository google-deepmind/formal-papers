module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Graphical Lagrangian Metric and Spectral Hessian Angle

This module develops algebraic and spectral foundations under standard Lean axioms for the
graphical Lagrangian metric $g(M) = I + M^{\mathsf{T}} M$ and the Lagrangian Hessian angle
operator $\Theta(M) = \sum_i \arctan \lambda_i\bigl(\frac{1}{2}(M + M^{\mathsf{T}})\bigr)$:

1. **Graphical Lagrangian metric**: symmetry, Hermitian structure, positive definiteness,
   invertibility, determinant lower bound $1 \le \det g(M)$, spectral determinant identity
   $\det g(S) = \prod_i (1 + \lambda_i(S)^2)$, and symmetry and positive definiteness of
   $g(M)^{-1}$.
2. **Spectral Hessian angle and integral resolvent representation**: symmetrization and transpose
   invariance, spectral resolvent trace identity
   $\mathrm{tr}\bigl((I + s^2 S^2)^{-1} S\bigr) = \sum_i \frac{\lambda_i}{1 + s^2 \lambda_i^2}$,
   the singularity-free integral representation
   $\Theta(M) = \int_0^1 \mathrm{tr}\bigl((I + s^2 S^2)^{-1} S\bigr)\,ds$, oddness
   $\Theta(-M) = -\Theta(M)$, and diagonal and isotropic evaluations.
3. **Range bounds, positive-semidefinite nonnegativity, and planar benchmark**: global range
   bounds $\lvert \Theta(M) \rvert \le \lvert \iota \rvert \frac{\pi}{2}$ (strict when $\iota$ is
   nonempty), nonnegativity on the positive semidefinite cone, and explicit $2 \times 2$
   determinant and angle witnesses.

## Main declarations

- **Graphical metric**: `CurvatureFlow.graphicalLagrangianMetric`,
  `CurvatureFlow.graphicalLagrangianMetric_eq_one_add_sq`,
  `CurvatureFlow.graphicalLagrangianMetric_posDef`,
  `CurvatureFlow.isUnit_graphicalLagrangianMetric`,
  `CurvatureFlow.one_le_det_graphicalLagrangianMetric`,
  `CurvatureFlow.det_graphicalLagrangianMetric_of_isHermitian`,
  `CurvatureFlow.posDef_inv_graphicalLagrangianMetric`.
- **Spectral angle & resolvent**: `CurvatureFlow.lagrangianHessianAngle`,
  `CurvatureFlow.trace_inv_one_add_sq_mul_eq_sum_eigenvalues`,
  `CurvatureFlow.lagrangianHessianAngle_eq_integral`,
  `CurvatureFlow.lagrangianHessianAngle_neg`,
  `CurvatureFlow.lagrangianHessianAngle_diagonal`,
  `CurvatureFlow.abs_lagrangianHessianAngle_le`,
  `CurvatureFlow.abs_lagrangianHessianAngle_lt`,
  `CurvatureFlow.lagrangianHessianAngle_nonneg_of_posSemidef`,
  `CurvatureFlow.graphicalLagrangianMetric_fin2_witness`.

## References

* Arunima Bhattacharya, Micah Warren, Daniel Weser, *A Liouville type theorem for ancient
  Lagrangian mean curvature flows*, arXiv:2407.12733 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Set Topology TauCeti
open scoped ContDiff Matrix.Norms.Elementwise MatrixOrder RealInnerProductSpace

/-! ### Graphical Lagrangian metric and spectral Hessian angle -/

section CoeffSymmHelpers

variable {ι : Type*}

private lemma coefficientSymmetricPart_zero_eq :
    TauCeti.PDE.coefficientSymmetricPart (0 : Matrix ι ι ℝ) = 0 := by
  ext i j; simp [TauCeti.PDE.coefficientSymmetricPart_apply]

private lemma coefficientSymmetricPart_transpose_eq (M : Matrix ι ι ℝ) :
    TauCeti.PDE.coefficientSymmetricPart Mᵀ = TauCeti.PDE.coefficientSymmetricPart M := by
  ext i j; simp [TauCeti.PDE.coefficientSymmetricPart_apply, add_comm]

private lemma coefficientSymmetricPart_neg_eq (M : Matrix ι ι ℝ) :
    TauCeti.PDE.coefficientSymmetricPart (-M) = -TauCeti.PDE.coefficientSymmetricPart M := by
  ext i j; simp [TauCeti.PDE.coefficientSymmetricPart_apply]; ring

end CoeffSymmHelpers

section BasicAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The graphical Lagrangian metric $g(M) = I + M^{\mathsf{T}} M$ associated to a real square
matrix $M$. When $M = D^2 u$ is the spatial Hessian of a potential $u$, this is the induced
Riemannian metric of the Lagrangian gradient graph $x \mapsto (x, \nabla u(x))$. -/
def graphicalLagrangianMetric (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 + Mᵀ * M

/-- Definitional unfolding of `CurvatureFlow.graphicalLagrangianMetric`. -/
theorem graphicalLagrangianMetric_def (M : Matrix ι ι ℝ) :
    graphicalLagrangianMetric M = 1 + Mᵀ * M := by
  rw [graphicalLagrangianMetric]

@[simp, grind =]
theorem graphicalLagrangianMetric_apply (M : Matrix ι ι ℝ) (i j : ι) :
    graphicalLagrangianMetric M i j =
      (1 : Matrix ι ι ℝ) i j + ∑ k : ι, M k i * M k j := by
  simp [graphicalLagrangianMetric_def, Matrix.mul_apply]

@[simp, grind =]
theorem graphicalLagrangianMetric_zero :
    graphicalLagrangianMetric (0 : Matrix ι ι ℝ) = 1 := by
  simp [graphicalLagrangianMetric_def]

@[simp, grind =]
theorem graphicalLagrangianMetric_neg (M : Matrix ι ι ℝ) :
    graphicalLagrangianMetric (-M) = graphicalLagrangianMetric M := by
  simp [graphicalLagrangianMetric_def]

/-- The graphical Lagrangian metric $I + M^{\mathsf{T}} M$ is symmetric for every $M$. -/
theorem graphicalLagrangianMetric_isSymm (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M).IsSymm := by
  rw [graphicalLagrangianMetric_def]
  exact Matrix.isSymm_one.add (Matrix.isSymm_transpose_mul_self M)

/-- The graphical Lagrangian metric $I + M^{\mathsf{T}} M$ is Hermitian for every $M$. -/
theorem graphicalLagrangianMetric_isHermitian (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (graphicalLagrangianMetric_isSymm M)

/-- For a symmetric matrix $M$, `graphicalLagrangianMetric M` equals $1 + M^2$. -/
theorem graphicalLagrangianMetric_eq_one_add_sq {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    graphicalLagrangianMetric M = 1 + M ^ 2 := by
  rw [graphicalLagrangianMetric_def, hM.eq, sq]

/-- For a symmetric matrix $S$ and scalar $s \in \mathbb{R}$,
`graphicalLagrangianMetric (s • S)` equals $1 + s^2 \cdot S^2$. -/
theorem graphicalLagrangianMetric_smul_eq_one_add_sq {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (s : ℝ) :
    graphicalLagrangianMetric (s • S) = 1 + s ^ 2 • S ^ 2 := by
  rw [graphicalLagrangianMetric_eq_one_add_sq (hS.smul s), smul_pow]

/-- The graphical Lagrangian metric $I + M^{\mathsf{T}} M$ is strictly positive definite for every
matrix $M$. -/
theorem graphicalLagrangianMetric_posDef (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M).PosDef := by
  rw [graphicalLagrangianMetric_def]
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  exact PosDef.one.add_posSemidef hpsd

/-- The graphical Lagrangian metric $I + M^{\mathsf{T}} M$ is positive semidefinite. -/
theorem graphicalLagrangianMetric_posSemidef (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M).PosSemidef :=
  (graphicalLagrangianMetric_posDef M).posSemidef

/-- The graphical Lagrangian metric $I + M^{\mathsf{T}} M$ is a unit in `Matrix ι ι ℝ`. -/
theorem isUnit_graphicalLagrangianMetric (M : Matrix ι ι ℝ) :
    IsUnit (graphicalLagrangianMetric M) :=
  (graphicalLagrangianMetric_posDef M).isUnit

/-- The determinant of `graphicalLagrangianMetric M` is always at least $1$. -/
theorem one_le_det_graphicalLagrangianMetric (M : Matrix ι ι ℝ) :
    1 ≤ (graphicalLagrangianMetric M).det := by
  rw [graphicalLagrangianMetric_def]
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  exact hpsd.one_le_det_one_add

/-- The determinant of `graphicalLagrangianMetric M` is strictly positive. -/
theorem det_graphicalLagrangianMetric_pos (M : Matrix ι ι ℝ) :
    0 < (graphicalLagrangianMetric M).det :=
  lt_of_lt_of_le zero_lt_one (one_le_det_graphicalLagrangianMetric M)

private lemma spectral_decomp_real {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S = U * diagonal hS.eigenvalues * Uᵀ := by
  intro U
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hstar : star U = Uᵀ := rfl
  have hspec := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨hstar ▸ hU_mul, hstar ▸ hstar_mul, ?_⟩
  simpa only [U, hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec

private lemma one_add_smul_sq_eq_conj_diagonal {S U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hUU : U * Uᵀ = 1) (hS_eq : S = U * diagonal lam * Uᵀ) (s : ℝ) :
    1 + s ^ 2 • S ^ 2 = U * diagonal (fun i ↦ 1 + s ^ 2 * (lam i) ^ 2) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have hS2 : S ^ 2 = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    calc S ^ 2
        = (U * diagonal lam * Uᵀ) * (U * diagonal lam * Uᵀ) := by rw [sq, hS_eq]
      _ = U * (diagonal lam * (Uᵀ * U) * diagonal lam) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal lam * diagonal lam) * Uᵀ := by rw [hUtU, Matrix.mul_one]
      _ = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
          rw [diagonal_mul_diagonal]
          rw [show (fun i ↦ lam i * lam i) = fun i ↦ (lam i) ^ 2 by
            ext i; exact (sq (lam i)).symm]
  have h1 : (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
    rw [diagonal_one, Matrix.mul_one, hUU]
  calc 1 + s ^ 2 • S ^ 2
      = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ +
          s ^ 2 • (U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) := by
          rw [← h1, hS2]
    _ = U * (diagonal (fun _ ↦ (1 : ℝ)) + s ^ 2 • diagonal (fun i ↦ (lam i) ^ 2)) * Uᵀ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    _ = U * diagonal (fun i ↦ 1 + s ^ 2 * (lam i) ^ 2) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma inv_one_add_smul_sq_eq_conj_diagonal {S U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hUU : U * Uᵀ = 1) (hS_eq : S = U * diagonal lam * Uᵀ) (s : ℝ) :
    (1 + s ^ 2 • S ^ 2)⁻¹ = U * diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  apply Matrix.inv_eq_right_inv
  rw [one_add_smul_sq_eq_conj_diagonal hUU hS_eq s]
  calc (U * diagonal (fun i ↦ 1 + s ^ 2 * (lam i) ^ 2) * Uᵀ) *
          (U * diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * Uᵀ)
      = U * (diagonal (fun i ↦ 1 + s ^ 2 * (lam i) ^ 2) * (Uᵀ * U) *
          diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2) *
          (1 + s ^ 2 * (lam i) ^ 2)⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
    _ = U * 1 * Uᵀ := by
          have hdiag : (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2) * (1 + s ^ 2 * (lam i) ^ 2)⁻¹) =
              fun _ ↦ (1 : ℝ) := by
            ext i; exact mul_inv_cancel₀ (by positivity)
          rw [hdiag, diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hUU]

/-- Spectral determinant formula for the graphical Lagrangian metric of a real Hermitian
(symmetric) matrix $S$: $\det(I + S^2) = \prod_i (1 + \lambda_i(S)^2)$. -/
theorem det_graphicalLagrangianMetric_of_isHermitian {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    (graphicalLagrangianMetric S).det = ∏ i : ι, (1 + (hS.eigenvalues i) ^ 2) := by
  obtain ⟨hUU, _, hS_eq⟩ := spectral_decomp_real hS
  have h1 := one_add_smul_sq_eq_conj_diagonal hUU hS_eq 1
  simp only [one_pow, one_smul, one_mul] at h1
  rw [graphicalLagrangianMetric_eq_one_add_sq (isHermitian_iff_isSymm.mp hS), h1,
    det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hUU, det_one, one_mul]

/-- The inverse `(graphicalLagrangianMetric M)⁻¹` is positive definite. -/
theorem posDef_inv_graphicalLagrangianMetric (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M)⁻¹.PosDef :=
  (graphicalLagrangianMetric_posDef M).inv

/-- The inverse `(graphicalLagrangianMetric M)⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_graphicalLagrangianMetric (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M)⁻¹.PosSemidef :=
  (posDef_inv_graphicalLagrangianMetric M).posSemidef

/-- The inverse `(graphicalLagrangianMetric M)⁻¹` is symmetric. -/
theorem isSymm_inv_graphicalLagrangianMetric (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric M)⁻¹.IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_inv_graphicalLagrangianMetric M).isHermitian

/-- The Lagrangian Hessian angle operator
$\Theta(M) = \sum_{i \in \iota} \arctan \lambda_i\bigl(\frac{1}{2}(M + M^{\mathsf{T}})\bigr)$ on
real $\iota \times \iota$ matrices. -/
def lagrangianHessianAngle (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, Real.arctan ((TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues i)

/-- Definitional unfolding of `CurvatureFlow.lagrangianHessianAngle`. -/
theorem lagrangianHessianAngle_def (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle M =
      ∑ i : ι,
        Real.arctan ((TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues i) := by
  rw [lagrangianHessianAngle]

@[simp, grind =]
theorem lagrangianHessianAngle_zero :
    lagrangianHessianAngle (0 : Matrix ι ι ℝ) = 0 := by
  rw [lagrangianHessianAngle_def,
    (TauCeti.PDE.isHermitian_coefficientSymmetricPart 0).eigenvalues_eq_zero_iff.mpr
      coefficientSymmetricPart_zero_eq]
  simp

@[simp, grind =]
theorem lagrangianHessianAngle_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle (TauCeti.PDE.coefficientSymmetricPart M) =
      lagrangianHessianAngle M := by
  have heig :
      (TauCeti.PDE.isHermitian_coefficientSymmetricPart
        (TauCeti.PDE.coefficientSymmetricPart M)).eigenvalues =
      (TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff,
      TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm
        (TauCeti.PDE.coefficientSymmetricPart_isSymm M)]
  simp only [lagrangianHessianAngle_def, heig]

@[simp, grind =]
theorem lagrangianHessianAngle_transpose (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle Mᵀ = lagrangianHessianAngle M := by
  have heig :
      (TauCeti.PDE.isHermitian_coefficientSymmetricPart Mᵀ).eigenvalues =
      (TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, coefficientSymmetricPart_transpose_eq]
  simp only [lagrangianHessianAngle_def, heig]

/-- Evaluation of `lagrangianHessianAngle` on a real Hermitian matrix $M$ in terms of
`hM.eigenvalues`. -/
theorem lagrangianHessianAngle_of_isHermitian {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    lagrangianHessianAngle M = ∑ i : ι, Real.arctan (hM.eigenvalues i) := by
  have heig : (TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues =
      hM.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff,
      TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm (isHermitian_iff_isSymm.mp hM)]
  simp only [lagrangianHessianAngle_def, heig]

/-- Evaluation of `lagrangianHessianAngle` on a symmetric real matrix $M$. -/
theorem lagrangianHessianAngle_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    lagrangianHessianAngle M =
      ∑ i : ι, Real.arctan ((isHermitian_iff_isSymm.mpr hM).eigenvalues i) :=
  lagrangianHessianAngle_of_isHermitian (isHermitian_iff_isSymm.mpr hM)

end BasicAPI

/-! ### Integral resolvent identity, symmetries, and range bounds -/

private lemma intervalIntegral_sum_arctan_deriv {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    (∫ s in (0 : ℝ)..1, ∑ i : ι, d i / (1 + s ^ 2 * (d i) ^ 2)) =
      ∑ i : ι, Real.arctan (d i) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ∑ i : ι, Real.arctan (t * d i))
        (∑ i : ι, d i / (1 + s ^ 2 * (d i) ^ 2)) s := fun s _ ↦ by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 := (Real.hasDerivAt_arctan (s * d i)).comp s ((hasDerivAt_id s).mul_const (d i))
    refine h1.congr_deriv ?_
    rw [one_mul, mul_pow]; ring
  have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ ∑ i : ι, d i / (1 + s ^ 2 * (d i) ^ 2)) :=
    ContDiff.sum fun i _ ↦ contDiff_const.div
      (contDiff_const.add ((contDiff_id.pow 2).mul contDiff_const)) fun s ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcd.continuous.intervalIntegrable 0 1)]
  simp

section ResolventAndBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral trace formula for the resolvent $((1 + s^2 \cdot S^2)^{-1} S)$ of a real Hermitian
matrix $S$. -/
theorem trace_inv_one_add_sq_mul_eq_sum_eigenvalues {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (s : ℝ) :
    ((1 + s ^ 2 • S ^ 2)⁻¹ * S).trace =
      ∑ i : ι, hS.eigenvalues i / (1 + s ^ 2 * (hS.eigenvalues i) ^ 2) := by
  obtain ⟨hUU, hUtU, hS_eq⟩ := spectral_decomp_real hS
  let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
  let lam := hS.eigenvalues
  conv_lhs =>
    arg 1; rw [inv_one_add_smul_sq_eq_conj_diagonal hUU hS_eq s]; arg 2; rw [hS_eq]
  have hmul :
      U * diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * Uᵀ * (U * diagonal lam * Uᵀ) =
        U * diagonal (fun i ↦ lam i / (1 + s ^ 2 * (lam i) ^ 2)) * Uᵀ := by
    calc U * diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * Uᵀ * (U * diagonal lam * Uᵀ)
        = U * (diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * (Uᵀ * U) *
            diagonal lam) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹) * diagonal lam) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
      _ = _ := by
          rw [diagonal_mul_diagonal]
          rw [show (fun i ↦ (1 + s ^ 2 * (lam i) ^ 2)⁻¹ * lam i) =
              fun i ↦ lam i / (1 + s ^ 2 * (lam i) ^ 2) by ext i; rw [div_eq_inv_mul]]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Integral resolvent identity**: for every square matrix $M$ with symmetric part
$S = \frac{1}{2}(M + M^{\mathsf{T}})$,
$\Theta(M) = \int_0^1 \mathrm{tr}\bigl((I + s^2 S^2)^{-1} S\bigr)\,ds$. -/
theorem lagrangianHessianAngle_eq_integral (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle M =
      ∫ s in (0 : ℝ)..1,
        ((1 + s ^ 2 • (TauCeti.PDE.coefficientSymmetricPart M) ^ 2)⁻¹ *
          TauCeti.PDE.coefficientSymmetricPart M).trace := by
  set hS := TauCeti.PDE.isHermitian_coefficientSymmetricPart M
  have hfun :
      (fun s : ℝ ↦
        ((1 + s ^ 2 • (TauCeti.PDE.coefficientSymmetricPart M) ^ 2)⁻¹ *
          TauCeti.PDE.coefficientSymmetricPart M).trace) =
      fun s : ℝ ↦ ∑ i : ι, hS.eigenvalues i / (1 + s ^ 2 * (hS.eigenvalues i) ^ 2) :=
    funext fun s ↦ trace_inv_one_add_sq_mul_eq_sum_eigenvalues hS s
  rw [hfun, intervalIntegral_sum_arctan_deriv, lagrangianHessianAngle_def]

/-- Integral resolvent representation of `lagrangianHessianAngle` on a symmetric matrix $M$. -/
theorem lagrangianHessianAngle_eq_integral_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    lagrangianHessianAngle M =
      ∫ s in (0 : ℝ)..1, ((1 + s ^ 2 • M ^ 2)⁻¹ * M).trace := by
  rw [lagrangianHessianAngle_eq_integral,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM]

/-- `lagrangianHessianAngle` is an odd operator: $\Theta(-M) = -\Theta(M)$. -/
@[simp, grind =]
theorem lagrangianHessianAngle_neg (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle (-M) = -lagrangianHessianAngle M := by
  rw [lagrangianHessianAngle_eq_integral (-M), lagrangianHessianAngle_eq_integral M,
    coefficientSymmetricPart_neg_eq, neg_sq, ← intervalIntegral.integral_neg]
  congr 1; ext s
  rw [Matrix.mul_neg, Matrix.trace_neg]

/-- Evaluation of `lagrangianHessianAngle` on a diagonal matrix `Matrix.diagonal d`. -/
@[simp, grind =]
theorem lagrangianHessianAngle_diagonal (d : ι → ℝ) :
    lagrangianHessianAngle (Matrix.diagonal d) = ∑ i : ι, Real.arctan (d i) := by
  rw [lagrangianHessianAngle_eq_integral_of_isSymm (isSymm_diagonal d)]
  have hfun : (fun s : ℝ ↦ ((1 + s ^ 2 • (diagonal d) ^ 2)⁻¹ * diagonal d).trace) =
      fun s : ℝ ↦ ∑ i : ι, d i / (1 + s ^ 2 * (d i) ^ 2) := by
    ext s
    have h1 : 1 + s ^ 2 • (diagonal d) ^ 2 = diagonal (fun i ↦ 1 + s ^ 2 * (d i) ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij, sq]
    have hinv : (diagonal (fun i ↦ 1 + s ^ 2 * (d i) ^ 2))⁻¹ =
        diagonal (fun i ↦ (1 + s ^ 2 * (d i) ^ 2)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal]
      have hd1 : (fun i ↦ (1 + s ^ 2 * (d i) ^ 2) * (1 + s ^ 2 * (d i) ^ 2)⁻¹) =
          fun _ ↦ (1 : ℝ) := by
        ext i; exact mul_inv_cancel₀ (by positivity)
      rw [hd1, diagonal_one]
    rw [h1, hinv, diagonal_mul_diagonal, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_inv_mul]
  rw [hfun, intervalIntegral_sum_arctan_deriv]

/-- Evaluation of `lagrangianHessianAngle` on an isotropic scalar multiple `c • 1`. -/
@[simp, grind =]
theorem lagrangianHessianAngle_smul_one (c : ℝ) :
    lagrangianHessianAngle (c • (1 : Matrix ι ι ℝ)) = Fintype.card ι * Real.arctan c := by
  have heq : c • (1 : Matrix ι ι ℝ) = diagonal (fun _ : ι ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, lagrangianHessianAngle_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Evaluation of `lagrangianHessianAngle` at the identity matrix `1`. -/
@[simp, grind =]
theorem lagrangianHessianAngle_one :
    lagrangianHessianAngle (1 : Matrix ι ι ℝ) = Fintype.card ι * (Real.pi / 4) := by
  simpa only [one_smul, Real.arctan_one] using lagrangianHessianAngle_smul_one (ι := ι) 1

/-- Global range bound $\lvert \Theta(M) \rvert \le \lvert \iota \rvert \frac{\pi}{2}$. -/
theorem abs_lagrangianHessianAngle_le (M : Matrix ι ι ℝ) :
    |lagrangianHessianAngle M| ≤ Fintype.card ι * (Real.pi / 2) := by
  let eig := (TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues
  rw [lagrangianHessianAngle_def]
  calc |∑ i : ι, Real.arctan (eig i)|
      ≤ ∑ i : ι, |Real.arctan (eig i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (Real.pi / 2) := Finset.sum_le_sum fun _ _ ↦
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    _ = Fintype.card ι * (Real.pi / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Strict range bound $\lvert \Theta(M) \rvert < \lvert \iota \rvert \frac{\pi}{2}$ on a nonempty
index type $\iota$. -/
theorem abs_lagrangianHessianAngle_lt [Nonempty ι] (M : Matrix ι ι ℝ) :
    |lagrangianHessianAngle M| < Fintype.card ι * (Real.pi / 2) := by
  let eig := (TauCeti.PDE.isHermitian_coefficientSymmetricPart M).eigenvalues
  rw [lagrangianHessianAngle_def]
  calc |∑ i : ι, Real.arctan (eig i)|
      ≤ ∑ i : ι, |Real.arctan (eig i)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i : ι, (Real.pi / 2) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun _ _ ↦
        abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    _ = Fintype.card ι * (Real.pi / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On any positive semidefinite matrix $M$, `lagrangianHessianAngle M` is nonnegative. -/
theorem lagrangianHessianAngle_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    0 ≤ lagrangianHessianAngle M := by
  rw [lagrangianHessianAngle_of_isHermitian hM.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ Real.arctan_nonneg.mpr (hM.eigenvalues_nonneg i)

end ResolventAndBounds

/-! ### Planar benchmark witness on `Fin 2` -/

section Fin2Benchmark

/-- **Planar benchmark on `Fin 2`**: for the anisotropic positive-definite matrix
$\mathrm{diag}(1, 2)$, the graphical Lagrangian metric has determinant $10$ and strictly positive
Hessian angle $\frac{\pi}{4} + \arctan 2 > 0$, whereas the indefinite saddle matrix
$\mathrm{diag}(1, -1)$ has graphical metric determinant $4$ and vanishing Hessian angle $0$. -/
theorem graphicalLagrangianMetric_fin2_witness :
    (graphicalLagrangianMetric (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ)).det = 10 ∧
      lagrangianHessianAngle (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        Real.pi / 4 + Real.arctan 2 ∧
      0 < lagrangianHessianAngle (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (graphicalLagrangianMetric
        (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 ∧
      lagrangianHessianAngle (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have hdet12 :
      (graphicalLagrangianMetric (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ)).det =
        10 := by
    have hg : graphicalLagrangianMetric (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![2, 5] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [graphicalLagrangianMetric_apply] <;> norm_num
    rw [hg, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hang12 :
      lagrangianHessianAngle (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        Real.pi / 4 + Real.arctan 2 := by
    rw [lagrangianHessianAngle_diagonal, Fin.sum_univ_two]; simp [Real.arctan_one]
  have hdet_sad :
      (graphicalLagrangianMetric
        (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 := by
    have hg : graphicalLagrangianMetric (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [graphicalLagrangianMetric_apply] <;> norm_num
    rw [hg, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hang_sad :
      lagrangianHessianAngle (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    rw [lagrangianHessianAngle_diagonal, Fin.sum_univ_two]; simp
  refine ⟨hdet12, hang12, ?_, hdet_sad, hang_sad⟩
  rw [hang12]
  linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end Fin2Benchmark

end CurvatureFlow
end

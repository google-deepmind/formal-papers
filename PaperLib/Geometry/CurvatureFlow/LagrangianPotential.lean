module

public import PaperLib.Geometry.CurvatureFlow.LagrangianMetric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Smoothness and Variational Calculus of the Lagrangian Hessian Angle

This module establishes global $C^\infty$ smoothness and exact first- and second-variation
formulas under standard Lean axioms for `CurvatureFlow.lagrangianHessianAngle`:

1. **Global $C^\infty$ smoothness**: differentiating the singularity-free resolvent integral
   $\Theta(M) = \int_0^1 \mathrm{tr}\bigl((I + s^2 S^2)^{-1} S\bigr)\,ds$ yields global smoothness
   `ContDiff ℝ ∞ lagrangianHessianAngle` across eigenvalue multiplicities.
2. **First variation**: directional Fréchet derivative
   $D\Theta(M)[H] = \mathrm{tr}\bigl(g(S)^{-1} H\bigr)$, symmetric specialization
   $D\Theta(M)[H] = \mathrm{tr}\bigl((I + M^2)^{-1} H\bigr)$, entrywise sum formulas, and
   `HasFDerivAt` certificate.
3. **Second variation and coordinate partial derivatives**: exact second variation
   $D^2\Theta(S)[H_1, H_2] = -\mathrm{tr}\bigl((I + S^2)^{-1}(S H_1 + H_1 S)
   (I + S^2)^{-1} H_2\bigr)$, orthogonal-eigenframe expansion, and identification of
   `TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M` and its symmetric part with
   $g(S)^{-1}$.

## Main declarations

- `CurvatureFlow.contDiff_lagrangianHessianAngle`,
  `CurvatureFlow.differentiable_lagrangianHessianAngle`,
  `CurvatureFlow.fderiv_lagrangianHessianAngle_apply`,
  `CurvatureFlow.fderiv_lagrangianHessianAngle_eq_trace_mul`,
  `CurvatureFlow.fderiv_lagrangianHessianAngle_eq_sum`,
  `CurvatureFlow.fderiv_lagrangianHessianAngle_of_isSymm`,
  `CurvatureFlow.fderiv_lagrangianHessianAngle_eq_sum_of_isSymm`,
  `CurvatureFlow.hasFDerivAt_lagrangianHessianAngle`.
- `CurvatureFlow.fderiv_fderiv_lagrangianHessianAngle_of_isSymm`,
  `CurvatureFlow.fderiv_fderiv_lagrangianHessianAngle_eq_sum_of_ortho`,
  `CurvatureFlow.fderiv_fderiv_lagrangianHessianAngle_eq_sum_eigenvalues`,
  `CurvatureFlow.matrixPartialDeriv_lagrangianHessianAngle`,
  `CurvatureFlow.matrixPartialDeriv_lagrangianHessianAngle_of_isSymm`,
  `CurvatureFlow.symPart_matrixPartialDeriv_lagrangianHessianAngle`,
  `CurvatureFlow.symPart_matrixPartialDeriv_lagrangianHessianAngle_of_isSymm`.

## References

* Arunima Bhattacharya, Micah Warren, Daniel Weser, *A Liouville type theorem for ancient
  Lagrangian mean curvature flows*, arXiv:2407.12733 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Set Topology TauCeti
open scoped ContDiff Matrix.Norms.Elementwise MatrixOrder RealInnerProductSpace

/-! ### Matrix smoothness and directional derivative helpers -/

section MatrixSmoothnessHelpers

variable {ι : Type*} [Fintype ι]

private lemma contDiff_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) (i j : ι) :
    ContDiff ℝ n (fun x ↦ A x i j) :=
  contDiff_pi.mp (contDiff_pi.mp hA i) j

private lemma contDiff_of_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n A :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hA i j

private lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A B : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x ↦ A x * B x) := by
  refine contDiff_of_matrix_entry fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (contDiff_matrix_entry hA i k).mul (contDiff_matrix_entry hB k j)

private lemma contDiff_matrix_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ (A x).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ContDiff.sum fun i _ ↦ contDiff_matrix_entry hA i i

private lemma contDiff_coefficientSymmetricPart :
    ContDiff ℝ ∞ (TauCeti.PDE.coefficientSymmetricPart : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  refine contDiff_of_matrix_entry fun i j ↦ ?_
  simp only [TauCeti.PDE.coefficientSymmetricPart_apply]
  exact ((contDiff_matrix_entry contDiff_id i j).add
    (contDiff_matrix_entry contDiff_id j i)).div_const 2

private def HasMatrixDerivAt (A : ℝ → Matrix ι ι ℝ) (A' : Matrix ι ι ℝ) (t₀ : ℝ) : Prop :=
  ∀ i j : ι, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀

private lemma hasMatrixDerivAt_mul {A B : ℝ → Matrix ι ι ℝ} {A' B' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : HasMatrixDerivAt A A' t₀) (hB : HasMatrixDerivAt B B' t₀) :
    HasMatrixDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma hasMatrixDerivAt_trace {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : HasMatrixDerivAt A A' t₀) :
    HasDerivAt (fun t ↦ (A t).trace) A'.trace t₀ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ hA i i

private lemma trace_mul_coefficientSymmetricPart_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (H : Matrix ι ι ℝ) :
    (A * TauCeti.PDE.coefficientSymmetricPart H).trace = (A * H).trace := by
  have htrT : (A * Hᵀ).trace = (A * H).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, transpose_transpose, hA.eq,
      Matrix.trace_mul_comm]
  have hsym_eq : TauCeti.PDE.coefficientSymmetricPart H = (1 / 2 : ℝ) • (H + Hᵀ) := by
    ext i j; simp [TauCeti.PDE.coefficientSymmetricPart_apply]; ring
  rw [hsym_eq, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
    smul_eq_mul, htrT]
  ring

private lemma trace_mul_eq_sum_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (H : Matrix ι ι ℝ) :
    (A * H).trace = ∑ i : ι, ∑ j : ι, A i j * H i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply j i]

end MatrixSmoothnessHelpers

/-! ### Global $C^\infty$ smoothness, first variation, and second variation -/

section ResolventCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectral_decomp_real {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S = U * diagonal hS.eigenvalues * Uᵀ := by
  intro U
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hspec := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨hU_mul, hstar_mul, ?_⟩
  simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hspec

private lemma inv_one_add_sq_eq_conj_diagonal {S U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hUU : U * Uᵀ = 1) (hS_eq : S = U * diagonal lam * Uᵀ) :
    (1 + S ^ 2)⁻¹ = U * diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have hS2 : S ^ 2 = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    calc S ^ 2 = U * (diagonal lam * (Uᵀ * U) * diagonal lam) * Uᵀ := by
            rw [sq, hS_eq]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
          have hd : (fun i ↦ lam i * lam i) = fun i ↦ (lam i) ^ 2 := by
            ext i; exact (sq (lam i)).symm
          rw [hd]
  have h1 : (1 : Matrix ι ι ℝ) + S ^ 2 = U * diagonal (fun i ↦ 1 + (lam i) ^ 2) * Uᵀ := by
    have hone : (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
      rw [diagonal_one, Matrix.mul_one, hUU]
    conv_lhs => arg 1; rw [hone]
    rw [hS2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  apply Matrix.inv_eq_right_inv
  rw [h1]
  calc (U * diagonal (fun i ↦ 1 + (lam i) ^ 2) * Uᵀ) *
          (U * diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹) * Uᵀ)
      = U * (diagonal (fun i ↦ 1 + (lam i) ^ 2) * (Uᵀ * U) *
          diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
          have hd1 : (fun i ↦ (1 + (lam i) ^ 2) * (1 + (lam i) ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
            ext i; exact mul_inv_cancel₀ (by positivity)
          rw [hd1]
    _ = 1 := by rw [diagonal_one, Matrix.mul_one, hUU]

private lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ (A x).det) := by
  rw [show (fun x ↦ (A x).det) = fun x ↦
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i by
    ext x; simp [Matrix.det_apply']]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ contDiff_matrix_entry hA (σ i) i)

private lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ (A x).adjugate) := by
  refine contDiff_of_matrix_entry fun i j ↦ ?_
  rw [funext fun x ↦ Matrix.adjugate_apply (A x) i j]
  refine contDiff_matrix_det (contDiff_of_matrix_entry fun a b ↦ ?_)
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne haj]; exact contDiff_matrix_entry hA a b

private lemma contDiff_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ n A) (hdet : ∀ x, (A x).det ≠ 0) :
    ContDiff ℝ n (fun x ↦ (A x)⁻¹) := by
  rw [show (fun x ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((contDiff_matrix_det hA).inv hdet).smul (contDiff_matrix_adjugate hA)

private lemma contDiff_inv_one_add_smul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {S : E → Matrix ι ι ℝ} (hs : ContDiff ℝ ∞ s) (hS : ContDiff ℝ ∞ S)
    (hS_symm : ∀ x, (S x).IsSymm) :
    ContDiff ℝ ∞ (fun x ↦ ((1 : Matrix ι ι ℝ) + (s x) ^ 2 • (S x) ^ 2)⁻¹) := by
  have hS2 : ContDiff ℝ ∞ (fun x ↦ (S x) ^ 2) := by
    simpa only [sq] using contDiff_matrix_mul hS hS
  refine contDiff_matrix_inv (contDiff_const.add ((hs.pow 2).smul hS2)) fun x ↦ ?_
  rw [← graphicalLagrangianMetric_smul_eq_one_add_sq (hS_symm x) (s x)]
  exact (det_graphicalLagrangianMetric_pos _).ne'

private lemma contDiff_resolvent_integrand :
    ContDiff ℝ ∞ (fun p : Matrix ι ι ℝ × ℝ ↦
      ((1 + p.2 ^ 2 • (TauCeti.PDE.coefficientSymmetricPart p.1) ^ 2)⁻¹ *
        TauCeti.PDE.coefficientSymmetricPart p.1).trace) := by
  have hS : ContDiff ℝ ∞ (fun p : Matrix ι ι ℝ × ℝ ↦ TauCeti.PDE.coefficientSymmetricPart p.1) :=
    contDiff_coefficientSymmetricPart.comp contDiff_fst
  exact contDiff_matrix_trace (contDiff_matrix_mul
    (contDiff_inv_one_add_smul_sq contDiff_snd hS fun p ↦
      TauCeti.PDE.coefficientSymmetricPart_isSymm p.1) hS)

/-- **Global smoothness**: `lagrangianHessianAngle` is $C^\infty$ on the entire space
`Matrix ι ι ℝ` of real square matrices, including across eigenvalue multiplicities. -/
theorem contDiff_lagrangianHessianAngle :
    ContDiff ℝ ∞ (lagrangianHessianAngle : Matrix ι ι ℝ → ℝ) := by
  rw [funext lagrangianHessianAngle_eq_integral, contDiff_infty]
  exact fun k ↦ ContDiff.parametric_intervalIntegral
    (contDiff_resolvent_integrand.of_le (by simp : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞))

/-- `lagrangianHessianAngle` is differentiable everywhere on `Matrix ι ι ℝ`. -/
theorem differentiable_lagrangianHessianAngle :
    Differentiable ℝ (lagrangianHessianAngle : Matrix ι ι ℝ → ℝ) :=
  contDiff_lagrangianHessianAngle.differentiable (by simp)

private lemma hasMatrixDerivAt_inv {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA_cd : ContDiff ℝ ∞ A) (hA_deriv : HasMatrixDerivAt A A' t₀)
    (hdet : ∀ t, (A t).det ≠ 0) :
    HasMatrixDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  let B : ℝ → Matrix ι ι ℝ := fun t ↦ (A t)⁻¹
  let D : Matrix ι ι ℝ := Matrix.of fun i j ↦ deriv (fun t ↦ B t i j) t₀
  have hB_cd : ContDiff ℝ ∞ B := contDiff_matrix_inv hA_cd hdet
  have hB_deriv : HasMatrixDerivAt B D t₀ := fun i j ↦ by
    simpa only [D, Matrix.of_apply] using
      ((contDiff_matrix_entry hB_cd i j).differentiable (by simp) t₀).hasDerivAt
  have hmul_one : ∀ t, A t * B t = 1 := fun t ↦
    Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr (hdet t))
  have hprod := hasMatrixDerivAt_mul hA_deriv hB_deriv
  have hzero : A' * B t₀ + A t₀ * D = 0 := by
    ext i j
    have hconst : HasDerivAt (fun t ↦ (A t * B t) i j) 0 t₀ := by
      simp_rw [hmul_one]; exact hasDerivAt_const t₀ _
    exact (hprod i j).unique hconst
  have hBA : B t₀ * A t₀ = 1 := Matrix.nonsing_inv_mul (A t₀) (isUnit_iff_ne_zero.mpr (hdet t₀))
  have hD_eq : D = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by
    have h2 : B t₀ * (A' * B t₀) + B t₀ * A t₀ * D = 0 := by
      simpa only [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_zero] using
        congrArg (B t₀ * ·) hzero
    rw [hBA, Matrix.one_mul, ← Matrix.mul_assoc] at h2
    calc D = B t₀ * A' * B t₀ + D - B t₀ * A' * B t₀ := by abel
      _ = -(A t₀)⁻¹ * A' * (A t₀)⁻¹ := by rw [h2]; simp [B]
  rwa [hD_eq] at hB_deriv

private lemma comm_inv_one_add_smul_sq (S : Matrix ι ι ℝ) (s : ℝ) :
    (1 + s ^ 2 • S ^ 2)⁻¹ * S = S * (1 + s ^ 2 • S ^ 2)⁻¹ := by
  let A : Matrix ι ι ℝ := 1 + s ^ 2 • S ^ 2
  change A⁻¹ * S = S * A⁻¹
  by_cases hu : IsUnit A.det
  · have hcomm : S * A = A * S := by
      simp [A, Matrix.mul_add, Matrix.add_mul, sq, Matrix.mul_assoc]
    calc A⁻¹ * S = A⁻¹ * ((S * A) * A⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hu, Matrix.mul_one]
      _ = (A⁻¹ * A) * S * A⁻¹ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = S * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hu, Matrix.zero_mul, Matrix.mul_zero]

private lemma comm_sq_inv_one_add_smul_sq (S : Matrix ι ι ℝ) (s : ℝ) :
    (1 + s ^ 2 • S ^ 2)⁻¹ * S ^ 2 = S ^ 2 * (1 + s ^ 2 • S ^ 2)⁻¹ := by
  let B : Matrix ι ι ℝ := (1 + s ^ 2 • S ^ 2)⁻¹
  have h1 : B * S = S * B := comm_inv_one_add_smul_sq S s
  change B * S ^ 2 = S ^ 2 * B
  calc B * S ^ 2 = (B * S) * S := by rw [sq, Matrix.mul_assoc]
    _ = S * B * S := by rw [h1]
    _ = S * (B * S) := by rw [Matrix.mul_assoc]
    _ = S * (S * B) := by rw [h1]
    _ = S ^ 2 * B := by rw [← Matrix.mul_assoc, ← sq]

private lemma deriv_resolvent_line_eq {S K : Matrix ι ι ℝ} (hS : S.IsSymm) (hK : K.IsSymm)
    (s : ℝ) :
    deriv (fun t : ℝ ↦ ((1 + s ^ 2 • (S + t • K) ^ 2)⁻¹ * (S + t • K)).trace) 0 =
      (((1 + s ^ 2 • S ^ 2)⁻¹ -
        (2 * s ^ 2) • (S ^ 2 * ((1 + s ^ 2 • S ^ 2)⁻¹) ^ 2)) * K).trace := by
  let L : ℝ → Matrix ι ι ℝ := fun t ↦ S + t • K
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ 1 + s ^ 2 • (L t) ^ 2
  have hL_deriv : HasMatrixDerivAt L K 0 := fun i j ↦ by
    simpa only [L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (K i j)).const_add (S i j)
  have hL0 : L 0 = S := by simp [L]
  have hL2_deriv : HasMatrixDerivAt (fun t ↦ (L t) ^ 2) (S * K + K * S) 0 := by
    simpa only [sq, hL0, add_comm] using hasMatrixDerivAt_mul hL_deriv hL_deriv
  have hA_deriv : HasMatrixDerivAt A (s ^ 2 • (S * K + K * S)) 0 := fun i j ↦ by
    simpa only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      ((hL2_deriv i j).const_mul (s ^ 2)).const_add ((1 : Matrix ι ι ℝ) i j)
  have hA_cd : ContDiff ℝ ∞ A := by
    have hL_cd : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
    refine contDiff_const.add ((?_ : ContDiff ℝ ∞ (fun t ↦ (L t) ^ 2)).const_smul (s ^ 2))
    simpa only [sq] using contDiff_matrix_mul hL_cd hL_cd
  have hdet : ∀ t, (A t).det ≠ 0 := fun t ↦ by
    dsimp only [A]; rw [← graphicalLagrangianMetric_smul_eq_one_add_sq (hS.add (hK.smul t)) s]
    exact (det_graphicalLagrangianMetric_pos _).ne'
  have hB_deriv := hasMatrixDerivAt_inv hA_cd hA_deriv hdet
  have hA0 : A 0 = 1 + s ^ 2 • S ^ 2 := by simp [A, hL0]
  rw [hA0] at hB_deriv
  set B₀ : Matrix ι ι ℝ := (1 + s ^ 2 • S ^ 2)⁻¹
  have hprod_deriv := hasMatrixDerivAt_mul hB_deriv hL_deriv
  rw [hL0, hA0] at hprod_deriv
  rw [(hasMatrixDerivAt_trace hprod_deriv).deriv]
  have hBS : B₀ * S = S * B₀ := comm_inv_one_add_smul_sq S s
  have hBSBS : B₀ * S * B₀ * S = S ^ 2 * B₀ ^ 2 := by
    calc B₀ * S * B₀ * S = (S * B₀) * B₀ * S := by rw [hBS]
      _ = S * (B₀ * (B₀ * S)) := by simp only [Matrix.mul_assoc]
      _ = S * (B₀ * (S * B₀)) := by rw [hBS]
      _ = S * ((B₀ * S) * B₀) := by rw [Matrix.mul_assoc]
      _ = S ^ 2 * B₀ ^ 2 := by rw [hBS]; simp only [sq, Matrix.mul_assoc]
  have hSBSB : S * B₀ * S * B₀ = S ^ 2 * B₀ ^ 2 := by
    calc S * B₀ * S * B₀ = S * (B₀ * S) * B₀ := by simp only [Matrix.mul_assoc]
      _ = S ^ 2 * B₀ ^ 2 := by rw [hBS]; simp only [sq, Matrix.mul_assoc]
  have h1 : (B₀ * (S * K) * B₀ * S).trace = (S ^ 2 * B₀ ^ 2 * K).trace := by
    calc (B₀ * (S * K) * B₀ * S).trace = ((B₀ * S) * (K * B₀ * S)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (K * (B₀ * S * B₀ * S)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (S ^ 2 * B₀ ^ 2 * K).trace := by rw [hBSBS, Matrix.trace_mul_comm]
  have h2 : (B₀ * (K * S) * B₀ * S).trace = (S ^ 2 * B₀ ^ 2 * K).trace := by
    calc (B₀ * (K * S) * B₀ * S).trace = (B₀ * (K * S * B₀ * S)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (K * (S * B₀ * S * B₀)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (S ^ 2 * B₀ ^ 2 * K).trace := by rw [hSBSB, Matrix.trace_mul_comm]
  simp only [Matrix.trace_add, neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_neg, Matrix.mul_add, Matrix.add_mul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, h1, h2]
  ring

private lemma hasDerivAt_s_mul_inv_trace (S K : Matrix ι ι ℝ) (hS : S.IsSymm) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((r • (1 + r ^ 2 • S ^ 2)⁻¹) * K).trace)
      ((((1 + s ^ 2 • S ^ 2)⁻¹ -
        (2 * s ^ 2) • (S ^ 2 * ((1 + s ^ 2 • S ^ 2)⁻¹) ^ 2)) * K).trace) s := by
  let A : ℝ → Matrix ι ι ℝ := fun r ↦ 1 + r ^ 2 • S ^ 2
  have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
  have hA_deriv : HasMatrixDerivAt A ((2 * s) • S ^ 2) s := fun i j ↦ by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    simpa only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (hsq.mul_const ((S ^ 2) i j)).const_add ((1 : Matrix ι ι ℝ) i j)
  have hdet : ∀ r, (A r).det ≠ 0 := fun r ↦ by
    dsimp only [A]; rw [← graphicalLagrangianMetric_smul_eq_one_add_sq hS r]
    exact (det_graphicalLagrangianMetric_pos _).ne'
  have hB_deriv := hasMatrixDerivAt_inv hA_cd hA_deriv hdet
  set B_s : Matrix ι ι ℝ := (1 + s ^ 2 • S ^ 2)⁻¹
  have hB_eq : -B_s * ((2 * s) • S ^ 2) * B_s = -((2 * s) • (S ^ 2 * B_s ^ 2)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_mul, neg_mul, smul_neg,
      comm_sq_inv_one_add_smul_sq S s, Matrix.mul_assoc, ← sq]
  dsimp only [A] at hB_deriv; rw [hB_eq] at hB_deriv
  have hrB_deriv : HasMatrixDerivAt (fun r : ℝ ↦ r • (A r)⁻¹)
      (B_s - (2 * s ^ 2) • (S ^ 2 * B_s ^ 2)) s := fun i j ↦ by
    refine ((hasDerivAt_id' s).mul (hB_deriv i j)).congr_deriv ?_
    change 1 * B_s i j + s * (-((2 * s) • (S ^ 2 * B_s ^ 2))) i j =
      (B_s - (2 * s ^ 2) • (S ^ 2 * B_s ^ 2)) i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hmul_deriv :=
    hasMatrixDerivAt_mul (B' := 0) hrB_deriv fun i j ↦ hasDerivAt_const s (K i j)
  rw [Matrix.mul_zero, add_zero] at hmul_deriv
  exact hasMatrixDerivAt_trace hmul_deriv

/-- Directional evaluation of `fderiv ℝ lagrangianHessianAngle M` on any perturbation $H$. -/
theorem fderiv_lagrangianHessianAngle_apply (M H : Matrix ι ι ℝ) :
    fderiv ℝ lagrangianHessianAngle M H =
      ((graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ *
        TauCeti.PDE.coefficientSymmetricPart H).trace := by
  let S := TauCeti.PDE.coefficientSymmetricPart M
  let K := TauCeti.PDE.coefficientSymmetricPart H
  have hS : S.IsSymm := TauCeti.PDE.coefficientSymmetricPart_isSymm M
  have hK : K.IsSymm := TauCeti.PDE.coefficientSymmetricPart_isSymm H
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add M
  rw [one_smul] at hline
  have hcomp : HasDerivAt (fun t : ℝ ↦ lagrangianHessianAngle (M + t • H))
      (fderiv ℝ lagrangianHessianAngle M H) 0 := by
    have hf : HasFDerivAt lagrangianHessianAngle (fderiv ℝ lagrangianHessianAngle M)
        (M + (0 : ℝ) • H) := by
      simpa only [zero_smul, add_zero] using
        (differentiable_lagrangianHessianAngle M).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  let f : ℝ → ℝ → ℝ := fun t s ↦ ((1 + s ^ 2 • (S + t • K) ^ 2)⁻¹ * (S + t • K)).trace
  have hsym_line : ∀ t : ℝ, TauCeti.PDE.coefficientSymmetricPart (M + t • H) = S + t • K := by
    intro t; ext i j; simp only [S, K, TauCeti.PDE.coefficientSymmetricPart_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hint_eq : (fun t : ℝ ↦ lagrangianHessianAngle (M + t • H)) =
      fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, f t s := by
    ext t; rw [lagrangianHessianAngle_eq_integral, hsym_line]
  have hf_cd : ContDiff ℝ ∞ f.uncurry := by
    rw [show f.uncurry = (fun p : Matrix ι ι ℝ × ℝ ↦
        ((1 + p.2 ^ 2 • (TauCeti.PDE.coefficientSymmetricPart p.1) ^ 2)⁻¹ *
          TauCeti.PDE.coefficientSymmetricPart p.1).trace) ∘
      fun p : ℝ × ℝ ↦ (M + p.1 • H, p.2) by
        ext p; dsimp only [Function.uncurry, Function.comp_apply, f]; rw [hsym_line]]
    exact contDiff_resolvent_integrand.comp
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 (0 : ℝ)) (μ := volume) (a := (0 : ℝ)) (b := 1)
    ((hf_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn)
  have hparam_deriv : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, f t s)
      ((∫ s in (0 : ℝ)..1, fderiv ℝ (fun t ↦ f t s) 0) 1) 0 := hparam.hasDerivAt
  rw [← hint_eq] at hparam_deriv
  have heq_fderiv : fderiv ℝ lagrangianHessianAngle M H =
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun t ↦ f t s) 0) 1 := hcomp.unique hparam_deriv
  have hinter : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ (fun t ↦ f t s) 0) volume 0 1 := by
    rw [show (fun s : ℝ ↦ fderiv ℝ (fun t ↦ f t s) 0) =
        fun s : ℝ ↦ (fderiv ℝ f.uncurry (0, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) by
      ext s : 1; apply ContinuousLinearMap.ext; intro v
      have hcf := ((hf_cd.differentiable (by simp) ((0 : ℝ), s)).hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) s (0 : ℝ)))).fderiv
      exact DFunLike.congr_fun hcf v]
    exact (((hf_cd.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)).continuous.intervalIntegrable 0 1
  have happ : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun t ↦ f t s) 0) 1 =
      ∫ s in (0 : ℝ)..1, deriv (fun t ↦ f t s) 0 := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hinter
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun t ↦ f t s) 0) = _
    rw [← hclm]
    exact intervalIntegral.integral_congr fun s _ ↦
      ((hf_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        0).hasFDerivAt.hasDerivAt.deriv.symm
  rw [heq_fderiv, happ, funext fun s ↦ deriv_resolvent_line_eq hS hK s]
  have hftc_int : IntervalIntegrable
      (fun s : ℝ ↦ (((1 + s ^ 2 • S ^ 2)⁻¹ -
        (2 * s ^ 2) • (S ^ 2 * ((1 + s ^ 2 • S ^ 2)⁻¹) ^ 2)) * K).trace) volume 0 1 := by
    have hB_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((1 : Matrix ι ι ℝ) + s ^ 2 • S ^ 2)⁻¹) :=
      contDiff_inv_one_add_smul_sq contDiff_fun_id (contDiff_const (c := S)) fun _ ↦ hS
    have hB2_cd := contDiff_matrix_mul hB_cd hB_cd
    have hsub_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((1 : Matrix ι ι ℝ) + s ^ 2 • S ^ 2)⁻¹ -
        (2 * s ^ 2) • (S ^ 2 * (((1 : Matrix ι ι ℝ) + s ^ 2 • S ^ 2)⁻¹ *
          ((1 : Matrix ι ι ℝ) + s ^ 2 • S ^ 2)⁻¹))) :=
      hB_cd.sub ((contDiff_const.mul (contDiff_id.pow 2)).smul
        (contDiff_matrix_mul contDiff_const hB2_cd))
    have htr_cd := contDiff_matrix_trace (contDiff_matrix_mul hsub_cd (contDiff_const (c := K)))
    simpa only [sq] using htr_cd.continuous.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_s_mul_inv_trace S K hS s) hftc_int]
  simp only [one_pow, one_smul, zero_smul, Matrix.zero_mul, Matrix.trace_zero, sub_zero]
  rw [← graphicalLagrangianMetric_eq_one_add_sq hS]

/-- Because `(graphicalLagrangianMetric S)⁻¹` is symmetric, the first variation of
`lagrangianHessianAngle` at $M$ in direction $H$ simplifies to
$\mathrm{tr}\bigl(g(S)^{-1} H\bigr)$. -/
theorem fderiv_lagrangianHessianAngle_eq_trace_mul (M H : Matrix ι ι ℝ) :
    fderiv ℝ lagrangianHessianAngle M H =
      ((graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ * H).trace := by
  rw [fderiv_lagrangianHessianAngle_apply,
    trace_mul_coefficientSymmetricPart_of_isSymm (isSymm_inv_graphicalLagrangianMetric _)]

/-- Entrywise Frobenius inner-product expansion of `fderiv ℝ lagrangianHessianAngle M H`. -/
theorem fderiv_lagrangianHessianAngle_eq_sum (M H : Matrix ι ι ℝ) :
    fderiv ℝ lagrangianHessianAngle M H =
      ∑ i : ι, ∑ j : ι,
        (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ i j * H i j := by
  rw [fderiv_lagrangianHessianAngle_eq_trace_mul,
    trace_mul_eq_sum_of_isSymm (isSymm_inv_graphicalLagrangianMetric _)]

/-- First variation of `lagrangianHessianAngle` at a symmetric matrix $M$:
$D\Theta(M)[H] = \mathrm{tr}\bigl((1 + M^2)^{-1} H\bigr)$. -/
theorem fderiv_lagrangianHessianAngle_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (H : Matrix ι ι ℝ) :
    fderiv ℝ lagrangianHessianAngle M H = ((1 + M ^ 2)⁻¹ * H).trace := by
  rw [fderiv_lagrangianHessianAngle_eq_trace_mul,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
    graphicalLagrangianMetric_eq_one_add_sq hM]

/-- Entrywise sum formula for `fderiv ℝ lagrangianHessianAngle M H` at a symmetric matrix $M$. -/
theorem fderiv_lagrangianHessianAngle_eq_sum_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (H : Matrix ι ι ℝ) :
    fderiv ℝ lagrangianHessianAngle M H =
      ∑ i : ι, ∑ j : ι, (1 + M ^ 2 : Matrix ι ι ℝ)⁻¹ i j * H i j := by
  rw [fderiv_lagrangianHessianAngle_eq_sum,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
    graphicalLagrangianMetric_eq_one_add_sq hM]

/-- Explicit `HasFDerivAt` certificate for `lagrangianHessianAngle` at any matrix $M$, paired with
the directional trace evaluation formula. -/
theorem hasFDerivAt_lagrangianHessianAngle (M : Matrix ι ι ℝ) :
    HasFDerivAt lagrangianHessianAngle (fderiv ℝ lagrangianHessianAngle M) M ∧
      ∀ H : Matrix ι ι ℝ,
        fderiv ℝ lagrangianHessianAngle M H =
          ((graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ *
            TauCeti.PDE.coefficientSymmetricPart H).trace :=
  ⟨(differentiable_lagrangianHessianAngle M).hasFDerivAt, fderiv_lagrangianHessianAngle_apply M⟩

private lemma contDiff_fderiv_lagrangianHessianAngle_dir (H : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun X : Matrix ι ι ℝ ↦ fderiv ℝ lagrangianHessianAngle X H) := by
  have heq : (fun X : Matrix ι ι ℝ ↦ fderiv ℝ lagrangianHessianAngle X H) =
      fun X ↦ (((1 : Matrix ι ι ℝ) + (1 : ℝ) ^ 2 •
        (TauCeti.PDE.coefficientSymmetricPart X) ^ 2)⁻¹ * H).trace := by
    ext X; rw [fderiv_lagrangianHessianAngle_eq_trace_mul,
      graphicalLagrangianMetric_eq_one_add_sq (TauCeti.PDE.coefficientSymmetricPart_isSymm X),
      one_pow, one_smul]
  rw [heq]
  exact contDiff_matrix_trace (contDiff_matrix_mul
    (contDiff_inv_one_add_smul_sq contDiff_const contDiff_coefficientSymmetricPart
      TauCeti.PDE.coefficientSymmetricPart_isSymm) contDiff_const)

/-- **Second variation of `lagrangianHessianAngle`** at a symmetric matrix $S$ along a symmetric
perturbation $H_1$ and arbitrary $H_2$:
$D^2\Theta(S)[H_1, H_2] =
-\mathrm{tr}\bigl((1 + S^2)^{-1}(S H_1 + H_1 S)(1 + S^2)^{-1} H_2\bigr)$. -/
theorem fderiv_fderiv_lagrangianHessianAngle_of_isSymm {S H₁ : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hH₁ : H₁.IsSymm) (H₂ : Matrix ι ι ℝ) :
    fderiv ℝ (fun X ↦ fderiv ℝ lagrangianHessianAngle X H₂) S H₁ =
      -(((1 + S ^ 2)⁻¹ * (S * H₁ + H₁ * S) * (1 + S ^ 2)⁻¹ * H₂).trace) := by
  let G : Matrix ι ι ℝ → ℝ := fun X ↦ fderiv ℝ lagrangianHessianAngle X H₂
  have hG_cd : ContDiff ℝ ∞ G := contDiff_fderiv_lagrangianHessianAngle_dir H₂
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const H₁).const_add S
  rw [one_smul] at hline
  have hcomp : HasDerivAt (fun t : ℝ ↦ G (S + t • H₁)) (fderiv ℝ G S H₁) 0 := by
    let L₀ := fderiv ℝ G S
    have h0 : S + (0 : ℝ) • H₁ = S := by simp
    have hf : HasFDerivAt G L₀ (S + (0 : ℝ) • H₁) :=
      h0.symm ▸ ((hG_cd.differentiable (by simp) S).hasFDerivAt : HasFDerivAt G L₀ S)
    exact hf.comp_hasDerivAt 0 hline
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ 1 + (S + t • H₁) ^ 2
  have hG_line : (fun t : ℝ ↦ G (S + t • H₁)) = fun t : ℝ ↦ ((A t)⁻¹ * H₂).trace := by
    ext t; dsimp only [G, A]; rw [fderiv_lagrangianHessianAngle_of_isSymm (hS.add (hH₁.smul t))]
  have hL_deriv : HasMatrixDerivAt (fun t : ℝ ↦ S + t • H₁) H₁ 0 := fun i j ↦ by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (H₁ i j)).const_add (S i j)
  have hL2_deriv : HasMatrixDerivAt (fun t : ℝ ↦ (S + t • H₁) ^ 2) (S * H₁ + H₁ * S) 0 := by
    simpa only [sq, zero_smul, add_zero, add_comm] using hasMatrixDerivAt_mul hL_deriv hL_deriv
  have hA_deriv : HasMatrixDerivAt A (S * H₁ + H₁ * S) 0 := fun i j ↦ by
    simpa only [A, Matrix.add_apply] using (hL2_deriv i j).const_add ((1 : Matrix ι ι ℝ) i j)
  have hA_cd : ContDiff ℝ ∞ A := by
    have hL_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ S + t • H₁) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    refine contDiff_const.add ?_
    simpa only [sq] using contDiff_matrix_mul hL_cd hL_cd
  have hdet : ∀ t : ℝ, (A t).det ≠ 0 := fun t ↦ by
    dsimp only [A]; rw [← graphicalLagrangianMetric_eq_one_add_sq (hS.add (hH₁.smul t))]
    exact (det_graphicalLagrangianMetric_pos _).ne'
  have hB_deriv := hasMatrixDerivAt_inv hA_cd hA_deriv hdet
  rw [show A 0 = 1 + S ^ 2 by simp [A]] at hB_deriv
  have hmul_deriv :=
    hasMatrixDerivAt_mul (B' := 0) hB_deriv fun i j ↦ hasDerivAt_const 0 (H₂ i j)
  rw [Matrix.mul_zero, add_zero] at hmul_deriv
  have htr_deriv := hasMatrixDerivAt_trace hmul_deriv
  rw [← hG_line] at htr_deriv
  exact (hcomp.unique htr_deriv).trans (by simp only [neg_mul, Matrix.trace_neg])

/-- **Orthogonal-eigenframe expansion of the second variation**: for symmetric $S, H_1, H_2$ and
any orthogonal diagonalization $S = U \mathrm{diag}(\lambda) U^{\mathsf{T}}$ with
$U U^{\mathsf{T}} = I$, setting $\widetilde{H}_k = U^{\mathsf{T}} H_k U$,
$D^2\Theta(S)[H_1, H_2] = -\sum_{i,j}
\frac{\lambda_i + \lambda_j}{(1 + \lambda_i^2)(1 + \lambda_j^2)}
\widetilde{H}_{1,ij}\widetilde{H}_{2,ij}$. -/
theorem fderiv_fderiv_lagrangianHessianAngle_eq_sum_of_ortho {S H₁ H₂ U : Matrix ι ι ℝ}
    {lam : ι → ℝ} (hS : S.IsSymm) (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm)
    (hUU : U * Uᵀ = 1) (hS_eq : S = U * diagonal lam * Uᵀ) :
    fderiv ℝ (fun X ↦ fderiv ℝ lagrangianHessianAngle X H₂) S H₁ =
      -∑ i : ι, ∑ j : ι,
        ((lam i + lam j) / ((1 + (lam i) ^ 2) * (1 + (lam j) ^ 2))) *
          (Uᵀ * H₁ * U) i j * (Uᵀ * H₂ * U) i j := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  rw [fderiv_fderiv_lagrangianHessianAngle_of_isSymm hS hH₁ H₂]
  congr 1
  have hinv := inv_one_add_sq_eq_conj_diagonal hUU hS_eq
  let H₁' := Uᵀ * H₁ * U
  let H₂' := Uᵀ * H₂ * U
  let D := diagonal lam
  let G := diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹)
  have hSH₁ : S * H₁ + H₁ * S = U * (D * H₁' + H₁' * D) * Uᵀ := by
    have h1 : S * H₁ = U * (D * H₁') * Uᵀ := by
      calc S * H₁ = U * D * Uᵀ * (H₁ * (U * Uᵀ)) := by rw [hUU, Matrix.mul_one, hS_eq]
        _ = U * (D * (Uᵀ * H₁ * U)) * Uᵀ := by simp only [Matrix.mul_assoc]
    have h2 : H₁ * S = U * (H₁' * D) * Uᵀ := by
      calc H₁ * S = (U * Uᵀ) * H₁ * (U * D * Uᵀ) := by rw [hUU, Matrix.one_mul, hS_eq]
        _ = U * ((Uᵀ * H₁ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  have hprod : (1 + S ^ 2)⁻¹ * (S * H₁ + H₁ * S) * (1 + S ^ 2)⁻¹ * H₂ =
      U * (G * (D * H₁' + H₁' * D) * G * (Uᵀ * H₂)) := by
    rw [hinv, hSH₁]
    calc (U * G * Uᵀ * (U * (D * H₁' + H₁' * D) * Uᵀ) * (U * G * Uᵀ)) * H₂
        = U * (G * (Uᵀ * U) * (D * H₁' + H₁' * D) * (Uᵀ * U) * G) * Uᵀ * H₂ := by
            simp only [Matrix.mul_assoc]
      _ = U * (G * (D * H₁' + H₁' * D) * G * (Uᵀ * H₂)) := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr : ((1 + S ^ 2)⁻¹ * (S * H₁ + H₁ * S) * (1 + S ^ 2)⁻¹ * H₂).trace =
      (G * (D * H₁' + H₁' * D) * G * H₂').trace := by
    rw [hprod, Matrix.trace_mul_comm]; congr 1; simp only [H₂', Matrix.mul_assoc]
  rw [htr]
  have hH₂'_symm : H₂'.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [H₂']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hH₂.eq,
      Matrix.mul_assoc]
  let M₁ := G * (D * H₁' + H₁' * D) * G
  change (M₁ * H₂').trace = _
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hM₁ :
      M₁ i j = ((lam i + lam j) / ((1 + (lam i) ^ 2) * (1 + (lam j) ^ 2))) * H₁' i j := by
    simp only [M₁, G, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
      div_eq_mul_inv, mul_inv]; ring
  have h2ij : H₂' j i = H₂' i j := (congrFun (congrFun hH₂'_symm.eq j) i).symm
  rw [hM₁, h2ij]

/-- Spectral expansion of the second variation of `lagrangianHessianAngle` in the canonical
orthonormal eigenbasis of `hS : S.IsHermitian`. -/
theorem fderiv_fderiv_lagrangianHessianAngle_eq_sum_eigenvalues {S H₁ H₂ : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) :
    let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
    fderiv ℝ (fun X ↦ fderiv ℝ lagrangianHessianAngle X H₂) S H₁ =
      -∑ i : ι, ∑ j : ι,
        ((hS.eigenvalues i + hS.eigenvalues j) /
          ((1 + (hS.eigenvalues i) ^ 2) * (1 + (hS.eigenvalues j) ^ 2))) *
          (Uᵀ * H₁ * U) i j * (Uᵀ * H₂ * U) i j := by
  obtain ⟨hUU, _, hS_eq⟩ := spectral_decomp_real hS
  exact fderiv_fderiv_lagrangianHessianAngle_eq_sum_of_ortho
    (isHermitian_iff_isSymm.mp hS) hH₁ hH₂ hUU hS_eq

end ResolventCalculus

/-! ### Coordinate partial derivative matrix on `Fin n` -/

section MatrixPartialDeriv

variable {n : ℕ}

/-- On `Matrix (Fin n) (Fin n) ℝ`, the entrywise partial derivative matrix
`TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M` equals
`(graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹`. -/
theorem matrixPartialDeriv_lagrangianHessianAngle (M : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M =
      (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ := by
  ext i j
  rw [TauCeti.PDE.matrixPartialDeriv_apply]
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add M
  rw [one_smul] at hline
  have hcomp : HasDerivAt (fun s : ℝ ↦ lagrangianHessianAngle (M + s • Matrix.single i j 1))
      (fderiv ℝ lagrangianHessianAngle M (Matrix.single i j 1)) 0 := by
    let L₀ := fderiv ℝ lagrangianHessianAngle M
    have h0 : M + (0 : ℝ) • Matrix.single i j (1 : ℝ) = M := by simp
    have hf : HasFDerivAt lagrangianHessianAngle L₀ (M + (0 : ℝ) • Matrix.single i j 1) :=
      h0.symm ▸ ((differentiable_lagrangianHessianAngle M).hasFDerivAt :
        HasFDerivAt lagrangianHessianAngle L₀ M)
    exact hf.comp_hasDerivAt 0 hline
  rw [hcomp.deriv, fderiv_lagrangianHessianAngle_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For a symmetric $n \times n$ matrix $M$,
`TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M` equals $(1 + M^2)^{-1}$. -/
theorem matrixPartialDeriv_lagrangianHessianAngle_of_isSymm {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M = (1 + M ^ 2)⁻¹ := by
  rw [matrixPartialDeriv_lagrangianHessianAngle,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
    graphicalLagrangianMetric_eq_one_add_sq hM]

/-- Because `matrixPartialDeriv lagrangianHessianAngle M` is already symmetric, taking `symPart`
returns `(graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹`. -/
@[simp, grind =]
theorem symPart_matrixPartialDeriv_lagrangianHessianAngle (M : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M) =
      (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart M))⁻¹ := by
  rw [matrixPartialDeriv_lagrangianHessianAngle]
  exact TauCeti.PDE.symPart_eq_self_of_isSymm (isSymm_inv_graphicalLagrangianMetric _)

/-- For a symmetric $n \times n$ matrix $M$,
`TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M)` equals
$(1 + M^2)^{-1}$. -/
theorem symPart_matrixPartialDeriv_lagrangianHessianAngle_of_isSymm
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M) =
      (1 + M ^ 2)⁻¹ := by
  rw [symPart_matrixPartialDeriv_lagrangianHessianAngle,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hM,
    graphicalLagrangianMetric_eq_one_add_sq hM]

end MatrixPartialDeriv

end CurvatureFlow
end

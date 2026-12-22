module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hessian Algebra, Hessian–Gradient Inequalities, and $\sigma_2$ Power-Gradient Identities

Matrix-algebraic and differential identities for Hessian matrices, the Frobenius norm, the signed
second elementary symmetric invariant $\sigma_2$, and the regularized power-weighted gradient field
$F_{\beta, \varepsilon}(q) = (\|q\|^2 + \varepsilon)^{\beta/2} q$:

* Symmetry and trace bridge connecting `TauCeti.PDE.euclidHessian`, `TauCeti.hessianOperator`,
  `Δ`, and `TauCeti.PDE.infinityLaplacian` under $C^2$ regularity at a point.
* Trace and Cauchy–Schwarz bounds for `TauCeti.PDE.frobeniusNorm` and
  `NormalizedPLaplace.sigma2Matrix`.
* Exact two-dimensional Hessian–gradient identity and general $n \ge 2$ Hessian–gradient
  inequality for real symmetric matrices and $C^2$ functions.
* Fréchet derivative of `NormalizedPLaplace.powerGradient`, Jacobian matrix of
  $y \mapsto F_{\beta, \varepsilon}(\nabla v(y))$, exact and upper Frobenius norm formulas,
  and the structural $\sigma_2$ identity for $D[(\|\nabla v\|^2 + \varepsilon)^{\beta/2} \nabla v]$.

## Main declarations

* `NormalizedPLaplace.isSymmetric_hessianMatrix`, `NormalizedPLaplace.isHermitian_hessianMatrix`,
  `NormalizedPLaplace.trace_hessianMatrix_eq_trace_hessianOperator`,
  `NormalizedPLaplace.trace_hessianMatrix_eq_laplacian`,
  `NormalizedPLaplace.mulVec_hessianMatrix_gradient`,
  `NormalizedPLaplace.sum_mulVec_hessianMatrix_gradient_mul`.
* `NormalizedPLaplace.frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian`,
  `NormalizedPLaplace.sigma2Matrix_eq_half_frobeniusNorm_sq_sub_trace_sq_of_isHermitian`,
  `NormalizedPLaplace.sum_mulVec_sq_le_frobeniusNorm_sq_mul_norm_sq`,
  `NormalizedPLaplace.abs_inner_mulVec_le_frobeniusNorm_mul_norm_sq`,
  `NormalizedPLaplace.trace_sq_le_dim_mul_frobeniusNorm_sq`.
* `NormalizedPLaplace.sq_mulVec_norm_sq_sub_inner_sq_nonneg`,
  `NormalizedPLaplace.hessian_gradient_eq_fin_two_of_isHermitian`,
  `NormalizedPLaplace.hessian_gradient_ineq_of_isHermitian`,
  `NormalizedPLaplace.hessian_gradient_eq_fin_two`,
  `NormalizedPLaplace.hessian_gradient_ineq_of_three_le`.
* `NormalizedPLaplace.hasFDerivAt_powerGradient`,
  `NormalizedPLaplace.fderiv_powerGradient_apply`,
  `NormalizedPLaplace.jacobianMatrix_powerGradient_gradient`,
  `NormalizedPLaplace.jacobianMatrix_powerGradient_gradient_apply`,
  `NormalizedPLaplace.frobeniusNorm_sq_jacobianMatrix_powerGradient_eq`,
  `NormalizedPLaplace.frobeniusNorm_sq_jacobianMatrix_powerGradient_le`,
  `NormalizedPLaplace.sigma2Matrix_jacobianMatrix_powerGradient_gradient`.

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open PaperLib.Curvilinear InnerProductSpace MeasureTheory Set TauCeti TauCeti.PDE
open TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Laplacian Matrix RealInnerProductSpace

namespace NormalizedPLaplace

/-! ### Section 1: Symmetry, Trace Bridge, and Matrix Cauchy–Schwarz Bounds -/

section HessianBridge

private lemma euclideanSpace_apply_eq_inner {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v i = ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ := by
  simp [EuclideanSpace.inner_single_left]

private lemma hessianMatrix_apply_of_contDiffAt {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    euclidHessian u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [euclidHessian_apply, (hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv]
  rfl

/-- For a function $u$ that is $C^2$ at $x$, its Hessian matrix `TauCeti.PDE.euclidHessian u x` is
symmetric. -/
theorem isSymmetric_hessianMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [hessianMatrix_apply_of_contDiffAt hu, hessianMatrix_apply_of_contDiffAt hu]
  exact hu.isSymmSndFDerivAt (by norm_num) _ _

/-- For a function $u$ that is $C^2$ at $x$, its Hessian matrix `TauCeti.PDE.euclidHessian u x` is
Hermitian. -/
theorem isHermitian_hessianMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymmetric_hessianMatrix hu)

/-- For a function $u$ that is $C^2$ at $x$, the trace of `TauCeti.PDE.euclidHessian u x` equals
the operator trace of `TauCeti.hessianOperator u x`. -/
theorem trace_hessianMatrix_eq_trace_hessianOperator {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (TauCeti.hessianOperator u x).toLinearMap := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, b.toMatrix_hessianOperator_apply,
    hessianMatrix_apply_of_contDiffAt hu]
  simp only [b, EuclideanSpace.basisFun_apply]

/-- For a function $u$ that is $C^2$ at $x$, the trace of `TauCeti.PDE.euclidHessian u x` equals
the Laplacian $\Delta u(x)$. -/
theorem trace_hessianMatrix_eq_laplacian {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).trace = Δ u x := by
  have hf : DifferentiableAt ℝ (fderiv ℝ u) x := (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hf,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, euclidHessian_apply, EuclideanSpace.basisFun_apply]

/-- For a function $u$ that is $C^2$ at $x$, matrix–vector multiplication of
`TauCeti.PDE.euclidHessian u x` with $\nabla u(x)$ computes the coordinates of
`TauCeti.hessianOperator u x (∇ u x)`. -/
theorem mulVec_hessianMatrix_gradient {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ∑ j : Fin n, euclidHessian u x i j * ∇ u x j =
      (TauCeti.hessianOperator u x (∇ u x)) i := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hexp : ∇ u x = ∑ j : Fin n, ∇ u x j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← b.sum_repr (∇ u x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b]
  rw [euclideanSpace_apply_eq_inner]
  conv_rhs => rw [hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, ← euclideanSpace_apply_eq_inner,
    TauCeti.hessianOperator_single_apply hu i j, ← hessianMatrix_apply_of_contDiffAt hu, mul_comm]

/-- For a function $u$ that is $C^2$ at $x$, the quadratic pairing
$\langle D^2 u(x) \nabla u(x), \nabla u(x) \rangle$ equals
`TauCeti.PDE.infinityLaplacian u x`. -/
theorem sum_mulVec_hessianMatrix_gradient_mul {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ∑ i : Fin n, (∑ j : Fin n, euclidHessian u x i j * ∇ u x j) * ∇ u x i =
      infinityLaplacian u x := by
  rw [infinityLaplacian_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_hessianMatrix_gradient hu i, RCLike.inner_apply', conj_trivial, mul_comm]

/-- For a real Hermitian matrix $M$, `frobeniusNorm M ^ 2 = (M * M).trace`. -/
theorem frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    frobeniusNorm M ^ 2 = (M * M).trace := by
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, hM.isSymm.eq]

/-- For a real Hermitian matrix $M$,
$\sigma_2(M) = \frac{1}{2}(|M|_F^2 - (\mathrm{tr}\, M)^2)$. -/
theorem sigma2Matrix_eq_half_frobeniusNorm_sq_sub_trace_sq_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    sigma2Matrix M = (1 / 2 : ℝ) * (frobeniusNorm M ^ 2 - M.trace ^ 2) := by
  rw [sigma2Matrix_eq_half_trace, frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian hM]

private lemma sum_sq_euclideanSpace {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, q j ^ 2 = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Matrix–vector Frobenius Cauchy–Schwarz bound:
$\sum_i (\sum_j M_{ij} q_j)^2 \le |M|_F^2 \|q\|^2$. -/
theorem sum_mulVec_sq_le_frobeniusNorm_sq_mul_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (∑ j : Fin n, M i j * q j) ^ 2 ≤ frobeniusNorm M ^ 2 * ‖q‖ ^ 2 := by
  have hrow : ∀ i : Fin n, (∑ j : Fin n, M i j * q j) ^ 2 ≤
      (∑ j : Fin n, M i j ^ 2) * ‖q‖ ^ 2 := fun i ↦ by
    rw [← sum_sq_euclideanSpace q]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ q j)
  calc ∑ i : Fin n, (∑ j : Fin n, M i j * q j) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, M i j ^ 2) * ‖q‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = frobeniusNorm M ^ 2 * ‖q‖ ^ 2 := by
        rw [← Finset.sum_mul, ← frobeniusNorm_sq]

/-- Cauchy–Schwarz bound for the quadratic form:
$|\langle M q, q \rangle| \le |M|_F \|q\|^2$. -/
theorem abs_inner_mulVec_le_frobeniusNorm_mul_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    |∑ i : Fin n, (∑ j : Fin n, M i j * q j) * q i| ≤ frobeniusNorm M * ‖q‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ ∑ j : Fin n, M i j * q j) (fun i ↦ q i)
  rw [sum_sq_euclideanSpace q] at hcs
  have hsq : (∑ i : Fin n, (∑ j : Fin n, M i j * q j) * q i) ^ 2 ≤
      (frobeniusNorm M * ‖q‖ ^ 2) ^ 2 := by
    calc (∑ i : Fin n, (∑ j : Fin n, M i j * q j) * q i) ^ 2
        ≤ (∑ i : Fin n, (∑ j : Fin n, M i j * q j) ^ 2) * ‖q‖ ^ 2 := hcs
      _ ≤ (frobeniusNorm M ^ 2 * ‖q‖ ^ 2) * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (sum_mulVec_sq_le_frobeniusNorm_sq_mul_norm_sq M q)
            (sq_nonneg _)
      _ = (frobeniusNorm M * ‖q‖ ^ 2) ^ 2 := by ring
  have hnn : 0 ≤ frobeniusNorm M * ‖q‖ ^ 2 := mul_nonneg (frobeniusNorm_nonneg M) (sq_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hnn)

/-- Trace–Frobenius Cauchy–Schwarz inequality: $(\mathrm{tr}\, M)^2 \le n |M|_F^2$. -/
theorem trace_sq_le_dim_mul_frobeniusNorm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.trace ^ 2 ≤ (n : ℝ) * frobeniusNorm M ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ M i i)
  have h1 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
  have htr : ∑ i : Fin n, (1 : ℝ) * M i i = M.trace := by simp [Matrix.trace]
  have hdiag : ∑ i : Fin n, M i i ^ 2 ≤ frobeniusNorm M ^ 2 := by
    rw [frobeniusNorm_sq]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i j)) (Finset.mem_univ i)
  rw [htr, h1] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg n))

end HessianBridge

/-! ### Section 2: Two-Dimensional Identity and $n$-Dimensional Hessian–Gradient Inequality -/

section HessianGradientIneq

/-- Cauchy–Schwarz nonnegativity $|A q|^2 \|q\|^2 - \langle A q, q \rangle^2 \ge 0$ for every
real square matrix $A$ and vector $q \in \mathbb{R}^n$. -/
theorem sq_mulVec_norm_sq_sub_inner_sq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2) * ‖q‖ ^ 2 -
      (∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ ∑ j : Fin n, A i j * q j) (fun i ↦ q i)
  rw [sum_sq_euclideanSpace q] at hcs
  linarith

/-- Two-dimensional algebraic Hessian–gradient identity for any real symmetric $2 \times 2$
matrix $A$ and vector $q \in \mathbb{R}^2$. -/
theorem hessian_gradient_eq_fin_two_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (q : EuclideanSpace ℝ (Fin 2)) :
    (frobeniusNorm A ^ 2 - A.trace ^ 2) * ‖q‖ ^ 2 =
      2 * (∑ i : Fin 2, (∑ j : Fin 2, A i j * q j) ^ 2) -
        2 * (∑ i : Fin 2, (∑ j : Fin 2, A i j * q j) * q i) * A.trace := by
  have hsym : A 1 0 = A 0 1 := hA.isSymm.apply 0 1
  rw [← sum_sq_euclideanSpace q, frobeniusNorm_sq, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, hsym]
  ring

/-- General $n \ge 2$ Hessian–gradient inequality for any real symmetric $n \times n$ matrix $A$
and vector $q \in \mathbb{R}^n$, proved via orthonormal basis extension along $q / \|q\|$ and
Cauchy–Schwarz on the orthogonal $(n - 1) \times (n - 1)$ block. -/
theorem hessian_gradient_ineq_of_isHermitian {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (q : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) / ((n : ℝ) - 1) * (∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2) * ‖q‖ ^ 2 -
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * A.trace ^ 2 * ‖q‖ ^ 4 -
        2 / ((n : ℝ) - 1) * (∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i) *
          A.trace * ‖q‖ ^ 2 +
        ((n : ℝ) - 2) / ((n : ℝ) - 1) *
          ((∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2) * ‖q‖ ^ 2 -
            (∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i) ^ 2) ≤
      (frobeniusNorm A ^ 2 - A.trace ^ 2) * ‖q‖ ^ 4 := by
  by_cases hq : q = 0
  · subst hq
    simp
  · have hn0 : 0 < n := by omega
    let i₀ : Fin n := ⟨0, hn0⟩
    have hqn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let e₀ : EuclideanSpace ℝ (Fin n) := ‖q‖⁻¹ • q
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn_pos.le),
        inv_mul_cancel₀ hqn_pos.ne']
    let s : Set (Fin n) := {i₀}
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then e₀ else 0
    have hw : Orthonormal ℝ (s.domRestrict w) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi : (i : Fin n) = i₀ := Set.mem_singleton_iff.mp i.property
        simp [w, hi, he₀_norm]
      · have hi : (i : Fin n) = i₀ := Set.mem_singleton_iff.mp i.property
        have hj : (j : Fin n) = i₀ := Set.mem_singleton_iff.mp j.property
        exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp
    obtain ⟨b, hb0⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
    have hbi₀ : b i₀ = e₀ := by
      simpa [w] using hb0 i₀ (Set.mem_singleton i₀)
    have hq_eq : q = ‖q‖ • b i₀ := by
      rw [hbi₀]
      simp [e₀, smul_smul, mul_inv_cancel₀ hqn_pos.ne']
    let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A.toEuclideanLin
    let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis T
    have hB_herm : B.IsHermitian :=
      (LinearMap.isHermitian_toMatrix_iff b).mpr (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    have hB_symm : ∀ i j : Fin n, B j i = B i j := hB_herm.isSymm.apply
    let std := EuclideanSpace.basisFun (Fin n) ℝ
    have hA_mat : LinearMap.toMatrix std.toBasis std.toBasis T = A := by
      ext i j
      simp only [LinearMap.toMatrix_apply, std, EuclideanSpace.basisFun_toBasis,
        PiLp.basisFun_repr, PiLp.basisFun_apply, T, Matrix.toLpLin_apply, PiLp.ofLp_single]
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have hB_trace : B.trace = A.trace := by
      rw [← LinearMap.trace_eq_matrix_trace ℝ b.toBasis T,
        LinearMap.trace_eq_matrix_trace ℝ std.toBasis T, hA_mat]
    have hB_frob : frobeniusNorm B ^ 2 = frobeniusNorm A ^ 2 := by
      rw [frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian hB_herm,
        frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian hA,
        ← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis T T,
        ← LinearMap.trace_eq_matrix_trace ℝ b.toBasis (T ∘ₗ T),
        LinearMap.trace_eq_matrix_trace ℝ std.toBasis (T ∘ₗ T),
        LinearMap.toMatrix_comp std.toBasis std.toBasis std.toBasis T T, hA_mat]
    have hB_entry : ∀ i j : Fin n, B i j = ⟪b i, T (b j)⟫_ℝ := fun i j ↦ by
      simp [B, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    have hTq_sq : ∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2 =
        ‖q‖ ^ 2 * ∑ i : Fin n, B i i₀ ^ 2 := by
      have hvec : ∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2 = ‖T q‖ ^ 2 := by
        rw [← sum_sq_euclideanSpace (T q)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      conv_lhs => rw [hvec, hq_eq, map_smul, norm_smul, Real.norm_of_nonneg hqn_pos.le, mul_pow]
      congr 1
      rw [← b.sum_sq_inner_left (T (b i₀))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB_entry i i₀, real_inner_comm]
    have hTq_inner : ∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i = ‖q‖ ^ 2 * B i₀ i₀ := by
      have hvec : ∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i = ⟪T q, q⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      conv_lhs =>
        rw [hvec, hq_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
      rw [hB_entry i₀ i₀, real_inner_comm]
      ring
    let s' : Finset (Fin n) := Finset.univ.erase i₀
    have hs'_card : (s'.card : ℝ) = (n : ℝ) - 1 := by
      have hc : s'.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hT_split : A.trace = B i₀ i₀ + ∑ i ∈ s', B i i := by
      rw [← hB_trace, Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ B i i) (Finset.mem_univ i₀)]
    have hcol_split : ∑ i : Fin n, B i i₀ ^ 2 = B i₀ i₀ ^ 2 + ∑ i ∈ s', B i i₀ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ B i i₀ ^ 2) (Finset.mem_univ i₀)]
    have hfrob_split : frobeniusNorm A ^ 2 =
        B i₀ i₀ ^ 2 + 2 * (∑ i ∈ s', B i i₀ ^ 2) + ∑ i ∈ s', ∑ j ∈ s', B i j ^ 2 := by
      rw [← hB_frob, frobeniusNorm_sq,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin n, B i j ^ 2) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ B i₀ j ^ 2) (Finset.mem_univ i₀)]
      have hrow_split : ∀ i ∈ s', ∑ j : Fin n, B i j ^ 2 = B i i₀ ^ 2 + ∑ j ∈ s', B i j ^ 2 :=
        fun i _ ↦ (Finset.add_sum_erase Finset.univ (fun j ↦ B i j ^ 2) (Finset.mem_univ i₀)).symm
      rw [Finset.sum_congr rfl hrow_split, Finset.sum_add_distrib]
      have hrow0 : ∑ j ∈ s', B i₀ j ^ 2 = ∑ i ∈ s', B i i₀ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hB_symm j i₀]
      rw [hrow0]
      ring
    let a : ℝ := B i₀ i₀
    let S₁ : ℝ := ∑ i ∈ s', B i i₀ ^ 2
    let T' : ℝ := ∑ i ∈ s', B i i
    let F' : ℝ := ∑ i ∈ s', ∑ j ∈ s', B i j ^ 2
    have hcs_block : T' ^ 2 ≤ ((n : ℝ) - 1) * F' := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s' (fun _ ↦ (1 : ℝ)) (fun i ↦ B i i)
      have h1 : ∑ _i ∈ s', (1 : ℝ) ^ 2 = (n : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, hs'_card]
      have hdiag : ∑ i ∈ s', B i i ^ 2 ≤ F' := Finset.sum_le_sum fun i hi ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (B i j)) hi
      have hT'_eq : ∑ i ∈ s', (1 : ℝ) * B i i = T' := by simp [T']
      rw [h1, hT'_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith))
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hdiff_id : (frobeniusNorm A ^ 2 - A.trace ^ 2) * ‖q‖ ^ 4 -
        ((n : ℝ) / ((n : ℝ) - 1) * (∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2) * ‖q‖ ^ 2 -
          ((n : ℝ) - 2) / ((n : ℝ) - 1) * A.trace ^ 2 * ‖q‖ ^ 4 -
          2 / ((n : ℝ) - 1) * (∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i) *
            A.trace * ‖q‖ ^ 2 +
          ((n : ℝ) - 2) / ((n : ℝ) - 1) *
            ((∑ i : Fin n, (∑ j : Fin n, A i j * q j) ^ 2) * ‖q‖ ^ 2 -
              (∑ i : Fin n, (∑ j : Fin n, A i j * q j) * q i) ^ 2)) =
        ‖q‖ ^ 4 * (((n : ℝ) - 1) * F' - T' ^ 2) / ((n : ℝ) - 1) := by
      rw [hfrob_split, hT_split, hTq_sq, hcol_split, hTq_inner]
      change (a ^ 2 + 2 * S₁ + F' - (a + T') ^ 2) * ‖q‖ ^ 4 -
          ((n : ℝ) / ((n : ℝ) - 1) * (‖q‖ ^ 2 * (a ^ 2 + S₁)) * ‖q‖ ^ 2 -
            ((n : ℝ) - 2) / ((n : ℝ) - 1) * (a + T') ^ 2 * ‖q‖ ^ 4 -
            2 / ((n : ℝ) - 1) * (‖q‖ ^ 2 * a) * (a + T') * ‖q‖ ^ 2 +
            ((n : ℝ) - 2) / ((n : ℝ) - 1) *
              (‖q‖ ^ 2 * (a ^ 2 + S₁) * ‖q‖ ^ 2 - (‖q‖ ^ 2 * a) ^ 2)) =
          ‖q‖ ^ 4 * (((n : ℝ) - 1) * F' - T' ^ 2) / ((n : ℝ) - 1)
      field_simp [hn1_pos.ne']
      ring
    have hnonneg : 0 ≤ ‖q‖ ^ 4 * (((n : ℝ) - 1) * F' - T' ^ 2) / ((n : ℝ) - 1) :=
      div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) 4) (sub_nonneg.mpr hcs_block))
        hn1_pos.le
    linarith [hdiff_id, hnonneg]

/-- Two-dimensional $C^2$ specialization of the Hessian–gradient identity:
$(|D^2 v|_F^2 - (\Delta v)^2) \|\nabla v\|^2 =
  2 |D^2 v \nabla v|^2 - 2 \Delta_\infty v \Delta v$. -/
theorem hessian_gradient_eq_fin_two {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) :
    (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) * ‖∇ v x‖ ^ 2 =
      2 * (∑ i : Fin 2, (∑ j : Fin 2, euclidHessian v x i j * ∇ v x j) ^ 2) -
        2 * infinityLaplacian v x * Δ v x := by
  have h := hessian_gradient_eq_fin_two_of_isHermitian (isHermitian_hessianMatrix hv) (∇ v x)
  rw [trace_hessianMatrix_eq_laplacian hv, sum_mulVec_hessianMatrix_gradient_mul hv] at h
  exact h

/-- Higher-dimensional ($n \ge 3$) $C^2$ specialization of the Hessian–gradient inequality
relating $|D^2 v|_F^2 - (\Delta v)^2$, $|D^2 v \nabla v|^2$, and $\Delta_\infty v \Delta v$. -/
theorem hessian_gradient_ineq_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    (n : ℝ) / ((n : ℝ) - 1) *
          (∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) * ‖∇ v x‖ ^ 2 -
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * (Δ v x) ^ 2 * ‖∇ v x‖ ^ 4 -
        2 / ((n : ℝ) - 1) * infinityLaplacian v x * Δ v x * ‖∇ v x‖ ^ 2 +
        ((n : ℝ) - 2) / ((n : ℝ) - 1) *
          ((∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) * ‖∇ v x‖ ^ 2 -
            infinityLaplacian v x ^ 2) ≤
      (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) * ‖∇ v x‖ ^ 4 := by
  have h := hessian_gradient_ineq_of_isHermitian (by omega : 2 ≤ n)
    (isHermitian_hessianMatrix hv) (∇ v x)
  rw [trace_hessianMatrix_eq_laplacian hv, sum_mulVec_hessianMatrix_gradient_mul hv] at h
  exact h

end HessianGradientIneq

/-! ### Section 3: Power-Gradient Derivative, Jacobian, Frobenius Bound, and $\sigma_2$ Identity -/

section PowerGradientCalculus

/-- Fréchet derivative of $q \mapsto (\|q\|^2 + \varepsilon)^{\beta/2} q$ for $\varepsilon > 0$:
$h \mapsto (\|q\|^2 + \varepsilon)^{\beta/2} h +
  \beta (\|q\|^2 + \varepsilon)^{\beta/2 - 1} \langle q, h \rangle q$. -/
theorem hasFDerivAt_powerGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (q : E) :
    HasFDerivAt (powerGradient (E := E) β ε)
      ((‖q‖ ^ 2 + ε) ^ (β / 2) • ContinuousLinearMap.id ℝ E +
        (β * (‖q‖ ^ 2 + ε) ^ (β / 2 - 1)) • (innerSL ℝ q).smulRight q) q := by
  have hfun : powerGradient (E := E) β ε = fun y : E ↦ (‖y‖ ^ 2 + ε) ^ (β / 2) • y :=
    funext (powerGradient_def β ε)
  rw [hfun]
  have hr : 0 < ‖q‖ ^ 2 + ε := by positivity
  have hbase : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε) (2 • innerSL ℝ q) q :=
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt.add_const ε
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (β / 2)) ((β / 2) * (‖q‖ ^ 2 + ε) ^ (β / 2 - 1))
      (‖q‖ ^ 2 + ε) :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hwt : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2 + ε) ^ (β / 2))
      ((β * (‖q‖ ^ 2 + ε) ^ (β / 2 - 1)) • innerSL ℝ q) q := by
    refine (hrpow.comp_hasFDerivAt q hbase).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    ring
  refine (hwt.smul (hasFDerivAt_id q)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

/-- Pointwise evaluation of the Fréchet derivative of `NormalizedPLaplace.powerGradient β ε` for
$\varepsilon > 0$. -/
theorem fderiv_powerGradient_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (q h : E) :
    fderiv ℝ (powerGradient (E := E) β ε) q h =
      (‖q‖ ^ 2 + ε) ^ (β / 2) • h +
        (β * (‖q‖ ^ 2 + ε) ^ (β / 2 - 1) * ⟪q, h⟫_ℝ) • q := by
  rw [(hasFDerivAt_powerGradient (E := E) β hε q).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc]

/-- Entrywise Jacobian formula for $y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2}
\nabla v(y)$ at a $C^2$ point $x$ when $\varepsilon > 0$. -/
theorem jacobianMatrix_powerGradient_gradient_apply {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) (i j : Fin n) :
    jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x i j =
      (‖∇ v x‖ ^ 2 + ε) ^ (β / 2) * euclidHessian v x i j +
        β * (‖∇ v x‖ ^ 2 + ε) ^ (β / 2 - 1) *
          (∇ v x i * ∑ k : Fin n, euclidHessian v x j k * ∇ v x k) := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ powerGradient β ε (∇ v y)
  have hcomp : HasFDerivAt F
      ((fderiv ℝ (powerGradient (E := EuclideanSpace ℝ (Fin n)) β ε) (∇ v x)).comp
        (TauCeti.hessianOperator v x)) x :=
    (hasFDerivAt_powerGradient β hε (∇ v x)).fderiv ▸
      (hasFDerivAt_powerGradient β hε (∇ v x)).comp x hv.hasFDerivAt_gradient
  have hproj : (fun y ↦ F y i) = (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ F := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  have hcoord : HasFDerivAt (fun y ↦ F y i)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        ((fderiv ℝ (powerGradient (E := EuclideanSpace ℝ (Fin n)) β ε) (∇ v x)).comp
          (TauCeti.hessianOperator v x))) x :=
    hproj ▸ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x hcomp
  rw [jacobianMatrix_apply, partialDeriv_eq_fderiv, hcoord.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul,
    fderiv_powerGradient_apply β hε, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hw_i : TauCeti.hessianOperator v x (EuclideanSpace.single j 1) i =
      euclidHessian v x i j := by
    rw [TauCeti.hessianOperator_single_apply hv i j, ← hessianMatrix_apply_of_contDiffAt hv]
  have hw_k : ∀ k : Fin n, TauCeti.hessianOperator v x (EuclideanSpace.single j 1) k =
      euclidHessian v x j k := fun k ↦ by
    rw [TauCeti.hessianOperator_single_apply hv k j, ← hessianMatrix_apply_of_contDiffAt hv]
    exact (isSymmetric_hessianMatrix hv).apply j k
  have hinner : ⟪∇ v x, TauCeti.hessianOperator v x (EuclideanSpace.single j 1)⟫_ℝ =
      ∑ k : Fin n, euclidHessian v x j k * ∇ v x k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply', conj_trivial, hw_k k, mul_comm]
  rw [hw_i, hinner]
  ring

/-- Matrix formula for the Jacobian of $y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2}
\nabla v(y)$ at a $C^2$ point $x$ when $\varepsilon > 0$. -/
theorem jacobianMatrix_powerGradient_gradient {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x =
      (‖∇ v x‖ ^ 2 + ε) ^ (β / 2) • euclidHessian v x +
        (β * (‖∇ v x‖ ^ 2 + ε) ^ (β / 2 - 1)) •
          Matrix.vecMulVec (∇ v x).ofLp (euclidHessian v x *ᵥ (∇ v x).ofLp) := by
  ext i j
  rw [jacobianMatrix_powerGradient_gradient_apply β hε hv i j]
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc]

/-- Exact squared Frobenius norm identity for the Jacobian of
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ at a $C^2$ point $x$ when
$\varepsilon > 0$. -/
theorem frobeniusNorm_sq_jacobianMatrix_powerGradient_eq {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 =
      (‖∇ v x‖ ^ 2 + ε) ^ β *
        (frobeniusNorm (euclidHessian v x) ^ 2 +
          2 * β * (∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) /
            (‖∇ v x‖ ^ 2 + ε) +
          β ^ 2 *
            ((∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2) *
              ‖∇ v x‖ ^ 2) /
            (‖∇ v x‖ ^ 2 + ε) ^ 2) := by
  let q : EuclideanSpace ℝ (Fin n) := ∇ v x
  let H : Matrix (Fin n) (Fin n) ℝ := euclidHessian v x
  let r : ℝ := ‖q‖ ^ 2 + ε
  have hr : 0 < r := by positivity
  have hrpow_sq : (r ^ (β / 2)) ^ 2 = r ^ β := by
    rw [← Real.rpow_natCast (r ^ (β / 2)) 2, ← Real.rpow_mul hr.le]
    ring_nf
  have hrpow_sub : r ^ (β / 2 - 1) = r ^ (β / 2) / r := by
    rw [Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  let w : Fin n → ℝ := fun j ↦ ∑ k : Fin n, H j k * q k
  have hsym : ∀ i j : Fin n, H i j = H j i := fun i j ↦ (isSymmetric_hessianMatrix hv).apply j i
  have hentry : ∀ i j : Fin n,
      jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x i j ^ 2 =
        (r ^ (β / 2)) ^ 2 * (H i j + β / r * q i * w j) ^ 2 := fun i j ↦ by
    rw [jacobianMatrix_powerGradient_gradient_apply β hε hv i j]
    change (r ^ (β / 2) * H i j + β * r ^ (β / 2 - 1) * (q i * w j)) ^ 2 = _
    rw [hrpow_sub]
    ring
  rw [frobeniusNorm_sq]
  simp_rw [hentry, ← Finset.mul_sum, hrpow_sq]
  congr 1
  have hexpand : ∀ i j : Fin n, (H i j + β / r * q i * w j) ^ 2 =
      H i j ^ 2 + 2 * (β / r) * (H i j * q i * w j) +
        (β / r) ^ 2 * (q i ^ 2 * w j ^ 2) := fun i j ↦ by ring
  have hcross : ∑ i : Fin n, ∑ j : Fin n, H i j * q i * w j = ∑ j : Fin n, w j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have hrow : ∑ i : Fin n, H i j * q i = w j :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
    rw [hrow, sq]
  have hnorm_w : ∑ i : Fin n, ∑ j : Fin n, q i ^ 2 * w j ^ 2 =
      ‖q‖ ^ 2 * ∑ j : Fin n, w j ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, q i ^ 2 * w j ^ 2
        = ∑ i : Fin n, q i ^ 2 * ∑ j : Fin n, w j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin n, q i ^ 2) * ∑ j : Fin n, w j ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ‖q‖ ^ 2 * ∑ j : Fin n, w j ^ 2 := by rw [sum_sq_euclideanSpace q]
  have hpull : ∀ (c : ℝ) (f : Fin n → Fin n → ℝ),
      ∑ i : Fin n, ∑ j : Fin n, c * f i j = c * ∑ i : Fin n, ∑ j : Fin n, f i j :=
    fun c f ↦ by simp_rw [← Finset.mul_sum]
  simp_rw [hexpand, Finset.sum_add_distrib]
  rw [hpull (2 * (β / r)) (fun i j ↦ H i j * q i * w j),
    hpull ((β / r) ^ 2) (fun i j ↦ q i ^ 2 * w j ^ 2), hcross, hnorm_w, ← frobeniusNorm_sq H]
  change frobeniusNorm H ^ 2 + 2 * (β / r) * ∑ j : Fin n, w j ^ 2 +
      (β / r) ^ 2 * (‖q‖ ^ 2 * ∑ j : Fin n, w j ^ 2) =
    frobeniusNorm H ^ 2 + 2 * β * (∑ j : Fin n, w j ^ 2) / r +
      β ^ 2 * ((∑ j : Fin n, w j ^ 2) * ‖q‖ ^ 2) / r ^ 2
  field_simp [hr.ne']

/-- Upper Frobenius norm bound for the Jacobian of
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ at a $C^2$ point $x$ when
$\varepsilon > 0$. -/
theorem frobeniusNorm_sq_jacobianMatrix_powerGradient_le {n : ℕ} (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 ≤
      (1 + |β|) ^ 2 * (‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2 := by
  rw [frobeniusNorm_sq_jacobianMatrix_powerGradient_eq β hε hv]
  let q : EuclideanSpace ℝ (Fin n) := ∇ v x
  let H : Matrix (Fin n) (Fin n) ℝ := euclidHessian v x
  let r : ℝ := ‖q‖ ^ 2 + ε
  let S : ℝ := ∑ i : Fin n, (∑ j : Fin n, H i j * q j) ^ 2
  have hr : 0 < r := by positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le : S ≤ frobeniusNorm H ^ 2 * ‖q‖ ^ 2 :=
    sum_mulVec_sq_le_frobeniusNorm_sq_mul_norm_sq H q
  have hqr : ‖q‖ ^ 2 ≤ r := le_add_of_nonneg_right hε.le
  have hdiv_le : S / r ≤ frobeniusNorm H ^ 2 := by
    rw [div_le_iff₀ hr]
    calc S ≤ frobeniusNorm H ^ 2 * ‖q‖ ^ 2 := hS_le
      _ ≤ frobeniusNorm H ^ 2 * r :=
          mul_le_mul_of_nonneg_left hqr (sq_nonneg (frobeniusNorm H))
  have hdiv2_le : S * ‖q‖ ^ 2 / r ^ 2 ≤ frobeniusNorm H ^ 2 := by
    rw [div_le_iff₀ (pow_pos hr 2)]
    calc S * ‖q‖ ^ 2 ≤ (frobeniusNorm H ^ 2 * ‖q‖ ^ 2) * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hS_le (sq_nonneg _)
      _ ≤ (frobeniusNorm H ^ 2 * r) * r :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqr (sq_nonneg (frobeniusNorm H))) hqr
            (sq_nonneg _) (mul_nonneg (sq_nonneg (frobeniusNorm H)) hr.le)
      _ = frobeniusNorm H ^ 2 * r ^ 2 := by ring
  have h1 : 2 * β * S / r ≤ 2 * |β| * frobeniusNorm H ^ 2 := by
    calc 2 * β * S / r = 2 * β * (S / r) := by ring
      _ ≤ 2 * |β| * (S / r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self β) zero_le_two)
            (div_nonneg hS_nn hr.le)
      _ ≤ 2 * |β| * frobeniusNorm H ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  have h2 : β ^ 2 * (S * ‖q‖ ^ 2) / r ^ 2 ≤ |β| ^ 2 * frobeniusNorm H ^ 2 := by
    rw [← sq_abs β, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv2_le (sq_nonneg _)
  have hsum : frobeniusNorm H ^ 2 + 2 * β * S / r + β ^ 2 * (S * ‖q‖ ^ 2) / r ^ 2 ≤
      (1 + |β|) ^ 2 * frobeniusNorm H ^ 2 := by
    linarith [show (1 + |β|) ^ 2 * frobeniusNorm H ^ 2 =
      frobeniusNorm H ^ 2 + 2 * |β| * frobeniusNorm H ^ 2 + |β| ^ 2 * frobeniusNorm H ^ 2
      by ring]
  calc r ^ β * (frobeniusNorm H ^ 2 + 2 * β * S / r + β ^ 2 * (S * ‖q‖ ^ 2) / r ^ 2)
      ≤ r ^ β * ((1 + |β|) ^ 2 * frobeniusNorm H ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr.le β)
    _ = (1 + |β|) ^ 2 * r ^ β * frobeniusNorm H ^ 2 := by ring

/-- Structural $\sigma_2$ identity for the Jacobian of
$y \mapsto (\|\nabla v(y)\|^2 + \varepsilon)^{\beta/2} \nabla v(y)$ at a $C^2$ point $x$ when
$\varepsilon > 0$. -/
theorem sigma2Matrix_jacobianMatrix_powerGradient_gradient {n : ℕ} (β : ℝ) {ε : ℝ}
    (hε : 0 < ε) {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) =
      (1 / 2 : ℝ) * (‖∇ v x‖ ^ 2 + ε) ^ β *
          (frobeniusNorm (euclidHessian v x) ^ 2 - (Δ v x) ^ 2) +
        β * (‖∇ v x‖ ^ 2 + ε) ^ (β - 1) *
          (∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2 -
            Δ v x * infinityLaplacian v x) := by
  let q : EuclideanSpace ℝ (Fin n) := ∇ v x
  let H : Matrix (Fin n) (Fin n) ℝ := euclidHessian v x
  let r : ℝ := ‖q‖ ^ 2 + ε
  let M : Matrix (Fin n) (Fin n) ℝ := jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x
  let w : Fin n → ℝ := fun j ↦ ∑ k : Fin n, H j k * q k
  have hr : 0 < r := by positivity
  have hrpow_sq : (r ^ (β / 2)) ^ 2 = r ^ β := by
    rw [← Real.rpow_natCast (r ^ (β / 2)) 2, ← Real.rpow_mul hr.le]
    ring_nf
  have hrpow_sub : r ^ (β / 2 - 1) = r ^ (β / 2) / r := by
    rw [Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  have hrpow_sub1 : r ^ (β - 1) = r ^ β / r := by
    rw [Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  have hsym : ∀ i j : Fin n, H i j = H j i := fun i j ↦ (isSymmetric_hessianMatrix hv).apply j i
  have hentry : ∀ i j : Fin n, M i j = r ^ (β / 2) * (H i j + β / r * q i * w j) := by
    intro i j
    rw [show M i j = jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x i j from rfl,
      jacobianMatrix_powerGradient_gradient_apply β hε hv i j]
    change r ^ (β / 2) * H i j + β * r ^ (β / 2 - 1) * (q i * w j) = _
    rw [hrpow_sub]
    ring
  have hL : ∑ i : Fin n, q i * w i = infinityLaplacian v x := by
    rw [← sum_mulVec_hessianMatrix_gradient_mul hv]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hT : H.trace = Δ v x := trace_hessianMatrix_eq_laplacian hv
  have hFrob : ∑ i : Fin n, ∑ j : Fin n, H i j * H j i = frobeniusNorm H ^ 2 := by
    have htr : ∑ i : Fin n, ∑ j : Fin n, H i j * H j i = (H * H).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htr, ← frobeniusNorm_sq_eq_trace_mul_self_of_isHermitian (isHermitian_hessianMatrix hv)]
  have hM_tr : M.trace = r ^ (β / 2) * (Δ v x + β / r * infinityLaplacian v x) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hentry, ← Finset.mul_sum, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hL]
    rw [← hT, Matrix.trace]
    rfl
  have hM2_tr : (M * M).trace = r ^ β *
      (frobeniusNorm H ^ 2 + 2 * (β / r) * ∑ i : Fin n, w i ^ 2 +
        (β / r) ^ 2 * infinityLaplacian v x ^ 2) := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hentry]
    have hprod : ∀ i j : Fin n,
        (r ^ (β / 2) * (H i j + β / r * q i * w j)) *
          (r ^ (β / 2) * (H j i + β / r * q j * w i)) =
          (r ^ (β / 2)) ^ 2 *
            (H i j * H j i + (β / r) * (H i j * q j * w i) + (β / r) * (H j i * q i * w j) +
              (β / r) ^ 2 * ((q i * w i) * (q j * w j))) := fun i j ↦ by ring
    simp_rw [hprod, ← Finset.mul_sum, hrpow_sq]
    congr 1
    have hterm1 : ∑ i : Fin n, ∑ j : Fin n, H i j * q j * w i = ∑ i : Fin n, w i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← sq]
    have hterm2 : ∑ i : Fin n, ∑ j : Fin n, H j i * q i * w j = ∑ j : Fin n, w j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← sq]
    have hterm3 : ∑ i : Fin n, ∑ j : Fin n, (q i * w i) * (q j * w j) =
        infinityLaplacian v x ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (q i * w i) * (q j * w j)
          = ∑ i : Fin n, (q i * w i) * ∑ j : Fin n, (q j * w j) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i : Fin n, q i * w i) * ∑ j : Fin n, q j * w j := (Finset.sum_mul _ _ _).symm
        _ = infinityLaplacian v x ^ 2 := by rw [hL, sq]
    have hpull : ∀ (c : ℝ) (f : Fin n → Fin n → ℝ),
        ∑ i : Fin n, ∑ j : Fin n, c * f i j = c * ∑ i : Fin n, ∑ j : Fin n, f i j :=
      fun c f ↦ by simp_rw [← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    rw [hpull (β / r) (fun i j ↦ H i j * q j * w i),
      hpull (β / r) (fun i j ↦ H j i * q i * w j),
      hpull ((β / r) ^ 2) (fun i j ↦ (q i * w i) * (q j * w j)),
      hFrob, hterm1, hterm2, hterm3]
    ring
  rw [sigma2Matrix_eq_half_trace M, hM2_tr, hM_tr, mul_pow, hrpow_sq, hrpow_sub1]
  change (1 / 2 : ℝ) * (r ^ β * (frobeniusNorm H ^ 2 + 2 * (β / r) * ∑ i : Fin n, w i ^ 2 +
      (β / r) ^ 2 * infinityLaplacian v x ^ 2) -
      r ^ β * (Δ v x + β / r * infinityLaplacian v x) ^ 2) =
    (1 / 2 : ℝ) * r ^ β * (frobeniusNorm H ^ 2 - (Δ v x) ^ 2) +
      β * (r ^ β / r) * (∑ i : Fin n, w i ^ 2 - Δ v x * infinityLaplacian v x)
  field_simp [hr.ne']
  ring

end PowerGradientCalculus

end NormalizedPLaplace

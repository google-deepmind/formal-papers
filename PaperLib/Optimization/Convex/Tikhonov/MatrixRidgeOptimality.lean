module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Convex.Tikhonov.MatrixRidge
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Fréchet Derivatives and Global Optimality for Column-Weighted Matrix Ridge Regression

This module establishes $C^\infty$ smoothness, the exact Frobenius Fréchet derivative (bridging
`TauCeti`'s scoped Frobenius inner product with `Matrix.module` via
`PaperLib.Optimization.frobeniusDualCLM`), first-order stationarity equivalence, the exact
quadratic excess identity, global optimality and uniqueness of
`PaperLib.Optimization.weightedRidgeSol` (and unconditional global optimality of the Moore--Penrose
pseudoinverse estimator `PaperLib.Optimization.weightedRidgePinvSol` even for singular normal
matrices), together with private concrete $2 \times 2$ positive and non-optimal witnesses.

## Main definitions

- `PaperLib.Optimization.weightedRidgePinvSol`: Moore--Penrose pseudoinverse matrix ridge
  estimator $W_d^+ = Y X^\top (X X^\top + \mathrm{diag}(d))^+$.
- `PaperLib.Optimization.frobeniusDualCLM`: continuous linear functional
  $H \mapsto \langle G, H \rangle_{\mathbb{R}}$ on `Matrix m n ℝ` with the Frobenius norm.

## Main results

- `PaperLib.Optimization.weightedRidgePinvSol_def`,
  `PaperLib.Optimization.weightedRidgePinvSol_eq_weightedRidgeSol`,
  `PaperLib.Optimization.frobeniusDualCLM_def`, `PaperLib.Optimization.frobeniusDualCLM_apply`:
  defining equations, inner-product evaluation, and agreement with `weightedRidgeSol` when the
  normal matrix is invertible.
- `PaperLib.Optimization.frobenius_real_inner_mul_left`,
  `PaperLib.Optimization.frobenius_real_inner_mul_right`,
  `PaperLib.Optimization.weightedRidgeObj_add_eq`: Frobenius adjoint identities and exact
  quadratic increment identity for `PaperLib.Optimization.weightedRidgeObj`.
- `PaperLib.Optimization.contDiff_weightedRidgeObj`,
  `PaperLib.Optimization.hasFDerivAt_weightedRidgeObj`,
  `PaperLib.Optimization.fderiv_weightedRidgeObj_apply`,
  `PaperLib.Optimization.weightedRidgeGrad_eq_zero_iff`,
  `PaperLib.Optimization.weightedRidgeObj_sub_eq_of_normal_eq`: $C^k$ smoothness, exact Fréchet
  differentiability, first-order stationarity equivalence, and quadratic excess identity.
- `PaperLib.Optimization.weightedRidgeSol_mul_normal`,
  `PaperLib.Optimization.weightedRidgeObj_ge_weightedRidgeSol`,
  `PaperLib.Optimization.isMinOn_weightedRidgeSol`,
  `PaperLib.Optimization.eq_weightedRidgeSol_of_weightedRidgeObj_eq`: global optimality and
  uniqueness of `PaperLib.Optimization.weightedRidgeSol`.
- `PaperLib.Optimization.weightedRidgePinvSol_mul_normal`,
  `PaperLib.Optimization.weightedRidgeObj_ge_weightedRidgePinvSol`,
  `PaperLib.Optimization.isMinOn_weightedRidgePinvSol`: normal equation and unconditional global
  optimality of `PaperLib.Optimization.weightedRidgePinvSol` without invertibility hypotheses.

## References

- Heinz W. Engl, Martin Hanke, and Andreas Neubauer, *Regularization of Inverse Problems*,
  Springer, 1996, DOI `10.1007/978-94-009-1740-8`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, DOI `10.1017/cbo9780511804441`.
- Arthur E. Hoerl and Robert W. Kennard, *Ridge Regression: Biased Estimation for Nonorthogonal
  Problems*, Technometrics 12 (1970), 55–67, DOI `10.1080/00401706.1970.10488634`.
- E. De Vito, S. Pereverzyev, and L. Rosasco, *Adaptive Kernel Methods Using the Balancing
  Principle*, Foundations of Computational Mathematics 10 (2010), 455–479,
  DOI `10.1007/s10208-010-9064-2`.
* Hanyu Hu, Xiaoming Yuan, *SPAP: Structured Pruning via Alternating Optimization and Penalty
  Methods*, arXiv:2505.03373 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section PseudoinverseEstimator

/-- Moore--Penrose pseudoinverse matrix ridge estimator
`W_d^+ = Y Xᵀ (X Xᵀ + diag(d))⁺`. -/
noncomputable def weightedRidgePinvSol {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) : Matrix m n ℝ :=
  Y * Xᵀ * (weightedRidgeNormal X d).pinv

/-- Unfolded definition of `PaperLib.Optimization.weightedRidgePinvSol`. -/
theorem weightedRidgePinvSol_def {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) :
    weightedRidgePinvSol X Y d = Y * Xᵀ * (weightedRidgeNormal X d).pinv := by rfl

/-- When the regularized normal matrix is invertible, `weightedRidgePinvSol` coincides with
`weightedRidgeSol`. -/
theorem weightedRidgePinvSol_eq_weightedRidgeSol {m n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ}
    (hA : IsUnit (weightedRidgeNormal X d)) (Y : Matrix m p ℝ) :
    weightedRidgePinvSol X Y d = weightedRidgeSol X Y d := by
  rw [weightedRidgePinvSol_def, weightedRidgeSol_def, Matrix.IsUnit.pinv_eq_inv hA]

end PseudoinverseEstimator

section FrechetAndExcess

/-- Continuous linear functional `H ↦ ⟪G, H⟫_ℝ` on `Matrix m n ℝ` equipped with the Frobenius
norm (bridging `Matrix.frobeniusInnerProductSpace` with `Matrix.module`). -/
noncomputable def frobeniusDualCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ ⟪G, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ inner_add_right G H₁ H₂
      map_smul' := fun c H ↦ by simp [Finset.mul_sum, mul_assoc] }
    ‖G‖
    fun H ↦ by
      change ‖⟪G, H⟫_ℝ‖ ≤ ‖G‖ * ‖H‖
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm G H

/-- Unfolded definition of `PaperLib.Optimization.frobeniusDualCLM`. -/
theorem frobeniusDualCLM_def {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) :
    frobeniusDualCLM G =
      LinearMap.mkContinuous
        { toFun := fun H ↦ ⟪G, H⟫_ℝ
          map_add' := fun H₁ H₂ ↦ inner_add_right G H₁ H₂
          map_smul' := fun c H ↦ by simp [Finset.mul_sum, mul_assoc] }
        ‖G‖
        fun H ↦ by
          change ‖⟪G, H⟫_ℝ‖ ≤ ‖G‖ * ‖H‖
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm G H := by rfl

@[simp, grind =]
theorem frobeniusDualCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G H : Matrix m n ℝ) :
    frobeniusDualCLM G H = ⟪G, H⟫_ℝ := by rfl

private noncomputable def entryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W : Matrix m n ℝ ↦ W i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun W ↦ by
      change ‖W i j‖ ≤ 1 * ‖W‖
      simpa using Matrix.norm_apply_le_frobenius_norm W i j

private lemma contDiff_entry {m n : Type*} [Fintype m] [Fintype n]
    {k : WithTop ℕ∞} (i : m) (j : n) :
    ContDiff ℝ k (fun W : Matrix m n ℝ ↦ W i j) :=
  (entryCLM i j).contDiff

private noncomputable def matrixEuclideanCLE (m n : Type*) :
    Matrix m n ℝ ≃L[ℝ] EuclideanSpace ℝ (m × n) where
  toFun W := WithLp.toLp 2 (fun p : m × n ↦ W p.1 p.2)
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : m × n ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    PiLp.continuous_apply 2 (fun _ : m × n ↦ ℝ) (i, j)

private lemma norm_matrixEuclideanCLE {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) :
    ‖matrixEuclideanCLE m n H‖ = ‖H‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [matrixEuclideanCLE, Real.norm_eq_abs, sq_abs, Real.rpow_two, Fintype.sum_prod_type]
  rfl

private lemma hasFDerivAt_matrix_of_quadratic_bound {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {L : Matrix m n ℝ →L[ℝ] ℝ} {W : Matrix m n ℝ} {C : ℝ}
    (hbound : ∀ H : Matrix m n ℝ, ‖f (W + H) - f W - L H‖ ≤ C * ‖H‖ ^ 2) :
    HasFDerivAt f L W := by
  refine hasFDerivAt_iff_isLittleOTVS.mpr ?_
  set e : Matrix m n ℝ ≃L[ℝ] EuclideanSpace ℝ (m × n) := matrixEuclideanCLE m n
  let r₀ : Matrix m n ℝ → ℝ := fun H ↦ f (W + H) - f W - L H
  have ho_euclid :
      (fun v : EuclideanSpace ℝ (m × n) ↦ r₀ (e.symm v)) =o[nhds (0 : EuclideanSpace ℝ (m × n))]
        (fun v ↦ v) := by
    have hle : ∀ v : EuclideanSpace ℝ (m × n), ‖r₀ (e.symm v)‖ ≤ C * ‖v‖ ^ 2 := by
      intro v
      have hnorm : ‖e.symm v‖ = ‖v‖ := by
        simpa [e] using (norm_matrixEuclideanCLE (e.symm v)).symm
      simpa [r₀, hnorm] using hbound (e.symm v)
    have hbigO :
        (fun v : EuclideanSpace ℝ (m × n) ↦ r₀ (e.symm v)) =O[nhds (0 : EuclideanSpace ℝ (m × n))]
          (fun v : EuclideanSpace ℝ (m × n) ↦ ‖v‖ ^ 2) :=
      Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun v ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg ‖v‖)] using hle v⟩
    have ho_sq :
        (fun v : EuclideanSpace ℝ (m × n) ↦ ‖v‖ ^ 2) =o[nhds (0 : EuclideanSpace ℝ (m × n))]
          (fun v ↦ v) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (m × n)) hc] with v hv
      rw [mem_ball_zero_iff] at hv
      rw [Real.norm_of_nonneg (sq_nonneg ‖v‖), sq]
      exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)
    exact hbigO.trans_isLittleO ho_sq
  have ho_tvs :
      (fun v : EuclideanSpace ℝ (m × n) ↦ r₀ (e.symm v)) =o[ℝ; nhds (0 : EuclideanSpace ℝ (m × n))]
        (fun v ↦ v) :=
    Asymptotics.isLittleOTVS_iff_isLittleO.mpr ho_euclid
  have hlim : Filter.Tendsto (fun W' : Matrix m n ℝ ↦ e (W' - W)) (nhds W)
      (nhds (0 : EuclideanSpace ℝ (m × n))) := by
    have hzero : (0 : EuclideanSpace ℝ (m × n)) = e (W - W) := by simp
    rw [hzero]
    exact e.continuous.continuousAt.comp (Filter.tendsto_id.sub tendsto_const_nhds)
  have hcomp :
      (fun W' : Matrix m n ℝ ↦ r₀ (e.symm (e (W' - W)))) =o[ℝ; nhds W]
        (fun W' ↦ e (W' - W)) :=
    ho_tvs.comp_tendsto hlim
  have he_theta :
      (fun W' : Matrix m n ℝ ↦ e (W' - W)) =Θ[ℝ; nhds W] (fun W' ↦ W' - W) :=
    e.toContinuousLinearMap.isThetaTVS_comp e.toHomeomorph.isInducing
  refine (hcomp.trans_isThetaTVS he_theta).congr_left fun W' ↦ ?_
  simp [r₀, e.symm_apply_apply]

/-- Left Frobenius inner-product adjoint identity `⟪A, B * C⟫_ℝ = ⟪Bᵀ * A, C⟫_ℝ`. -/
theorem frobenius_real_inner_mul_left {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    ⟪A, B * C⟫_ℝ = ⟪Bᵀ * A, C⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Right Frobenius inner-product adjoint identity `⟪A, B * C⟫_ℝ = ⟪A * Cᵀ, B⟫_ℝ`. -/
theorem frobenius_real_inner_mul_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    ⟪A, B * C⟫_ℝ = ⟪A * Cᵀ, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) :
    ‖A‖ ^ 2 = Matrix.trace (A * Aᵀ) := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_mul_transpose_eq_sum_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℝ) (M : Matrix n n ℝ) :
    Matrix.trace (Δ * M * Δᵀ) =
      ∑ i : m, (fun j ↦ Δ i j) ⬝ᵥ (M *ᵥ fun j ↦ Δ i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact quadratic increment identity for `PaperLib.Optimization.weightedRidgeObj`:
`J_d(W + H) - J_d(W) = ⟪∇J_d(W), H⟫_ℝ + (1/2) ‖H X‖_F^2 + (1/2) ∑ j, d j * ‖H[:, j]‖₂²`. -/
theorem weightedRidgeObj_add_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ)
    (W H : Matrix m n ℝ) :
    weightedRidgeObj X Y d (W + H) - weightedRidgeObj X Y d W =
      ⟪weightedRidgeGrad X Y d W, H⟫_ℝ +
        (1 / 2 : ℝ) * ‖H * X‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq H j := by
  have hnorm : ‖(W + H) * X - Y‖ ^ 2 =
      ‖W * X - Y‖ ^ 2 + 2 * ⟪(W * X - Y) * Xᵀ, H⟫_ℝ + ‖H * X‖ ^ 2 := by
    have hsplit : (W + H) * X - Y = (W * X - Y) + H * X := by
      rw [Matrix.add_mul, add_sub_right_comm]
    rw [hsplit, norm_add_sq_real, frobenius_real_inner_mul_right (W * X - Y) H X]
  have hpen : (∑ j : n, d j * matrixColNormSq (W + H) j) =
      (∑ j : n, d j * matrixColNormSq W j) +
        2 * ⟪W * Matrix.diagonal d, H⟫_ℝ +
        (∑ j : n, d j * matrixColNormSq H j) := by
    have hinner : ⟪W * Matrix.diagonal d, H⟫_ℝ = ∑ j : n, d j * ∑ i : m, W i j * H i j := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal]
      ring
    rw [hinner]
    have hmid : (∑ j : n, d j * ∑ i : m, (2 * W i j * H i j)) =
        2 * ∑ j : n, d j * ∑ i : m, W i j * H i j := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [matrixColNormSq_def, Matrix.add_apply, add_sq, Finset.sum_add_distrib, mul_add,
      hmid]
  rw [weightedRidgeObj_def, weightedRidgeObj_def, hnorm, hpen, weightedRidgeGrad_def,
    inner_add_left]
  set c₁ : ℝ := ‖W * X - Y‖ ^ 2
  set c₂ : ℝ := ‖H * X‖ ^ 2
  set c₃ : ℝ := ∑ j : n, d j * matrixColNormSq W j
  set c₄ : ℝ := ∑ j : n, d j * matrixColNormSq H j
  set a : ℝ := ⟪(W * X - Y) * Xᵀ, H⟫_ℝ
  set b : ℝ := ⟪W * Matrix.diagonal d, H⟫_ℝ
  ring

/-- The column-weighted ridge objective `PaperLib.Optimization.weightedRidgeObj X Y d` is `C^k`
smooth for every regularity order `k : WithTop ℕ∞` (including `C^∞`). -/
theorem contDiff_weightedRidgeObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {k : WithTop ℕ∞} (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) :
    ContDiff ℝ k (weightedRidgeObj X Y d) := by
  have hform : weightedRidgeObj X Y d = fun W : Matrix m n ℝ ↦
      (1 / 2 : ℝ) * (∑ i : m, ∑ q : p, ((∑ j : n, W i j * X j q) - Y i q) ^ 2) +
      (1 / 2 : ℝ) * (∑ j : n, d j * ∑ i : m, W i j ^ 2) := by
    ext W
    rw [weightedRidgeObj_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num
    simp [Matrix.mul_apply, matrixColNormSq_def]
  rw [hform]
  refine ContDiff.add
    (ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.sum fun q _ ↦
      ContDiff.pow (ContDiff.sub (ContDiff.sum fun j _ ↦
        ContDiff.mul (contDiff_entry i j) contDiff_const) contDiff_const) 2))
    (ContDiff.mul contDiff_const (ContDiff.sum fun j _ ↦
      ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦
        ContDiff.pow (contDiff_entry i j) 2)))

/-- Exact Fréchet derivative of `PaperLib.Optimization.weightedRidgeObj X Y d` at `W` represented
via the Frobenius inner product against `PaperLib.Optimization.weightedRidgeGrad X Y d W`. -/
theorem hasFDerivAt_weightedRidgeObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) :
    HasFDerivAt (weightedRidgeObj X Y d)
      (frobeniusDualCLM (weightedRidgeGrad X Y d W)) W := by
  set C : ℝ := (1 / 2 : ℝ) * ‖X‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : n, |d j|
  refine hasFDerivAt_matrix_of_quadratic_bound (C := C) fun H ↦ ?_
  have hsub : weightedRidgeObj X Y d (W + H) - weightedRidgeObj X Y d W -
      frobeniusDualCLM (weightedRidgeGrad X Y d W) H =
      (1 / 2 : ℝ) * ‖H * X‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq H j := by
    rw [weightedRidgeObj_add_eq, frobeniusDualCLM_apply]
    ring
  rw [hsub]
  have hHX : ‖H * X‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖X‖ ^ 2 := by
    have hmul := Matrix.frobenius_norm_mul H X
    nlinarith [norm_nonneg (H * X), norm_nonneg H, norm_nonneg X]
  have hcol : ∀ j : n, matrixColNormSq H j ≤ ‖H‖ ^ 2 := by
    intro j
    rw [frobenius_norm_sq_eq_sum_matrixColNormSq]
    exact Finset.single_le_sum (fun j' _ ↦ matrixColNormSq_nonneg H j') (Finset.mem_univ j)
  have hsum : ∑ j : n, d j * matrixColNormSq H j ≤ (∑ j : n, |d j|) * ‖H‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul (le_abs_self (d j)) (hcol j) (matrixColNormSq_nonneg H j) (abs_nonneg _)
  have hsum_neg : -(∑ j : n, d j * matrixColNormSq H j) ≤ (∑ j : n, |d j|) * ‖H‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← neg_mul]
    exact mul_le_mul (neg_le_abs (d j)) (hcol j) (matrixColNormSq_nonneg H j) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [C]
  constructor
  · have h0 : 0 ≤ (1 / 2 : ℝ) * ‖H * X‖ ^ 2 := by positivity
    linarith
  · linarith

/-- Application formula for `fderiv ℝ (PaperLib.Optimization.weightedRidgeObj X Y d) W H`. -/
theorem fderiv_weightedRidgeObj_apply {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W H : Matrix m n ℝ) :
    fderiv ℝ (weightedRidgeObj X Y d) W H = ⟪weightedRidgeGrad X Y d W, H⟫_ℝ := by
  rw [(hasFDerivAt_weightedRidgeObj X Y d W).fderiv, frobeniusDualCLM_apply]

/-- First-order stationarity `∇J_d(W) = 0` holds if and only if `W A_d = Y Xᵀ`. -/
theorem weightedRidgeGrad_eq_zero_iff {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) :
    weightedRidgeGrad X Y d W = 0 ↔ W * weightedRidgeNormal X d = Y * Xᵀ := by
  rw [weightedRidgeGrad_def, weightedRidgeNormal_def, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_assoc, sub_add_eq_add_sub, sub_eq_zero]

/-- **Exact quadratic excess identity**: whenever `Wstar` solves the normal equation
`Wstar A_d = Y Xᵀ`, every `W` satisfies
`J_d(W) - J_d(Wstar) = (1/2) ‖(W - Wstar) X‖_F^2 + (1/2) ∑ j, d j * ‖(W - Wstar)[:, j]‖₂²`. -/
theorem weightedRidgeObj_sub_eq_of_normal_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {d : n → ℝ} {Wstar : Matrix m n ℝ}
    (hstat : Wstar * weightedRidgeNormal X d = Y * Xᵀ) (W : Matrix m n ℝ) :
    weightedRidgeObj X Y d W - weightedRidgeObj X Y d Wstar =
      (1 / 2 : ℝ) * ‖(W - Wstar) * X‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq (W - Wstar) j := by
  have hgrad : weightedRidgeGrad X Y d Wstar = 0 :=
    (weightedRidgeGrad_eq_zero_iff X Y d Wstar).mpr hstat
  have hadd := weightedRidgeObj_add_eq X Y d Wstar (W - Wstar)
  rw [add_sub_cancel, hgrad, inner_zero_left, zero_add] at hadd
  exact hadd

end FrechetAndExcess

section GlobalOptimality

/-- When `A_d = X Xᵀ + diag(d)` is invertible, `W_d^* = Y Xᵀ A_d⁻¹` satisfies
`W_d^* A_d = Y Xᵀ`. -/
theorem weightedRidgeSol_mul_normal {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {d : n → ℝ} (hA : IsUnit (weightedRidgeNormal X d)) (Y : Matrix m p ℝ) :
    weightedRidgeSol X Y d * weightedRidgeNormal X d = Y * Xᵀ := by
  rw [weightedRidgeSol_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.mul_one]

/-- Global optimality of `W_d^*` whenever `d j ≥ 0` and `A_d` is invertible. -/
theorem weightedRidgeObj_ge_weightedRidgeSol {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hA : IsUnit (weightedRidgeNormal X d)) (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    weightedRidgeObj X Y d (weightedRidgeSol X Y d) ≤ weightedRidgeObj X Y d W := by
  have hexcess := weightedRidgeObj_sub_eq_of_normal_eq (weightedRidgeSol_mul_normal hA Y) W
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖(W - weightedRidgeSol X Y d) * X‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq (W - weightedRidgeSol X Y d) j :=
    mul_nonneg (by positivity) (sum_mul_matrixColNormSq_nonneg _ hd)
  linarith

/-- `IsMinOn` global optimality of `W_d^*` over `Set.univ`. -/
theorem isMinOn_weightedRidgeSol {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hA : IsUnit (weightedRidgeNormal X d)) (Y : Matrix m p ℝ) :
    IsMinOn (weightedRidgeObj X Y d) Set.univ (weightedRidgeSol X Y d) :=
  fun W _ ↦ weightedRidgeObj_ge_weightedRidgeSol hd hA Y W

/-- **Uniqueness of the closed-form minimizer**: if `A_d` is strictly positive definite, then
`W_d^*` is the unique global minimizer of `J_d` over `Matrix m n ℝ`. -/
theorem eq_weightedRidgeSol_of_weightedRidgeObj_eq {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ}
    (hA : (weightedRidgeNormal X d).PosDef) (Y : Matrix m p ℝ) {W : Matrix m n ℝ}
    (hW : weightedRidgeObj X Y d W = weightedRidgeObj X Y d (weightedRidgeSol X Y d)) :
    W = weightedRidgeSol X Y d := by
  set Δ : Matrix m n ℝ := W - weightedRidgeSol X Y d
  have hexcess := weightedRidgeObj_sub_eq_of_normal_eq
    (weightedRidgeSol_mul_normal hA.isUnit Y) W
  have hzero : ‖Δ * X‖ ^ 2 + ∑ j : n, d j * matrixColNormSq Δ j = 0 := by
    linarith [hexcess, hW]
  have hquad : ‖Δ * X‖ ^ 2 + ∑ j : n, d j * matrixColNormSq Δ j =
      ∑ i : m, (fun j ↦ Δ i j) ⬝ᵥ (weightedRidgeNormal X d *ᵥ fun j ↦ Δ i j) := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, sum_mul_matrixColNormSq_eq_trace,
      Matrix.trace_mul_cycle Δᵀ Δ (Matrix.diagonal d),
      Matrix.trace_mul_cycle (Matrix.diagonal d) Δᵀ Δ]
    have htr : Matrix.trace ((Δ * X) * (Δ * X)ᵀ) + Matrix.trace (Δ * Matrix.diagonal d * Δᵀ) =
        Matrix.trace (Δ * weightedRidgeNormal X d * Δᵀ) := by
      rw [← Matrix.trace_add, weightedRidgeNormal_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [htr, trace_mul_mul_transpose_eq_sum_dotProduct]
  rw [hquad] at hzero
  have hrow_nonneg : ∀ i ∈ (Finset.univ : Finset m),
      0 ≤ (fun j ↦ Δ i j) ⬝ᵥ (weightedRidgeNormal X d *ᵥ fun j ↦ Δ i j) := by
    intro i _
    by_cases hi : (fun j ↦ Δ i j) = 0
    · simp [hi]
    · exact le_of_lt (by simpa using hA.dotProduct_mulVec_pos hi)
  have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg hrow_nonneg).mp hzero
  have hΔ : Δ = 0 := by
    ext i j
    by_cases hi : (fun j' ↦ Δ i j') = 0
    · exact congrFun hi j
    · have hpos : 0 < (fun j' ↦ Δ i j') ⬝ᵥ (weightedRidgeNormal X d *ᵥ fun j' ↦ Δ i j') := by
        simpa using hA.dotProduct_mulVec_pos hi
      exact absurd (hrow_zero i (Finset.mem_univ i)) (ne_of_gt hpos)
  exact sub_eq_zero.mp hΔ

private lemma trace_mul_diagonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (d : n → ℝ) :
    Matrix.trace (P * Matrix.diagonal d * Pᵀ) = ∑ j : n, d j * matrixColNormSq P j := by
  rw [Matrix.trace_mul_cycle]
  exact (sum_mul_matrixColNormSq_eq_trace P d).symm

/-- **Normal equation for the Moore--Penrose pseudoinverse ridge estimator**: even when
`A_d = X Xᵀ + diag(d)` is singular, whenever `d j ≥ 0` for all `j`,
`W_d^+ A_d = Y Xᵀ`. -/
theorem weightedRidgePinvSol_mul_normal {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) (Y : Matrix m p ℝ) :
    weightedRidgePinvSol X Y d * weightedRidgeNormal X d = Y * Xᵀ := by
  set A : Matrix n n ℝ := weightedRidgeNormal X d
  set P : Matrix n n ℝ := 1 - A * A.pinv
  have hPA : P * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have htrace_zero : Matrix.trace (P * A * Pᵀ) = 0 := by
    rw [hPA, Matrix.zero_mul, Matrix.trace_zero]
  have htrace_expand : Matrix.trace (P * A * Pᵀ) =
      ‖P * X‖ ^ 2 + ∑ j : n, d j * matrixColNormSq P j := by
    have hsplit : P * A * Pᵀ = (P * X) * (P * X)ᵀ + P * Matrix.diagonal d * Pᵀ := by
      dsimp only [A]
      rw [weightedRidgeNormal_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_add, frobenius_norm_sq_eq_trace_mul_transpose,
      trace_mul_diagonal_mul_transpose]
  rw [htrace_expand] at htrace_zero
  have hPX_sq : ‖P * X‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ‖P * X‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∑ j : n, d j * matrixColNormSq P j := sum_mul_matrixColNormSq_nonneg _ hd
    linarith
  have hPX : P * X = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hPX_sq)
  have hAAPX : A * A.pinv * X = X := by
    have hsub : X - A * A.pinv * X = 0 := by
      simpa [P, Matrix.sub_mul, Matrix.one_mul] using hPX
    exact (sub_eq_zero.mp hsub).symm
  have hXT : Xᵀ * A.pinv * A = Xᵀ := by
    have hsymmA : Aᵀ = A := isSymm_weightedRidgeNormal X d
    have hsymmPinv : A.pinvᵀ = A.pinv := by
      simpa using (Matrix.pinv_conjTranspose A).symm.trans (congrArg Matrix.pinv hsymmA)
    have ht := congrArg Matrix.transpose hAAPX
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymmA, hsymmPinv] at ht
    rwa [Matrix.mul_assoc]
  calc weightedRidgePinvSol X Y d * weightedRidgeNormal X d
      = Y * (Xᵀ * A.pinv * A) := by
          rw [weightedRidgePinvSol_def]
          simp only [A, Matrix.mul_assoc]
    _ = Y * Xᵀ := by rw [hXT]

/-- **Unconditional global optimality of `W_d^+`**: for every `d` with `d j ≥ 0` (without
requiring invertibility of `A_d`), `W_d^+ = Y Xᵀ A_d⁺` globally minimizes `J_d` over
`Matrix m n ℝ`. -/
theorem weightedRidgeObj_ge_weightedRidgePinvSol {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    (Y : Matrix m p ℝ) (W : Matrix m n ℝ) :
    weightedRidgeObj X Y d (weightedRidgePinvSol X Y d) ≤ weightedRidgeObj X Y d W := by
  have hexcess := weightedRidgeObj_sub_eq_of_normal_eq
    (X := X) (weightedRidgePinvSol_mul_normal hd Y) W
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖(W - weightedRidgePinvSol X Y d) * X‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      ∑ j : n, d j * matrixColNormSq (W - weightedRidgePinvSol X Y d) j :=
    mul_nonneg (by positivity) (sum_mul_matrixColNormSq_nonneg _ hd)
  linarith

/-- `IsMinOn` global optimality of `W_d^+` over `Set.univ` without invertibility assumptions. -/
theorem isMinOn_weightedRidgePinvSol {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) (Y : Matrix m p ℝ) :
    IsMinOn (weightedRidgeObj X Y d) Set.univ (weightedRidgePinvSol X Y d) :=
  fun W _ ↦ weightedRidgeObj_ge_weightedRidgePinvSol hd Y W

end GlobalOptimality

section Witnesses

/-- Concrete $2 \times 2$ singular-Gram weighted ridge witness: for `X = diag(1, 0)`, `Y = 1`, and
`d = (1, 2)`, the unregularized Gram matrix `X * Xᵀ` is not invertible, whereas
`weightedRidgeNormal X d = diag(2, 2)` is strictly positive definite and
`weightedRidgeSol X Y d = diag(1/2, 0)` is the unique global minimizer with objective `3/4`. -/
private theorem weightedRidge_fin_two_singular_gram_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![1, 2]
    ¬ IsUnit (X * Xᵀ) ∧
    (weightedRidgeNormal X d).PosDef ∧
    weightedRidgeSol X Y d = Matrix.diagonal ![1 / 2, 0] ∧
    weightedRidgeObj X Y d (weightedRidgeSol X Y d) = 3 / 4 ∧
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      weightedRidgeObj X Y d (weightedRidgeSol X Y d) ≤ weightedRidgeObj X Y d W ∧
      (weightedRidgeObj X Y d W = weightedRidgeObj X Y d (weightedRidgeSol X Y d) →
        W = weightedRidgeSol X Y d)) := by
  intro X Y d
  have hd_pos : ∀ j : Fin 2, 0 < d j := by
    intro j
    fin_cases j <;> norm_num [d]
  have hPD : (weightedRidgeNormal X d).PosDef := posDef_weightedRidgeNormal X hd_pos
  have hA_eq : weightedRidgeNormal X d = Matrix.diagonal ![2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedRidgeNormal_def, X, d]; norm_num
  have hAinv : (weightedRidgeNormal X d)⁻¹ = Matrix.diagonal ![1 / 2, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hSol : weightedRidgeSol X Y d = Matrix.diagonal ![1 / 2, 0] := by
    rw [weightedRidgeSol_def, hAinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hVal : weightedRidgeObj X Y d (weightedRidgeSol X Y d) = 3 / 4 := by
    rw [hSol, weightedRidgeObj_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num [X, Y, d, matrixColNormSq_def, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, hPD, hSol, hVal, fun W ↦ ⟨weightedRidgeObj_ge_weightedRidgeSol
    (fun j ↦ (hd_pos j).le) hPD.isUnit Y W,
    fun hW ↦ eq_weightedRidgeSol_of_weightedRidgeObj_eq hPD Y hW⟩⟩
  intro hunit
  obtain ⟨U, hU⟩ := hunit
  have h11 : ((X * Xᵀ) * (U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = 1 := by
    have hm : (X * Xᵀ) * (U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp [← hU]
    simp [hm]
  have hrow1 : ∀ k : Fin 2, (X * Xᵀ) 1 k = 0 := by
    intro k
    fin_cases k <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_apply, hrow1] at h11

/-- Concrete $2 \times 2$ non-optimality witness: on `X = Y = 1` and `d = (1, 1)`, the zero matrix
has objective `1 > 1/2 = J_d((1/2) • 1)` and therefore fails to minimize `J_d`. -/
private theorem weightedRidge_fin_two_zero_nonoptimal_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![1, 1]
    weightedRidgeObj X Y d 0 = 1 ∧
    weightedRidgeObj X Y d ((1 / 2 : ℝ) • 1) = 1 / 2 ∧
    weightedRidgeObj X Y d ((1 / 2 : ℝ) • 1) < weightedRidgeObj X Y d 0 := by
  intro X Y d
  have h0 : weightedRidgeObj X Y d 0 = 1 := by
    rw [weightedRidgeObj_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num [X, Y, d, matrixColNormSq_def, Fin.sum_univ_two]
  have hhalf : weightedRidgeObj X Y d ((1 / 2 : ℝ) • 1) = 1 / 2 := by
    rw [weightedRidgeObj_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num [X, Y, d, matrixColNormSq_def, Fin.sum_univ_two]
  exact ⟨h0, hhalf, by linarith⟩

end Witnesses

end PaperLib.Optimization

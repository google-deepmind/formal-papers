module

public import PaperLib.NumericalAnalysis.NeuralNetwork.GatedLinearUnit
public import PaperLib.Optimization.Convex.Tikhonov.MatrixRidgeOptimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Swish-GLU Smoothness, Exact Matrix Gradients, and Least-Squares Structure

This module establishes the differential and least-squares theory of Swish-GLU weight optimization
for the Frobenius reconstruction objective
`L(Wdown, Wup, Wgate) = ‖swishGluForward Wdown Wup Wgate X - Y‖_F^2`, including $C^\infty$ joint
smoothness, exact Frobenius Fr\'echet derivatives with respect to `Wup`, `Wgate`, and `Wdown`,
closed-form and Moore--Penrose pseudoinverse global optimality for the down-projection subproblem
(reusing `PaperLib.Optimization.weightedRidgeSol` and
`PaperLib.Optimization.weightedRidgePinvSol`), vectorized Euclidean least-squares equivalence for
the up-projection subproblem, and concrete $2 \times 2$ non-zero gradient witnesses.

## Main declarations

- **Swish derivative, hidden state, loss, gradients, and vectorized design**:
  `NeuralNetwork.swishDeriv`, `NeuralNetwork.swishDeriv_def`, `NeuralNetwork.hasDerivAt_swish'`,
  `NeuralNetwork.contDiff_swishDeriv`, `NeuralNetwork.swishGluHidden`,
  `NeuralNetwork.swishGluHidden_def`, `NeuralNetwork.swishGluHidden_apply`,
  `NeuralNetwork.swishGluForward_eq_mul_swishGluHidden`, `NeuralNetwork.swishGluLoss`,
  `NeuralNetwork.swishGluLoss_def`, `NeuralNetwork.swishGluLoss_nonneg`,
  `NeuralNetwork.swishGluLoss_eq_two_mul_weightedRidgeObj_zero`,
  `NeuralNetwork.swishGluGradUp`, `NeuralNetwork.swishGluGradUp_def`,
  `NeuralNetwork.swishGluGradGate`, `NeuralNetwork.swishGluGradGate_def`,
  `NeuralNetwork.swishGluGradDown`, `NeuralNetwork.swishGluGradDown_def`,
  `NeuralNetwork.swishGluUpDesign`, `NeuralNetwork.swishGluUpDesign_def`,
  `NeuralNetwork.swishGluUpDesign_apply`, `NeuralNetwork.swishGluDownOpt`,
  `NeuralNetwork.swishGluDownOpt_def`, `NeuralNetwork.swishGluDownPinv`,
  `NeuralNetwork.swishGluDownPinv_def`,
  `NeuralNetwork.swishGluDownOpt_eq_weightedRidgeSol_zero`,
  `NeuralNetwork.swishGluDownPinv_eq_weightedRidgePinvSol_zero`,
  `NeuralNetwork.swishGluDownPinv_eq_swishGluDownOpt`.
- **Smoothness and exact matrix Fr\'echet derivatives**:
  `NeuralNetwork.contDiff_swishGluForward`, `NeuralNetwork.contDiff_swishGluLoss`,
  `NeuralNetwork.contDiff_swishGluLoss_up`, `NeuralNetwork.contDiff_swishGluLoss_gate`,
  `NeuralNetwork.contDiff_swishGluLoss_down`, `NeuralNetwork.hasFDerivAt_swishGluLoss_up`,
  `NeuralNetwork.hasFDerivAt_swishGluLoss_gate`,
  `NeuralNetwork.hasFDerivAt_swishGluLoss_down`, `NeuralNetwork.fderiv_swishGluLoss_up_apply`,
  `NeuralNetwork.fderiv_swishGluLoss_gate_apply`,
  `NeuralNetwork.fderiv_swishGluLoss_down_apply`.
- **Down-projection optimality and vectorized up-projection equivalence**:
  `NeuralNetwork.swishGluDownOpt_mul`, `NeuralNetwork.swishGluLoss_sub_eq_of_normal_eq`,
  `NeuralNetwork.swishGluLoss_ge_swishGluDownOpt`, `NeuralNetwork.isMinOn_swishGluDownOpt`,
  `NeuralNetwork.eq_swishGluDownOpt_of_swishGluLoss_eq`, `NeuralNetwork.swishGluDownPinv_mul`,
  `NeuralNetwork.swishGluLoss_ge_swishGluDownPinv`, `NeuralNetwork.isMinOn_swishGluDownPinv`,
  `NeuralNetwork.swishGluUpDesign_mulVec`, `NeuralNetwork.swishGluLoss_eq_sum_sq_upDesign`,
  `NeuralNetwork.swishGluLoss_eq_euclidean_norm_sq_upDesign`,
  `NeuralNetwork.isMinOn_swishGluLoss_up_iff_leastSquares`.
- **Concrete witnesses**: `NeuralNetwork.swishGluGrad_fin_two_witness`.

## References

* Hanyu Hu, Xiaoming Yuan, *SPAP: Structured Pruning via Alternating Optimization and Penalty
  Methods*, arXiv:2505.03373 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section SwishGluDefs

/-- Scalar derivative `swish' z = sigmoid z + z * sigmoid z * (1 - sigmoid z)` of Swish. -/
noncomputable def swishDeriv (z : ℝ) : ℝ :=
  Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z)

/-- Unfolded definition of `NeuralNetwork.swishDeriv`. -/
theorem swishDeriv_def (z : ℝ) :
    swishDeriv z = Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) := rfl

/-- `NeuralNetwork.swish` has derivative `NeuralNetwork.swishDeriv z` at every `z : ℝ`. -/
theorem hasDerivAt_swish' (z : ℝ) : HasDerivAt swish (swishDeriv z) z :=
  hasDerivAt_swish z

/-- `NeuralNetwork.swishDeriv` is `C^k` smooth for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_swishDeriv {k : WithTop ℕ∞} : ContDiff ℝ k swishDeriv := by
  have hsig : ContDiff ℝ k Real.sigmoid := contDiff_sigmoid.of_le le_top
  exact hsig.add ((contDiff_id.mul hsig).mul (contDiff_const.sub hsig))

/-- Hidden Swish-GLU activation matrix `Z = (Wup * X) ⊙ swish(Wgate * X)`. -/
noncomputable def swishGluHidden {m r p : Type*} [Fintype m]
    (Wup Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) : Matrix r p ℝ :=
  (Wup * X) ⊙ (Wgate * X).map swish

/-- Unfolded definition of `NeuralNetwork.swishGluHidden`. -/
theorem swishGluHidden_def {m r p : Type*} [Fintype m]
    (Wup Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    swishGluHidden Wup Wgate X = (Wup * X) ⊙ (Wgate * X).map swish := rfl

@[simp, grind =]
theorem swishGluHidden_apply {m r p : Type*} [Fintype m]
    (Wup Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) (i : r) (b : p) :
    swishGluHidden Wup Wgate X i b =
      (∑ c : m, Wup i c * X c b) * swish (∑ c : m, Wgate i c * X c b) := by
  simp [swishGluHidden_def, Matrix.mul_apply]

/-- Factorization `swishGluForward Wdown Wup Wgate X = Wdown * swishGluHidden Wup Wgate X`. -/
theorem swishGluForward_eq_mul_swishGluHidden {m r p : Type*} [Fintype m] [Fintype r]
    (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    swishGluForward Wdown Wup Wgate X = Wdown * swishGluHidden Wup Wgate X := rfl

/-- Squared Frobenius reconstruction loss
`L(Wdown, Wup, Wgate) = ‖swishGluForward Wdown Wup Wgate X - Y‖_F^2`. -/
noncomputable def swishGluLoss {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : ℝ :=
  ‖swishGluForward Wdown Wup Wgate X - Y‖ ^ 2

/-- Unfolded definition of `NeuralNetwork.swishGluLoss`. -/
theorem swishGluLoss_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluLoss X Y Wdown Wup Wgate = ‖swishGluForward Wdown Wup Wgate X - Y‖ ^ 2 := rfl

/-- Nonnegativity of `NeuralNetwork.swishGluLoss`. -/
theorem swishGluLoss_nonneg {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    0 ≤ swishGluLoss X Y Wdown Wup Wgate :=
  sq_nonneg _

/-- Exact identification of `swishGluLoss` (as a function of `Wdown`) with `2` times the
zero-weight column ridge objective `PaperLib.Optimization.weightedRidgeObj Z Y 0 Wdown`. -/
theorem swishGluLoss_eq_two_mul_weightedRidgeObj_zero {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluLoss X Y Wdown Wup Wgate = 2 *
      PaperLib.Optimization.weightedRidgeObj (swishGluHidden Wup Wgate X) Y (fun _ ↦ 0) Wdown := by
  rw [swishGluLoss_def, PaperLib.Optimization.weightedRidgeObj_def,
    swishGluForward_eq_mul_swishGluHidden]
  simp

/-- Frobenius matrix gradient of `swishGluLoss` with respect to `Wup`:
`2 • (((Wdownᵀ * R) ⊙ swish(Wgate * X)) * Xᵀ)`. -/
noncomputable def swishGluGradUp {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix r m ℝ :=
  (2 : ℝ) •
    (((Wdownᵀ * (swishGluForward Wdown Wup Wgate X - Y)) ⊙ (Wgate * X).map swish) * Xᵀ)

/-- Unfolded definition of `NeuralNetwork.swishGluGradUp`. -/
theorem swishGluGradUp_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluGradUp X Y Wdown Wup Wgate =
      (2 : ℝ) •
        (((Wdownᵀ * (swishGluForward Wdown Wup Wgate X - Y)) ⊙ (Wgate * X).map swish) * Xᵀ) := rfl

/-- Frobenius matrix gradient of `swishGluLoss` with respect to `Wgate`:
`2 • ((((Wdownᵀ * R) ⊙ (Wup * X)) ⊙ swish'(Wgate * X)) * Xᵀ)`. -/
noncomputable def swishGluGradGate {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix r m ℝ :=
  (2 : ℝ) •
    ((((Wdownᵀ * (swishGluForward Wdown Wup Wgate X - Y)) ⊙ (Wup * X)) ⊙
      (Wgate * X).map swishDeriv) * Xᵀ)

/-- Unfolded definition of `NeuralNetwork.swishGluGradGate`. -/
theorem swishGluGradGate_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluGradGate X Y Wdown Wup Wgate =
      (2 : ℝ) •
        ((((Wdownᵀ * (swishGluForward Wdown Wup Wgate X - Y)) ⊙ (Wup * X)) ⊙
          (Wgate * X).map swishDeriv) * Xᵀ) := rfl

/-- Frobenius matrix gradient of `swishGluLoss` with respect to `Wdown`:
`2 • ((swishGluForward Wdown Wup Wgate X - Y) * (swishGluHidden Wup Wgate X)ᵀ)`. -/
noncomputable def swishGluGradDown {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  (2 : ℝ) • ((swishGluForward Wdown Wup Wgate X - Y) * (swishGluHidden Wup Wgate X)ᵀ)

/-- Unfolded definition of `NeuralNetwork.swishGluGradDown`. -/
theorem swishGluGradDown_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluGradDown X Y Wdown Wup Wgate =
      (2 : ℝ) • ((swishGluForward Wdown Wup Wgate X - Y) * (swishGluHidden Wup Wgate X)ᵀ) := rfl

/-- Vectorized design matrix `M_up ∈ ℝ^{(m × p) × (r × m)}` for the linear least-squares
subproblem in `Wup`, with entry
`(M_up)_{(i, k), (a, b)} = Wdown_{i, a} * swish((Wgate X)_{a, k}) * X_{b, k}`. -/
noncomputable def swishGluUpDesign {m r p : Type*} [Fintype m]
    (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    Matrix (m × p) (r × m) ℝ :=
  Matrix.of fun ik ab ↦
    Wdown ik.1 ab.1 * swish (∑ c : m, Wgate ab.1 c * X c ik.2) * X ab.2 ik.2

/-- Unfolded definition of `NeuralNetwork.swishGluUpDesign`. -/
theorem swishGluUpDesign_def {m r p : Type*} [Fintype m]
    (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    swishGluUpDesign Wdown Wgate X =
      Matrix.of fun ik ab ↦
        Wdown ik.1 ab.1 * swish (∑ c : m, Wgate ab.1 c * X c ik.2) * X ab.2 ik.2 := rfl

@[simp, grind =]
theorem swishGluUpDesign_apply {m r p : Type*} [Fintype m]
    (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) (X : Matrix m p ℝ)
    (ik : m × p) (ab : r × m) :
    swishGluUpDesign Wdown Wgate X ik ab =
      Wdown ik.1 ab.1 * swish (∑ c : m, Wgate ab.1 c * X c ik.2) * X ab.2 ik.2 := rfl

/-- Closed-form down-projection estimator `Wdown^* = Y Zᵀ (Z Zᵀ)⁻¹` where
`Z = swishGluHidden Wup Wgate X`. -/
noncomputable def swishGluDownOpt {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  let Z := swishGluHidden Wup Wgate X
  Y * Zᵀ * (Z * Zᵀ)⁻¹

/-- Unfolded definition of `NeuralNetwork.swishGluDownOpt`. -/
theorem swishGluDownOpt_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluDownOpt X Y Wup Wgate =
      Y * (swishGluHidden Wup Wgate X)ᵀ *
        (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ)⁻¹ := rfl

/-- Moore--Penrose pseudoinverse down-projection estimator `Wdown^+ = Y Zᵀ (Z Zᵀ)⁺` where
`Z = swishGluHidden Wup Wgate X`. -/
noncomputable def swishGluDownPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  let Z := swishGluHidden Wup Wgate X
  Y * Zᵀ * (Z * Zᵀ).pinv

/-- Unfolded definition of `NeuralNetwork.swishGluDownPinv`. -/
theorem swishGluDownPinv_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluDownPinv X Y Wup Wgate =
      Y * (swishGluHidden Wup Wgate X)ᵀ *
        (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ).pinv := rfl

/-- Identification of `swishGluDownOpt` with `PaperLib.Optimization.weightedRidgeSol` at zero
weights. -/
theorem swishGluDownOpt_eq_weightedRidgeSol_zero {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluDownOpt X Y Wup Wgate =
      PaperLib.Optimization.weightedRidgeSol (swishGluHidden Wup Wgate X) Y (fun _ ↦ 0) := by
  simp [swishGluDownOpt_def, PaperLib.Optimization.weightedRidgeSol_def,
    PaperLib.Optimization.weightedRidgeNormal_def]

/-- Identification of `swishGluDownPinv` with `PaperLib.Optimization.weightedRidgePinvSol` at zero
weights. -/
theorem swishGluDownPinv_eq_weightedRidgePinvSol_zero {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluDownPinv X Y Wup Wgate =
      PaperLib.Optimization.weightedRidgePinvSol (swishGluHidden Wup Wgate X) Y (fun _ ↦ 0) := by
  simp [swishGluDownPinv_def, PaperLib.Optimization.weightedRidgePinvSol_def,
    PaperLib.Optimization.weightedRidgeNormal_def]

/-- When `Z * Zᵀ` is invertible, `swishGluDownPinv` coincides with `swishGluDownOpt`. -/
theorem swishGluDownPinv_eq_swishGluDownOpt {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) :
    swishGluDownPinv X Y Wup Wgate = swishGluDownOpt X Y Wup Wgate := by
  rw [swishGluDownPinv_def, swishGluDownOpt_def, Matrix.IsUnit.pinv_eq_inv hZ]

end SwishGluDefs

section SmoothnessAndFrechet

private noncomputable def gluMatrixEuclideanCLE (m n : Type*) :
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

@[simp]
private lemma gluMatrixEuclideanCLE_apply {m n : Type*}
    (W : Matrix m n ℝ) (q : m × n) :
    gluMatrixEuclideanCLE m n W q = W q.1 q.2 := rfl

@[simp]
private lemma gluMatrixEuclideanCLE_symm_apply {m n : Type*}
    (v : EuclideanSpace ℝ (m × n)) (i : m) (j : n) :
    (gluMatrixEuclideanCLE m n).symm v i j = v (i, j) := rfl

private noncomputable def gluEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W : Matrix m n ℝ ↦ W i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun W ↦ by
      change ‖W i j‖ ≤ 1 * ‖W‖
      simpa using Matrix.norm_apply_le_frobenius_norm W i j

@[simp]
private lemma gluEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (W : Matrix m n ℝ) :
    gluEntryCLM i j W = W i j := rfl

private noncomputable def euclideanCoordCLM (ι : Type*) [Fintype ι] (q : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v : EuclideanSpace ℝ ι ↦ v q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun v ↦ by
      change ‖v q‖ ≤ 1 * ‖v‖
      simpa using PiLp.norm_apply_le v q

@[simp]
private lemma euclideanCoordCLM_apply (ι : Type*) [Fintype ι] (q : ι)
    (v : EuclideanSpace ℝ ι) :
    euclideanCoordCLM ι q v = v q := rfl

private lemma norm_gluMatrixEuclideanCLE {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) :
    ‖gluMatrixEuclideanCLE m n H‖ = ‖H‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [gluMatrixEuclideanCLE, Real.norm_eq_abs, sq_abs, Real.rpow_two, Fintype.sum_prod_type]
  rfl

private lemma hasFDerivAt_matrix_of_quadratic_bound {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {L : Matrix m n ℝ →L[ℝ] ℝ} {W : Matrix m n ℝ} {C : ℝ}
    (hbound : ∀ H : Matrix m n ℝ, ‖f (W + H) - f W - L H‖ ≤ C * ‖H‖ ^ 2) :
    HasFDerivAt f L W := by
  refine hasFDerivAt_iff_isLittleOTVS.mpr ?_
  set e : Matrix m n ℝ ≃L[ℝ] EuclideanSpace ℝ (m × n) := gluMatrixEuclideanCLE m n
  let r₀ : Matrix m n ℝ → ℝ := fun H ↦ f (W + H) - f W - L H
  have ho_euclid :
      (fun v : EuclideanSpace ℝ (m × n) ↦ r₀ (e.symm v)) =o[nhds (0 : EuclideanSpace ℝ (m × n))]
        (fun v ↦ v) := by
    have hle : ∀ v : EuclideanSpace ℝ (m × n), ‖r₀ (e.symm v)‖ ≤ C * ‖v‖ ^ 2 := by
      intro v
      have hnorm : ‖e.symm v‖ = ‖v‖ := by
        simpa [e] using (norm_gluMatrixEuclideanCLE (e.symm v)).symm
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

private lemma hasFDerivAt_matrix_of_euclidean {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {G : Matrix m n ℝ} {W : Matrix m n ℝ}
    {L₀ : EuclideanSpace ℝ (m × n) →L[ℝ] ℝ}
    (hg : HasFDerivAt
      (fun v : EuclideanSpace ℝ (m × n) ↦ f ((gluMatrixEuclideanCLE m n).symm v))
      L₀ (gluMatrixEuclideanCLE m n W))
    (hL : ∀ H : Matrix m n ℝ,
      L₀ (gluMatrixEuclideanCLE m n H) = PaperLib.Optimization.frobeniusDualCLM G H) :
    HasFDerivAt f (PaperLib.Optimization.frobeniusDualCLM G) W := by
  refine hasFDerivAt_iff_isLittleOTVS.mpr ?_
  set e : Matrix m n ℝ ≃L[ℝ] EuclideanSpace ℝ (m × n) := gluMatrixEuclideanCLE m n
  have hg_tvs := hasFDerivAt_iff_isLittleOTVS.mp hg
  have hcomp := hg_tvs.comp_tendsto e.continuous.continuousAt
  have he_theta :
      (fun W' : Matrix m n ℝ ↦ e (W' - W)) =Θ[ℝ; nhds W] (fun W' ↦ W' - W) :=
    e.toContinuousLinearMap.isThetaTVS_comp e.toHomeomorph.isInducing
  refine (hcomp.trans_isThetaTVS he_theta).congr_left fun W' ↦ ?_
  have heq1 : (e.symm (e W')) = W' := e.symm_apply_apply W'
  have heq2 : (e.symm (e W)) = W := e.symm_apply_apply W
  have heq3 : e W' - e W = e (W' - W) := (e.map_sub W' W).symm
  simp only [Function.comp_apply, heq1, heq2, heq3, hL]

private noncomputable def hadamardLoss {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (Wdown : Matrix m r ℝ) (B : Matrix r p ℝ) (X Y : Matrix m p ℝ) (φ : ℝ → ℝ)
    (M : Matrix r m ℝ) : ℝ :=
  ‖Wdown * ((M * X).map φ ⊙ B) - Y‖ ^ 2

private noncomputable def hadamardGrad {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (Wdown : Matrix m r ℝ) (B : Matrix r p ℝ) (X Y : Matrix m p ℝ) (φ φ' : ℝ → ℝ)
    (M : Matrix r m ℝ) : Matrix r m ℝ :=
  (2 : ℝ) •
    ((((Wdownᵀ * (Wdown * ((M * X).map φ ⊙ B) - Y)) ⊙ B) ⊙ (M * X).map φ') * Xᵀ)

private lemma frobenius_norm_sq_eq_sum_sum_sq {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) :
    ‖A‖ ^ 2 = ∑ a : m, ∑ b : p, A a b ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num

private lemma hasFDerivAt_hadamardLoss {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (Wdown : Matrix m r ℝ) (B : Matrix r p ℝ) (X Y : Matrix m p ℝ)
    {φ φ' : ℝ → ℝ} (hφ : ∀ z : ℝ, HasDerivAt φ (φ' z) z) (M : Matrix r m ℝ) :
    HasFDerivAt (hadamardLoss Wdown B X Y φ)
      (PaperLib.Optimization.frobeniusDualCLM (hadamardGrad Wdown B X Y φ φ' M)) M := by
  set e : Matrix r m ℝ ≃L[ℝ] EuclideanSpace ℝ (r × m) := gluMatrixEuclideanCLE r m
  let z : r → p → EuclideanSpace ℝ (r × m) → ℝ :=
    fun i b v ↦ ∑ c : m, X c b * euclideanCoordCLM (r × m) (i, c) v
  let dz : r → p → EuclideanSpace ℝ (r × m) →L[ℝ] ℝ :=
    fun i b ↦ ∑ c : m, (X c b) • euclideanCoordCLM (r × m) (i, c)
  have hz : ∀ i b v, HasFDerivAt (z i b) (dz i b) v := by
    intro i b v
    simpa [z, dz] using HasFDerivAt.fun_sum fun c _ ↦
      (euclideanCoordCLM (r × m) (i, c)).hasFDerivAt.const_mul (X c b)
  let res : m → p → EuclideanSpace ℝ (r × m) → ℝ :=
    fun a b v ↦ (∑ i : r, (Wdown a i * B i b) * φ (z i b v)) - Y a b
  let dres : m → p → EuclideanSpace ℝ (r × m) →L[ℝ] ℝ :=
    fun a b ↦ ∑ i : r, (Wdown a i * B i b * φ' (z i b (e M))) • dz i b
  have hres : ∀ a b, HasFDerivAt (res a b) (dres a b) (e M) := by
    intro a b
    have hsum : HasFDerivAt
        (fun v ↦ ∑ i : r, (Wdown a i * B i b) * φ (z i b v)) (dres a b) (e M) := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcomp : HasFDerivAt (fun v ↦ φ (z i b v))
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' (z i b (e M)))).comp
            (dz i b)) (e M) :=
        (hφ (z i b (e M))).hasFDerivAt.comp (e M) (hz i b (e M))
      refine (hcomp.const_mul (Wdown a i * B i b)).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      ring
    exact hsum.sub_const (Y a b)
  let L₀ : EuclideanSpace ℝ (r × m) →L[ℝ] ℝ :=
    ∑ a : m, ∑ b : p, ((2 : ℝ) * res a b (e M)) • dres a b
  have hloss : HasFDerivAt (fun v ↦ ∑ a : m, ∑ b : p, (res a b v) ^ 2) L₀ (e M) := by
    refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ ?_
    simpa only [sq] using ((hres a b).fun_mul (hres a b)).congr_fderiv
      (by ext v; simp [two_mul, add_mul])
  have hloss_eq : (fun v : EuclideanSpace ℝ (r × m) ↦ hadamardLoss Wdown B X Y φ (e.symm v)) =
      fun v ↦ ∑ a : m, ∑ b : p, (res a b v) ^ 2 := by
    ext v
    rw [hadamardLoss, frobenius_norm_sq_eq_sum_sum_sq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp [res, z, e, Matrix.mul_apply, mul_comm, mul_assoc]
  rw [← hloss_eq] at hloss
  refine hasFDerivAt_matrix_of_euclidean hloss fun H ↦ ?_
  rw [PaperLib.Optimization.frobeniusDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  have heq_res : ∀ a b,
      res a b (e M) = (Wdown * ((M * X).map φ ⊙ B) - Y) a b := by
    intro a b
    simp [res, z, e, Matrix.mul_apply, mul_comm, mul_assoc]
  have heq_z : ∀ i b, z i b (e M) = (M * X) i b := by
    intro i b
    simp [z, e, Matrix.mul_apply, mul_comm]
  have heq_dz : ∀ i b, dz i b (e H) = ∑ c : m, H i c * X c b := by
    intro i b
    simp [dz, e, mul_comm]
  have hdres_eval : ∀ a b,
      dres a b (e H) =
        ∑ i : r, Wdown a i * B i b * φ' ((M * X) i b) * ∑ c : m, H i c * X c b := by
    intro a b
    simp [dres, sum_apply, smul_apply, smul_eq_mul, heq_z, heq_dz]
  simp only [L₀, sum_apply, smul_apply, smul_eq_mul]
  set R : Matrix m p ℝ := Wdown * ((M * X).map φ ⊙ B) - Y
  have hterm : ∀ a b,
      2 * res a b (e M) * (dres a b) ((gluMatrixEuclideanCLE r m) H) =
        2 * R a b * ∑ i : r, Wdown a i * B i b * φ' ((M * X) i b) * ∑ c : m, H i c * X c b := by
    intro a b
    rw [heq_res a b]
    exact congrArg (fun t ↦ 2 * R a b * t) (hdres_eval a b)
  simp_rw [hterm]
  let F : m → p → r → m → ℝ := fun a b i c ↦
    2 * R a b * Wdown a i * B i b * φ' ((M * X) i b) * H i c * X c b
  have hLHS :
      (∑ a : m, ∑ b : p, 2 * R a b *
        ∑ i : r, Wdown a i * B i b * φ' ((M * X) i b) * ∑ c : m, H i c * X c b) =
      ∑ a : m, ∑ b : p, ∑ i : r, ∑ c : m, F a b i c := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [F]
    ring
  have hRHS :
      (∑ i : r, ∑ c : m, hadamardGrad Wdown B X Y φ φ' M i c * H i c) =
      ∑ i : r, ∑ c : m, ∑ b : p, ∑ a : m, F a b i c := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hentry : hadamardGrad Wdown B X Y φ φ' M i c =
        2 * ∑ b : p, (∑ a : m, Wdown a i * R a b) * B i b * φ' ((M * X) i b) * X c b := by
      dsimp only [hadamardGrad]
      change
        ((2 : ℝ) • ((((Wdownᵀ * R) ⊙ B) ⊙ (M * X).map φ') * Xᵀ)) i c = _
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.hadamard_apply, Matrix.map_apply, Matrix.transpose_apply]
    rw [hentry]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [F]
    ring
  rw [hLHS, hRHS]
  have hswap1 :
      (∑ a : m, ∑ b : p, ∑ i : r, ∑ c : m, F a b i c) =
      ∑ i : r, ∑ a : m, ∑ b : p, ∑ c : m, F a b i c := by
    have hinner : ∀ a : m,
        (∑ b : p, ∑ i : r, ∑ c : m, F a b i c) =
        ∑ i : r, ∑ b : p, ∑ c : m, F a b i c := fun a ↦ Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ b : p,
      (∑ a : m, ∑ c : m, F a b i c) = ∑ c : m, ∑ a : m, F a b i c :=
    fun b ↦ Finset.sum_comm
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Joint $C^k$ smoothness of `NeuralNetwork.swishGluForward` in `(Wdown, Wup, Wgate)` for every
regularity order `k : WithTop ℕ∞` (including `C^∞`). -/
theorem contDiff_swishGluForward {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X : Matrix m p ℝ) :
    ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swishGluForward θ.1 θ.2.1 θ.2.2 X) := by
  set e : Matrix m p ℝ ≃L[ℝ] EuclideanSpace ℝ (m × p) := gluMatrixEuclideanCLE m p
  have hfun :
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swishGluForward θ.1 θ.2.1 θ.2.2 X) =
      e.symm.toContinuousLinearMap ∘
        (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
          WithLp.toLp 2 (fun q : m × p ↦ swishGluForward θ.1 θ.2.1 θ.2.2 X q.1 q.2)) := by
    ext θ a b
    rfl
  rw [hfun]
  refine e.symm.toContinuousLinearMap.contDiff.comp (contDiff_piLp' 2 fun q ↦ ?_)
  simp only [swishGluForward_apply]
  refine ContDiff.sum fun i _ ↦ ?_
  let pDown : (Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ) →L[ℝ] Matrix m r ℝ :=
    ContinuousLinearMap.fst ℝ (Matrix m r ℝ) (Matrix r m ℝ × Matrix r m ℝ)
  let pRest : (Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ) →L[ℝ]
      (Matrix r m ℝ × Matrix r m ℝ) :=
    ContinuousLinearMap.snd ℝ (Matrix m r ℝ) (Matrix r m ℝ × Matrix r m ℝ)
  let pUp : (Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ) →L[ℝ] Matrix r m ℝ :=
    (ContinuousLinearMap.fst ℝ (Matrix r m ℝ) (Matrix r m ℝ)).comp pRest
  let pGate : (Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ) →L[ℝ] Matrix r m ℝ :=
    (ContinuousLinearMap.snd ℝ (Matrix r m ℝ) (Matrix r m ℝ)).comp pRest
  have hdown : ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦ θ.1 q.1 i) :=
    ((gluEntryCLM q.1 i).comp pDown).contDiff
  have hup : ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦ ∑ c : m, θ.2.1 i c * X c q.2) :=
    ContDiff.sum fun c _ ↦ ((gluEntryCLM i c).comp pUp).contDiff.mul contDiff_const
  have hgate : ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swish (∑ c : m, θ.2.2 i c * X c q.2)) :=
    contDiff_swish.comp
      (ContDiff.sum fun c _ ↦ ((gluEntryCLM i c).comp pGate).contDiff.mul contDiff_const)
  exact hdown.mul (hup.mul hgate)

/-- Joint $C^k$ smoothness of `NeuralNetwork.swishGluLoss` in `(Wdown, Wup, Wgate)` for every
regularity order `k : WithTop ℕ∞` (including `C^∞`). -/
theorem contDiff_swishGluLoss {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X Y : Matrix m p ℝ) :
    ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swishGluLoss X Y θ.1 θ.2.1 θ.2.2) := by
  have hfun :
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swishGluLoss X Y θ.1 θ.2.1 θ.2.2) =
      fun θ ↦ ∑ q : m × p, (swishGluForward θ.1 θ.2.1 θ.2.2 X q.1 q.2 - Y q.1 q.2) ^ 2 := by
    ext θ
    rw [swishGluLoss_def, frobenius_norm_sq_eq_sum_sum_sq, Fintype.sum_prod_type]
    rfl
  rw [hfun]
  refine ContDiff.sum fun q _ ↦ ?_
  have hcoord : ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        swishGluForward θ.1 θ.2.1 θ.2.2 X q.1 q.2) :=
    (gluEntryCLM q.1 q.2).contDiff.comp (contDiff_swishGluForward X)
  exact (hcoord.sub contDiff_const).pow 2

/-- $C^k$ smoothness of `swishGluLoss` in `Wup` alone. -/
theorem contDiff_swishGluLoss_up {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) :
    ContDiff ℝ k (fun Wup : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) := by
  have hfun : (fun Wup : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) =
      fun Wup ↦ ∑ a : m, ∑ b : p,
        ((∑ i : r, Wdown a i *
          ((∑ c : m, Wup i c * X c b) * swish (∑ c : m, Wgate i c * X c b))) - Y a b) ^ 2 := by
    ext Wup
    rw [swishGluLoss_def, frobenius_norm_sq_eq_sum_sum_sq]
    simp [swishGluForward_apply]
  rw [hfun]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
  exact ((ContDiff.sum fun i _ ↦ contDiff_const.mul
    ((ContDiff.sum fun c _ ↦ (gluEntryCLM i c).contDiff.mul contDiff_const).mul
      contDiff_const)).sub contDiff_const).pow 2

/-- $C^k$ smoothness of `swishGluLoss` in `Wgate` alone. -/
theorem contDiff_swishGluLoss_gate {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup : Matrix r m ℝ) :
    ContDiff ℝ k (fun Wgate : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) := by
  have hfun : (fun Wgate : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) =
      fun Wgate ↦ ∑ a : m, ∑ b : p,
        ((∑ i : r, Wdown a i *
          ((∑ c : m, Wup i c * X c b) * swish (∑ c : m, Wgate i c * X c b))) - Y a b) ^ 2 := by
    ext Wgate
    rw [swishGluLoss_def, frobenius_norm_sq_eq_sum_sum_sq]
    simp [swishGluForward_apply]
  rw [hfun]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
  exact ((ContDiff.sum fun i _ ↦ contDiff_const.mul
    (contDiff_const.mul (contDiff_swish.comp
      (ContDiff.sum fun c _ ↦ (gluEntryCLM i c).contDiff.mul contDiff_const)))).sub
    contDiff_const).pow 2

/-- $C^k$ smoothness of `swishGluLoss` in `Wdown` alone. -/
theorem contDiff_swishGluLoss_down {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    ContDiff ℝ k (fun Wdown : Matrix m r ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) := by
  have hfun : (fun Wdown : Matrix m r ℝ ↦ swishGluLoss X Y Wdown Wup Wgate) =
      fun Wdown ↦ 2 *
        PaperLib.Optimization.weightedRidgeObj (swishGluHidden Wup Wgate X) Y (fun _ ↦ 0)
          Wdown := by
    ext Wdown
    exact swishGluLoss_eq_two_mul_weightedRidgeObj_zero X Y Wdown Wup Wgate
  rw [hfun]
  exact contDiff_const.mul (PaperLib.Optimization.contDiff_weightedRidgeObj _ Y _)

/-- **Exact partial Fr\'echet derivative with respect to `Wup`**:
`D_{Wup} L(Wdown, Wup, Wgate)(H) = ⟪swishGluGradUp X Y Wdown Wup Wgate, H⟫_ℝ`. -/
theorem hasFDerivAt_swishGluLoss_up {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wup' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup' Wgate)
      (PaperLib.Optimization.frobeniusDualCLM (swishGluGradUp X Y Wdown Wup Wgate)) Wup := by
  have h := hasFDerivAt_hadamardLoss Wdown ((Wgate * X).map swish) X Y
    (fun z ↦ hasDerivAt_id z) Wup
  have hloss : (fun Wup' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup' Wgate) =
      hadamardLoss Wdown ((Wgate * X).map swish) X Y id := by
    ext Wup'
    rw [swishGluLoss_def, hadamardLoss, swishGluForward_def, gluForward_def, Matrix.map_id]
  have hgrad : swishGluGradUp X Y Wdown Wup Wgate =
      hadamardGrad Wdown ((Wgate * X).map swish) X Y id (fun _ ↦ 1) Wup := by
    ext i c
    simp [swishGluGradUp_def, hadamardGrad, swishGluForward_def, gluForward_def,
      Matrix.mul_apply]
  rw [hloss, hgrad]
  exact h

/-- **Exact partial Fr\'echet derivative with respect to `Wgate`**:
`D_{Wgate} L(Wdown, Wup, Wgate)(H) = ⟪swishGluGradGate X Y Wdown Wup Wgate, H⟫_ℝ`. -/
theorem hasFDerivAt_swishGluLoss_gate {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wgate' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate')
      (PaperLib.Optimization.frobeniusDualCLM (swishGluGradGate X Y Wdown Wup Wgate)) Wgate := by
  have h := hasFDerivAt_hadamardLoss Wdown (Wup * X) X Y hasDerivAt_swish' Wgate
  have hloss : (fun Wgate' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate') =
      hadamardLoss Wdown (Wup * X) X Y swish := by
    ext Wgate'
    rw [swishGluLoss_def, hadamardLoss, swishGluForward_def, gluForward_def,
      Matrix.hadamard_comm (Wup * X) ((Wgate' * X).map swish)]
  have hgrad : swishGluGradGate X Y Wdown Wup Wgate =
      hadamardGrad Wdown (Wup * X) X Y swish swishDeriv Wgate := by
    rw [swishGluGradGate_def, hadamardGrad, swishGluForward_def, gluForward_def,
      Matrix.hadamard_comm (Wup * X) ((Wgate * X).map swish)]
  rw [hloss, hgrad]
  exact h

/-- **Exact partial Fr\'echet derivative with respect to `Wdown`**:
`D_{Wdown} L(Wdown, Wup, Wgate)(K) = ⟪swishGluGradDown X Y Wdown Wup Wgate, K⟫_ℝ`. -/
theorem hasFDerivAt_swishGluLoss_down {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wdown' : Matrix m r ℝ ↦ swishGluLoss X Y Wdown' Wup Wgate)
      (PaperLib.Optimization.frobeniusDualCLM (swishGluGradDown X Y Wdown Wup Wgate)) Wdown := by
  classical
  set Z : Matrix r p ℝ := swishGluHidden Wup Wgate X
  refine hasFDerivAt_matrix_of_quadratic_bound (C := ‖Z‖ ^ 2) fun K ↦ ?_
  have hsub : swishGluLoss X Y (Wdown + K) Wup Wgate - swishGluLoss X Y Wdown Wup Wgate -
      PaperLib.Optimization.frobeniusDualCLM (swishGluGradDown X Y Wdown Wup Wgate) K =
      ‖K * Z‖ ^ 2 := by
    rw [swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
      swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
      PaperLib.Optimization.frobeniusDualCLM_apply]
    have hadd := PaperLib.Optimization.weightedRidgeObj_add_eq Z Y (fun _ ↦ 0) Wdown K
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hadd
    have hgrad_inner : ⟪swishGluGradDown X Y Wdown Wup Wgate, K⟫_ℝ =
        2 * ⟪PaperLib.Optimization.weightedRidgeGrad Z Y (fun _ ↦ 0) Wdown, K⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [swishGluGradDown_def, PaperLib.Optimization.weightedRidgeGrad_def,
        swishGluForward_eq_mul_swishGluHidden, Z, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.mul_diagonal, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [hsub, Real.norm_of_nonneg (sq_nonneg ‖K * Z‖)]
  have hmul := Matrix.frobenius_norm_mul K Z
  nlinarith [norm_nonneg (K * Z), norm_nonneg K, norm_nonneg Z]

/-- Application formula for `fderiv ℝ (fun Wup' ↦ swishGluLoss X Y Wdown Wup' Wgate) Wup H`. -/
theorem fderiv_swishGluLoss_up_apply {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate H : Matrix r m ℝ) :
    fderiv ℝ (fun Wup' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup' Wgate) Wup H =
      ⟪swishGluGradUp X Y Wdown Wup Wgate, H⟫_ℝ := by
  rw [(hasFDerivAt_swishGluLoss_up X Y Wdown Wup Wgate).fderiv,
    PaperLib.Optimization.frobeniusDualCLM_apply]

/-- Application formula for `fderiv ℝ (fun Wgate' ↦ swishGluLoss X Y Wdown Wup Wgate') Wgate H`. -/
theorem fderiv_swishGluLoss_gate_apply {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate H : Matrix r m ℝ) :
    fderiv ℝ (fun Wgate' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup Wgate') Wgate H =
      ⟪swishGluGradGate X Y Wdown Wup Wgate, H⟫_ℝ := by
  rw [(hasFDerivAt_swishGluLoss_gate X Y Wdown Wup Wgate).fderiv,
    PaperLib.Optimization.frobeniusDualCLM_apply]

/-- Application formula for `fderiv ℝ (fun Wdown' ↦ swishGluLoss X Y Wdown' Wup Wgate) Wdown K`. -/
theorem fderiv_swishGluLoss_down_apply {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ)
    (K : Matrix m r ℝ) :
    fderiv ℝ (fun Wdown' : Matrix m r ℝ ↦ swishGluLoss X Y Wdown' Wup Wgate) Wdown K =
      ⟪swishGluGradDown X Y Wdown Wup Wgate, K⟫_ℝ := by
  rw [(hasFDerivAt_swishGluLoss_down X Y Wdown Wup Wgate).fderiv,
    PaperLib.Optimization.frobeniusDualCLM_apply]

end SmoothnessAndFrechet

section DownAndUpLeastSquares

/-- Normal equation for `swishGluDownOpt`: when `Z * Zᵀ` is invertible,
`swishGluDownOpt X Y Wup Wgate * (Z * Zᵀ) = Y * Zᵀ`. -/
theorem swishGluDownOpt_mul {m r p : Type*} [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) :
    swishGluDownOpt X Y Wup Wgate *
        (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ) =
      Y * (swishGluHidden Wup Wgate X)ᵀ := by
  rw [swishGluDownOpt_eq_weightedRidgeSol_zero]
  simpa [PaperLib.Optimization.weightedRidgeNormal_def] using
    PaperLib.Optimization.weightedRidgeSol_mul_normal
      (X := swishGluHidden Wup Wgate X) (d := fun _ ↦ 0)
      (by simpa [PaperLib.Optimization.weightedRidgeNormal_def] using hZ) Y

/-- **Exact quadratic excess identity for the down-projection subproblem**: whenever `Wstar` solves
`Wstar * (Z * Zᵀ) = Y * Zᵀ`, every `Wdown` satisfies
`L(Wdown, Wup, Wgate) - L(Wstar, Wup, Wgate) = ‖(Wdown - Wstar) * Z‖_F^2`. -/
theorem swishGluLoss_sub_eq_of_normal_eq {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {X Y : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ} {Wstar : Matrix m r ℝ}
    (hstat : Wstar * (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ) =
      Y * (swishGluHidden Wup Wgate X)ᵀ)
    (Wdown : Matrix m r ℝ) :
    swishGluLoss X Y Wdown Wup Wgate - swishGluLoss X Y Wstar Wup Wgate =
      ‖(Wdown - Wstar) * swishGluHidden Wup Wgate X‖ ^ 2 := by
  classical
  rw [swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
    swishGluLoss_eq_two_mul_weightedRidgeObj_zero]
  have hexcess := PaperLib.Optimization.weightedRidgeObj_sub_eq_of_normal_eq
    (X := swishGluHidden Wup Wgate X) (Y := Y) (d := fun _ ↦ 0)
    (by simpa [PaperLib.Optimization.weightedRidgeNormal_def] using hstat) Wdown
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hexcess
  linarith

/-- Global optimality of `swishGluDownOpt` whenever `Z * Zᵀ` is invertible. -/
theorem swishGluLoss_ge_swishGluDownOpt {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) :
    swishGluLoss X Y (swishGluDownOpt X Y Wup Wgate) Wup Wgate ≤
      swishGluLoss X Y Wdown Wup Wgate := by
  rw [swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
    swishGluLoss_eq_two_mul_weightedRidgeObj_zero, swishGluDownOpt_eq_weightedRidgeSol_zero]
  have hge := PaperLib.Optimization.weightedRidgeObj_ge_weightedRidgeSol
    (X := swishGluHidden Wup Wgate X) (d := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (by simpa [PaperLib.Optimization.weightedRidgeNormal_def] using hZ) Y Wdown
  linarith

/-- `IsMinOn` global optimality of `swishGluDownOpt` over `Set.univ`. -/
theorem isMinOn_swishGluDownOpt {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) :
    IsMinOn (fun Wdown ↦ swishGluLoss X Y Wdown Wup Wgate) Set.univ
      (swishGluDownOpt X Y Wup Wgate) :=
  fun Wdown _ ↦ swishGluLoss_ge_swishGluDownOpt hZ Y Wdown

/-- Uniqueness of `swishGluDownOpt` when `Z * Zᵀ` is strictly positive definite. -/
theorem eq_swishGluDownOpt_of_swishGluLoss_eq {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ).PosDef)
    (Y : Matrix m p ℝ) {Wdown : Matrix m r ℝ}
    (hW : swishGluLoss X Y Wdown Wup Wgate =
      swishGluLoss X Y (swishGluDownOpt X Y Wup Wgate) Wup Wgate) :
    Wdown = swishGluDownOpt X Y Wup Wgate := by
  rw [swishGluDownOpt_eq_weightedRidgeSol_zero]
  refine PaperLib.Optimization.eq_weightedRidgeSol_of_weightedRidgeObj_eq
    (by simpa [PaperLib.Optimization.weightedRidgeNormal_def] using hZ) Y ?_
  rw [swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
    swishGluLoss_eq_two_mul_weightedRidgeObj_zero, swishGluDownOpt_eq_weightedRidgeSol_zero] at hW
  linarith

/-- Unconditional normal equation for `swishGluDownPinv` (even when `Z * Zᵀ` is singular):
`swishGluDownPinv X Y Wup Wgate * (Z * Zᵀ) = Y * Zᵀ`. -/
theorem swishGluDownPinv_mul {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluDownPinv X Y Wup Wgate *
        (swishGluHidden Wup Wgate X * (swishGluHidden Wup Wgate X)ᵀ) =
      Y * (swishGluHidden Wup Wgate X)ᵀ := by
  classical
  rw [swishGluDownPinv_eq_weightedRidgePinvSol_zero]
  simpa [PaperLib.Optimization.weightedRidgeNormal_def] using
    PaperLib.Optimization.weightedRidgePinvSol_mul_normal
      (X := swishGluHidden Wup Wgate X) (d := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl) Y

/-- Unconditional global optimality of `swishGluDownPinv` without requiring invertibility of
`Z * Zᵀ`. -/
theorem swishGluLoss_ge_swishGluDownPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) (Wdown : Matrix m r ℝ) :
    swishGluLoss X Y (swishGluDownPinv X Y Wup Wgate) Wup Wgate ≤
      swishGluLoss X Y Wdown Wup Wgate := by
  classical
  rw [swishGluLoss_eq_two_mul_weightedRidgeObj_zero,
    swishGluLoss_eq_two_mul_weightedRidgeObj_zero, swishGluDownPinv_eq_weightedRidgePinvSol_zero]
  have hge := PaperLib.Optimization.weightedRidgeObj_ge_weightedRidgePinvSol
    (X := swishGluHidden Wup Wgate X) (d := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl) Y Wdown
  linarith

/-- `IsMinOn` global optimality of `swishGluDownPinv` over `Set.univ`. -/
theorem isMinOn_swishGluDownPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    IsMinOn (fun Wdown ↦ swishGluLoss X Y Wdown Wup Wgate) Set.univ
      (swishGluDownPinv X Y Wup Wgate) :=
  fun Wdown _ ↦ swishGluLoss_ge_swishGluDownPinv X Y Wup Wgate Wdown

/-- Vectorized linear operator action of `swishGluUpDesign`:
`(M_up *ᵥ vec(Wup)) (i, k) = swishGluForward Wdown Wup Wgate X i k`. -/
theorem swishGluUpDesign_mulVec {m r p : Type*} [Fintype m] [Fintype r]
    (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) (ik : m × p) :
    (swishGluUpDesign Wdown Wgate X *ᵥ fun ab : r × m ↦ Wup ab.1 ab.2) ik =
      swishGluForward Wdown Wup Wgate X ik.1 ik.2 := by
  simp only [Matrix.mulVec, dotProduct, swishGluUpDesign_apply, swishGluForward_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Vectorized least-squares residual identity for `Wup`**:
`L(Wdown, Wup, Wgate) = ∑ ik, ((M_up *ᵥ vec(Wup)) ik - Y ik.1 ik.2)^2`. -/
theorem swishGluLoss_eq_sum_sq_upDesign {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluLoss X Y Wdown Wup Wgate =
      ∑ ik : m × p,
        ((swishGluUpDesign Wdown Wgate X *ᵥ fun ab : r × m ↦ Wup ab.1 ab.2) ik -
          Y ik.1 ik.2) ^ 2 := by
  rw [swishGluLoss_def, frobenius_norm_sq_eq_sum_sum_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [swishGluUpDesign_mulVec Wdown Wup Wgate X (i, k), Matrix.sub_apply]

/-- Euclidean norm-squared version of `swishGluLoss_eq_sum_sq_upDesign` in
`EuclideanSpace ℝ (m × p)`. -/
theorem swishGluLoss_eq_euclidean_norm_sq_upDesign {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    swishGluLoss X Y Wdown Wup Wgate =
      ‖WithLp.toLp 2 (swishGluUpDesign Wdown Wgate X *ᵥ fun ab : r × m ↦ Wup ab.1 ab.2) -
        WithLp.toLp 2 (fun ik : m × p ↦ Y ik.1 ik.2)‖ ^ 2 := by
  rw [swishGluLoss_eq_sum_sq_upDesign, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun ik _ ↦ ?_
  rfl

/-- **Up-projection least-squares equivalence**: `Wup` globally minimizes
`Wup' ↦ L(Wdown, Wup', Wgate)` over `Matrix r m ℝ` if and only if `vec(Wup)` globally minimizes
the Euclidean least-squares objective `u ↦ ∑ ik, ((M_up *ᵥ u) ik - Y ik.1 ik.2)^2` over
`r × m → ℝ`. -/
theorem isMinOn_swishGluLoss_up_iff_leastSquares {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    IsMinOn (fun Wup' : Matrix r m ℝ ↦ swishGluLoss X Y Wdown Wup' Wgate) Set.univ Wup ↔
      IsMinOn
        (fun u : r × m → ℝ ↦
          ∑ ik : m × p, ((swishGluUpDesign Wdown Wgate X *ᵥ u) ik - Y ik.1 ik.2) ^ 2)
        Set.univ (fun ab : r × m ↦ Wup ab.1 ab.2) := by
  constructor
  · intro hmin u _
    have h : swishGluLoss X Y Wdown Wup Wgate ≤
        swishGluLoss X Y Wdown (Matrix.of fun a b ↦ u (a, b)) Wgate :=
      hmin (Set.mem_univ _)
    rw [swishGluLoss_eq_sum_sq_upDesign, swishGluLoss_eq_sum_sq_upDesign] at h
    exact h
  · intro hmin Wup' _
    have h :
        (∑ ik : m × p,
          ((swishGluUpDesign Wdown Wgate X *ᵥ fun ab : r × m ↦ Wup ab.1 ab.2) ik -
            Y ik.1 ik.2) ^ 2) ≤
        ∑ ik : m × p,
          ((swishGluUpDesign Wdown Wgate X *ᵥ fun ab : r × m ↦ Wup' ab.1 ab.2) ik -
            Y ik.1 ik.2) ^ 2 :=
      hmin (Set.mem_univ _)
    rw [← swishGluLoss_eq_sum_sq_upDesign, ← swishGluLoss_eq_sum_sq_upDesign] at h
    exact h

end DownAndUpLeastSquares

section Witnesses

/-- Concrete $2 \times 2 \times 2$ Swish-GLU gradient witness: on `X = Y = 1` and
`Wdown = Wup = 1`, setting `Wgate = 0` gives `swishGluGradGate 1 1 1 1 0 = -1 ≠ 0` (while
`swishGluGradUp 1 1 1 1 0 = 0`), whereas `Wgate = 1` gives `swishGluGradUp 1 1 1 1 1 ≠ 0`. -/
theorem swishGluGrad_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wdown : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wup : Matrix (Fin 2) (Fin 2) ℝ := 1
    swishGluGradGate X Y Wdown Wup 0 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    swishGluGradGate X Y Wdown Wup 0 ≠ 0 ∧
    swishGluGradUp X Y Wdown Wup 1 ≠ 0 := by
  intro X Y Wdown Wup
  have hgate_eq : swishGluGradGate X Y Wdown Wup 0 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Wdown, Wup, swishGluGradGate_def, swishGluForward_def, gluForward_def,
        swishDeriv_def]
  have hgate_ne : swishGluGradGate X Y Wdown Wup 0 ≠ 0 := by
    intro h
    have h00 : swishGluGradGate X Y Wdown Wup 0 0 0 = 0 := by simp [h]
    rw [hgate_eq] at h00
    norm_num at h00
  have hup_ne : swishGluGradUp X Y Wdown Wup 1 ≠ 0 := by
    intro h
    have h00 : swishGluGradUp X Y Wdown Wup 1 0 0 = 0 := by simp [h]
    have hval : swishGluGradUp X Y Wdown Wup 1 0 0 = 2 * ((swish 1 - 1) * swish 1) := by
      simp [X, Y, Wdown, Wup, swishGluGradUp_def, swishGluForward_def, gluForward_def]
    rw [hval] at h00
    have hpos : 0 < swish 1 := (swish_pos_iff 1).mpr one_pos
    have hlt : swish 1 < 1 := by
      rw [swish_def, one_mul]
      exact Real.sigmoid_lt_one 1
    nlinarith
  exact ⟨hgate_eq, hgate_ne, hup_ne⟩

end Witnesses

end NeuralNetwork

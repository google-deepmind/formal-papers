module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Log-Domain Interior-Point Method for Convex Quadratic Programming

Foundational definitions and theorems for the log-domain interior-point method (LDIPM) of
Permenter (2021) for inequality-constrained convex quadratic programs
$\min_{z} \frac{1}{2} z^\top H z + c^\top z$ subject to $A z + b \ge 0$ over canonical `Matrix`
carriers on $\mathbb{R}$:

- Positive-definite diagonal log-domain scaling `Optimization.InteriorPoint.logDomainScaling`
  ($\Phi(\gamma) = \mathrm{diag}(e^{2\gamma})$) and normal-equation matrix
  `Optimization.InteriorPoint.logDomainNormalMatrix` ($A^\top \Phi(\gamma) A + H$).
- Log-domain central-path equations `Optimization.InteriorPoint.IsLogDomainCentralPath` and
  linearized log-domain Newton step equations `Optimization.InteriorPoint.IsLogDomainNewtonStep`.
- Closed-form Newton primal iterate `Optimization.InteriorPoint.logDomainNewtonPrimal` and Newton
  direction `Optimization.InteriorPoint.logDomainNewtonDir`, with existence, uniqueness, and
  equivalence (`Optimization.InteriorPoint.isLogDomainNewtonStep_iff_eq`).
- Primal-dual feasibility, complementarity residual identity
  $\lVert s \circ \lambda \rVert_1 = \eta (m - \lVert d \rVert_2^2)$, and weak-duality
  suboptimality bound $\frac{1}{2} z^\top H z + c^\top z \le \frac{1}{2} (z')^\top H z' +
  c^\top z' + m \eta$ whenever $\lVert d \rVert_\infty \le 1$
  (`Optimization.InteriorPoint.logDomain_primalDualFeasible_of_norm_le_one`,
  `Optimization.InteriorPoint.logDomain_suboptimality_bound_of_norm_le_one`).
- Affine parameterization of $d(\gamma, \eta)$ in $\eta^{-1/2}$, exact $2m$-inequality
  characterization of $\lVert d(\gamma, \eta) \rVert_\infty \le 1$, longstep penalty update
  `Optimization.InteriorPoint.longstepEtaStar`, and output suboptimality upon termination.

## Main declarations

- `Optimization.InteriorPoint.logDomainScaling`, `Optimization.InteriorPoint.logDomainNormalMatrix`,
  `Optimization.InteriorPoint.posDef_logDomainNormalMatrix`.
- `Optimization.InteriorPoint.IsLogDomainCentralPath`,
  `Optimization.InteriorPoint.IsLogDomainNewtonStep`,
  `Optimization.InteriorPoint.logDomainNewtonPrimal`,
  `Optimization.InteriorPoint.logDomainNewtonDir`,
  `Optimization.InteriorPoint.isLogDomainNewtonStep_iff_eq`.
- `Optimization.InteriorPoint.logDomainDualVar`, `Optimization.InteriorPoint.logDomainPrimalSlack`,
  `Optimization.InteriorPoint.logDomain_primalDualFeasible_of_norm_le_one`,
  `Optimization.InteriorPoint.logDomain_suboptimality_bound_of_norm_le_one`.
- `Optimization.InteriorPoint.logDomainNewtonDirConst`,
  `Optimization.InteriorPoint.logDomainNewtonDirSlope`,
  `Optimization.InteriorPoint.logDomainNewtonDir_eq_const_add_invSqrt`,
  `Optimization.InteriorPoint.norm_logDomainNewtonDir_le_one_iff`,
  `Optimization.InteriorPoint.longstepEtaStar`, `Optimization.InteriorPoint.longstepStep`,
  `Optimization.InteriorPoint.longstepIter`,
  `Optimization.InteriorPoint.longstep_output_feasible_and_suboptimal`,
  `Optimization.InteriorPoint.logDomain_witness_fin2`.

## References

* Jordan Leung, Frank Permenter, Ilya V. Kolmanovsky, *A Computationally Governed Log-domain
  Interior-point Method for Model Predictive Control*, arXiv:2205.05648 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Log-Domain Scaling and Normal Equations -/

section ScalingAndNormalMatrix

variable {ιp ιm : Type*}

/-- The **log-domain diagonal scaling matrix**
$\Phi(\gamma) = \mathrm{diag}(e^{2\gamma}) \in M_{\iota_m}(\mathbb{R})$ for
$\gamma : \iota_m \to \mathbb{R}$. -/
noncomputable def logDomainScaling [DecidableEq ιm] (γ : ιm → ℝ) : Matrix ιm ιm ℝ :=
  Matrix.diagonal fun i ↦ Real.exp (2 * γ i)

/-- Definitional formula for `logDomainScaling`. -/
theorem logDomainScaling_def [DecidableEq ιm] (γ : ιm → ℝ) :
    logDomainScaling γ = Matrix.diagonal fun i ↦ Real.exp (2 * γ i) := rfl

/-- Diagonal entry evaluation of `logDomainScaling`. -/
@[simp, grind =]
lemma logDomainScaling_apply_same [DecidableEq ιm] (γ : ιm → ℝ) (i : ιm) :
    logDomainScaling γ i i = Real.exp (2 * γ i) := by
  simp [logDomainScaling_def]

/-- Off-diagonal entry evaluation of `logDomainScaling`. -/
@[simp, grind =]
lemma logDomainScaling_apply_ne [DecidableEq ιm] (γ : ιm → ℝ) {i j : ιm} (hij : i ≠ j) :
    logDomainScaling γ i j = 0 := by
  simp [logDomainScaling_def, hij]

/-- Symmetry of `logDomainScaling γ`. -/
theorem isSymm_logDomainScaling [DecidableEq ιm] (γ : ιm → ℝ) :
    (logDomainScaling γ).IsSymm := by
  rw [logDomainScaling_def]; exact Matrix.isSymm_diagonal _

/-- Action of `logDomainScaling γ` on a vector `v : ιm → ℝ`. -/
theorem logDomainScaling_mulVec [Fintype ιm] [DecidableEq ιm] (γ v : ιm → ℝ) :
    logDomainScaling γ *ᵥ v = fun i ↦ Real.exp (2 * γ i) * v i := by
  ext i; simp [logDomainScaling_def, Matrix.mulVec_diagonal]

/-- The **log-domain Newton normal matrix**
$G(\gamma) = A^\top \Phi(\gamma) A + H \in M_{\iota_p}(\mathbb{R})$. -/
noncomputable def logDomainNormalMatrix [Fintype ιm] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) : Matrix ιp ιp ℝ :=
  Aᵀ * logDomainScaling γ * A + H

/-- Definitional formula for `logDomainNormalMatrix`. -/
theorem logDomainNormalMatrix_def [Fintype ιm] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) :
    logDomainNormalMatrix H A γ = Aᵀ * logDomainScaling γ * A + H := rfl

/-- Symmetry of `logDomainNormalMatrix H A γ` when `H` is symmetric. -/
theorem isSymm_logDomainNormalMatrix [Fintype ιm] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} (hH : H.IsSymm) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) :
    (logDomainNormalMatrix H A γ).IsSymm := by
  rw [logDomainNormalMatrix_def]
  refine Matrix.IsSymm.add ?_ hH
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_logDomainScaling γ).eq, Matrix.mul_assoc]

/-- Quadratic-form expansion for `logDomainNormalMatrix H A γ`. -/
theorem dotProduct_logDomainNormalMatrix_mulVec [Fintype ιp] [Fintype ιm] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) (x : ιp → ℝ) :
    x ⬝ᵥ (logDomainNormalMatrix H A γ *ᵥ x) =
      (∑ i : ιm, Real.exp (2 * γ i) * (A *ᵥ x) i ^ 2) + x ⬝ᵥ (H *ᵥ x) := by
  rw [logDomainNormalMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ,
    Matrix.vecMul_transpose, logDomainScaling_mulVec]
  congr 1
  simp only [dotProduct, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive definiteness of $A^\top \Phi(\gamma) A + H$ for all $\gamma : \iota_m \to \mathbb{R}$
whenever $H \succeq 0$ and $A^\top A + H \succ 0$. -/
theorem posDef_logDomainNormalMatrix [Finite ιp] [Fintype ιm] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef) (γ : ιm → ℝ) :
    (logDomainNormalMatrix H A γ).PosDef := by
  have := Fintype.ofFinite ιp
  have hSymm : (logDomainNormalMatrix H A γ).IsSymm :=
    isSymm_logDomainNormalMatrix hH.isHermitian.isSymm A γ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro x hx
  simp only [star_trivial, dotProduct_logDomainNormalMatrix_mulVec]
  have hQuadH : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x
  have hSumNonneg : 0 ≤ ∑ i : ιm, Real.exp (2 * γ i) * (A *ᵥ x) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hPosHA : 0 < x ⬝ᵥ ((Aᵀ * A + H) *ᵥ x) := by
    simpa only [star_trivial] using hHA.dotProduct_mulVec_pos hx
  have hQuadHA : x ⬝ᵥ ((Aᵀ * A + H) *ᵥ x) =
      (∑ i : ιm, (A *ᵥ x) i ^ 2) + x ⬝ᵥ (H *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ,
      Matrix.vecMul_transpose]
    congr 1
    simp only [dotProduct, sq]
  by_contra hLe
  push Not at hLe
  have hEqZero : (∑ i : ιm, Real.exp (2 * γ i) * (A *ᵥ x) i ^ 2) + x ⬝ᵥ (H *ᵥ x) = 0 :=
    le_antisymm hLe (add_nonneg hSumNonneg hQuadH)
  have hSumZero : ∑ i : ιm, Real.exp (2 * γ i) * (A *ᵥ x) i ^ 2 = 0 :=
    le_antisymm (by linarith) hSumNonneg
  have hHZero : x ⬝ᵥ (H *ᵥ x) = 0 := by linarith
  have hAxZero : ∀ i : ιm, (A *ᵥ x) i = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))] at hSumZero
    intro i
    have hi := hSumZero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hExp | hSq
    · exact absurd hExp (Real.exp_ne_zero _)
    · exact sq_eq_zero_iff.mp hSq
  have hSumAxZero : ∑ i : ιm, (A *ᵥ x) i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hAxZero i]
  linarith

end ScalingAndNormalMatrix

/-! ### 2. Log-Domain Central Path and Linearized Newton Step -/

section CentralPathAndNewtonStep

variable {ιp ιm : Type*}

/-- **Log-domain central-path equations** at homotopy parameter $\eta > 0$:
$\sqrt{\eta} A^\top e^\gamma = H z + c$ and $\sqrt{\eta} e^{-\gamma} = A z + b$. -/
def IsLogDomainCentralPath [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (z : ιp → ℝ) (γ : ιm → ℝ) : Prop :=
  Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) = H *ᵥ z + c ∧
    Real.sqrt η • (fun i ↦ Real.exp (-γ i)) = A *ᵥ z + b

/-- Definitional unfolding of `IsLogDomainCentralPath`. -/
theorem isLogDomainCentralPath_def [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (z : ιp → ℝ) (γ : ιm → ℝ) :
    IsLogDomainCentralPath H c A b η z γ =
      (Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) = H *ᵥ z + c ∧
        Real.sqrt η • (fun i ↦ Real.exp (-γ i)) = A *ᵥ z + b) := rfl

/-- Characterization of `IsLogDomainCentralPath`. -/
@[simp, grind =]
lemma isLogDomainCentralPath_iff [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    {η : ℝ} {z : ιp → ℝ} {γ : ιm → ℝ} :
    IsLogDomainCentralPath H c A b η z γ ↔
      Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) = H *ᵥ z + c ∧
        Real.sqrt η • (fun i ↦ Real.exp (-γ i)) = A *ᵥ z + b :=
  Iff.rfl

/-- **Log-domain Newton direction equations** at $(\gamma, \eta)$:
$\sqrt{\eta} A^\top (e^\gamma + e^\gamma \circ d) = H z + c$ and
$\sqrt{\eta} (e^{-\gamma} - e^{-\gamma} \circ d) = A z + b$. -/
def IsLogDomainNewtonStep [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ d : ιm → ℝ) (z : ιp → ℝ) : Prop :=
  Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) = H *ᵥ z + c ∧
    Real.sqrt η • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) = A *ᵥ z + b

/-- Definitional unfolding of `IsLogDomainNewtonStep`. -/
theorem isLogDomainNewtonStep_def [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ d : ιm → ℝ) (z : ιp → ℝ) :
    IsLogDomainNewtonStep H c A b η γ d z =
      (Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) = H *ᵥ z + c ∧
        Real.sqrt η • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) = A *ᵥ z + b) := rfl

/-- Characterization of `IsLogDomainNewtonStep`. -/
@[simp, grind =]
lemma isLogDomainNewtonStep_iff [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    {η : ℝ} {γ d : ιm → ℝ} {z : ιp → ℝ} :
    IsLogDomainNewtonStep H c A b η γ d z ↔
      Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) = H *ᵥ z + c ∧
        Real.sqrt η • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) = A *ᵥ z + b :=
  Iff.rfl

/-- Closed-form **log-domain Newton primal iterate**
$z(\gamma, \eta) = (A^\top \Phi(\gamma) A + H)^{-1}
(2 \sqrt{\eta} A^\top e^\gamma - (c + A^\top \Phi(\gamma) b))$. -/
noncomputable def logDomainNewtonPrimal [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ : ιm → ℝ) : ιp → ℝ :=
  (logDomainNormalMatrix H A γ)⁻¹ *ᵥ
    ((2 * Real.sqrt η) • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) -
      (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b)))

/-- Definitional formula for `logDomainNewtonPrimal`. -/
theorem logDomainNewtonPrimal_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ : ιm → ℝ) :
    logDomainNewtonPrimal H c A b η γ =
      (logDomainNormalMatrix H A γ)⁻¹ *ᵥ
        ((2 * Real.sqrt η) • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) -
          (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b))) := rfl

/-- Closed-form **log-domain Newton direction**
$d(\gamma, \eta) = \mathbf{1} - \eta^{-1/2} e^\gamma \circ (A z(\gamma, \eta) + b)$. -/
noncomputable def logDomainNewtonDir [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ : ιm → ℝ) : ιm → ℝ :=
  fun i ↦ 1 - (1 / Real.sqrt η) * (Real.exp (γ i) * (A *ᵥ logDomainNewtonPrimal H c A b η γ + b) i)

/-- Definitional formula for `logDomainNewtonDir`. -/
theorem logDomainNewtonDir_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ : ιm → ℝ) :
    logDomainNewtonDir H c A b η γ =
      fun i ↦ 1 -
        (1 / Real.sqrt η) * (Real.exp (γ i) * (A *ᵥ logDomainNewtonPrimal H c A b η γ + b) i) :=
  rfl

/-- Entrywise evaluation of `logDomainNewtonDir`. -/
@[simp, grind =]
lemma logDomainNewtonDir_apply [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (γ : ιm → ℝ) (i : ιm) :
    logDomainNewtonDir H c A b η γ i =
      1 - (1 / Real.sqrt η) *
        (Real.exp (γ i) * (A *ᵥ logDomainNewtonPrimal H c A b η γ + b) i) := rfl

/-- Normal-equation identity for `logDomainNewtonPrimal` when
$A^\top \Phi(\gamma) A + H \succ 0$. -/
theorem logDomainNormalMatrix_mulVec_newtonPrimal [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    (c : ιp → ℝ) (b : ιm → ℝ) (η : ℝ) (γ : ιm → ℝ) :
    logDomainNormalMatrix H A γ *ᵥ logDomainNewtonPrimal H c A b η γ =
      (2 * Real.sqrt η) • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) -
        (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b)) := by
  have hPos : (logDomainNormalMatrix H A γ).PosDef := posDef_logDomainNormalMatrix hH hHA γ
  rw [logDomainNewtonPrimal_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit),
    Matrix.one_mulVec]

/-- **Existence, uniqueness, and closed-form equivalence for the log-domain Newton step**
(Permenter 2021, Theorem 2.1): for $\eta > 0$ and $\gamma : \iota_m \to \mathbb{R}$,
$(d, z)$ solves the linearized log-domain Newton system if and only if
$d = d(\gamma, \eta)$ and $z = z(\gamma, \eta)$. -/
theorem isLogDomainNewtonStep_iff_eq [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {γ d : ιm → ℝ} {z : ιp → ℝ} :
    IsLogDomainNewtonStep H c A b η γ d z ↔
      d = logDomainNewtonDir H c A b η γ ∧ z = logDomainNewtonPrimal H c A b η γ := by
  have hSqrtNe : Real.sqrt η ≠ 0 := Real.sqrt_ne_zero'.mpr hη
  have hPos : (logDomainNormalMatrix H A γ).PosDef := posDef_logDomainNormalMatrix hH hHA γ
  constructor
  · rintro ⟨h1, h2⟩
    have hd : ∀ i, d i = 1 - (1 / Real.sqrt η) * (Real.exp (γ i) * (A *ᵥ z + b) i) := by
      intro i
      have h2i := congrFun h2 i
      simp only [Pi.smul_apply, smul_eq_mul] at h2i
      have hExp : Real.exp (γ i) * Real.exp (-γ i) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hMul : Real.exp (γ i) * (Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) * d i)) =
          Real.exp (γ i) * (A *ᵥ z + b) i := by rw [h2i]
      have hAlg : Real.sqrt η * (1 - d i) = Real.exp (γ i) * (A *ᵥ z + b) i := by
        calc
          Real.sqrt η * (1 - d i)
              = Real.sqrt η * (Real.exp (γ i) * Real.exp (-γ i) * (1 - d i)) := by
                rw [hExp, one_mul]
          _ = Real.exp (γ i) * (Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) * d i)) := by ring
          _ = Real.exp (γ i) * (A *ᵥ z + b) i := hMul
      field_simp [hSqrtNe]
      linarith
    have hzNorm : logDomainNormalMatrix H A γ *ᵥ z =
        (2 * Real.sqrt η) • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) -
          (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b)) := by
      ext j
      have h1j := congrFun h1 j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1j
      have hVecEq : (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) =
          (fun i ↦ 2 * Real.exp (γ i) -
            (1 / Real.sqrt η) * (Real.exp (2 * γ i) * (A *ᵥ z + b) i)) := by
        ext i
        rw [hd i]
        have hExp2 : Real.exp (2 * γ i) = Real.exp (γ i) * Real.exp (γ i) := by
          rw [two_mul, Real.exp_add]
        rw [hExp2]
        field_simp [hSqrtNe]
        ring
      rw [hVecEq] at h1j
      have hLhs : (logDomainNormalMatrix H A γ *ᵥ z) j =
          (Aᵀ *ᵥ (logDomainScaling γ *ᵥ (A *ᵥ z))) j + (H *ᵥ z) j := by
        rw [logDomainNormalMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hLhs]
      have h1j' : (2 * Real.sqrt η) * (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) j -
          (Aᵀ *ᵥ (logDomainScaling γ *ᵥ (A *ᵥ z + b))) j = (H *ᵥ z) j + c j := by
        rw [logDomainScaling_mulVec]
        simp only [Matrix.mulVec, dotProduct] at h1j ⊢
        calc
          (2 * Real.sqrt η) * ∑ i, Aᵀ j i * Real.exp (γ i) -
              ∑ i, Aᵀ j i * (Real.exp (2 * γ i) * (A *ᵥ z + b) i)
              = Real.sqrt η * ∑ i, Aᵀ j i *
                  (2 * Real.exp (γ i) -
                    1 / Real.sqrt η * (Real.exp (2 * γ i) * (A *ᵥ z + b) i)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                field_simp [hSqrtNe]
          _ = (H *ᵥ z) j + c j := h1j
      have hDist : (Aᵀ *ᵥ (logDomainScaling γ *ᵥ (A *ᵥ z + b))) j =
          (Aᵀ *ᵥ (logDomainScaling γ *ᵥ (A *ᵥ z))) j +
            (Aᵀ *ᵥ (logDomainScaling γ *ᵥ b)) j := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1j' ⊢
      linarith
    have hz : z = logDomainNewtonPrimal H c A b η γ := by
      apply hPos.mulVec_injective
      rw [hzNorm, logDomainNormalMatrix_mulVec_newtonPrimal hH hHA c b η γ]
    refine ⟨?_, hz⟩
    ext i
    rw [hd i, hz, logDomainNewtonDir_apply]
  · rintro ⟨rfl, rfl⟩
    have hzNorm := logDomainNormalMatrix_mulVec_newtonPrimal hH hHA c b η γ
    refine ⟨?_, ?_⟩
    · ext j
      have hzj := congrFun hzNorm j
      have hLhs : (logDomainNormalMatrix H A γ *ᵥ logDomainNewtonPrimal H c A b η γ) j =
          (Aᵀ *ᵥ (logDomainScaling γ *ᵥ (A *ᵥ logDomainNewtonPrimal H c A b η γ))) j +
            (H *ᵥ logDomainNewtonPrimal H c A b η γ) j := by
        rw [logDomainNormalMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hLhs, logDomainScaling_mulVec, logDomainScaling_mulVec] at hzj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        logDomainNewtonDir_apply] at hzj ⊢
      have hExp2 : ∀ i, Real.exp (γ i) * Real.exp (γ i) = Real.exp (2 * γ i) := by
        intro i; rw [two_mul, Real.exp_add]
      simp only [Matrix.mulVec, dotProduct] at hzj ⊢
      have hSum : ∑ i, Aᵀ j i * (Real.exp (γ i) + Real.exp (γ i) *
          (1 - 1 / Real.sqrt η * (Real.exp (γ i) *
            ((∑ k, A i k * logDomainNewtonPrimal H c A b η γ k) + b i)))) =
          2 * ∑ i, Aᵀ j i * Real.exp (γ i) -
            (1 / Real.sqrt η) * (∑ i, Aᵀ j i * (Real.exp (2 * γ i) *
              (∑ k, A i k * logDomainNewtonPrimal H c A b η γ k)) +
              ∑ i, Aᵀ j i * (Real.exp (2 * γ i) * b i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hExp2 i]
        field_simp [hSqrtNe]
        ring
      rw [hSum]
      have hMul : Real.sqrt η * (2 * ∑ i, Aᵀ j i * Real.exp (γ i) -
          1 / Real.sqrt η * (∑ i, Aᵀ j i * (Real.exp (2 * γ i) *
            (∑ k, A i k * logDomainNewtonPrimal H c A b η γ k)) +
            ∑ i, Aᵀ j i * (Real.exp (2 * γ i) * b i))) =
          2 * Real.sqrt η * ∑ i, Aᵀ j i * Real.exp (γ i) -
            (∑ i, Aᵀ j i * (Real.exp (2 * γ i) *
              (∑ k, A i k * logDomainNewtonPrimal H c A b η γ k)) +
              ∑ i, Aᵀ j i * (Real.exp (2 * γ i) * b i)) := by
        field_simp [hSqrtNe]
      linarith
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul, logDomainNewtonDir_apply, Pi.add_apply]
      have hExp : Real.exp (-γ i) * Real.exp (γ i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) *
            (1 - 1 / Real.sqrt η * (Real.exp (γ i) *
              ((A *ᵥ logDomainNewtonPrimal H c A b η γ) i + b i))))
            = Real.sqrt η * (1 / Real.sqrt η) * (Real.exp (-γ i) * Real.exp (γ i)) *
                ((A *ᵥ logDomainNewtonPrimal H c A b η γ) i + b i) := by ring
        _ = (A *ᵥ logDomainNewtonPrimal H c A b η γ) i + b i := by
            rw [hExp, mul_one, mul_one_div_cancel hSqrtNe, one_mul]

/-- Uniqueness corollary of `isLogDomainNewtonStep_iff_eq`. -/
theorem IsLogDomainNewtonStep.eq_dir_and_primal [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {γ d : ιm → ℝ} {z : ιp → ℝ}
    (hStep : IsLogDomainNewtonStep H c A b η γ d z) :
    d = logDomainNewtonDir H c A b η γ ∧ z = logDomainNewtonPrimal H c A b η γ :=
  (isLogDomainNewtonStep_iff_eq hH hHA hη).mp hStep

end CentralPathAndNewtonStep

/-! ### 3. Primal-Dual Feasibility and Weak-Duality Suboptimality Bound -/

section PrimalDualFeasibility

variable {ιp ιm : Type*}

/-- The **log-domain Newton dual variable**
$\lambda(\eta, \gamma, d) = \sqrt{\eta}(e^\gamma + e^\gamma \circ d)$. -/
noncomputable def logDomainDualVar (η : ℝ) (γ d : ιm → ℝ) : ιm → ℝ :=
  Real.sqrt η • fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i

/-- Definitional formula for `logDomainDualVar`. -/
theorem logDomainDualVar_def (η : ℝ) (γ d : ιm → ℝ) :
    logDomainDualVar η γ d =
      Real.sqrt η • fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i := rfl

/-- Entrywise evaluation of `logDomainDualVar`. -/
@[simp, grind =]
lemma logDomainDualVar_apply (η : ℝ) (γ d : ιm → ℝ) (i : ιm) :
    logDomainDualVar η γ d i = Real.sqrt η * (Real.exp (γ i) + Real.exp (γ i) * d i) := rfl

/-- The **log-domain Newton primal slack variable**
$s(\eta, \gamma, d) = \sqrt{\eta}(e^{-\gamma} - e^{-\gamma} \circ d)$. -/
noncomputable def logDomainPrimalSlack (η : ℝ) (γ d : ιm → ℝ) : ιm → ℝ :=
  Real.sqrt η • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i

/-- Definitional formula for `logDomainPrimalSlack`. -/
theorem logDomainPrimalSlack_def (η : ℝ) (γ d : ιm → ℝ) :
    logDomainPrimalSlack η γ d =
      Real.sqrt η • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i := rfl

/-- Entrywise evaluation of `logDomainPrimalSlack`. -/
@[simp, grind =]
lemma logDomainPrimalSlack_apply (η : ℝ) (γ d : ιm → ℝ) (i : ιm) :
    logDomainPrimalSlack η γ d i = Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) * d i) := rfl

/-- Componentwise product identity $s_i \lambda_i = \eta (1 - d_i^2)$ for $\eta \ge 0$. -/
theorem logDomainPrimalSlack_mul_logDomainDualVar
    {η : ℝ} (hη : 0 ≤ η) (γ d : ιm → ℝ) (i : ιm) :
    logDomainPrimalSlack η γ d i * logDomainDualVar η γ d i = η * (1 - d i ^ 2) := by
  simp only [logDomainPrimalSlack_apply, logDomainDualVar_apply]
  have hExp : Real.exp (-γ i) * Real.exp (γ i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) * d i) *
        (Real.sqrt η * (Real.exp (γ i) + Real.exp (γ i) * d i))
        = (Real.sqrt η * Real.sqrt η) * (Real.exp (-γ i) * Real.exp (γ i)) *
            ((1 - d i) * (1 + d i)) := by ring
    _ = η * 1 * (1 - d i ^ 2) := by rw [Real.mul_self_sqrt hη, hExp]; ring
    _ = η * (1 - d i ^ 2) := by ring

/-- **Primal-dual feasibility and $\ell_1$-complementarity identity**
(Permenter 2021, Lemma 3.3): if $\eta > 0$ and $\lVert d(\gamma, \eta) \rVert_\infty \le 1$,
then $(z, s, \lambda)$ satisfies $A z + b = s$, $A^\top \lambda = H z + c$, $\lambda \ge 0$,
$s \ge 0$, and $\sum_i \lvert s_i \lambda_i \rvert = \eta (m - \sum_i d_i^2)$. -/
theorem logDomain_primalDualFeasible_of_norm_le_one [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    (c : ιp → ℝ) (b : ιm → ℝ) {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ)
    (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1) :
    let d := logDomainNewtonDir H c A b η γ
    let z := logDomainNewtonPrimal H c A b η γ
    let lam := logDomainDualVar η γ d
    let s := logDomainPrimalSlack η γ d
    A *ᵥ z + b = s ∧ Aᵀ *ᵥ lam = H *ᵥ z + c ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ s i) ∧
      (∑ i : ιm, |s i * lam i|) = η * ((Fintype.card ιm : ℝ) - ∑ i : ιm, d i ^ 2) := by
  intro d z lam s
  have hStep : IsLogDomainNewtonStep H c A b η γ d z :=
    (isLogDomainNewtonStep_iff_eq hH hHA hη).mpr ⟨rfl, rfl⟩
  have hCoord : ∀ i : ιm, |d i| ≤ 1 := by
    intro i
    exact (norm_le_pi_norm d i).trans hd
  have hLamNonneg : ∀ i : ιm, 0 ≤ lam i := by
    intro i
    have hdi : -1 ≤ d i := (abs_le.mp (hCoord i)).1
    simp only [lam, logDomainDualVar_apply]
    have hFac : Real.exp (γ i) + Real.exp (γ i) * d i = Real.exp (γ i) * (1 + d i) := by ring
    rw [hFac]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_nonneg _) (by linarith))
  have hSNonneg : ∀ i : ιm, 0 ≤ s i := by
    intro i
    have hdi : d i ≤ 1 := (abs_le.mp (hCoord i)).2
    simp only [s, logDomainPrimalSlack_apply]
    have hFac : Real.exp (-γ i) - Real.exp (-γ i) * d i = Real.exp (-γ i) * (1 - d i) := by ring
    rw [hFac]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_nonneg _) (by linarith))
  have hDualEq : Aᵀ *ᵥ lam = H *ᵥ z + c := by
    have h1 := hStep.1
    rw [← Matrix.mulVec_smul] at h1
    exact h1
  refine ⟨by simpa [s, logDomainPrimalSlack_def] using hStep.2.symm,
    hDualEq, hLamNonneg, hSNonneg, ?_⟩
  have hSum : (∑ i : ιm, |s i * lam i|) = ∑ i : ιm, η * (1 - d i ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hSNonneg i) (hLamNonneg i))]
    exact logDomainPrimalSlack_mul_logDomainDualVar hη.le γ d i
  rw [hSum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- **Weak-duality suboptimality bound**: when $H \succeq 0$, $\eta > 0$,
$\lVert d(\gamma, \eta) \rVert_\infty \le 1$, and $z'$ is any primal-feasible vector
($A z' + b \ge 0$), the Newton iterate $z = z(\gamma, \eta)$ satisfies
$\frac{1}{2} z^\top H z + c^\top z \le \frac{1}{2} (z')^\top H z' + c^\top z' + m \eta$. -/
theorem logDomain_suboptimality_bound_of_norm_le_one [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    (c : ιp → ℝ) (b : ιm → ℝ) {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ)
    (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1)
    {z' : ιp → ℝ} (hz' : ∀ i : ιm, 0 ≤ (A *ᵥ z' + b) i) :
    let z := logDomainNewtonPrimal H c A b η γ
    (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤
      (1 / 2 : ℝ) * (z' ⬝ᵥ (H *ᵥ z')) + c ⬝ᵥ z' + (Fintype.card ιm : ℝ) * η := by
  intro z
  obtain ⟨hPrimal, hDual, hLam, hS, hComp⟩ :=
    logDomain_primalDualFeasible_of_norm_le_one hH hHA c b hη γ hd
  set d := logDomainNewtonDir H c A b η γ
  set lam := logDomainDualVar η γ d
  set s := logDomainPrimalSlack η γ d
  have hHSymm : H.IsSymm := hH.isHermitian.isSymm
  have hComm : z' ⬝ᵥ (H *ᵥ z) = z ⬝ᵥ (H *ᵥ z') := hHSymm.dotProduct_mulVec_comm
  have hQuadDiff :
      ((1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z) -
        ((1 / 2 : ℝ) * (z' ⬝ᵥ (H *ᵥ z')) + c ⬝ᵥ z') =
      (H *ᵥ z + c) ⬝ᵥ (z - z') - (1 / 2 : ℝ) * ((z - z') ⬝ᵥ (H *ᵥ (z - z'))) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub,
      add_dotProduct, add_dotProduct, dotProduct_comm (H *ᵥ z) z, dotProduct_comm (H *ᵥ z) z']
    linarith
  have hQuadNonneg : 0 ≤ (z - z') ⬝ᵥ (H *ᵥ (z - z')) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (z - z')
  have hDualDot : (H *ᵥ z + c) ⬝ᵥ (z - z') = lam ⬝ᵥ s - lam ⬝ᵥ (A *ᵥ z' + b) := by
    rw [← hDual, dotProduct_comm (Aᵀ *ᵥ lam) (z - z'),
      Matrix.dotProduct_mulVec (z - z') Aᵀ lam, Matrix.vecMul_transpose,
      dotProduct_comm (A *ᵥ (z - z')) lam, Matrix.mulVec_sub]
    have hVec : A *ᵥ z - A *ᵥ z' = s - (A *ᵥ z' + b) := by
      rw [← hPrimal]
      ext i; dsimp only [z]; simp [Pi.add_apply, Pi.sub_apply]
    rw [hVec, dotProduct_sub]
  have hLamFeasNonneg : 0 ≤ lam ⬝ᵥ (A *ᵥ z' + b) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hLam i) (hz' i)
  have hLamSLess : lam ⬝ᵥ s ≤ (Fintype.card ιm : ℝ) * η := by
    have hDotEq : lam ⬝ᵥ s = ∑ i : ιm, |s i * lam i| := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, abs_of_nonneg (mul_nonneg (hS i) (hLam i))]
    rw [hDotEq, hComp]
    have hSumSqNonneg : 0 ≤ ∑ i : ιm, d i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  linarith

end PrimalDualFeasibility

/-! ### 4. Affine Parameterization in $\eta^{-1/2}$ and Longstep Iteration -/

section AffineAndLongstep

variable {ιp ιm : Type*}

/-- Constant part $d_{\mathrm{const}}(\gamma)$ in the decomposition
$d(\gamma, \eta) = d_{\mathrm{const}}(\gamma) + \eta^{-1/2} d_{\mathrm{slope}}(\gamma)$. -/
noncomputable def logDomainNewtonDirConst [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) : ιm → ℝ :=
  fun i ↦ 1 - 2 * Real.exp (γ i) *
    (A *ᵥ ((logDomainNormalMatrix H A γ)⁻¹ *ᵥ (Aᵀ *ᵥ fun j ↦ Real.exp (γ j)))) i

/-- Definitional formula for `logDomainNewtonDirConst`. -/
theorem logDomainNewtonDirConst_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (A : Matrix ιm ιp ℝ) (γ : ιm → ℝ) :
    logDomainNewtonDirConst H A γ =
      fun i ↦ 1 - 2 * Real.exp (γ i) *
        (A *ᵥ ((logDomainNormalMatrix H A γ)⁻¹ *ᵥ (Aᵀ *ᵥ fun j ↦ Real.exp (γ j)))) i := rfl

/-- Slope part $d_{\mathrm{slope}}(\gamma)$ in the decomposition
$d(\gamma, \eta) = d_{\mathrm{const}}(\gamma) + \eta^{-1/2} d_{\mathrm{slope}}(\gamma)$. -/
noncomputable def logDomainNewtonDirSlope [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ : ιm → ℝ) : ιm → ℝ :=
  fun i ↦ Real.exp (γ i) *
    (A *ᵥ ((logDomainNormalMatrix H A γ)⁻¹ *ᵥ (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b))) - b) i

/-- Definitional formula for `logDomainNewtonDirSlope`. -/
theorem logDomainNewtonDirSlope_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ : ιm → ℝ) :
    logDomainNewtonDirSlope H c A b γ =
      fun i ↦ Real.exp (γ i) *
        (A *ᵥ ((logDomainNormalMatrix H A γ)⁻¹ *ᵥ (c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b))) - b) i :=
  rfl

/-- **Affine decomposition of $d(\gamma, \eta)$ in $\eta^{-1/2}$** for $\eta > 0$:
$d(\gamma, \eta) = d_{\mathrm{const}}(\gamma) + \eta^{-1/2} d_{\mathrm{slope}}(\gamma)$. -/
theorem logDomainNewtonDir_eq_const_add_invSqrt [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ) :
    logDomainNewtonDir H c A b η γ =
      logDomainNewtonDirConst H A γ +
        (1 / Real.sqrt η) • logDomainNewtonDirSlope H c A b γ := by
  have hSqrtNe : Real.sqrt η ≠ 0 := Real.sqrt_ne_zero'.mpr hη
  ext i
  simp only [logDomainNewtonDir_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    logDomainNewtonDirConst, logDomainNewtonDirSlope, logDomainNewtonPrimal_def]
  set Ginv := (logDomainNormalMatrix H A γ)⁻¹
  set v1 := Aᵀ *ᵥ fun j ↦ Real.exp (γ j)
  set v2 := c + Aᵀ *ᵥ (logDomainScaling γ *ᵥ b)
  have hMulVec : (A *ᵥ (Ginv *ᵥ ((2 * Real.sqrt η) • v1 - v2))) i + b i =
      (2 * Real.sqrt η) * (A *ᵥ (Ginv *ᵥ v1)) i - ((A *ᵥ (Ginv *ᵥ v2)) i - b i) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hMulVec, Pi.sub_apply]
  field_simp [hSqrtNe]
  ring

/-- **Linear $2m$-inequality characterization of $\lVert d(\gamma, \eta) \rVert_\infty \le 1$**
in terms of $\sigma = \sqrt{\eta} > 0$. -/
theorem norm_logDomainNewtonDir_le_one_iff [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ) :
    ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 ↔
      ∀ i : ιm,
        (logDomainNewtonDirConst H A γ i - 1) * Real.sqrt η ≤
          -logDomainNewtonDirSlope H c A b γ i ∧
        -(logDomainNewtonDirConst H A γ i + 1) * Real.sqrt η ≤
          logDomainNewtonDirSlope H c A b γ i := by
  have hSqrtPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [logDomainNewtonDir_eq_const_add_invSqrt _ _ _ _ hη]
  simp only [Real.norm_eq_abs, abs_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set u := logDomainNewtonDirConst H A γ i
  set w := logDomainNewtonDirSlope H c A b γ i
  set s := Real.sqrt η
  have hSimp : (u + (1 / s) * w) * s = u * s + w := by
    field_simp [hSqrtPos.ne']
  have hLower : -1 ≤ u + (1 / s) * w ↔ -(u + 1) * s ≤ w := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h hSqrtPos.le
      linarith
    · intro h
      refine le_of_mul_le_mul_right ?_ hSqrtPos
      linarith
  have hUpper : u + (1 / s) * w ≤ 1 ↔ (u - 1) * s ≤ -w := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h hSqrtPos.le
      linarith
    · intro h
      refine le_of_mul_le_mul_right ?_ hSqrtPos
      linarith
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hUpper.mp h2, hLower.mp h1⟩,
         fun ⟨h1, h2⟩ ↦ ⟨hLower.mpr h2, hUpper.mpr h1⟩⟩

/-- The **longstep penalty parameter**
$\eta^*(\gamma) = \inf \{ \eta > 0 \mid \lVert d(\gamma, \eta) \rVert_\infty \le 1 \}$. -/
noncomputable def longstepEtaStar [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ : ιm → ℝ) : ℝ :=
  sInf { η : ℝ | 0 < η ∧ ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 }

/-- Definitional formula for `longstepEtaStar`. -/
theorem longstepEtaStar_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ : ιm → ℝ) :
    longstepEtaStar H c A b γ =
      sInf { η : ℝ | 0 < η ∧ ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 } := rfl

/-- Single iteration of the LDIPM longstep algorithm (Algorithm 1): updates $\eta$ via
$\eta^*(\gamma)$ when the feasible $\eta$-set is nonempty and updates
$\gamma \gets \gamma + \alpha^{-1} d(\gamma, \eta')$ with
$\alpha = \max \{ 1, \lVert d(\gamma, \eta') \rVert_\infty^2 \}$. -/
noncomputable def longstepStep [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (state : (ιm → ℝ) × ℝ) : (ιm → ℝ) × ℝ :=
  let γ := state.1
  let η := state.2
  let S := { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 }
  let η' := by
    classical
    exact if S.Nonempty then min η (sInf S) else η
  let d := logDomainNewtonDir H c A b η' γ
  let α := max 1 (‖d‖ ^ 2)
  (γ + (1 / α) • d, η')

/-- $k$-step trajectory of the LDIPM longstep iteration starting from $(\gamma_0, \eta_0)$. -/
noncomputable def longstepIter [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ₀ : ιm → ℝ) (η₀ : ℝ) : ℕ → (ιm → ℝ) × ℝ
  | 0 => (γ₀, η₀)
  | k + 1 => longstepStep H c A b (longstepIter H c A b γ₀ η₀ k)

/-- At step `0`, `longstepIter` equals `(γ₀, η₀)`. -/
@[simp, grind =]
lemma longstepIter_zero [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ₀ : ιm → ℝ) (η₀ : ℝ) :
    longstepIter H c A b γ₀ η₀ 0 = (γ₀, η₀) := rfl

/-- Step recursion for `longstepIter`. -/
@[simp, grind =]
lemma longstepIter_succ [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (γ₀ : ιm → ℝ) (η₀ : ℝ) (k : ℕ) :
    longstepIter H c A b γ₀ η₀ (k + 1) = longstepStep H c A b (longstepIter H c A b γ₀ η₀ k) := rfl

/-- **Output feasibility and suboptimality guarantee upon termination of `Longstep`**
(Permenter 2021, Theorem 3.2): at any terminated state `(γ, η)` satisfying `0 < η`,
`η ≤ η_f`, and `‖d(γ, η)‖_∞ ≤ 1`, the returned primal vector `z = z(γ, η)` satisfies
`A z + b ≥ 0` and `(1 / 2) zᵀ H z + cᵀ z ≤ (1 / 2) (z')ᵀ H z' + cᵀ z' + m * η` for every
feasible `z'`. -/
theorem longstep_output_feasible_and_suboptimal [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    (c : ιp → ℝ) (b : ιm → ℝ) {η η_f : ℝ} (hη : 0 < η) (hηf : η ≤ η_f)
    (γ : ιm → ℝ) (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1) :
    let z := logDomainNewtonPrimal H c A b η γ
    η ≤ η_f ∧ ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 ∧
      (∀ i : ιm, 0 ≤ (A *ᵥ z + b) i) ∧
      (∀ z' : ιp → ℝ, (∀ i : ιm, 0 ≤ (A *ᵥ z' + b) i) →
        (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤
          (1 / 2 : ℝ) * (z' ⬝ᵥ (H *ᵥ z')) + c ⬝ᵥ z' + (Fintype.card ιm : ℝ) * η) := by
  intro z
  obtain ⟨hPrimal, _, _, hS, _⟩ :=
    logDomain_primalDualFeasible_of_norm_le_one hH hHA c b hη γ hd
  refine ⟨hηf, hd, ?_, ?_⟩
  · intro i
    have hi := congrFun hPrimal i
    rw [hi]
    exact hS i
  · intro z' hz'
    exact logDomain_suboptimality_bound_of_norm_le_one hH hHA c b hη γ hd hz'

end AffineAndLongstep

/-! ### 5. Non-Degenerate Intended-Domain Witness on `Fin 2` -/

section ConcreteWitness

/-- **Concrete `Fin 2` non-degenerate witness** for the log-domain QP central path and Newton
system: with $H = I_2 \succ 0$, $A = I_2$, $b = (0, 0)$, $c = (0, 0)$, $\eta = 1$, and
$\gamma = (0, 0)$, $(z, \gamma) = ((1, 1), (0, 0))$ lies on the log-domain central path,
$d(\gamma, \eta) = (0, 0)$, and primal-dual feasibility holds with complementarity gap
$2 \eta = 2$. -/
theorem logDomain_witness_fin2 :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := 0
    let c : Fin 2 → ℝ := 0
    let z : Fin 2 → ℝ := fun _ ↦ 1
    let η : ℝ := 1
    let γ : Fin 2 → ℝ := 0
    H.PosSemidef ∧ (Aᵀ * A + H).PosDef ∧
      IsLogDomainCentralPath H c A b η z γ ∧
      logDomainNewtonDir H c A b η γ = 0 ∧
      ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 := by
  intro H A b c z η γ
  have hH : H.PosSemidef := Matrix.PosSemidef.one
  have hHA : (Aᵀ * A + H).PosDef := by
    have hEq : Aᵀ * A + H = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, H] <;> norm_num
    rw [hEq]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hCentral : IsLogDomainCentralPath H c A b η z γ := by
    rw [isLogDomainCentralPath_iff]
    constructor <;> ext i <;> fin_cases i <;> simp [H, A, b, c, z, η, γ]
  have hNewton : IsLogDomainNewtonStep H c A b η γ 0 z := by
    rw [isLogDomainNewtonStep_iff]
    constructor <;> ext i <;> fin_cases i <;> simp [H, A, b, c, z, η, γ]
  have hDir : logDomainNewtonDir H c A b η γ = 0 :=
    ((isLogDomainNewtonStep_iff_eq hH hHA zero_lt_one).mp hNewton).1.symm
  refine ⟨hH, hHA, hCentral, hDir, ?_⟩
  rw [hDir, norm_zero]
  exact zero_le_one

end ConcreteWitness

end Optimization.InteriorPoint

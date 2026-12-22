module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Residual-Norm Armijo Line Search and Stopping Criteria for Nonlinear Equations

Dimension-free residual-norm Armijo line-search theory, executable bounded-threshold geometric
backtracking, finite-dimensional stopping and divergence criteria, and concrete sharpness
witnesses for iterative solvers of nonlinear systems `F x = 0`:

1. **Residual-norm Armijo acceptance and solver stopping criteria**:
   `IsResidualArmijoStep` on arbitrary real seminormed modules (`0 < ω` and
   `‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖`), monotonicity in `α`, strict residual decrease,
   impossibility at roots or for `1 ≤ α * ω`, and finite-dimensional `ℓ₂`/`ℓ_∞` solver predicates
   (`l2ResidualNorm`, `IsRelL2Converged`, `IsAbsLInfConverged`, `IsSolverConverged`,
   `IsSolverDiverged`) bridged to `EuclideanSpace ℝ I`.
2. **Universal normed-space Armijo step existence**:
   without requiring an inner product or differentiability of the norm, any Fréchet-differentiable
   operator `F : E → E` on a real normed space admits residual-norm Armijo steps for all
   sufficiently small `ω > 0` (and hence along geometric grids `γ ^ m`) along both exact Newton
   directions `J d = -F x` (`α < 1`) and inexact Newton directions `‖J d + F x‖ ≤ η * ‖F x‖`
   (`α + η < 1`).
3. **Quantitative Lipschitz-Jacobian step-size bound and unit-step acceptance**:
   explicit quadratic Taylor remainder estimate along segments via comparison fencing, explicit
   step-size acceptance criterion `(L : ℝ) * ‖d‖ ^ 2 * ω < 2 * (1 - α) * ‖F x‖` (`0 < ω ≤ 1`),
   unit-step (`ω = 1`) acceptance, and uniform local unit-step acceptance in a neighborhood of a
   nondegenerate root `F xStar = 0` with uniformly bounded inverse Jacobians.
4. **Bounded-threshold Armijo backtracking and hybrid relaxation schedules**:
   `armijoBacktrackAux` and `armijoBacktrack` testing `ω = γ ^ j` while `ωMin < ω`, soundness,
   strict per-step contraction `< (1 - α * ωMin) * ‖F x‖`, multi-step geometric residual bound
   `(1 - α * ωMin) ^ k * ‖F (x 0)‖`, completeness, and initial fixed-relaxation then Armijo
   update schedule `fixedThenArmijoUpdate`.
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses and sharpness counterexamples**:
   a smooth nonlinear 2D system where `ω = 1` overshoots far from the root (`armijoBacktrack`
   selects `ω = 1 / 4 < 1`) while `ω = 1` is accepted near the root; impossibility of Armijo
   acceptance along an ascent direction `J d = J x ≠ 0` of a linear map; and non-convergent
   period-2 alternation under unguarded weak decrease `‖F (x + ω • d)‖ ≤ ‖F x‖`.

## Main declarations

- **Residual-norm Armijo condition and stopping predicates**:
  `NumericalAnalysis.NonlinearEquations.IsResidualArmijoStep`,
  `NumericalAnalysis.NonlinearEquations.IsResidualArmijoStep.mono`,
  `NumericalAnalysis.NonlinearEquations.IsResidualArmijoStep.norm_lt_norm`,
  `NumericalAnalysis.NonlinearEquations.not_isResidualArmijoStep_of_eq_zero`,
  `NumericalAnalysis.NonlinearEquations.not_isResidualArmijoStep_of_one_le_mul`,
  `NumericalAnalysis.NonlinearEquations.l2ResidualNorm`,
  `NumericalAnalysis.NonlinearEquations.IsRelL2Converged`,
  `NumericalAnalysis.NonlinearEquations.IsAbsLInfConverged`,
  `NumericalAnalysis.NonlinearEquations.IsSolverConverged`,
  `NumericalAnalysis.NonlinearEquations.IsSolverDiverged`,
  `NumericalAnalysis.NonlinearEquations.isSolverConverged_of_eq_zero`,
  `NumericalAnalysis.NonlinearEquations.isResidualArmijoStep_euclidean_iff`.
- **Universal normed-space Armijo existence**:
  `NumericalAnalysis.NonlinearEquations.eventually_isResidualArmijoStep_of_inexact`,
  `NumericalAnalysis.NonlinearEquations.exists_isResidualArmijoStep_pow_of_inexact`,
  `NumericalAnalysis.NonlinearEquations.eventually_isResidualArmijoStep_of_hasFDerivAt`,
  `NumericalAnalysis.NonlinearEquations.exists_isResidualArmijoStep_pow`.
- **Quantitative Lipschitz-Jacobian bounds and unit-step acceptance**:
  `NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_of_lipschitzOnWith`,
  `NumericalAnalysis.NonlinearEquations.isResidualArmijoStep_of_lipschitzOnWith`,
  `NumericalAnalysis.NonlinearEquations.isResidualArmijoStep_one_of_lipschitzOnWith`,
  `NumericalAnalysis.NonlinearEquations.exists_closedBall_isResidualArmijoStep_one`.
- **Bounded-threshold Armijo backtracking and hybrid schedules**:
  `NumericalAnalysis.NonlinearEquations.armijoBacktrackAux`,
  `NumericalAnalysis.NonlinearEquations.armijoBacktrack`,
  `NumericalAnalysis.NonlinearEquations.armijoBacktrack_eq_some_iff_spec`,
  `NumericalAnalysis.NonlinearEquations.spec_of_armijoBacktrack_eq_some`,
  `NumericalAnalysis.NonlinearEquations.norm_lt_of_armijoBacktrack_eq_some`,
  `NumericalAnalysis.NonlinearEquations.norm_le_pow_of_armijoBacktrack_seq`,
  `NumericalAnalysis.NonlinearEquations.exists_armijoBacktrack_eq_some`,
  `NumericalAnalysis.NonlinearEquations.fixedThenArmijoUpdate`.
- **Witnesses and sharpness counterexamples**:
  `NumericalAnalysis.NonlinearEquations.exists_overshoot_and_unit_armijoBacktrack_fin2`,
  `NumericalAnalysis.NonlinearEquations.not_isResidualArmijoStep_linear_of_ascent`,
  `NumericalAnalysis.NonlinearEquations.exists_linear_ascent_no_armijo_fin2`,
  `NumericalAnalysis.NonlinearEquations.exists_weak_decrease_periodic_oscillation_fin2`.

## References

* Denis Anuprienko, *Comparison of nonlinear solvers within continuation method for steady-state
  variably saturated groundwater flow modeling*, arXiv:2105.12511 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology NNReal

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Residual-Norm Armijo Condition and Stopping Criteria -/

section ResidualArmijoSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- Residual-norm Armijo sufficient-decrease condition at iterate `x` along direction `d` with
step size `ω > 0` and slope parameter `α`:
`0 < ω ∧ ‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖`. -/
def IsResidualArmijoStep (F : E → E) (α ω : ℝ) (x d : E) : Prop :=
  0 < ω ∧ ‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖

/-- Definitional unfolding of `IsResidualArmijoStep`. -/
theorem isResidualArmijoStep_def (F : E → E) (α ω : ℝ) (x d : E) :
    IsResidualArmijoStep F α ω x d = (0 < ω ∧ ‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖) :=
  rfl

@[simp, grind =]
theorem isResidualArmijoStep_iff {F : E → E} {α ω : ℝ} {x d : E} :
    IsResidualArmijoStep F α ω x d ↔ 0 < ω ∧ ‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖ :=
  Iff.rfl

/-- Step-size positivity from `IsResidualArmijoStep`. -/
theorem IsResidualArmijoStep.pos {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) : 0 < ω :=
  h.1

/-- Sufficient residual-norm decrease inequality from `IsResidualArmijoStep`. -/
theorem IsResidualArmijoStep.norm_lt {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) : ‖F (x + ω • d)‖ < (1 - α * ω) * ‖F x‖ :=
  h.2

/-- Monotonicity of `IsResidualArmijoStep` with respect to decreasing the Armijo parameter `α`. -/
theorem IsResidualArmijoStep.mono {F : E → E} {α₁ α₂ ω : ℝ} {x d : E}
    (hα : α₁ ≤ α₂) (h : IsResidualArmijoStep F α₂ ω x d) :
    IsResidualArmijoStep F α₁ ω x d := by
  refine ⟨h.1, h.2.trans_le ?_⟩
  have hmul : α₁ * ω ≤ α₂ * ω := mul_le_mul_of_nonneg_right hα h.1.le
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (F x))

/-- Strict residual-norm decrease `‖F (x + ω • d)‖ < ‖F x‖` whenever `0 ≤ α`. -/
theorem IsResidualArmijoStep.norm_lt_norm {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) (hα : 0 ≤ α) :
    ‖F (x + ω • d)‖ < ‖F x‖ := by
  have hprod : 0 ≤ α * ω := mul_nonneg hα h.1.le
  have hle : (1 - α * ω) * ‖F x‖ ≤ ‖F x‖ := by
    nlinarith [norm_nonneg (F x)]
  exact h.2.trans_le hle

/-- Strict positivity of `‖F x‖` whenever `IsResidualArmijoStep F α ω x d` holds. -/
theorem IsResidualArmijoStep.norm_pos {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) : 0 < ‖F x‖ := by
  by_contra hle
  have hzero : ‖F x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg (F x))
  have hlt : ‖F (x + ω • d)‖ < 0 := by simpa [hzero] using h.2
  exact (not_lt_of_ge (norm_nonneg _)) hlt

/-- Nonvanishing of the current residual `F x` whenever `IsResidualArmijoStep F α ω x d` holds. -/
theorem IsResidualArmijoStep.apply_ne_zero {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) : F x ≠ 0 := by
  intro hFx
  have hpos := h.norm_pos
  simp [hFx] at hpos

/-- Upper bound `α * ω < 1` implied by `IsResidualArmijoStep F α ω x d`. -/
theorem IsResidualArmijoStep.mul_lt_one {F : E → E} {α ω : ℝ} {x d : E}
    (h : IsResidualArmijoStep F α ω x d) : α * ω < 1 := by
  have hprod : 0 < (1 - α * ω) * ‖F x‖ := (norm_nonneg _).trans_lt h.2
  have hpos : 0 < 1 - α * ω := pos_of_mul_pos_left hprod (norm_nonneg (F x))
  linarith

/-- At a root `F x = 0`, no step size `ω` satisfies `IsResidualArmijoStep F α ω x d`. -/
theorem not_isResidualArmijoStep_of_eq_zero {F : E → E} {α ω : ℝ} {x d : E}
    (hFx : F x = 0) : ¬ IsResidualArmijoStep F α ω x d :=
  fun h ↦ h.apply_ne_zero hFx

/-- Whenever `1 ≤ α * ω`, `IsResidualArmijoStep F α ω x d` cannot hold. -/
theorem not_isResidualArmijoStep_of_one_le_mul {F : E → E} {α ω : ℝ} {x d : E}
    (hαω : 1 ≤ α * ω) : ¬ IsResidualArmijoStep F α ω x d :=
  fun h ↦ (not_lt_of_ge hαω) h.mul_lt_one

/-- Nonpositive step sizes `ω ≤ 0` never satisfy `IsResidualArmijoStep F α ω x d`. -/
theorem not_isResidualArmijoStep_of_nonpos {F : E → E} {α ω : ℝ} {x d : E}
    (hω : ω ≤ 0) : ¬ IsResidualArmijoStep F α ω x d :=
  fun h ↦ (not_lt_of_ge hω) h.pos

end ResidualArmijoSeminormed

section StoppingCriteria

variable {I : Type*} [Fintype I]

/-- Euclidean `ℓ₂` residual norm `(∑ i, r i ^ 2) ^ (1 / 2)` of a finite-dimensional residual vector
`r : I → ℝ`, realized canonically via `EuclideanSpace ℝ I`. -/
noncomputable def l2ResidualNorm (r : I → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (I → ℝ)).symm r‖

/-- Definitional unfolding of `l2ResidualNorm`. -/
theorem l2ResidualNorm_def (r : I → ℝ) :
    l2ResidualNorm r = ‖(WithLp.equiv 2 (I → ℝ)).symm r‖ :=
  rfl

@[simp, grind =]
theorem l2ResidualNorm_zero : l2ResidualNorm (0 : I → ℝ) = 0 := by
  simp [l2ResidualNorm_def]

@[simp, grind =]
theorem l2ResidualNorm_neg (r : I → ℝ) : l2ResidualNorm (-r) = l2ResidualNorm r := by
  simp [l2ResidualNorm_def]

/-- Nonnegativity of `l2ResidualNorm`. -/
theorem l2ResidualNorm_nonneg (r : I → ℝ) : 0 ≤ l2ResidualNorm r :=
  norm_nonneg _

@[simp, grind =]
theorem l2ResidualNorm_eq_zero_iff {r : I → ℝ} : l2ResidualNorm r = 0 ↔ r = 0 := by
  simp [l2ResidualNorm_def]

/-- Strict positivity characterization of `l2ResidualNorm`. -/
theorem l2ResidualNorm_pos_iff {r : I → ℝ} : 0 < l2ResidualNorm r ↔ r ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (l2ResidualNorm_nonneg r), ne_comm]
  exact not_congr l2ResidualNorm_eq_zero_iff

/-- Homogeneity of `l2ResidualNorm` under scalar multiplication. -/
theorem l2ResidualNorm_smul (c : ℝ) (r : I → ℝ) :
    l2ResidualNorm (c • r) = |c| * l2ResidualNorm r := by
  simp [l2ResidualNorm_def, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `l2ResidualNorm`. -/
theorem l2ResidualNorm_add_le (r s : I → ℝ) :
    l2ResidualNorm (r + s) ≤ l2ResidualNorm r + l2ResidualNorm s :=
  norm_add_le _ _

/-- Squared Euclidean residual norm identity `l2ResidualNorm r ^ 2 = ∑ i, r i ^ 2`. -/
theorem sq_l2ResidualNorm (r : I → ℝ) :
    l2ResidualNorm r ^ 2 = ∑ i : I, r i ^ 2 := by
  simpa [l2ResidualNorm_def] using
    EuclideanSpace.real_norm_sq_eq ((WithLp.equiv 2 (I → ℝ)).symm r)

/-- Dominance of the supremum `ℓ_∞` norm `‖r‖` by the Euclidean `ℓ₂` norm `l2ResidualNorm r`. -/
theorem norm_le_l2ResidualNorm (r : I → ℝ) : ‖r‖ ≤ l2ResidualNorm r := by
  rw [pi_norm_le_iff_of_nonneg (l2ResidualNorm_nonneg r)]
  intro i
  simpa [l2ResidualNorm_def] using PiLp.norm_apply_le ((WithLp.equiv 2 (I → ℝ)).symm r) i

@[simp, grind =]
theorem l2ResidualNorm_ofLp (v : EuclideanSpace ℝ I) :
    l2ResidualNorm v.ofLp = ‖v‖ := by
  simp [l2ResidualNorm_def]

/-- Evaluation of `l2ResidualNorm` on `WithLp.equiv 2 (I → ℝ) v`. -/
theorem l2ResidualNorm_equiv (v : EuclideanSpace ℝ I) :
    l2ResidualNorm (WithLp.equiv 2 (I → ℝ) v) = ‖v‖ := by
  simp

/-- Relative `ℓ₂` stopping criterion `‖F x‖₂ < εRel * ‖F x₀‖₂` relative to initial guess `x₀`. -/
def IsRelL2Converged (F : (I → ℝ) → (I → ℝ)) (εRel : ℝ) (x₀ x : I → ℝ) : Prop :=
  l2ResidualNorm (F x) < εRel * l2ResidualNorm (F x₀)

/-- Definitional unfolding of `IsRelL2Converged`. -/
theorem isRelL2Converged_def (F : (I → ℝ) → (I → ℝ)) (εRel : ℝ) (x₀ x : I → ℝ) :
    IsRelL2Converged F εRel x₀ x = (l2ResidualNorm (F x) < εRel * l2ResidualNorm (F x₀)) :=
  rfl

@[simp, grind =]
theorem isRelL2Converged_iff {F : (I → ℝ) → (I → ℝ)} {εRel : ℝ} {x₀ x : I → ℝ} :
    IsRelL2Converged F εRel x₀ x ↔ l2ResidualNorm (F x) < εRel * l2ResidualNorm (F x₀) :=
  Iff.rfl

/-- Absolute `ℓ_∞` stopping criterion `‖F x‖_∞ < εAbs` using the canonical `Pi` supremum norm. -/
def IsAbsLInfConverged (F : (I → ℝ) → (I → ℝ)) (εAbs : ℝ) (x : I → ℝ) : Prop :=
  ‖F x‖ < εAbs

/-- Definitional unfolding of `IsAbsLInfConverged`. -/
theorem isAbsLInfConverged_def (F : (I → ℝ) → (I → ℝ)) (εAbs : ℝ) (x : I → ℝ) :
    IsAbsLInfConverged F εAbs x = (‖F x‖ < εAbs) :=
  rfl

@[simp, grind =]
theorem isAbsLInfConverged_iff {F : (I → ℝ) → (I → ℝ)} {εAbs : ℝ} {x : I → ℝ} :
    IsAbsLInfConverged F εAbs x ↔ ‖F x‖ < εAbs :=
  Iff.rfl

/-- Combined iterative nonlinear solver stopping predicate: either relative `ℓ₂` convergence or
absolute `ℓ_∞` convergence holds. -/
def IsSolverConverged (F : (I → ℝ) → (I → ℝ)) (εRel εAbs : ℝ) (x₀ x : I → ℝ) : Prop :=
  IsRelL2Converged F εRel x₀ x ∨ IsAbsLInfConverged F εAbs x

/-- Definitional unfolding of `IsSolverConverged`. -/
theorem isSolverConverged_def (F : (I → ℝ) → (I → ℝ)) (εRel εAbs : ℝ) (x₀ x : I → ℝ) :
    IsSolverConverged F εRel εAbs x₀ x =
      (IsRelL2Converged F εRel x₀ x ∨ IsAbsLInfConverged F εAbs x) :=
  rfl

@[simp, grind =]
theorem isSolverConverged_iff {F : (I → ℝ) → (I → ℝ)} {εRel εAbs : ℝ} {x₀ x : I → ℝ} :
    IsSolverConverged F εRel εAbs x₀ x ↔
      l2ResidualNorm (F x) < εRel * l2ResidualNorm (F x₀) ∨ ‖F x‖ < εAbs :=
  Iff.rfl

/-- Divergence detection predicate `εDiv < ‖F x‖₂` for iterative nonlinear solvers. -/
def IsSolverDiverged (F : (I → ℝ) → (I → ℝ)) (εDiv : ℝ) (x : I → ℝ) : Prop :=
  εDiv < l2ResidualNorm (F x)

/-- Definitional unfolding of `IsSolverDiverged`. -/
theorem isSolverDiverged_def (F : (I → ℝ) → (I → ℝ)) (εDiv : ℝ) (x : I → ℝ) :
    IsSolverDiverged F εDiv x = (εDiv < l2ResidualNorm (F x)) :=
  rfl

@[simp, grind =]
theorem isSolverDiverged_iff {F : (I → ℝ) → (I → ℝ)} {εDiv : ℝ} {x : I → ℝ} :
    IsSolverDiverged F εDiv x ↔ εDiv < l2ResidualNorm (F x) :=
  Iff.rfl

/-- An exact root `F x = 0` satisfies `IsAbsLInfConverged` for every tolerance `εAbs > 0`. -/
theorem isAbsLInfConverged_of_eq_zero {F : (I → ℝ) → (I → ℝ)} {εAbs : ℝ} {x : I → ℝ}
    (hFx : F x = 0) (hε : 0 < εAbs) : IsAbsLInfConverged F εAbs x := by
  simp [hFx, hε]

/-- An exact root `F x = 0` satisfies `IsRelL2Converged` whenever `F x₀ ≠ 0` and `0 < εRel`. -/
theorem isRelL2Converged_of_eq_zero {F : (I → ℝ) → (I → ℝ)} {εRel : ℝ} {x₀ x : I → ℝ}
    (hFx : F x = 0) (hFx₀ : F x₀ ≠ 0) (hε : 0 < εRel) :
    IsRelL2Converged F εRel x₀ x := by
  simp [hFx, mul_pos hε (l2ResidualNorm_pos_iff.mpr hFx₀)]

/-- An exact root `F x = 0` satisfies `IsSolverConverged` for every `0 < εAbs`. -/
theorem isSolverConverged_of_eq_zero {F : (I → ℝ) → (I → ℝ)} {εRel εAbs : ℝ} {x₀ x : I → ℝ}
    (hFx : F x = 0) (hε : 0 < εAbs) : IsSolverConverged F εRel εAbs x₀ x :=
  Or.inr (isAbsLInfConverged_of_eq_zero hFx hε)

/-- An exact root `F x = 0` is never flagged as diverged when `0 ≤ εDiv`. -/
theorem not_isSolverDiverged_of_eq_zero {F : (I → ℝ) → (I → ℝ)} {εDiv : ℝ} {x : I → ℝ}
    (hFx : F x = 0) (hε : 0 ≤ εDiv) : ¬ IsSolverDiverged F εDiv x := by
  simp [hFx, not_lt_of_ge hε]

/-- An `ℓ₂` residual bound `< εAbs` implies `IsAbsLInfConverged F εAbs x`. -/
theorem isAbsLInfConverged_of_l2ResidualNorm_lt {F : (I → ℝ) → (I → ℝ)} {εAbs : ℝ} {x : I → ℝ}
    (h : l2ResidualNorm (F x) < εAbs) : IsAbsLInfConverged F εAbs x :=
  isAbsLInfConverged_iff.mpr ((norm_le_l2ResidualNorm (F x)).trans_lt h)

/-- Equivalence between `IsResidualArmijoStep` on `EuclideanSpace ℝ I` for the `WithLp` lift of
`F : (I → ℝ) → (I → ℝ)` and the `l2ResidualNorm` Armijo inequality on `I → ℝ`. -/
theorem isResidualArmijoStep_euclidean_iff (F : (I → ℝ) → (I → ℝ)) (α ω : ℝ) (x d : I → ℝ) :
    IsResidualArmijoStep
      (fun y : EuclideanSpace ℝ I ↦
        (WithLp.equiv 2 (I → ℝ)).symm (F (WithLp.equiv 2 (I → ℝ) y)))
      α ω ((WithLp.equiv 2 (I → ℝ)).symm x) ((WithLp.equiv 2 (I → ℝ)).symm d) ↔
      0 < ω ∧ l2ResidualNorm (F (x + ω • d)) < (1 - α * ω) * l2ResidualNorm (F x) := by
  simp [IsResidualArmijoStep, l2ResidualNorm_def]

/-- Equivalence between `IsResidualArmijoStep` for `G : EuclideanSpace ℝ I → EuclideanSpace ℝ I`
and the `l2ResidualNorm` inequality on underlying coordinate vectors. -/
theorem isResidualArmijoStep_iff_l2ResidualNorm
    (G : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (α ω : ℝ) (x d : EuclideanSpace ℝ I) :
    IsResidualArmijoStep G α ω x d ↔
      0 < ω ∧
        l2ResidualNorm (WithLp.equiv 2 (I → ℝ) (G (x + ω • d))) <
          (1 - α * ω) * l2ResidualNorm (WithLp.equiv 2 (I → ℝ) (G x)) := by
  simp [IsResidualArmijoStep]

end StoppingCriteria

/-! ### 2. Universal Normed-Space Armijo Existence -/

section ArmijoExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Universal Normed-Space Inexact-Newton Armijo Existence**: if `F : E → E` has Fréchet
derivative `J` at `x` with `F x ≠ 0`, and `d` is an inexact Newton direction satisfying
`‖J d + F x‖ ≤ η * ‖F x‖` with `α + η < 1`, then `IsResidualArmijoStep F α ω x d` holds for all
sufficiently small `ω > 0`. -/
theorem eventually_isResidualArmijoStep_of_inexact {F : E → E} {J : E →L[ℝ] E} {α η : ℝ}
    {x d : E} (hF : HasFDerivAt F J x) (hd : ‖J d + F x‖ ≤ η * ‖F x‖)
    (hFx : F x ≠ 0) (hαη : α + η < 1) :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsResidualArmijoStep F α ω x d := by
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
  have hgap : 0 < (1 - α - η) * ‖F x‖ := mul_pos (by linarith) hFx_pos
  have hray : HasDerivAt (fun ω : ℝ ↦ F (x + ω • d)) (J d) 0 := by
    have hlin : HasDerivAt (fun ω : ℝ ↦ x + ω • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hF0 : HasFDerivAt F J (x + (0 : ℝ) • d) := by simpa using hF
    exact hF0.comp_hasDerivAt (0 : ℝ) hlin
  have htend :
      Tendsto (fun ω : ℝ ↦ ‖ω - 0‖⁻¹ * ‖F (x + ω • d) - F (x + (0 : ℝ) • d) - (ω - 0) • J d‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hasDerivAt_iff_tendsto.mp hray).mono_left nhdsWithin_le_nhds
  have hev_rem : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      ‖ω - 0‖⁻¹ * ‖F (x + ω • d) - F (x + (0 : ℝ) • d) - (ω - 0) • J d‖ <
        (1 - α - η) * ‖F x‖ :=
    htend.eventually (Iio_mem_nhds hgap)
  have hev_Ioo : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hev_Ioo, hev_rem] with ω ⟨hω0, hω1⟩ hrem
  refine ⟨hω0, ?_⟩
  have hrem' : ‖F (x + ω • d) - F x - ω • J d‖ < ω * ((1 - α - η) * ‖F x‖) := by
    simp only [sub_zero, zero_smul, add_zero, Real.norm_of_nonneg hω0.le] at hrem
    have hmul := mul_lt_mul_of_pos_left hrem hω0
    rwa [← mul_assoc, mul_inv_cancel₀ hω0.ne', one_mul] at hmul
  have hdecomp :
      F (x + ω • d) =
        (1 - ω) • F x + ω • (J d + F x) + (F (x + ω • d) - F x - ω • J d) := by
    rw [sub_smul, one_smul, smul_add]
    abel
  have h1 : ‖(1 - ω) • F x‖ = (1 - ω) * ‖F x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖ω • (J d + F x)‖ ≤ ω * (η * ‖F x‖) := by
    rw [norm_smul, Real.norm_of_nonneg hω0.le]
    exact mul_le_mul_of_nonneg_left hd hω0.le
  calc
    ‖F (x + ω • d)‖ =
        ‖(1 - ω) • F x + ω • (J d + F x) + (F (x + ω • d) - F x - ω • J d)‖ :=
      congrArg norm hdecomp
    _ ≤ ‖(1 - ω) • F x + ω • (J d + F x)‖ + ‖F (x + ω • d) - F x - ω • J d‖ :=
      norm_add_le _ _
    _ ≤ ‖(1 - ω) • F x‖ + ‖ω • (J d + F x)‖ + ‖F (x + ω • d) - F x - ω • J d‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ < (1 - ω) * ‖F x‖ + ω * (η * ‖F x‖) + ω * ((1 - α - η) * ‖F x‖) := by
      linarith
    _ = (1 - α * ω) * ‖F x‖ := by ring

/-- **Geometric Backtracking Existence for Inexact Newton Directions**: under the hypotheses of
`eventually_isResidualArmijoStep_of_inexact`, for every `0 < γ < 1` there exists `m : ℕ` such that
`IsResidualArmijoStep F α (γ ^ m) x d` holds. -/
theorem exists_isResidualArmijoStep_pow_of_inexact {F : E → E} {J : E →L[ℝ] E} {α η γ : ℝ}
    {x d : E} (hF : HasFDerivAt F J x) (hd : ‖J d + F x‖ ≤ η * ‖F x‖)
    (hFx : F x ≠ 0) (hαη : α + η < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ m : ℕ, IsResidualArmijoStep F α (γ ^ m) x d := by
  have hpow : Tendsto (fun m : ℕ ↦ γ ^ m) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1, .of_forall fun m ↦ pow_pos hγ0 m⟩
  exact (hpow.eventually (eventually_isResidualArmijoStep_of_inexact hF hd hFx hαη)).exists

/-- **Universal Normed-Space Armijo Existence for Exact Newton Directions**: if `F : E → E` has
Fréchet derivative `J` at `x`, `J d = -F x`, `F x ≠ 0`, and `α < 1`, then
`IsResidualArmijoStep F α ω x d` holds for all sufficiently small `ω > 0`. -/
theorem eventually_isResidualArmijoStep_of_hasFDerivAt {F : E → E} {J : E →L[ℝ] E} {α : ℝ}
    {x d : E} (hF : HasFDerivAt F J x) (hd : J d = -F x) (hFx : F x ≠ 0) (hα : α < 1) :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), IsResidualArmijoStep F α ω x d := by
  refine eventually_isResidualArmijoStep_of_inexact (η := 0) hF ?_ hFx (by linarith)
  simp [hd]

/-- **Geometric Backtracking Existence for Exact Newton Directions**: if `HasFDerivAt F J x`,
`J d = -F x`, `F x ≠ 0`, `α < 1`, and `0 < γ < 1`, then there exists `m : ℕ` such that
`IsResidualArmijoStep F α (γ ^ m) x d`. -/
theorem exists_isResidualArmijoStep_pow {F : E → E} {J : E →L[ℝ] E} {α γ : ℝ} {x d : E}
    (hF : HasFDerivAt F J x) (hd : J d = -F x) (hFx : F x ≠ 0) (hα : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ m : ℕ, IsResidualArmijoStep F α (γ ^ m) x d := by
  refine exists_isResidualArmijoStep_pow_of_inexact (η := 0) hF ?_ hFx (by linarith) hγ0 hγ1
  simp [hd]

end ArmijoExistence

/-! ### 3. Quantitative Lipschitz-Jacobian Step-Size Bound and Unit-Step Acceptance -/

section LipschitzStepBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quadratic Taylor Remainder Bound under Lipschitz Jacobian**: if `F : E → E` has `L`-Lipschitz
Fréchet derivative `J` on `Metric.closedBall x ‖d‖`, then for every `ω ∈ [0, 1]`,
`‖F (x + ω • d) - F x - ω • J x d‖ ≤ (L : ℝ) * ‖d‖ ^ 2 * ω ^ 2 / 2`. -/
theorem norm_sub_fderiv_le_of_lipschitzOnWith {F : E → E} {J : E → E →L[ℝ] E} {L : ℝ≥0}
    {ω : ℝ} {x d : E}
    (hF : ∀ y ∈ closedBall x ‖d‖, HasFDerivAt F (J y) y)
    (hLip : LipschitzOnWith L J (closedBall x ‖d‖))
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ‖F (x + ω • d) - F x - ω • J x d‖ ≤ (L : ℝ) * ‖d‖ ^ 2 * ω ^ 2 / 2 := by
  let φ : ℝ → E := fun s ↦ F (x + s • d) - F x - s • J x d
  let φ' : ℝ → E := fun s ↦ (J (x + s • d) - J x) d
  let B : ℝ → ℝ := fun s ↦ (L : ℝ) * ‖d‖ ^ 2 * s ^ 2 / 2
  let B' : ℝ → ℝ := fun s ↦ (L : ℝ) * ‖d‖ ^ 2 * s
  have hmem : ∀ s ∈ Icc (0 : ℝ) ω, x + s • d ∈ closedBall x ‖d‖ := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg d) (hs.2.trans hω1)
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) ω, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    have h1 : HasDerivAt (fun t : ℝ ↦ F (x + t • d)) (J (x + s • d) d) s :=
      (hF (x + s • d) (hmem s hs)).comp_hasDerivAt s hlin
    have h2 : HasDerivAt (fun t : ℝ ↦ t • J x d) (J x d) s := by
      simpa using (hasDerivAt_id s).smul_const (J x d)
    exact (h1.sub_const (F x)).sub h2
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := by
    intro s
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hmul : HasDerivAt (fun t : ℝ ↦ ((L : ℝ) * ‖d‖ ^ 2 / 2) * t ^ 2)
        (((L : ℝ) * ‖d‖ ^ 2 / 2) * (2 * s)) s := hsq.const_mul _
    convert hmul using 1
    · ext t; simp [B]; ring
    · simp [B']; ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) ω, ‖φ' s‖ ≤ B' s := by
    intro s hs
    have hs_mem : x + s • d ∈ closedBall x ‖d‖ := hmem s (Ico_subset_Icc_self hs)
    have hx_mem : x ∈ closedBall x ‖d‖ := mem_closedBall_self (norm_nonneg d)
    have hJ : ‖J (x + s • d) - J x‖ ≤ (L : ℝ) * (s * ‖d‖) := by
      have hdist := hLip.norm_sub_le hs_mem hx_mem
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at hdist
    calc
      ‖(J (x + s • d) - J x) d‖ ≤ ‖J (x + s • d) - J x‖ * ‖d‖ :=
        (J (x + s • d) - J x).le_opNorm d
      _ ≤ (L : ℝ) * (s * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg d)
      _ = B' s := by simp [B']; ring
  have hha : ‖φ 0‖ ≤ B 0 := by simp [φ, B]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hha hB_deriv hbound (right_mem_Icc.mpr hω0)

/-- **Quantitative Lipschitz-Jacobian Step-Size Bound**: if `F : E → E` has `L`-Lipschitz Fréchet
derivative `J` on `Metric.closedBall x ‖d‖`, `J x d = -F x`, `0 < ω ≤ 1`, and
`(L : ℝ) * ‖d‖ ^ 2 * ω < 2 * (1 - α) * ‖F x‖`, then `IsResidualArmijoStep F α ω x d` holds. -/
theorem isResidualArmijoStep_of_lipschitzOnWith {F : E → E} {J : E → E →L[ℝ] E} {L : ℝ≥0}
    {α ω : ℝ} {x d : E}
    (hF : ∀ y ∈ closedBall x ‖d‖, HasFDerivAt F (J y) y)
    (hLip : LipschitzOnWith L J (closedBall x ‖d‖))
    (hd : J x d = -F x) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hstep : (L : ℝ) * ‖d‖ ^ 2 * ω < 2 * (1 - α) * ‖F x‖) :
    IsResidualArmijoStep F α ω x d := by
  refine ⟨hω0, ?_⟩
  have hrem := norm_sub_fderiv_le_of_lipschitzOnWith hF hLip hω0.le hω1
  have hdecomp : F (x + ω • d) = (1 - ω) • F x + (F (x + ω • d) - F x - ω • J x d) := by
    rw [hd, smul_neg, sub_neg_eq_add, sub_smul, one_smul]
    abel
  have hlin : ‖(1 - ω) • F x‖ = (1 - ω) * ‖F x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hquad : (L : ℝ) * ‖d‖ ^ 2 * ω ^ 2 / 2 < ω * (1 - α) * ‖F x‖ := by
    have hmul := mul_lt_mul_of_pos_left hstep hω0
    nlinarith
  calc
    ‖F (x + ω • d)‖ = ‖(1 - ω) • F x + (F (x + ω • d) - F x - ω • J x d)‖ :=
      congrArg norm hdecomp
    _ ≤ ‖(1 - ω) • F x‖ + ‖F (x + ω • d) - F x - ω • J x d‖ := norm_add_le _ _
    _ ≤ (1 - ω) * ‖F x‖ + (L : ℝ) * ‖d‖ ^ 2 * ω ^ 2 / 2 := by linarith
    _ < (1 - ω) * ‖F x‖ + ω * (1 - α) * ‖F x‖ := by linarith
    _ = (1 - α * ω) * ‖F x‖ := by ring

/-- **Unit-Step Acceptance under Lipschitz Jacobian**: when
`(L : ℝ) * ‖d‖ ^ 2 < 2 * (1 - α) * ‖F x‖`, the full Newton step `ω = 1` satisfies
`IsResidualArmijoStep F α 1 x d`. -/
theorem isResidualArmijoStep_one_of_lipschitzOnWith {F : E → E} {J : E → E →L[ℝ] E} {L : ℝ≥0}
    {α : ℝ} {x d : E}
    (hF : ∀ y ∈ closedBall x ‖d‖, HasFDerivAt F (J y) y)
    (hLip : LipschitzOnWith L J (closedBall x ‖d‖))
    (hd : J x d = -F x)
    (hstep : (L : ℝ) * ‖d‖ ^ 2 < 2 * (1 - α) * ‖F x‖) :
    IsResidualArmijoStep F α 1 x d :=
  isResidualArmijoStep_of_lipschitzOnWith hF hLip hd zero_lt_one le_rfl (by simpa using hstep)

/-- **Uniform Local Unit-Step Acceptance near a Nondegenerate Root**: if `F xStar = 0`, `F` has
invertible `L`-Lipschitz Fréchet derivative `J y : E ≃L[ℝ] E` on `Metric.closedBall xStar r`
(`0 < r`) with `‖(J y).symm‖ ≤ M`, and `α < 1`, then there exists `δ > 0` such that for every
`x ∈ Metric.closedBall xStar δ` with `F x ≠ 0`, the exact Newton step `d = -(J x).symm (F x)`
satisfies `IsResidualArmijoStep F α 1 x d`. -/
theorem exists_closedBall_isResidualArmijoStep_one {F : E → E} {J : E → E ≃L[ℝ] E} {L : ℝ≥0}
    {M r α : ℝ} {xStar : E}
    (hroot : F xStar = 0)
    (hF : ∀ y ∈ closedBall xStar r, HasFDerivAt F (J y : E →L[ℝ] E) y)
    (hLip : LipschitzOnWith L (fun y ↦ (J y : E →L[ℝ] E)) (closedBall xStar r))
    (hinv : ∀ y ∈ closedBall xStar r, ‖((J y).symm : E →L[ℝ] E)‖ ≤ M)
    (hr : 0 < r) (hα : α < 1) :
    ∃ δ > 0, ∀ x ∈ closedBall xStar δ, F x ≠ 0 →
      IsResidualArmijoStep F α 1 x (-(J x).symm (F x)) := by
  let K : ℝ := ‖(J xStar : E →L[ℝ] E)‖ + (L : ℝ) * r + 1
  let M' : ℝ := max M 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ‖(J xStar : E →L[ℝ] E)‖ := norm_nonneg _
    have h2 : 0 ≤ (L : ℝ) * r := mul_nonneg L.coe_nonneg hr.le
    linarith
  have hM'_ge_one : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'_ge_one
  have hden1 : 0 < 1 + M' * K := by positivity
  have hden2 : 0 < ((L : ℝ) + 1) * M' ^ 2 * K := by
    have hL1 : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one
    positivity
  let δ : ℝ := min (r / (1 + M' * K)) ((1 - α) / (((L : ℝ) + 1) * M' ^ 2 * K))
  have hδ_pos : 0 < δ := lt_min (div_pos hr hden1) (div_pos (by linarith) hden2)
  have hJ_bound : ∀ y ∈ closedBall xStar r, ‖(J y : E →L[ℝ] E)‖ ≤ K := by
    intro y hy
    have hstar : xStar ∈ closedBall xStar r := mem_closedBall_self hr.le
    have hsub : ‖(J y : E →L[ℝ] E) - (J xStar : E →L[ℝ] E)‖ ≤ (L : ℝ) * r := by
      calc
        ‖(J y : E →L[ℝ] E) - (J xStar : E →L[ℝ] E)‖ ≤ (L : ℝ) * ‖y - xStar‖ :=
          hLip.norm_sub_le hy hstar
        _ ≤ (L : ℝ) * r :=
          mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) L.coe_nonneg
    have htri : ‖(J y : E →L[ℝ] E)‖ ≤
        ‖(J y : E →L[ℝ] E) - (J xStar : E →L[ℝ] E)‖ + ‖(J xStar : E →L[ℝ] E)‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le ((J y : E →L[ℝ] E) - (J xStar : E →L[ℝ] E)) (J xStar : E →L[ℝ] E)
    linarith
  have hF_lip : ∀ x ∈ closedBall xStar r, ‖F x‖ ≤ K * ‖x - xStar‖ := by
    intro x hx
    have hstar : xStar ∈ closedBall xStar r := mem_closedBall_self hr.le
    have hmvt := (convex_closedBall xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hF y hy).hasFDerivWithinAt) hJ_bound hstar hx
    simpa [hroot] using hmvt
  refine ⟨δ, hδ_pos, fun x hx hFx ↦ ?_⟩
  let d : E := -(J x).symm (F x)
  have hδ_le1 : δ ≤ r / (1 + M' * K) := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - α) / (((L : ℝ) + 1) * M' ^ 2 * K) := min_le_right _ _
  have hx_dist : ‖x - xStar‖ ≤ δ := mem_closedBall_iff_norm.mp hx
  have hx_in_r : x ∈ closedBall xStar r := by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : (1 + M' * K) * δ ≤ r := (le_div_iff₀' hden1).mp hδ_le1
    have hMK : 0 ≤ M' * K := mul_nonneg hM'_pos.le hK_pos.le
    nlinarith
  have hFx_le : ‖F x‖ ≤ K * δ :=
    (hF_lip x hx_in_r).trans (mul_le_mul_of_nonneg_left hx_dist hK_pos.le)
  have hd_le_F : ‖d‖ ≤ M' * ‖F x‖ := by
    calc
      ‖d‖ = ‖((J x).symm : E →L[ℝ] E) (F x)‖ := by simp [d]
      _ ≤ ‖((J x).symm : E →L[ℝ] E)‖ * ‖F x‖ := ((J x).symm : E →L[ℝ] E).le_opNorm (F x)
      _ ≤ M' * ‖F x‖ :=
        mul_le_mul_of_nonneg_right ((hinv x hx_in_r).trans (le_max_left M 1)) (norm_nonneg (F x))
  have hball_sub : closedBall x ‖d‖ ⊆ closedBall xStar r := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have h1 : (1 + M' * K) * δ ≤ r := (le_div_iff₀' hden1).mp hδ_le1
    have hd_le_δ : ‖d‖ ≤ M' * (K * δ) :=
      hd_le_F.trans (mul_le_mul_of_nonneg_left hFx_le hM'_pos.le)
    have htri : ‖y - xStar‖ ≤ ‖y - x‖ + ‖x - xStar‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - xStar)
    linarith
  have hd_eq : (J x : E →L[ℝ] E) d = -F x := by
    simp [d]
  have hstep : (L : ℝ) * ‖d‖ ^ 2 < 2 * (1 - α) * ‖F x‖ := by
    have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
    have hsq : ‖d‖ ^ 2 ≤ M' ^ 2 * ‖F x‖ ^ 2 := by
      have hmul := mul_le_mul hd_le_F hd_le_F (norm_nonneg d) (mul_nonneg hM'_pos.le hFx_pos.le)
      nlinarith
    have hcoeff : (L : ℝ) * M' ^ 2 * ‖F x‖ < 2 * (1 - α) := by
      have h2 : (((L : ℝ) + 1) * M' ^ 2 * K) * δ ≤ 1 - α := (le_div_iff₀' hden2).mp hδ_le2
      have h3 : (L : ℝ) * M' ^ 2 * ‖F x‖ ≤ (L : ℝ) * M' ^ 2 * (K * δ) :=
        mul_le_mul_of_nonneg_left hFx_le (mul_nonneg L.coe_nonneg (sq_nonneg M'))
      have h4 : 0 < M' ^ 2 * (K * δ) := by positivity
      linarith
    calc
      (L : ℝ) * ‖d‖ ^ 2 ≤ (L : ℝ) * (M' ^ 2 * ‖F x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq L.coe_nonneg
      _ = ((L : ℝ) * M' ^ 2 * ‖F x‖) * ‖F x‖ := by ring
      _ < (2 * (1 - α)) * ‖F x‖ := mul_lt_mul_of_pos_right hcoeff hFx_pos
  exact isResidualArmijoStep_one_of_lipschitzOnWith
    (fun y hy ↦ hF y (hball_sub hy)) (hLip.mono hball_sub) hd_eq hstep

end LipschitzStepBound

/-! ### 4. Bounded-Threshold Armijo Backtracking Algorithm and Schedules -/

section ArmijoBacktracking

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- Auxiliary bounded-fuel geometric backtracking loop testing trial step `ωCur`, accepting when
`ωMin < ωCur` and `IsResidualArmijoStep F α ωCur x d`, and otherwise scaling `ωCur ↦ γ * ωCur`. -/
noncomputable def armijoBacktrackAux (F : E → E) (α γ ωMin : ℝ) (x d : E) :
    ℕ → ℝ → Option ℝ
  | 0, _ => none
  | fuel + 1, ωCur => by
      classical
      exact if ωMin < ωCur then
        if IsResidualArmijoStep F α ωCur x d then some ωCur
        else armijoBacktrackAux F α γ ωMin x d fuel (γ * ωCur)
      else none

@[simp, grind =]
theorem armijoBacktrackAux_zero (F : E → E) (α γ ωMin : ℝ) (x d : E) (ωCur : ℝ) :
    armijoBacktrackAux F α γ ωMin x d 0 ωCur = none :=
  rfl

/-- Single-step unfolding equation for `armijoBacktrackAux` at `fuel + 1`. -/
theorem armijoBacktrackAux_succ (F : E → E) (α γ ωMin : ℝ) (x d : E) (fuel : ℕ) (ωCur : ℝ) :
    armijoBacktrackAux F α γ ωMin x d (fuel + 1) ωCur = by
      classical
      exact if ωMin < ωCur then
        if IsResidualArmijoStep F α ωCur x d then some ωCur
        else armijoBacktrackAux F α γ ωMin x d fuel (γ * ωCur)
      else none :=
  rfl

/-- Bounded-threshold residual-norm Armijo backtracking line search starting at `ω = 1` and
testing geometric steps `γ ^ j` (`j < maxSteps`) while `ωMin < γ ^ j`. -/
noncomputable def armijoBacktrack (F : E → E) (α γ ωMin : ℝ) (x d : E)
    (maxSteps : ℕ) : Option ℝ :=
  armijoBacktrackAux F α γ ωMin x d maxSteps 1

/-- Definitional unfolding of `armijoBacktrack`. -/
theorem armijoBacktrack_def (F : E → E) (α γ ωMin : ℝ) (x d : E) (maxSteps : ℕ) :
    armijoBacktrack F α γ ωMin x d maxSteps =
      armijoBacktrackAux F α γ ωMin x d maxSteps 1 :=
  rfl

@[simp, grind =]
theorem armijoBacktrack_zero (F : E → E) (α γ ωMin : ℝ) (x d : E) :
    armijoBacktrack F α γ ωMin x d 0 = none :=
  rfl

/-- Exact characterization of `armijoBacktrackAux ... = some ω` in terms of the first accepted
index `j < fuel` along the scaled geometric grid `γ ^ j * ωCur`. -/
private lemma armijoBacktrackAux_eq_some_iff {F : E → E} {α γ ωMin : ℝ} {x d : E} :
    ∀ {fuel : ℕ} {ωCur ω : ℝ},
      armijoBacktrackAux F α γ ωMin x d fuel ωCur = some ω ↔
        ∃ j < fuel, ω = γ ^ j * ωCur ∧ ωMin < ω ∧ IsResidualArmijoStep F α ω x d ∧
          ∀ i < j, ωMin < γ ^ i * ωCur ∧ ¬ IsResidualArmijoStep F α (γ ^ i * ωCur) x d
  | 0, _, _ => by simp
  | fuel + 1, ωCur, ω => by
      classical
      rw [armijoBacktrackAux_succ]
      split_ifs with hmin harm
      · constructor
        · intro h
          injection h with hω
          subst hω
          exact ⟨0, Nat.zero_lt_succ fuel, by simp, hmin, harm,
            fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
        · rintro ⟨j, _, rfl, _, _, hprev⟩
          cases j with
          | zero => simp
          | succ j =>
            have h0 := (hprev 0 (Nat.zero_lt_succ j)).2
            rw [pow_zero, one_mul] at h0
            exact absurd harm h0
      · rw [armijoBacktrackAux_eq_some_iff]
        constructor
        · rintro ⟨j, hj, hω, hminω, harmω, hprev⟩
          refine ⟨j + 1, Nat.succ_lt_succ hj, by rw [pow_succ, mul_assoc, hω], hminω, harmω, ?_⟩
          intro i hi
          cases i with
          | zero =>
            rw [pow_zero, one_mul]
            exact ⟨hmin, harm⟩
          | succ i =>
            have hi' := hprev i (Nat.lt_of_succ_lt_succ hi)
            rwa [pow_succ, mul_assoc]
        · rintro ⟨j, hj, hω, hminω, harmω, hprev⟩
          cases j with
          | zero =>
            simp only [pow_zero, one_mul] at hω
            subst hω
            exact absurd harmω harm
          | succ j =>
            refine ⟨j, Nat.lt_of_succ_lt_succ hj, by simpa [pow_succ, mul_assoc] using hω,
              hminω, harmω, ?_⟩
            intro i hi
            have hi' := hprev (i + 1) (Nat.succ_lt_succ hi)
            rwa [pow_succ, mul_assoc] at hi'
      · constructor
        · intro h; simp at h
        · rintro ⟨j, _, rfl, hminω, _, hprev⟩
          cases j with
          | zero =>
            simp only [pow_zero, one_mul] at hminω
            exact absurd hminω hmin
          | succ j =>
            have h0 := (hprev 0 (Nat.zero_lt_succ j)).1
            simp only [pow_zero, one_mul] at h0
            exact absurd h0 hmin

/-- Exact characterization of `armijoBacktrack F α γ ωMin x d maxSteps = some ω`: `ω = γ ^ j`
for the unique smallest index `j < maxSteps` satisfying `IsResidualArmijoStep F α (γ ^ j) x d`,
with `ωMin < γ ^ i` for all `i ≤ j`. -/
theorem armijoBacktrack_eq_some_iff_spec {F : E → E} {α γ ωMin : ℝ} {x d : E}
    {maxSteps : ℕ} {ω : ℝ} :
    armijoBacktrack F α γ ωMin x d maxSteps = some ω ↔
      ∃ j < maxSteps, ω = γ ^ j ∧ ωMin < ω ∧ IsResidualArmijoStep F α ω x d ∧
        ∀ i < j, ωMin < γ ^ i ∧ ¬ IsResidualArmijoStep F α (γ ^ i) x d := by
  simpa [armijoBacktrack_def] using
    (armijoBacktrackAux_eq_some_iff (F := F) (α := α) (γ := γ) (ωMin := ωMin) (x := x) (d := d)
      (fuel := maxSteps) (ωCur := 1) (ω := ω))

/-- When `ω = 1` satisfies `IsResidualArmijoStep`, `0 < maxSteps`, and `ωMin < 1`,
`armijoBacktrack` immediately returns `some 1`. -/
theorem armijoBacktrack_eq_some_one {F : E → E} {α γ ωMin : ℝ} {x d : E} {maxSteps : ℕ}
    (hsteps : 0 < maxSteps) (hmin : ωMin < 1) (harm : IsResidualArmijoStep F α 1 x d) :
    armijoBacktrack F α γ ωMin x d maxSteps = some 1 :=
  armijoBacktrack_eq_some_iff_spec.mpr
    ⟨0, hsteps, by simp, hmin, harm, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

/-- **Soundness of Bounded-Threshold Armijo Backtracking**: if `armijoBacktrack` returns `some ω`
for `0 < γ ≤ 1`, then `ωMin < ω`, `ω ≤ 1`, `IsResidualArmijoStep F α ω x d` holds, and
`ω = γ ^ j` for some `j < maxSteps`. -/
theorem spec_of_armijoBacktrack_eq_some {F : E → E} {α γ ωMin ω : ℝ} {x d : E} {maxSteps : ℕ}
    (h : armijoBacktrack F α γ ωMin x d maxSteps = some ω) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ωMin < ω ∧ ω ≤ 1 ∧ IsResidualArmijoStep F α ω x d ∧ ∃ j < maxSteps, ω = γ ^ j := by
  obtain ⟨j, hj, rfl, hmin, harm, -⟩ := armijoBacktrack_eq_some_iff_spec.mp h
  exact ⟨hmin, pow_le_one₀ hγ0.le hγ1, harm, j, hj, rfl⟩

/-- **Strict Threshold-Uniform Residual Decrease**: whenever `armijoBacktrack` accepts `ω` and
`0 ≤ α`, the updated residual norm satisfies `‖F (x + ω • d)‖ < (1 - α * ωMin) * ‖F x‖`. -/
theorem norm_lt_of_armijoBacktrack_eq_some {F : E → E} {α γ ωMin ω : ℝ} {x d : E}
    {maxSteps : ℕ} (h : armijoBacktrack F α γ ωMin x d maxSteps = some ω) (hα : 0 ≤ α) :
    ‖F (x + ω • d)‖ < (1 - α * ωMin) * ‖F x‖ := by
  obtain ⟨_, _, _, hmin, harm, -⟩ := armijoBacktrack_eq_some_iff_spec.mp h
  have hmul : α * ωMin ≤ α * ω := mul_le_mul_of_nonneg_left hmin.le hα
  have hle : (1 - α * ω) * ‖F x‖ ≤ (1 - α * ωMin) * ‖F x‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (F x))
  exact harm.norm_lt.trans_le hle

/-- **Multi-Step Geometric Residual Contraction**: if `k` consecutive iterates `x 0, …, x k`
are generated by accepted `armijoBacktrack` steps with `0 ≤ α`, then
`‖F (x k)‖ ≤ (1 - α * ωMin) ^ k * ‖F (x 0)‖`. -/
theorem norm_le_pow_of_armijoBacktrack_seq {F : E → E} {α γ ωMin : ℝ} {maxSteps k : ℕ}
    {x d : ℕ → E} {ω : ℕ → ℝ} (hα : 0 ≤ α)
    (hseq : ∀ j < k, armijoBacktrack F α γ ωMin (x j) (d j) maxSteps = some (ω j) ∧
      x (j + 1) = x j + ω j • d j) :
    ‖F (x k)‖ ≤ (1 - α * ωMin) ^ k * ‖F (x 0)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hseq j (Nat.lt_succ_of_lt hj))
    obtain ⟨hbt, hx⟩ := hseq k (Nat.lt_succ_self k)
    have hstep : ‖F (x (k + 1))‖ < (1 - α * ωMin) * ‖F (x k)‖ := by
      rw [hx]
      exact norm_lt_of_armijoBacktrack_eq_some hbt hα
    have hfactor_pos : 0 < 1 - α * ωMin :=
      pos_of_mul_pos_left ((norm_nonneg _).trans_lt hstep) (norm_nonneg _)
    calc
      ‖F (x (k + 1))‖ ≤ (1 - α * ωMin) * ‖F (x k)‖ := hstep.le
      _ ≤ (1 - α * ωMin) * ((1 - α * ωMin) ^ k * ‖F (x 0)‖) :=
        mul_le_mul_of_nonneg_left hprev hfactor_pos.le
      _ = (1 - α * ωMin) ^ (k + 1) * ‖F (x 0)‖ := by rw [pow_succ', mul_assoc]

/-- **Completeness of Bounded-Threshold Armijo Backtracking**: if `0 < γ < 1`, `m < maxSteps`,
`ωMin < γ ^ m`, and `IsResidualArmijoStep F α (γ ^ m) x d` holds, then `armijoBacktrack` succeeds
and returns `some ω` with `γ ^ m ≤ ω`. -/
theorem exists_armijoBacktrack_eq_some {F : E → E} {α γ ωMin : ℝ} {x d : E}
    {m maxSteps : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm : IsResidualArmijoStep F α (γ ^ m) x d)
    (hmax : m < maxSteps) (hmin : ωMin < γ ^ m) :
    ∃ ω, armijoBacktrack F α γ ωMin x d maxSteps = some ω ∧ γ ^ m ≤ ω := by
  classical
  have hex : ∃ k, IsResidualArmijoStep F α (γ ^ k) x d := ⟨m, hm⟩
  let j := Nat.find hex
  have hj_spec : IsResidualArmijoStep F α (γ ^ j) x d := Nat.find_spec hex
  have hj_le_m : j ≤ m := Nat.find_min' hex hm
  have hj_lt : j < maxSteps := lt_of_le_of_lt hj_le_m hmax
  have hpow_le : γ ^ m ≤ γ ^ j := pow_le_pow_of_le_one hγ0.le hγ1.le hj_le_m
  refine ⟨γ ^ j, armijoBacktrack_eq_some_iff_spec.mpr ⟨j, hj_lt, rfl, hmin.trans_le hpow_le,
    hj_spec, fun i hi ↦ ?_⟩, hpow_le⟩
  refine ⟨hmin.trans_le (pow_le_pow_of_le_one hγ0.le hγ1.le (hi.le.trans hj_le_m)),
    Nat.find_min hex hi⟩

/-- Hybrid nonlinear update schedule performing fixed relaxation `x + ωFix • d` during the first
`nNls` ("no line search") iterations `k < nNls`, and switching to bounded-threshold Armijo
backtracking for `k ≥ nNls`. -/
noncomputable def fixedThenArmijoUpdate (F : E → E) (α γ ωMin ωFix : ℝ)
    (maxSteps nNls k : ℕ) (x d : E) : Option E :=
  if k < nNls then
    some (x + ωFix • d)
  else
    (armijoBacktrack F α γ ωMin x d maxSteps).map (fun ω ↦ x + ω • d)

/-- Definitional unfolding of `fixedThenArmijoUpdate`. -/
theorem fixedThenArmijoUpdate_def (F : E → E) (α γ ωMin ωFix : ℝ)
    (maxSteps nNls k : ℕ) (x d : E) :
    fixedThenArmijoUpdate F α γ ωMin ωFix maxSteps nNls k x d =
      if k < nNls then
        some (x + ωFix • d)
      else
        (armijoBacktrack F α γ ωMin x d maxSteps).map (fun ω ↦ x + ω • d) :=
  rfl

@[simp, grind =]
theorem fixedThenArmijoUpdate_of_lt {F : E → E} {α γ ωMin ωFix : ℝ}
    {maxSteps nNls k : ℕ} {x d : E} (hk : k < nNls) :
    fixedThenArmijoUpdate F α γ ωMin ωFix maxSteps nNls k x d = some (x + ωFix • d) := by
  simp [fixedThenArmijoUpdate_def, hk]

@[simp, grind =]
theorem fixedThenArmijoUpdate_of_ge {F : E → E} {α γ ωMin ωFix : ℝ}
    {maxSteps nNls k : ℕ} {x d : E} (hk : nNls ≤ k) :
    fixedThenArmijoUpdate F α γ ωMin ωFix maxSteps nNls k x d =
      (armijoBacktrack F α γ ωMin x d maxSteps).map (fun ω ↦ x + ω • d) := by
  simp [fixedThenArmijoUpdate_def, not_lt_of_ge hk]

/-- In the Armijo regime `nNls ≤ k`, any iterate `xNext` returned by `fixedThenArmijoUpdate`
with `0 ≤ α` satisfies strict residual contraction `‖F xNext‖ < (1 - α * ωMin) * ‖F x‖`. -/
theorem norm_lt_of_fixedThenArmijoUpdate_eq_some {F : E → E} {α γ ωMin ωFix : ℝ}
    {maxSteps nNls k : ℕ} {x d xNext : E} (hk : nNls ≤ k) (hα : 0 ≤ α)
    (hupd : fixedThenArmijoUpdate F α γ ωMin ωFix maxSteps nNls k x d = some xNext) :
    ‖F xNext‖ < (1 - α * ωMin) * ‖F x‖ := by
  rw [fixedThenArmijoUpdate_of_ge hk, Option.map_eq_some_iff] at hupd
  obtain ⟨ω, hbt, rfl⟩ := hupd
  exact norm_lt_of_armijoBacktrack_eq_some hbt hα

end ArmijoBacktracking

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Coordinate constructor `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def euclVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ if i = 0 then a else b)

private lemma euclVec2_apply_zero (a b : ℝ) :
    WithLp.equiv 2 (Fin 2 → ℝ) (euclVec2 a b) 0 = a := by
  simp [euclVec2]

private lemma euclVec2_apply_one (a b : ℝ) :
    WithLp.equiv 2 (Fin 2 → ℝ) (euclVec2 a b) 1 = b := by
  simp [euclVec2]

private lemma euclVec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    euclVec2 a₁ b₁ + euclVec2 a₂ b₂ = euclVec2 (a₁ + a₂) (b₁ + b₂) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  fin_cases i <;> simp [euclVec2]

private lemma euclVec2_smul (c a b : ℝ) :
    c • euclVec2 a b = euclVec2 (c * a) (c * b) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  fin_cases i <;> simp [euclVec2]

private lemma sq_norm_euclVec2 (a b : ℝ) :
    ‖euclVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [euclVec2]

private lemma norm_euclVec2_lt_mul_iff {a₁ b₁ c a₂ b₂ : ℝ} (hc : 0 < c)
    (h₂ : 0 < a₂ ^ 2 + b₂ ^ 2) :
    ‖euclVec2 a₁ b₁‖ < c * ‖euclVec2 a₂ b₂‖ ↔
      a₁ ^ 2 + b₁ ^ 2 < c ^ 2 * (a₂ ^ 2 + b₂ ^ 2) := by
  have hnorm₂_pos : 0 < ‖euclVec2 a₂ b₂‖ := by
    by_contra hle
    have h0 : ‖euclVec2 a₂ b₂‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hsq := sq_norm_euclVec2 a₂ b₂
    rw [h0, zero_pow two_ne_zero] at hsq
    linarith
  have hrhs_pos : 0 < c * ‖euclVec2 a₂ b₂‖ := mul_pos hc hnorm₂_pos
  rw [← sq_lt_sq₀ (norm_nonneg _) hrhs_pos.le, mul_pow, sq_norm_euclVec2, sq_norm_euclVec2]

/-- Nonlinear planar witness `F(u₀, u₁) = (u₀ + u₀², u₁)` on `EuclideanSpace ℝ (Fin 2)` with exact
Jacobian `diag(1 + 2 u₀, 1)`:
1. `F 0 = 0`;
2. at `xFar = (-4/9, 1/9)` with exact Newton step `dFar` (`J(xFar) dFar = -F(xFar)`), the full
   step `ω = 1` overshoots (`‖F xFar‖ < ‖F (xFar + dFar)‖`) while `armijoBacktrack` with
   `α = 10⁻⁴`, `γ = 1 / 4`, `ωMin = 6 * 10⁻⁵`, `maxSteps = 10` accepts the damped step
   `ω = 1 / 4 < 1`;
3. at `xNear = (1/4, 1/4)` closer to `0` with exact Newton step `dNear`
   (`J(xNear) dNear = -F(xNear)`), `armijoBacktrack` immediately accepts the unit step `ω = 1`. -/
theorem exists_overshoot_and_unit_armijoBacktrack_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (xFar dFar xNear dNear : EuclideanSpace ℝ (Fin 2)),
      F 0 = 0 ∧
      (∀ u, HasFDerivAt F (J u) u) ∧
      J xFar dFar = -F xFar ∧
      ‖F xFar‖ < ‖F (xFar + dFar)‖ ∧
      ¬ IsResidualArmijoStep F (1 / 10000) 1 xFar dFar ∧
      armijoBacktrack F (1 / 10000) (1 / 4) (6 / 100000) xFar dFar 10 = some (1 / 4) ∧
      J xNear dNear = -F xNear ∧
      armijoBacktrack F (1 / 10000) (1 / 4) (6 / 100000) xNear dNear 10 = some 1 := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e0 : EuclideanSpace ℝ (Fin 2) := euclVec2 1 0
  let e1 : EuclideanSpace ℝ (Fin 2) := euclVec2 0 1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (proj0 u + (proj0 u) ^ 2) • e0 + (proj1 u) • e1
  let J : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ ((1 + 2 * proj0 u) • proj0).smulRight e0 + proj1.smulRight e1
  let xFar : EuclideanSpace ℝ (Fin 2) := euclVec2 (-4 / 9) (1 / 9)
  let dFar : EuclideanSpace ℝ (Fin 2) := euclVec2 (20 / 9) (-1 / 9)
  let xNear : EuclideanSpace ℝ (Fin 2) := euclVec2 (1 / 4) (1 / 4)
  let dNear : EuclideanSpace ℝ (Fin 2) := euclVec2 (-5 / 24) (-1 / 4)
  have hFeq : ∀ a b : ℝ, F (euclVec2 a b) = euclVec2 (a + a ^ 2) b := by
    intro a b
    have hp0 : proj0 (euclVec2 a b) = a := euclVec2_apply_zero a b
    have hp1 : proj1 (euclVec2 a b) = b := euclVec2_apply_one a b
    simp only [F, hp0, hp1, e0, e1, euclVec2_smul, euclVec2_add]
    ring_nf
  have hJeq : ∀ a b v₀ v₁ : ℝ,
      J (euclVec2 a b) (euclVec2 v₀ v₁) = euclVec2 ((1 + 2 * a) * v₀) v₁ := by
    intro a b v₀ v₁
    have hp0 : proj0 (euclVec2 a b) = a := euclVec2_apply_zero a b
    have hv0 : proj0 (euclVec2 v₀ v₁) = v₀ := euclVec2_apply_zero v₀ v₁
    have hv1 : proj1 (euclVec2 v₀ v₁) = v₁ := euclVec2_apply_one v₀ v₁
    simp only [J, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, hp0, hv0, hv1, smul_eq_mul, e0, e1, euclVec2_smul,
      euclVec2_add]
    ring_nf
  have hF0 : F 0 = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = euclVec2 0 0 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      ext i; fin_cases i <;> simp [euclVec2]
    rw [h0, hFeq]
    norm_num
  have hderiv : ∀ u, HasFDerivAt F (J u) u := by
    intro u
    have hquad : HasFDerivAt (fun v ↦ proj0 v + (proj0 v) ^ 2)
        ((1 + 2 * proj0 u) • proj0) u := by
      have hp : HasFDerivAt (fun v ↦ proj0 v) proj0 u := proj0.hasFDerivAt
      have hsq : HasFDerivAt (fun v ↦ (proj0 v) ^ 2) ((2 * proj0 u) • proj0) u := by
        simpa [pow_one] using hp.pow 2
      have hadd : HasFDerivAt (fun v ↦ proj0 v + (proj0 v) ^ 2)
          (proj0 + (2 * proj0 u) • proj0) u := hp.add hsq
      rwa [show proj0 + (2 * proj0 u) • proj0 = (1 + 2 * proj0 u) • proj0 by
        rw [add_smul, one_smul]] at hadd
    exact (hquad.smul_const e0).add (proj1.hasFDerivAt.smul_const e1)
  have hdFar : J xFar dFar = -F xFar := by
    have hneg : -euclVec2 (-20 / 81) (1 / 9) = euclVec2 (20 / 81) (-1 / 9) := by
      rw [← neg_one_smul ℝ, euclVec2_smul]
      norm_num
    rw [show xFar = euclVec2 (-4 / 9) (1 / 9) from rfl,
      show dFar = euclVec2 (20 / 9) (-1 / 9) from rfl, hJeq, hFeq]
    have h1 : (-4 / 9 : ℝ) + (-4 / 9) ^ 2 = -20 / 81 := by norm_num
    have h2 : (1 + 2 * (-4 / 9 : ℝ)) * (20 / 9) = 20 / 81 := by norm_num
    rw [h1, h2, hneg]
  have hovershoot : ‖F xFar‖ < ‖F (xFar + dFar)‖ := by
    have hsum : xFar + dFar = euclVec2 (16 / 9) 0 := by
      simp only [xFar, dFar, euclVec2_add]; norm_num
    rw [show xFar = euclVec2 (-4 / 9) (1 / 9) from rfl, hFeq, hsum, hFeq]
    simpa only [one_mul] using (norm_euclVec2_lt_mul_iff (c := 1) zero_lt_one (by norm_num)).mpr
      (by norm_num)
  have hnot1 : ¬ IsResidualArmijoStep F (1 / 10000) 1 xFar dFar := by
    intro h
    have hlt := h.norm_lt_norm (by norm_num)
    rw [one_smul] at hlt
    exact (not_lt_of_ge hlt.le) hovershoot
  have harm_q : IsResidualArmijoStep F (1 / 10000) (1 / 4) xFar dFar := by
    refine ⟨by norm_num, ?_⟩
    have hstep_pt : xFar + (1 / 4 : ℝ) • dFar = euclVec2 (1 / 9) (1 / 12) := by
      simp only [xFar, dFar, euclVec2_smul, euclVec2_add]; norm_num
    rw [hstep_pt, show xFar = euclVec2 (-4 / 9) (1 / 9) from rfl, hFeq, hFeq]
    exact (norm_euclVec2_lt_mul_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbtFar : armijoBacktrack F (1 / 10000) (1 / 4) (6 / 100000) xFar dFar 10 =
      some (1 / 4) := by
    refine armijoBacktrack_eq_some_iff_spec.mpr ⟨1, by decide, by norm_num, by norm_num,
      harm_q, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [pow_zero]
    exact ⟨by norm_num, hnot1⟩
  have hdNear : J xNear dNear = -F xNear := by
    have hneg : -euclVec2 (5 / 16) (1 / 4) = euclVec2 (-5 / 16) (-1 / 4) := by
      rw [← neg_one_smul ℝ, euclVec2_smul]
      norm_num
    rw [show xNear = euclVec2 (1 / 4) (1 / 4) from rfl,
      show dNear = euclVec2 (-5 / 24) (-1 / 4) from rfl, hJeq, hFeq]
    have h1 : (1 / 4 : ℝ) + (1 / 4) ^ 2 = 5 / 16 := by norm_num
    have h2 : (1 + 2 * (1 / 4 : ℝ)) * (-5 / 24) = -5 / 16 := by norm_num
    rw [h1, h2, hneg]
  have harmNear : IsResidualArmijoStep F (1 / 10000) 1 xNear dNear := by
    refine ⟨zero_lt_one, ?_⟩
    have hstep_pt : xNear + (1 : ℝ) • dNear = euclVec2 (1 / 24) 0 := by
      simp only [one_smul, xNear, dNear, euclVec2_add]; norm_num
    rw [hstep_pt, show xNear = euclVec2 (1 / 4) (1 / 4) from rfl, hFeq, hFeq]
    exact (norm_euclVec2_lt_mul_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbtNear : armijoBacktrack F (1 / 10000) (1 / 4) (6 / 100000) xNear dNear 10 = some 1 :=
    armijoBacktrack_eq_some_one (by decide) (by norm_num) harmNear
  exact ⟨F, J, xFar, dFar, xNear, dNear, hF0, hderiv, hdFar, hovershoot, hnot1, hbtFar,
    hdNear, hbtNear⟩

/-- **Sharpness of the Descent Sign Hypothesis**: for any continuous linear operator
`J : E →L[ℝ] E` on a normed space, if `d` is an ascent direction `J d = J x` at `J x ≠ 0` and
`0 ≤ α`, then NO step size `ω : ℝ` satisfies `IsResidualArmijoStep J α ω x d`. -/
theorem not_isResidualArmijoStep_linear_of_ascent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E →L[ℝ] E) {α ω : ℝ} {x d : E}
    (hd : J d = J x) (hx : J x ≠ 0) (hα : 0 ≤ α) :
    ¬ IsResidualArmijoStep J α ω x d := by
  rintro ⟨hω, hlt⟩
  have hx_pos : 0 < ‖J x‖ := norm_pos_iff.mpr hx
  have heval : J (x + ω • d) = (1 + ω) • J x := by
    rw [map_add, map_smul, hd, add_smul, one_smul]
  have hnorm : ‖J (x + ω • d)‖ = (1 + ω) * ‖J x‖ := by
    rw [heval, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hprod : 0 ≤ α * ω := mul_nonneg hα hω.le
  nlinarith

/-- Concrete `EuclideanSpace ℝ (Fin 2)` ascent-direction sharpness witness: on a smooth linear
system `J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)` with `J x ≠ 0` and
`J d = J x` (flipped sign compared to `J d = -J x`), `IsResidualArmijoStep J α ω x d` fails for
every `ω : ℝ` and `armijoBacktrack` returns `none` for all thresholds and step budgets (`0 ≤ α`). -/
theorem exists_linear_ascent_no_armijo_fin2 :
    ∃ (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x d : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt J J x ∧
      J x ≠ 0 ∧
      J d = J x ∧
      ∀ ⦃α : ℝ⦄, 0 ≤ α →
        (∀ ω : ℝ, ¬ IsResidualArmijoStep J α ω x d) ∧
        ∀ γ ωMin : ℝ, ∀ maxSteps : ℕ, armijoBacktrack J α γ ωMin x d maxSteps = none := by
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := euclVec2 1 0
  have hx : J x ≠ 0 := by
    intro h0
    have hsq := sq_norm_euclVec2 1 0
    change euclVec2 1 0 = 0 at h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  refine ⟨J, x, x, J.hasFDerivAt, hx, rfl, fun α hα ↦ ⟨fun ω ↦
    not_isResidualArmijoStep_linear_of_ascent J rfl hx hα, fun γ ωMin maxSteps ↦ ?_⟩⟩
  cases hbt : armijoBacktrack J α γ ωMin x x maxSteps with
  | none => rfl
  | some ω =>
    obtain ⟨_, _, _, _, harm, -⟩ := armijoBacktrack_eq_some_iff_spec.mp hbt
    exact False.elim (not_isResidualArmijoStep_linear_of_ascent J rfl hx hα harm)

/-- **Oscillation Counterexample for Unguarded Weak Residual Decrease vs Strict Armijo**:
on `EuclideanSpace ℝ (Fin 2)`, the linear system `F x = x` starting from `x₀ ≠ 0` with exact
Newton directions `d k = -x k` and step size `ω = 2` satisfies the unguarded weak decrease
condition `‖F (x k + 2 • d k)‖ ≤ ‖F (x k)‖` at every iteration `k`, yet alternates periodically
(`x (k + 1) = -x k`, `x (k + 2) = x k`) with constant positive residual norm
`‖F (x k)‖ = ‖x₀‖ > 0`, never converges to `0`, and is rejected by `IsResidualArmijoStep` for
every `α > 0`. -/
theorem exists_weak_decrease_periodic_oscillation_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)),
      F = id ∧
      0 < ‖x 0‖ ∧
      (∀ k, d k = -x k) ∧
      (∀ k, x (k + 1) = x k + (2 : ℝ) • d k) ∧
      (∀ k, x (k + 1) = -x k ∧ x (k + 2) = x k) ∧
      (∀ k, ‖F (x k + (2 : ℝ) • d k)‖ ≤ ‖F (x k)‖) ∧
      (∀ k, ‖F (x k)‖ = ‖x 0‖) ∧
      ¬ Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) ∧
      ∀ k, ∀ ⦃α : ℝ⦄, 0 < α → ¬ IsResidualArmijoStep F α 2 (x k) (d k) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := euclVec2 1 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((-1 : ℝ) ^ k) • x₀
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -x k
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq := sq_norm_euclVec2 1 0
    have hnn : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    nlinarith
  have hx_step : ∀ k, x (k + 1) = -x k := by
    intro k
    simp [x, pow_succ, mul_comm]
  have hx_upd : ∀ k, x (k + 1) = x k + (2 : ℝ) • d k := by
    intro k
    rw [hx_step k]
    simp only [d, smul_neg]
    rw [two_smul]
    abel
  have hx_per : ∀ k, x (k + 1) = -x k ∧ x (k + 2) = x k := by
    intro k
    exact ⟨hx_step k, by rw [hx_step (k + 1), hx_step k, neg_neg]⟩
  have hx_norm : ∀ k, ‖x k‖ = ‖x 0‖ := by
    intro k
    simp [x, norm_smul]
  have hweak : ∀ k, ‖x k + (2 : ℝ) • d k‖ ≤ ‖x k‖ := by
    intro k
    rw [← hx_upd k, hx_step k, norm_neg]
  have hnot_tendsto : ¬ Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 (0 : ℝ)) := by
    intro ht
    have hconst : (fun k : ℕ ↦ ‖x k‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      rw [hx_norm k]
      simpa [x] using hx₀_norm
    rw [hconst] at ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h01
  have hno_armijo : ∀ k, ∀ ⦃α : ℝ⦄, 0 < α → ¬ IsResidualArmijoStep id α 2 (x k) (d k) := by
    intro k α hα ⟨_, hlt⟩
    simp only [id_eq] at hlt
    rw [← hx_upd k, hx_step k, norm_neg, hx_norm k] at hlt
    have h0_norm : ‖x 0‖ = 1 := by simpa [x] using hx₀_norm
    rw [h0_norm] at hlt
    linarith
  refine ⟨id, x, d, rfl, by simpa [x] using zero_lt_one.trans_eq hx₀_norm.symm,
    fun _ ↦ rfl, hx_upd, hx_per, hweak, hx_norm, hnot_tendsto, hno_armijo⟩

end WitnessesAndSharpness

end NumericalAnalysis.NonlinearEquations

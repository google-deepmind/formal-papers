module

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Prothero–Robinson $S$-Stability and Alexander DIRK3 Stability

Scalar non-autonomous Prothero–Robinson linear stage and step operators for Runge–Kutta Butcher
tableaus, the exact affine error-defect decomposition, the separation between uniform $S$-stability,
pointwise $S$-stability on $C^2$ forcing, and strong $S$-stability, implications for $A$-stability,
and the complete stability and uniqueness theory of Alexander's 3-stage, 3rd-order stiffly
accurate SDIRK method (`dirk3Tableau`), proved under standard Lean axioms.

## Main declarations

- `ButcherTableau.protheroRobinsonStages`, `ButcherTableau.protheroRobinsonStep`,
  `ButcherTableau.protheroRobinsonStageResidual`, `ButcherTableau.protheroRobinsonStepResidual`,
  `ButcherTableau.protheroRobinsonDefect`, `ButcherTableau.protheroRobinsonStep_sub_eq`,
  `ButcherTableau.protheroRobinsonDefect_eq_step_sub`,
  `ButcherTableau.protheroRobinsonStages_isStageSolutionNonauto`,
  `ButcherTableau.protheroRobinsonStep_eq_stageOutNonauto`: exact Prothero–Robinson stage solve,
  affine error decomposition $y_1 - g(t_0 + h) = R_T(h\lambda)(y_0 - g(t_0)) + d$, and
  correspondence with non-autonomous Runge–Kutta stages.
- `ButcherTableau.IsSStable`, `ButcherTableau.IsSStableAt`, `ButcherTableau.IsStronglySStable`,
  `ButcherTableau.not_isSStable_of_exists_defect`, `ButcherTableau.isAStable_of_isSStable`,
  `ButcherTableau.isAStable_of_isSStableAt`,
  `ButcherTableau.isStronglySStable_of_isStifflyAccurate`: Prothero–Robinson stability notions,
  defect obstruction to uniform $S$-stability, $A$-stability consequences, and strong
  $S$-stability for stiffly accurate invertible tableaus with final node $1$.
- `NumericalAnalysis.det_dirk3Tableau_stabilityPencil`,
  `NumericalAnalysis.dirk3Tableau_stabilityFunction`, `NumericalAnalysis.dirk3Tableau_isAStable`,
  `NumericalAnalysis.dirk3Tableau_isLStable`,
  `NumericalAnalysis.not_isSStable_backwardEulerTableau`,
  `NumericalAnalysis.not_isSStable_dirk3Tableau`,
  `NumericalAnalysis.backwardEulerTableau_isStronglySStable`,
  `NumericalAnalysis.dirk3Tableau_isStronglySStable`, `NumericalAnalysis.dirk3Tableau_isSStableAt`,
  `NumericalAnalysis.alexander_dirk3_cubic`, `NumericalAnalysis.alexander_dirk3_mem_Icc`,
  `NumericalAnalysis.alexander_dirk3_uniqueness`: $A$-stability, $L$-stability, failure of uniform
  $S$-stability, strong/pointwise $S$-stability, and Alexander's classification and uniqueness of
  `dirk3Tableau`.

## References

* Jingcheng Lu, James D. Baeder, *Non-Oscillatory Limited-Time Integration for Conservation Laws
  and Convection-Diffusion Equations*, arXiv:2210.14075 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped Topology Matrix

namespace ButcherTableau

/-! ### Prothero–Robinson Stage System, Step Operator, and Affine Decomposition -/

section ProtheroRobinson

variable {s : ℕ}

/-- Complex stage solution vector `Y : Fin s → ℂ` of the Prothero–Robinson scalar problem
`y' = g'(t) + lam * (y - g(t))` solved from `(I_s - h * lam * A_ℂ) Y = y₀ 1 + h A_ℂ (g' - lam g)`
when `(T.stabilityPencil (h * lam)).det ≠ 0`, and `0` otherwise. -/
noncomputable def protheroRobinsonStages (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (lam y₀ : ℂ) : Fin s → ℂ :=
  have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
  if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
  else
    (T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ
      fun i ↦ y₀ + (h : ℂ) * ∑ j : Fin s,
        (T.matrix i j : ℂ) * (g' (t₀ + h * T.nodes j) - lam * g (t₀ + h * T.nodes j))

/-- Definitional unfolding of `protheroRobinsonStages`. -/
lemma protheroRobinsonStages_def (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (lam y₀ : ℂ) :
    T.protheroRobinsonStages g g' t₀ h lam y₀ =
      have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
      if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
      else
        (T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ
          fun i ↦ y₀ + (h : ℂ) * ∑ j : Fin s,
            (T.matrix i j : ℂ) * (g' (t₀ + h * T.nodes j) - lam * g (t₀ + h * T.nodes j)) := by
  rfl

/-- Totalized value of `protheroRobinsonStages` at singular stability pencils. -/
@[simp, grind =] lemma protheroRobinsonStages_of_det_eq_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det = 0) :
    T.protheroRobinsonStages g g' t₀ h lam y₀ = 0 := by
  classical
  rw [protheroRobinsonStages_def]; exact ite_eq_left hz

/-- Explicit matrix-inverse stage formula when `(T.stabilityPencil (h * lam)).det ≠ 0`. -/
@[simp, grind =] lemma protheroRobinsonStages_of_det_ne_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonStages g g' t₀ h lam y₀ =
      (T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ
        fun i ↦ y₀ + (h : ℂ) * ∑ j : Fin s,
          (T.matrix i j : ℂ) * (g' (t₀ + h * T.nodes j) - lam * g (t₀ + h * T.nodes j)) := by
  classical
  rw [protheroRobinsonStages_def]; exact ite_eq_right hz

/-- Linear stage system satisfied by `T.protheroRobinsonStages` when
`(T.stabilityPencil (h * lam)).det ≠ 0`. -/
theorem protheroRobinsonStages_mulVec (T : ButcherTableau s) (g g' : ℝ → ℂ)
    {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.stabilityPencil ((h : ℂ) * lam) *ᵥ T.protheroRobinsonStages g g' t₀ h lam y₀ =
      fun i ↦ y₀ + (h : ℂ) * ∑ j : Fin s,
        (T.matrix i j : ℂ) * (g' (t₀ + h * T.nodes j) - lam * g (t₀ + h * T.nodes j)) := by
  rw [protheroRobinsonStages_of_det_ne_zero T g g' y₀ hz, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz), Matrix.one_mulVec]

/-- When `(T.stabilityPencil (h * lam)).det ≠ 0`, `T.protheroRobinsonStages` solves the
non-autonomous Runge–Kutta stage equation for `fun t y ↦ g' t + lam * (y - g t)`. -/
theorem protheroRobinsonStages_isStageSolutionNonauto (T : ButcherTableau s) (g g' : ℝ → ℂ)
    {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.IsStageSolutionNonauto (fun t y ↦ g' t + lam * (y - g t)) t₀ h y₀
      (T.protheroRobinsonStages g g' t₀ h lam y₀) := by
  rw [isStageSolutionNonauto_iff_forall]; intro i
  have hi := congrFun (T.protheroRobinsonStages_mulVec g g' (t₀ := t₀) y₀ hz) i
  simp only [Matrix.mulVec, dotProduct, stabilityPencil_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hi
  have hsum : (h : ℝ) • ∑ j : Fin s, T.matrix i j •
      (g' (t₀ + h * T.nodes j) + lam *
        (T.protheroRobinsonStages g g' t₀ h lam y₀ j - g (t₀ + h * T.nodes j))) =
      (h : ℂ) * ∑ j : Fin s, (T.matrix i j : ℂ) *
        (g' (t₀ + h * T.nodes j) - lam * g (t₀ + h * T.nodes j)) +
        ∑ j : Fin s, (h : ℂ) * lam * (T.matrix i j : ℂ) *
          T.protheroRobinsonStages g g' t₀ h lam y₀ j := by
    simp only [Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; linear_combination -hi

/-- One-step Prothero–Robinson Runge–Kutta approximation for `y' = g'(t) + lam * (y - g(t))`
when `(T.stabilityPencil (h * lam)).det ≠ 0`, extended by `0` at singular pencils. -/
noncomputable def protheroRobinsonStep (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (lam y₀ : ℂ) : ℂ :=
  have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
  if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
  else y₀ + (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) *
    (g' (t₀ + h * T.nodes i) + lam *
      (T.protheroRobinsonStages g g' t₀ h lam y₀ i - g (t₀ + h * T.nodes i)))

/-- Definitional unfolding of `protheroRobinsonStep`. -/
lemma protheroRobinsonStep_def (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) (lam y₀ : ℂ) :
    T.protheroRobinsonStep g g' t₀ h lam y₀ =
      have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
      if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
      else y₀ + (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) *
        (g' (t₀ + h * T.nodes i) + lam *
          (T.protheroRobinsonStages g g' t₀ h lam y₀ i - g (t₀ + h * T.nodes i))) := by rfl

/-- Totalized value of `protheroRobinsonStep` at singular stability pencils. -/
@[simp, grind =] lemma protheroRobinsonStep_of_det_eq_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det = 0) :
    T.protheroRobinsonStep g g' t₀ h lam y₀ = 0 := by
  classical
  rw [protheroRobinsonStep_def]; exact ite_eq_left hz

/-- Explicit readout formula for `protheroRobinsonStep` when
`(T.stabilityPencil (h * lam)).det ≠ 0`. -/
@[simp, grind =] lemma protheroRobinsonStep_of_det_ne_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonStep g g' t₀ h lam y₀ =
      y₀ + (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) *
        (g' (t₀ + h * T.nodes i) + lam *
          (T.protheroRobinsonStages g g' t₀ h lam y₀ i - g (t₀ + h * T.nodes i))) := by
  classical
  rw [protheroRobinsonStep_def]; exact ite_eq_right hz

/-- Coincidence of `protheroRobinsonStep` with `stageOutNonauto` when
`(T.stabilityPencil (h * lam)).det ≠ 0`. -/
theorem protheroRobinsonStep_eq_stageOutNonauto (T : ButcherTableau s) (g g' : ℝ → ℂ)
    {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonStep g g' t₀ h lam y₀ =
      T.stageOutNonauto (fun t y ↦ g' t + lam * (y - g t)) t₀ h y₀
        (T.protheroRobinsonStages g g' t₀ h lam y₀) := by
  rw [protheroRobinsonStep_of_det_ne_zero T g g' y₀ hz, stageOutNonauto_apply]
  simp [Complex.real_smul, mul_add, Finset.sum_add_distrib]

/-- Internal stage truncation residual `(g(t₀ + h c_i) - g(t₀)) - h ∑_j a_{ij} g'(t₀ + h c_j)`. -/
def protheroRobinsonStageResidual (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (i : Fin s) : ℂ :=
  (g (t₀ + h * T.nodes i) - g t₀) -
    (h : ℂ) * ∑ j : Fin s, (T.matrix i j : ℂ) * g' (t₀ + h * T.nodes j)

/-- Definitional unfolding of `protheroRobinsonStageResidual`. -/
lemma protheroRobinsonStageResidual_def (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) :
    T.protheroRobinsonStageResidual g g' t₀ h = fun i ↦
      (g (t₀ + h * T.nodes i) - g t₀) -
        (h : ℂ) * ∑ j : Fin s, (T.matrix i j : ℂ) * g' (t₀ + h * T.nodes j) := by rfl

/-- Componentwise formula for `protheroRobinsonStageResidual`. -/
@[simp, grind =] lemma protheroRobinsonStageResidual_apply (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (i : Fin s) :
    T.protheroRobinsonStageResidual g g' t₀ h i =
      (g (t₀ + h * T.nodes i) - g t₀) -
        (h : ℂ) * ∑ j : Fin s, (T.matrix i j : ℂ) * g' (t₀ + h * T.nodes j) := by rfl

/-- Stage residual vanishes for the homogeneous test equation `g = 0, g' = 0`. -/
@[simp, grind =] lemma protheroRobinsonStageResidual_zero (T : ButcherTableau s) (t₀ h : ℝ) :
    T.protheroRobinsonStageResidual 0 0 t₀ h = 0 := by ext i; simp

/-- Quadrature step truncation residual `(g(t₀ + h) - g(t₀)) - h ∑_i b_i g'(t₀ + h c_i)`. -/
def protheroRobinsonStepResidual (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) : ℂ :=
  (g (t₀ + h) - g t₀) - (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) * g' (t₀ + h * T.nodes i)

/-- Definitional unfolding of `protheroRobinsonStepResidual`. -/
lemma protheroRobinsonStepResidual_def (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) :
    T.protheroRobinsonStepResidual g g' t₀ h =
      (g (t₀ + h) - g t₀) -
        (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) * g' (t₀ + h * T.nodes i) := by rfl

/-- Evaluation formula for `protheroRobinsonStepResidual`. -/
@[simp, grind =] lemma protheroRobinsonStepResidual_apply (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) :
    T.protheroRobinsonStepResidual g g' t₀ h =
      (g (t₀ + h) - g t₀) -
        (h : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) * g' (t₀ + h * T.nodes i) := by rfl

/-- Step residual vanishes for the homogeneous test equation `g = 0, g' = 0`. -/
@[grind =] lemma protheroRobinsonStepResidual_zero (T : ButcherTableau s) (t₀ h : ℝ) :
    T.protheroRobinsonStepResidual 0 0 t₀ h = 0 := by simp

/-- Exact Prothero–Robinson local defect `d = -δ_b - (h λ) bᵀ (I_s - h λ A_ℂ)⁻¹ δ` when
`(T.stabilityPencil (h * lam)).det ≠ 0`, and `0` otherwise. -/
noncomputable def protheroRobinsonDefect (T : ButcherTableau s) (g g' : ℝ → ℂ)
    (t₀ h : ℝ) (lam : ℂ) : ℂ :=
  have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
  if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
  else -T.protheroRobinsonStepResidual g g' t₀ h -
    ((h : ℂ) * lam) * dotProduct T.complexWeights
      ((T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ T.protheroRobinsonStageResidual g g' t₀ h)

/-- Definitional unfolding of `protheroRobinsonDefect`. -/
lemma protheroRobinsonDefect_def (T : ButcherTableau s) (g g' : ℝ → ℂ) (t₀ h : ℝ) (lam : ℂ) :
    T.protheroRobinsonDefect g g' t₀ h lam =
      have := Classical.propDecidable ((T.stabilityPencil ((h : ℂ) * lam)).det = 0)
      if (T.stabilityPencil ((h : ℂ) * lam)).det = 0 then 0
      else -T.protheroRobinsonStepResidual g g' t₀ h -
        ((h : ℂ) * lam) * dotProduct T.complexWeights
          ((T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ
            T.protheroRobinsonStageResidual g g' t₀ h) := by rfl

/-- Totalized value of `protheroRobinsonDefect` at singular stability pencils. -/
@[simp, grind =] lemma protheroRobinsonDefect_of_det_eq_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ}
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det = 0) :
    T.protheroRobinsonDefect g g' t₀ h lam = 0 := by
  classical
  rw [protheroRobinsonDefect_def]; exact ite_eq_left hz

/-- Explicit formula for `protheroRobinsonDefect` when
`(T.stabilityPencil (h * lam)).det ≠ 0`. -/
@[simp, grind =] lemma protheroRobinsonDefect_of_det_ne_zero (T : ButcherTableau s)
    (g g' : ℝ → ℂ) {t₀ h : ℝ} {lam : ℂ}
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonDefect g g' t₀ h lam =
      -T.protheroRobinsonStepResidual g g' t₀ h -
        ((h : ℂ) * lam) * dotProduct T.complexWeights
          ((T.stabilityPencil ((h : ℂ) * lam))⁻¹ *ᵥ T.protheroRobinsonStageResidual g g' t₀ h) := by
  classical
  rw [protheroRobinsonDefect_def]; exact ite_eq_right hz

/-- The Prothero–Robinson local defect vanishes identically for `g = 0, g' = 0`. -/
@[simp, grind =] lemma protheroRobinsonDefect_zero (T : ButcherTableau s) (t₀ h : ℝ) (lam : ℂ) :
    T.protheroRobinsonDefect 0 0 t₀ h lam = 0 := by
  by_cases hz : (T.stabilityPencil ((h : ℂ) * lam)).det = 0 <;> simp [hz]

/-- **Exact Prothero–Robinson Affine Error Decomposition**: whenever
`(T.stabilityPencil (h * lam)).det ≠ 0`,
`protheroRobinsonStep T g g' t₀ h lam y₀ - g (t₀ + h) =`
`T.stabilityFunction (h * lam) * (y₀ - g t₀) + protheroRobinsonDefect T g g' t₀ h lam`. -/
theorem protheroRobinsonStep_sub_eq (T : ButcherTableau s) (g g' : ℝ → ℂ)
    {t₀ h : ℝ} {lam : ℂ} (y₀ : ℂ)
    (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonStep g g' t₀ h lam y₀ - g (t₀ + h) =
      T.stabilityFunction ((h : ℂ) * lam) * (y₀ - g t₀) +
        T.protheroRobinsonDefect g g' t₀ h lam := by
  let z : ℂ := (h : ℂ) * lam
  let P := T.stabilityPencil z
  let gStage : Fin s → ℂ := fun i ↦ g (t₀ + h * T.nodes i)
  let Y := T.protheroRobinsonStages g g' t₀ h lam y₀
  let delta := T.protheroRobinsonStageResidual g g' t₀ h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hz
  have hPY := T.protheroRobinsonStages_mulVec g g' (t₀ := t₀) y₀ hz
  have hPg : P *ᵥ gStage = fun i ↦ gStage i -
      (h : ℂ) * ∑ j : Fin s, (T.matrix i j : ℂ) * (lam * gStage j) := by
    ext i
    simp only [P, z, Matrix.mulVec, dotProduct, stabilityPencil_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hPerr : P *ᵥ (Y - gStage) = (y₀ - g t₀) • (1 : Fin s → ℂ) - delta := by
    rw [Matrix.mulVec_sub, hPY, hPg]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, delta,
      protheroRobinsonStageResidual_apply, gStage, Finset.mul_sum]
    have hsum : (∑ j : Fin s, (h : ℂ) * ((T.matrix i j : ℂ) * (g' (t₀ + h * T.nodes j) -
        lam * g (t₀ + h * T.nodes j)))) +
        (∑ j : Fin s, (h : ℂ) * ((T.matrix i j : ℂ) * (lam * g (t₀ + h * T.nodes j)))) =
        ∑ j : Fin s, (h : ℂ) * ((T.matrix i j : ℂ) * g' (t₀ + h * T.nodes j)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination hsum
  have herr_vec : Y - gStage = (y₀ - g t₀) • (P⁻¹ *ᵥ 1) - P⁻¹ *ᵥ delta := by
    calc Y - gStage = (P⁻¹ * P) *ᵥ (Y - gStage) := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = P⁻¹ *ᵥ (P *ᵥ (Y - gStage)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (y₀ - g t₀) • (P⁻¹ *ᵥ 1) - P⁻¹ *ᵥ delta := by
          rw [hPerr, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hstep_dot : T.protheroRobinsonStep g g' t₀ h lam y₀ - g (t₀ + h) =
      (y₀ - g t₀) - T.protheroRobinsonStepResidual g g' t₀ h +
        z * dotProduct T.complexWeights (Y - gStage) := by
    rw [protheroRobinsonStep_of_det_ne_zero T g g' y₀ hz, protheroRobinsonStepResidual_apply]
    simp only [dotProduct, complexWeights_apply, Pi.sub_apply, Y, gStage, z, Finset.mul_sum]
    have hsum : ∑ i : Fin s, (h : ℂ) * ((T.weights i : ℂ) *
        (g' (t₀ + h * T.nodes i) + lam * (T.protheroRobinsonStages g g' t₀ h lam y₀ i -
          g (t₀ + h * T.nodes i)))) =
        (∑ i : Fin s, (h : ℂ) * ((T.weights i : ℂ) * g' (t₀ + h * T.nodes i))) +
          ∑ i : Fin s, (h : ℂ) * lam * ((T.weights i : ℂ) *
            (T.protheroRobinsonStages g g' t₀ h lam y₀ i - g (t₀ + h * T.nodes i))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linear_combination hsum
  rw [hstep_dot, herr_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    T.stabilityFunction_of_det_ne_zero hz, protheroRobinsonDefect_of_det_ne_zero T g g' hz]
  change (y₀ - g t₀) - T.protheroRobinsonStepResidual g g' t₀ h +
      z * ((y₀ - g t₀) * dotProduct T.complexWeights (P⁻¹ *ᵥ 1) -
        dotProduct T.complexWeights (P⁻¹ *ᵥ delta)) =
    (1 + z * dotProduct T.complexWeights (P⁻¹ *ᵥ 1)) * (y₀ - g t₀) +
      (-T.protheroRobinsonStepResidual g g' t₀ h -
        z * dotProduct T.complexWeights (P⁻¹ *ᵥ delta))
  ring

/-- The Prothero–Robinson defect equals the exact-data step error `step(g t₀) - g(t₀ + h)`. -/
theorem protheroRobinsonDefect_eq_step_sub (T : ButcherTableau s) (g g' : ℝ → ℂ)
    {t₀ h : ℝ} {lam : ℂ} (hz : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0) :
    T.protheroRobinsonDefect g g' t₀ h lam =
      T.protheroRobinsonStep g g' t₀ h lam (g t₀) - g (t₀ + h) := by
  rw [T.protheroRobinsonStep_sub_eq g g' (g t₀) hz, sub_self, mul_zero, zero_add]

/-- Homogeneous specialization (`g = 0, g' = 0`): `protheroRobinsonStep` reduces to
`T.stabilityFunction ((h : ℂ) * lam) * y₀`. -/
@[simp, grind =] theorem protheroRobinsonStep_zero_rhs (T : ButcherTableau s)
    (t₀ h : ℝ) (lam y₀ : ℂ) :
    T.protheroRobinsonStep 0 0 t₀ h lam y₀ = T.stabilityFunction ((h : ℂ) * lam) * y₀ := by
  by_cases hz : (T.stabilityPencil ((h : ℂ) * lam)).det = 0
  · simp [hz]
  · simpa [protheroRobinsonDefect_zero] using T.protheroRobinsonStep_sub_eq 0 0 y₀ hz

end ProtheroRobinson

/-! ### $S$-Stability Notions, Defect Obstruction, $A$-Stability, and Strong $S$-Stability -/

section SStabilityNotions

variable {s : ℕ}

/-- Uniform Prothero–Robinson $S$-stability: for all `T_end > 0`, bounded `g, g'` with
`HasDerivAt g (g' t) t` on `[0, T_end]`, and `lam0 > 0`, there exists `h0 > 0` independent of
`y_n` such that for all `t_n, t_n + h ∈ [0, T_end]` with `0 < h < h0`, all `lam` with
`lam0 ≤ (-lam).re`, and all `y_n ≠ g t_n`, the stage system is nonsingular and
`‖protheroRobinsonStep T g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖`. -/
def IsSStable (T : ButcherTableau s) : Prop :=
  ∀ T_end : ℝ, 0 < T_end → ∀ g g' : ℝ → ℂ,
    Bornology.IsBounded (g '' Set.Icc 0 T_end) → Bornology.IsBounded (g' '' Set.Icc 0 T_end) →
    (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) → ∀ lam0 : ℝ, 0 < lam0 →
      ∃ h0 > 0, ∀ t_n h : ℝ, ∀ lam y_n : ℂ,
        t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h → h < h0 →
        lam0 ≤ (-lam).re → y_n ≠ g t_n →
        (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
          ‖T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖

/-- Definitional unfolding of `IsSStable`. -/
lemma isSStable_def (T : ButcherTableau s) :
    T.IsSStable = (∀ T_end : ℝ, 0 < T_end → ∀ g g' : ℝ → ℂ,
      Bornology.IsBounded (g '' Set.Icc 0 T_end) → Bornology.IsBounded (g' '' Set.Icc 0 T_end) →
      (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) → ∀ lam0 : ℝ, 0 < lam0 →
        ∃ h0 > 0, ∀ t_n h : ℝ, ∀ lam y_n : ℂ,
          t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h → h < h0 →
          lam0 ≤ (-lam).re → y_n ≠ g t_n →
          (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
            ‖T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖) := by rfl

/-- Pointwise Prothero–Robinson $S$-stability on $C^2$ forcing: for all `T_end > 0`,
`g ∈ C^2([0, T_end])` with derivative `g'`, `lam0 > 0`, and error floor `δ > 0`, there exists
`h0 > 0` (depending on `δ` and `g`) such that `‖y_n - g t_n‖ ≥ δ` guarantees nonsingular stages
and strict contraction `‖y_{n+1} - g(t_n + h)‖ < ‖y_n - g t_n‖` for `0 < h < h0` and
`lam0 ≤ (-lam).re`. -/
def IsSStableAt (T : ButcherTableau s) : Prop :=
  ∀ T_end : ℝ, 0 < T_end → ∀ g g' : ℝ → ℂ,
    ContDiffOn ℝ 2 g (Set.Icc 0 T_end) → (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) →
    ∀ lam0 : ℝ, 0 < lam0 → ∀ δ : ℝ, 0 < δ →
      ∃ h0 > 0, ∀ t_n h : ℝ, ∀ lam y_n : ℂ,
        t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h → h < h0 →
        lam0 ≤ (-lam).re → δ ≤ ‖y_n - g t_n‖ →
        (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
          ‖T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖

/-- Definitional unfolding of `IsSStableAt`. -/
lemma isSStableAt_def (T : ButcherTableau s) :
    T.IsSStableAt = (∀ T_end : ℝ, 0 < T_end → ∀ g g' : ℝ → ℂ,
      ContDiffOn ℝ 2 g (Set.Icc 0 T_end) → (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) →
      ∀ lam0 : ℝ, 0 < lam0 → ∀ δ : ℝ, 0 < δ →
        ∃ h0 > 0, ∀ t_n h : ℝ, ∀ lam y_n : ℂ,
          t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h → h < h0 →
          lam0 ≤ (-lam).re → δ ≤ ‖y_n - g t_n‖ →
          (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
            ‖T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖) := by rfl

/-- Pointwise fixed-`(t_n, y_n)` consequence of `IsSStableAt`. -/
theorem IsSStableAt.pointwise {T : ButcherTableau s} (hT : T.IsSStableAt)
    {T_end : ℝ} (hT_end : 0 < T_end) {g g' : ℝ → ℂ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 T_end))
    (hg' : ∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t)
    {lam0 : ℝ} (hlam0 : 0 < lam0) {t_n : ℝ} (htn : t_n ∈ Set.Icc 0 T_end)
    {y_n : ℂ} (hy : y_n ≠ g t_n) :
    ∃ h0 > 0, ∀ h : ℝ, ∀ lam : ℂ,
      t_n + h ∈ Set.Icc 0 T_end → 0 < h → h < h0 → lam0 ≤ (-lam).re →
      (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
        ‖T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)‖ < ‖y_n - g t_n‖ := by
  obtain ⟨h0, hh0, hstep⟩ :=
    hT T_end hT_end g g' hg hg' lam0 hlam0 ‖y_n - g t_n‖ (norm_sub_pos_iff.mpr hy)
  exact ⟨h0, hh0, fun h lam hth hh0_lt hh_lt hlam ↦
    hstep t_n h lam y_n htn hth hh0_lt hh_lt hlam le_rfl⟩

/-- Uniform $S$-stability implies pointwise $S$-stability `IsSStableAt`. -/
theorem IsSStable.isSStableAt {T : ButcherTableau s} (hT : T.IsSStable) : T.IsSStableAt := by
  intro T_end hT_end g g' hg hg' lam0 hlam0 δ hδ
  have hU : UniqueDiffOn ℝ (Set.Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  have hg'_eq : Set.EqOn g' (iteratedDerivWithin 1 g (Set.Icc 0 T_end)) (Set.Icc 0 T_end) := by
    intro t ht; rw [iteratedDerivWithin_one]
    exact ((hg' t ht).hasDerivWithinAt.derivWithin (hU t ht)).symm
  have hg'_bnd : Bornology.IsBounded (g' '' Set.Icc 0 T_end) :=
    (isCompact_Icc.image_of_continuousOn
      ((hg.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hU).congr hg'_eq)).isBounded
  obtain ⟨h0, hh0, hstep⟩ := hT T_end hT_end g g'
    (isCompact_Icc.image_of_continuousOn hg.continuousOn).isBounded hg'_bnd hg' lam0 hlam0
  exact ⟨h0, hh0, fun t_n h lam y_n htn hth hh_pos hh_lt hlam hy_ge ↦
    hstep t_n h lam y_n htn hth hh_pos hh_lt hlam (norm_sub_pos_iff.mp (lt_of_lt_of_le hδ hy_ge))⟩

/-- Strong Prothero–Robinson $S$-stability: for every `T_end > 0`, differentiable `g` with
derivative `g'` on `[0, T_end]`, `t_n, t_n + h ∈ [0, T_end]` with `0 < h`, and `y_n ≠ g t_n`,
`(protheroRobinsonStep T g g' t_n h lam y_n - g (t_n + h)) / (y_n - g t_n) → 0` as
`(-lam).re → +∞`. -/
def IsStronglySStable (T : ButcherTableau s) : Prop :=
  ∀ T_end : ℝ, 0 < T_end →
    ∀ g g' : ℝ → ℂ, (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) →
      ∀ t_n h : ℝ, t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h →
        ∀ y_n : ℂ, y_n ≠ g t_n →
          Filter.Tendsto
            (fun lam : ℂ ↦
              (T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)) / (y_n - g t_n))
            (Filter.comap (fun lam : ℂ ↦ (-lam).re) Filter.atTop) (𝓝 0)

/-- Definitional unfolding of `IsStronglySStable`. -/
lemma isStronglySStable_def (T : ButcherTableau s) :
    T.IsStronglySStable = (∀ T_end : ℝ, 0 < T_end →
      ∀ g g' : ℝ → ℂ, (∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t) →
        ∀ t_n h : ℝ, t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h →
          ∀ y_n : ℂ, y_n ≠ g t_n →
            Filter.Tendsto
              (fun lam : ℂ ↦
                (T.protheroRobinsonStep g g' t_n h lam y_n - g (t_n + h)) / (y_n - g t_n))
              (Filter.comap (fun lam : ℂ ↦ (-lam).re) Filter.atTop) (𝓝 0)) := by rfl

/-- **Defect Obstruction to Uniform $S$-Stability**: if for some bounded `g, g'` on `[0, T_end]`
and `lam0 > 0`, every `h0 > 0` admits `(t_n, h, lam)` with `0 < h < h0`, `lam0 ≤ (-lam).re`,
nonsingular stability pencil, and nonzero Prothero–Robinson defect, then `¬ T.IsSStable`
(taking `y_n → g t_n`). -/
theorem not_isSStable_of_exists_defect {T : ButcherTableau s} {T_end : ℝ} (hT_end : 0 < T_end)
    {g g' : ℝ → ℂ} (hg_bnd : Bornology.IsBounded (g '' Set.Icc 0 T_end))
    (hg'_bnd : Bornology.IsBounded (g' '' Set.Icc 0 T_end))
    (hg' : ∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t)
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hdef : ∀ h0 > 0, ∃ t_n h : ℝ, ∃ lam : ℂ,
      t_n ∈ Set.Icc 0 T_end ∧ t_n + h ∈ Set.Icc 0 T_end ∧
      0 < h ∧ h < h0 ∧ lam0 ≤ (-lam).re ∧
      (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 ∧
      T.protheroRobinsonDefect g g' t_n h lam ≠ 0) :
    ¬ T.IsSStable := by
  intro hS
  obtain ⟨h0, hh0, hstep⟩ := hS T_end hT_end g g' hg_bnd hg'_bnd hg' lam0 hlam0
  obtain ⟨t_n, h, lam, htn, hth, hh_pos, hh_lt, hlam, hdet, hd_ne⟩ := hdef h0 hh0
  set d := T.protheroRobinsonDefect g g' t_n h lam
  set R := T.stabilityFunction ((h : ℂ) * lam)
  set eps : ℝ := ‖d‖ / (‖R‖ + 2)
  have heps_pos : 0 < eps := div_pos (norm_pos_iff.mpr hd_ne) (by positivity)
  set y_n : ℂ := g t_n + (eps : ℂ)
  have hdiff : y_n - g t_n = (eps : ℂ) := add_sub_cancel_left (g t_n) (eps : ℂ)
  have hyn_ne : y_n ≠ g t_n := fun h0_eq ↦ by
    have he0 : (eps : ℂ) = 0 := by rw [← hdiff, h0_eq, sub_self]
    exact heps_pos.ne' (Complex.ofReal_eq_zero.mp he0)
  have hlt := (hstep t_n h lam y_n htn hth hh_pos hh_lt hlam hyn_ne).2
  rw [T.protheroRobinsonStep_sub_eq g g' y_n hdet, hdiff] at hlt
  have hnorm_eps : ‖(eps : ℂ)‖ = eps := by
    rw [Complex.norm_real, Real.norm_of_nonneg heps_pos.le]
  have hrev : ‖d‖ - ‖R * (eps : ℂ)‖ ≤ ‖R * (eps : ℂ) + d‖ := by
    simpa [norm_neg] using norm_add_le (R * (eps : ℂ) + d) (-(R * (eps : ℂ)))
  have hR_eps : ‖R * (eps : ℂ)‖ = ‖R‖ * eps := by rw [norm_mul, hnorm_eps]
  have hd_eq : ‖d‖ = (‖R‖ + 2) * eps := by
    dsimp only [eps]
    have hden : ‖R‖ + 2 ≠ 0 := by positivity
    field_simp [hden]
  rw [hnorm_eps] at hlt; linarith

/-- Continuity of `T.stabilityFunction` at any `z : ℂ` with `(T.stabilityPencil z).det ≠ 0`. -/
theorem continuousAt_stabilityFunction (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) : ContinuousAt T.stabilityFunction z := by
  let den : ℂ → ℂ := fun w ↦ (T.stabilityPencil w).det
  let num : ℂ → ℂ := fun w ↦
    (T.stabilityPencil w + w • Matrix.vecMulVec 1 T.complexWeights).det
  have hpencil_cont : Continuous T.stabilityPencil :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hden_cont : Continuous den := hpencil_cont.matrix_det
  have hnum_cont : Continuous num :=
    (hpencil_cont.add (continuous_id.smul continuous_const)).matrix_det
  refine (hnum_cont.continuousAt.div hden_cont.continuousAt hz).congr ?_
  filter_upwards [hden_cont.continuousAt.eventually_ne hz] with w hw
  exact (T.stabilityFunction_eq_det_div hw).symm

/-- On the open left half-plane `z.re < 0`, pointwise $S$-stability `IsSStableAt` forces
`(T.stabilityPencil z).det ≠ 0` and `‖T.stabilityFunction z‖ < 1`. -/
theorem norm_stabilityFunction_lt_one_of_re_neg_of_isSStableAt {T : ButcherTableau s}
    (hT : T.IsSStableAt) {z : ℂ} (hz : z.re < 0) :
    (T.stabilityPencil z).det ≠ 0 ∧ ‖T.stabilityFunction z‖ < 1 := by
  obtain ⟨h0, hh0, hstep⟩ := hT 1 zero_lt_one 0 0 contDiffOn_const
    (fun t _ ↦ hasDerivAt_const t (0 : ℂ)) 1 zero_lt_one 1 zero_lt_one
  set h : ℝ := min (min h0 1 / 2) (-z.re)
  have hh_pos : 0 < h := lt_min (half_pos (lt_min hh0 zero_lt_one)) (neg_pos.mpr hz)
  have hh_lt : h < h0 :=
    (min_le_left _ _).trans_lt ((half_lt_self (lt_min hh0 zero_lt_one)).trans_le (min_le_left _ _))
  have hh_le_one : h ≤ 1 :=
    (min_le_left _ _).trans ((half_lt_self (lt_min hh0 zero_lt_one)).le.trans (min_le_right _ _))
  set lam : ℂ := z / (h : ℂ)
  have hmul : (h : ℂ) * lam = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hh_pos.ne')
  have hlam_re : 1 ≤ (-lam).re := by
    rw [show -lam = (-z) / (h : ℂ) by simp [lam, neg_div], Complex.div_ofReal_re, Complex.neg_re,
      le_div_iff₀ hh_pos, one_mul]
    exact min_le_right _ _
  have hres := hstep 0 h lam 1 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩
    hh_pos hh_lt hlam_re (by simp)
  rw [hmul, protheroRobinsonStep_zero_rhs, hmul, Pi.zero_apply, sub_zero, mul_one] at hres
  simpa using hres

/-- Pointwise $S$-stability `IsSStableAt` implies `‖T.stabilityFunction z‖ ≤ 1` throughout the
closed left half-plane `z.re ≤ 0`. -/
theorem norm_stabilityFunction_le_one_of_isSStableAt {T : ButcherTableau s}
    (hT : T.IsSStableAt) {z : ℂ} (hz : z.re ≤ 0) : ‖T.stabilityFunction z‖ ≤ 1 := by
  rcases hz.eq_or_lt with hz0 | hz_neg
  · by_cases hdet : (T.stabilityPencil z).det = 0
    · simp [T.stabilityFunction_of_det_eq_zero hdet]
    · have hcont : ContinuousAt (fun w ↦ ‖T.stabilityFunction w‖) z :=
        continuous_norm.continuousAt.comp (T.continuousAt_stabilityFunction hdet)
      have htend : Filter.Tendsto (fun eps : ℝ ↦ z - (eps : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        have hsub : Filter.Tendsto (fun eps : ℝ ↦ z - (eps : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (z - 0)) :=
          tendsto_const_nhds.sub Complex.continuous_ofReal.continuousAt
        rw [sub_zero] at hsub; exact hsub.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), ‖T.stabilityFunction (z - (eps : ℂ))‖ ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin] with eps (heps : (0 : ℝ) < eps)
        have hre : (z - (eps : ℂ)).re < 0 := by
          simp only [Complex.sub_re, Complex.ofReal_re, hz0, zero_sub]; exact neg_lt_zero.mpr heps
        exact (norm_stabilityFunction_lt_one_of_re_neg_of_isSStableAt hT hre).2.le
      exact le_of_tendsto (hcont.tendsto.comp htend) hev
  · exact (norm_stabilityFunction_lt_one_of_re_neg_of_isSStableAt hT hz_neg).2.le

/-- Pointwise $S$-stability `IsSStableAt`, together with nonsingularity of `T.stabilityPencil` on
the imaginary axis `z.re = 0`, implies `T.IsAStable`. -/
theorem isAStable_of_isSStableAt {T : ButcherTableau s} (hT : T.IsSStableAt)
    (hdet : ∀ z : ℂ, z.re = 0 → (T.stabilityPencil z).det ≠ 0) : T.IsAStable := fun z hz ↦
  ⟨hz.eq_or_lt.elim (hdet z)
    (fun h ↦ (norm_stabilityFunction_lt_one_of_re_neg_of_isSStableAt hT h).1),
    norm_stabilityFunction_le_one_of_isSStableAt hT hz⟩

/-- Uniform $S$-stability `IsSStable`, together with nonsingularity of `T.stabilityPencil` on the
imaginary axis `z.re = 0`, implies `T.IsAStable`. -/
theorem isAStable_of_isSStable {T : ButcherTableau s} (hT : T.IsSStable)
    (hdet : ∀ z : ℂ, z.re = 0 → (T.stabilityPencil z).det ≠ 0) : T.IsAStable :=
  isAStable_of_isSStableAt hT.isSStableAt hdet

private lemma tendsto_mul_cobounded_of_re_atTop {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun lam : ℂ ↦ (h : ℂ) * lam)
      (Filter.comap (fun lam : ℂ ↦ (-lam).re) Filter.atTop) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono (fun lam ↦ ?_) (Filter.tendsto_comap.const_mul_atTop hh)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self (-lam.re)).trans (by simpa [abs_neg] using Complex.abs_re_le_norm lam)) hh.le

private lemma cobounded_pencil_setup (T : ButcherTableau s) (hA : IsUnit T.matrix.det) :
    T.complexMatrix.det ≠ 0 ∧ (-T.complexMatrix).det ≠ 0 ∧
      (∀ᶠ z in Bornology.cobounded ℂ,
        (z⁻¹ • (1 : Matrix (Fin s) (Fin s) ℂ) - T.complexMatrix).det ≠ 0) ∧
      (∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0) ∧
      Filter.Tendsto (fun z : ℂ ↦ z⁻¹ • (1 : Matrix (Fin s) (Fin s) ℂ) - T.complexMatrix)
        (Bornology.cobounded ℂ) (𝓝 (-T.complexMatrix)) := by
  have hA_det_ne : T.complexMatrix.det ≠ 0 := by
    have hmap : T.complexMatrix = Complex.ofRealHom.mapMatrix T.matrix := rfl
    rw [hmap, ← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hA.ne_zero
  have hnegA_det : (-T.complexMatrix).det ≠ 0 := by
    rw [Matrix.det_neg]; exact mul_ne_zero (neg_one_pow_ne_zero _) hA_det_ne
  let Q : ℂ → Matrix (Fin s) (Fin s) ℂ := fun z ↦ z⁻¹ • 1 - T.complexMatrix
  have hQ_tendsto : Filter.Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-T.complexMatrix)) := by
    have hsmul : Filter.Tendsto (fun z : ℂ ↦ z⁻¹ • (1 : Matrix (Fin s) (Fin s) ℂ))
        (Bornology.cobounded ℂ) (𝓝 (0 : Matrix (Fin s) (Fin s) ℂ)) := by
      simpa using (Filter.tendsto_inv₀_cobounded (α := ℂ)).smul
        (tendsto_const_nhds (x := (1 : Matrix (Fin s) (Fin s) ℂ)))
    simpa [Q, zero_sub] using hsmul.sub_const T.complexMatrix
  have hQ_det_ev : ∀ᶠ z in Bornology.cobounded ℂ, (Q z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_tendsto).eventually_ne hnegA_det
  have hz_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0; subst h0; norm_num at hz
  exact ⟨hA_det_ne, hnegA_det, hQ_det_ev, hz_ne_ev, hQ_tendsto⟩

/-- When `T.matrix` is invertible, `T.stabilityPencil z` is eventually nonsingular as
`|z| → ∞`. -/
theorem eventually_det_stabilityPencil_ne_zero_of_isUnit (T : ButcherTableau s)
    (hA : IsUnit T.matrix.det) :
    ∀ᶠ z in Bornology.cobounded ℂ, (T.stabilityPencil z).det ≠ 0 := by
  obtain ⟨_, _, hQ_det_ev, hz_ne_ev, _⟩ := cobounded_pencil_setup T hA
  filter_upwards [hQ_det_ev, hz_ne_ev] with z hQz hz
  have hPz : T.stabilityPencil z = z • (z⁻¹ • 1 - T.complexMatrix) := by
    rw [stabilityPencil_def, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [hPz, Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero s hz) hQz

/-- **Stiff-Accuracy Strong $S$-Stability**: any stiffly accurate `(s + 1)`-stage tableau `T`
with invertible `T.matrix` and final node `T.nodes (Fin.last s) = 1` is strongly $S$-stable. -/
theorem isStronglySStable_of_isStifflyAccurate (T : ButcherTableau (s + 1))
    (hSA : T.IsStifflyAccurate) (hA : IsUnit T.matrix.det)
    (hc_last : T.nodes (Fin.last s) = 1) : T.IsStronglySStable := by
  intro T_end _ g g' _ t_n h _ _ hh y_n hy_ne
  let L := Filter.comap (fun lam : ℂ ↦ (-lam).re) Filter.atTop
  have hz_cob : Filter.Tendsto (fun lam : ℂ ↦ (h : ℂ) * lam) L (Bornology.cobounded ℂ) :=
    tendsto_mul_cobounded_of_re_atTop hh
  have hdet_ev : ∀ᶠ lam in L, (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 :=
    hz_cob.eventually (T.eventually_det_stabilityPencil_ne_zero_of_isUnit hA)
  obtain ⟨hA_det_ne, hnegA_det, hQ_det_ev, hz_ne_ev, hQ_tendsto⟩ := cobounded_pencil_setup T hA
  let A := T.complexMatrix; let b := T.complexWeights
  let delta_b := T.protheroRobinsonStepResidual g g' t_n h
  let delta := T.protheroRobinsonStageResidual g g' t_n h
  let Q : ℂ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ := fun z ↦ z⁻¹ • 1 - A
  have hinv_cont : ContinuousAt Inv.inv (-A) := by
    refine continuousAt_matrix_inv (-A) ?_
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hnegA_det
  have hQinv_tendsto : Filter.Tendsto (fun z ↦ (Q z)⁻¹) (Bornology.cobounded ℂ) (𝓝 (-A)⁻¹) :=
    hinv_cont.tendsto.comp hQ_tendsto
  have hrow : Matrix.vecMul b A⁻¹ = Pi.single (Fin.last s) 1 := by
    have hbA : Matrix.vecMul (Pi.single (Fin.last s) 1) A = b := by
      ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, A, b, ← hSA j]
    calc Matrix.vecMul b A⁻¹
        = Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last s) 1) A) A⁻¹ := by rw [hbA]
      _ = Matrix.vecMul (Pi.single (Fin.last s) 1) (A * A⁻¹) := Matrix.vecMul_vecMul _ _ _
      _ = Pi.single (Fin.last s) 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne), Matrix.vecMul_one]
  have hdelta_last : delta (Fin.last s) = delta_b := by
    simp only [delta, delta_b, protheroRobinsonStageResidual_apply,
      protheroRobinsonStepResidual_apply, hc_last, mul_one]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]
  have hlim_val : -delta_b - dotProduct b ((-A)⁻¹ *ᵥ delta) = 0 := by
    have hneg_inv : (-A)⁻¹ = -(A⁻¹) := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne)])
    rw [hneg_inv, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, hrow, dotProduct]
    simp [Pi.single_apply, hdelta_last]
  have hdef_z : Filter.Tendsto (fun z ↦ -delta_b - dotProduct b ((Q z)⁻¹ *ᵥ delta))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [← hlim_val]
    have hm : Continuous fun M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ ↦
        -delta_b - dotProduct b (M *ᵥ delta) := continuous_const.sub
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    exact hm.continuousAt.tendsto.comp hQinv_tendsto
  have hdef_tendsto : Filter.Tendsto (fun lam : ℂ ↦ T.protheroRobinsonDefect g g' t_n h lam)
      L (𝓝 0) := by
    refine (hdef_z.comp hz_cob).congr' ?_
    filter_upwards [hz_cob.eventually hQ_det_ev, hz_cob.eventually hz_ne_ev] with lam hQz hz
    have hPz : T.stabilityPencil ((h : ℂ) * lam) = ((h : ℂ) * lam) • Q ((h : ℂ) * lam) := by
      dsimp only [Q, A]; rw [stabilityPencil_def, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hP_det_ne : (T.stabilityPencil ((h : ℂ) * lam)).det ≠ 0 := by
      rw [hPz, Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero (s + 1) hz) hQz
    have hP_inv : (T.stabilityPencil ((h : ℂ) * lam))⁻¹ =
        ((h : ℂ) * lam)⁻¹ • (Q ((h : ℂ) * lam))⁻¹ := by
      rw [hPz]; refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQz)]
    rw [Function.comp_apply, T.protheroRobinsonDefect_of_det_ne_zero g g' hP_det_ne, hP_inv,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have hstab_tendsto :=
    (T.tendsto_stabilityFunction_cobounded_zero hA ⟨Fin.last s, hSA⟩).comp hz_cob
  refine ((by simpa using hstab_tendsto.add (hdef_tendsto.div_const (y_n - g t_n)) :
    Filter.Tendsto (fun lam : ℂ ↦ T.stabilityFunction ((h : ℂ) * lam) +
      T.protheroRobinsonDefect g g' t_n h lam / (y_n - g t_n)) L (𝓝 0))).congr' ?_
  filter_upwards [hdet_ev] with lam hdet
  rw [T.protheroRobinsonStep_sub_eq g g' y_n hdet, add_div,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy_ne)]

/-- Stiffly accurate, node-consistent, order-1 tableaus with invertible matrix `T.matrix` are
strongly $S$-stable. -/
theorem isStronglySStable_of_isStifflyAccurate_of_isOrderOne (T : ButcherTableau (s + 1))
    (hSA : T.IsStifflyAccurate) (hA : IsUnit T.matrix.det)
    (hNC : T.IsNodeConsistent) (hO1 : T.IsOrderOne) : T.IsStronglySStable := by
  refine T.isStronglySStable_of_isStifflyAccurate hSA hA ?_
  calc T.nodes (Fin.last s) = ∑ j : Fin (s + 1), T.matrix (Fin.last s) j := hNC (Fin.last s)
    _ = ∑ j : Fin (s + 1), T.weights j := Finset.sum_congr rfl fun j _ ↦ hSA j
    _ = 1 := hO1

end SStabilityNotions

end ButcherTableau

namespace NumericalAnalysis

/-! ### Alexander DIRK3 Stability, Uniqueness, and Prothero–Robinson Witnesses -/

section DIRK3StabilityAndSStability

private noncomputable def dirk3Num (α z : ℂ) : ℂ :=
  1 + (1 - 3 * α) * z + (3 * α ^ 2 - 3 * α + 1 / 2) * z ^ 2

private lemma stabilityPencil_det_of_dirk3_shape {T : ButcherTableau 3} {α : ℝ}
    (h00 : T.matrix 0 0 = α) (h01 : T.matrix 0 1 = 0) (h02 : T.matrix 0 2 = 0)
    (h11 : T.matrix 1 1 = α) (h12 : T.matrix 1 2 = 0) (h22 : T.matrix 2 2 = α) (z : ℂ) :
    (T.stabilityPencil z).det = (1 - (α : ℂ) * z) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    h00, h01, h02, h11, h12, h22]
  norm_num; ring

private lemma stabilityFunction_of_dirk3_shape {T : ButcherTableau 3} {α : ℝ}
    (h00 : T.matrix 0 0 = α) (h01 : T.matrix 0 1 = 0) (h02 : T.matrix 0 2 = 0)
    (h10 : T.matrix 1 0 = (1 - α) / 2) (h11 : T.matrix 1 1 = α) (h12 : T.matrix 1 2 = 0)
    (h20 : T.matrix 2 0 = -(3 / 2) * α ^ 2 + 4 * α - 1 / 4)
    (h21 : T.matrix 2 1 = (3 / 2) * α ^ 2 - 5 * α + 5 / 4) (h22 : T.matrix 2 2 = α)
    (hb0 : T.weights 0 = -(3 / 2) * α ^ 2 + 4 * α - 1 / 4)
    (hb1 : T.weights 1 = (3 / 2) * α ^ 2 - 5 * α + 5 / 4) (hb2 : T.weights 2 = α)
    (hpoly : 6 * α ^ 3 - 18 * α ^ 2 + 9 * α - 1 = 0) {z : ℂ} (hz : 1 - (α : ℂ) * z ≠ 0) :
    T.stabilityFunction z = dirk3Num (α : ℂ) z / (1 - (α : ℂ) * z) ^ 3 := by
  have hdet_ne : (T.stabilityPencil z).det ≠ 0 := by
    rw [stabilityPencil_det_of_dirk3_shape h00 h01 h02 h11 h12 h22]; exact pow_ne_zero 3 hz
  rw [T.stabilityFunction_eq_det_div hdet_ne,
    stabilityPencil_det_of_dirk3_shape h00 h01 h02 h11 h12 h22]
  congr 1; rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, h00, h01, h02, h10, h11, h12, h20, h21, h22, hb0, hb1, hb2]
  push_cast
  have hpolyC : 6 * (α : ℂ) ^ 3 - 18 * (α : ℂ) ^ 2 + 9 * (α : ℂ) - 1 = 0 := by exact_mod_cast hpoly
  dsimp only [dirk3Num]; linear_combination -(1 / 8 : ℂ) * z ^ 2 * hpolyC

/-- Determinant of the `dirk3Tableau` stability pencil: `det(I₃ - z A_ℂ) = (1 - ν z)^3`. -/
theorem det_dirk3Tableau_stabilityPencil (z : ℂ) :
    (dirk3Tableau.stabilityPencil z).det = (1 - (dirk3Nu : ℂ) * z) ^ 3 :=
  stabilityPencil_det_of_dirk3_shape dirk3Tableau_matrix_zero_zero
    dirk3Tableau_matrix_zero_one dirk3Tableau_matrix_zero_two
    dirk3Tableau_matrix_one_one dirk3Tableau_matrix_one_two dirk3Tableau_matrix_two_two z

/-- Explicit rational stability function
`R(z) = (1 + (1 - 3ν) z + (3ν^2 - 3ν + 1/2) z^2) / (1 - ν z)^3` for `dirk3Tableau`
whenever `1 - ν z ≠ 0`. -/
theorem dirk3Tableau_stabilityFunction {z : ℂ} (hz : 1 - (dirk3Nu : ℂ) * z ≠ 0) :
    dirk3Tableau.stabilityFunction z =
      (1 + (1 - 3 * (dirk3Nu : ℂ)) * z +
        (3 * (dirk3Nu : ℂ) ^ 2 - 3 * (dirk3Nu : ℂ) + 1 / 2) * z ^ 2) /
          (1 - (dirk3Nu : ℂ) * z) ^ 3 :=
  stabilityFunction_of_dirk3_shape dirk3Tableau_matrix_zero_zero
    dirk3Tableau_matrix_zero_one dirk3Tableau_matrix_zero_two
    dirk3Tableau_matrix_one_zero dirk3Tableau_matrix_one_one dirk3Tableau_matrix_one_two
    (dirk3Tableau_matrix_two_zero.trans dirk3Beta1_def)
    (dirk3Tableau_matrix_two_one.trans dirk3Beta2_def) dirk3Tableau_matrix_two_two
    (dirk3Tableau_weights_zero.trans dirk3Beta1_def)
    (dirk3Tableau_weights_one.trans dirk3Beta2_def) dirk3Tableau_weights_two dirk3Nu_poly hz

private lemma norm_sq_cube_sub_dirk3Num_sq (α : ℝ) (z : ℂ) :
    ‖(1 - (α : ℂ) * z) ^ 3‖ ^ 2 - ‖dirk3Num (α : ℂ) z‖ ^ 2 =
      2 * (-z.re) + (-(1 / 4) + 3 * α - 12 * α ^ 2 + 18 * α ^ 3 - 6 * α ^ 4) * (z.im ^ 2) ^ 2
        + α ^ 6 * (z.im ^ 2) ^ 3 + (1 - 9 * α + 24 * α ^ 2 - 6 * α ^ 3) * (-z.re) * z.im ^ 2
        + 6 * α ^ 5 * (-z.re) * (z.im ^ 2) ^ 2 + (-2 + 12 * α) * (-z.re) ^ 2
        + (-(1 / 2) + 6 * α - 24 * α ^ 2 + 36 * α ^ 3) * (-z.re) ^ 2 * z.im ^ 2
        + 3 * α ^ 6 * (-z.re) ^ 2 * (z.im ^ 2) ^ 2
        + (1 - 9 * α + 24 * α ^ 2 + 2 * α ^ 3) * (-z.re) ^ 3 + 12 * α ^ 5 * (-z.re) ^ 3 * z.im ^ 2
        + (-(1 / 4) + 3 * α - 12 * α ^ 2 + 18 * α ^ 3 + 6 * α ^ 4) * (-z.re) ^ 4
        + 3 * α ^ 6 * (-z.re) ^ 4 * z.im ^ 2 + 6 * α ^ 5 * (-z.re) ^ 5 + α ^ 6 * (-z.re) ^ 6 := by
  have hden : ‖(1 - (α : ℂ) * z) ^ 3‖ ^ 2 = (Complex.normSq (1 - (α : ℂ) * z)) ^ 3 := by
    rw [norm_pow, ← pow_mul, mul_comm 3 2, pow_mul, Complex.sq_norm]
  have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hden, Complex.sq_norm]
  simp only [dirk3Num, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hhalf_re, hhalf_im,
    sq]
  ring

private lemma dirk3_ePoly_ge {z : ℂ} (hz : z.re ≤ 0) :
    2 * (-z.re) ≤ ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 - ‖dirk3Num (dirk3Nu : ℂ) z‖ ^ 2 := by
  have h1 : (0.4358 : ℝ) < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have h2 : dirk3Nu < (0.4359 : ℝ) := lt_trans dirk3Nu_lt (by norm_num)
  have hnu2_lo : (0.4358 : ℝ) ^ 2 < dirk3Nu ^ 2 := by nlinarith
  have hnu2_hi : dirk3Nu ^ 2 < (0.4359 : ℝ) ^ 2 := by nlinarith
  have hnu3_lo : (0.4358 : ℝ) ^ 3 < dirk3Nu ^ 3 := by nlinarith
  have hnu3_hi : dirk3Nu ^ 3 < (0.4359 : ℝ) ^ 3 := by nlinarith
  have hnu4_lo : (0.4358 : ℝ) ^ 4 < dirk3Nu ^ 4 := by nlinarith
  have hnu4_hi : dirk3Nu ^ 4 < (0.4359 : ℝ) ^ 4 := by nlinarith
  have hc02 : 0 ≤ -(1 / 4 : ℝ) + 3 * dirk3Nu - 12 * dirk3Nu ^ 2 +
      18 * dirk3Nu ^ 3 - 6 * dirk3Nu ^ 4 := by linarith
  have hc11 : 0 ≤ 1 - 9 * dirk3Nu + 24 * dirk3Nu ^ 2 - 6 * dirk3Nu ^ 3 := by linarith
  have hc20 : 0 ≤ -2 + 12 * dirk3Nu := by linarith
  have hc21 : 0 ≤ -(1 / 2 : ℝ) + 6 * dirk3Nu - 24 * dirk3Nu ^ 2 + 36 * dirk3Nu ^ 3 := by linarith
  have hc30 : 0 ≤ 1 - 9 * dirk3Nu + 24 * dirk3Nu ^ 2 + 2 * dirk3Nu ^ 3 := by linarith
  have hc40 : 0 ≤ -(1 / 4 : ℝ) + 3 * dirk3Nu - 12 * dirk3Nu ^ 2 +
      18 * dirk3Nu ^ 3 + 6 * dirk3Nu ^ 4 := by linarith
  have hr : 0 ≤ -z.re := neg_nonneg.mpr hz; have hw : 0 ≤ z.im ^ 2 := sq_nonneg _
  have hnu_pos : 0 ≤ dirk3Nu := dirk3Nu_pos.le; rw [norm_sq_cube_sub_dirk3Num_sq dirk3Nu z]
  linarith [show 0 ≤ (-(1 / 4 : ℝ) + 3 * dirk3Nu - 12 * dirk3Nu ^ 2 + 18 * dirk3Nu ^ 3 -
      6 * dirk3Nu ^ 4) * (z.im ^ 2) ^ 2 + dirk3Nu ^ 6 * (z.im ^ 2) ^ 3 +
    (1 - 9 * dirk3Nu + 24 * dirk3Nu ^ 2 - 6 * dirk3Nu ^ 3) * (-z.re) * z.im ^ 2 +
    6 * dirk3Nu ^ 5 * (-z.re) * (z.im ^ 2) ^ 2 + (-2 + 12 * dirk3Nu) * (-z.re) ^ 2 +
    (-(1 / 2 : ℝ) + 6 * dirk3Nu - 24 * dirk3Nu ^ 2 + 36 * dirk3Nu ^ 3) *
      (-z.re) ^ 2 * z.im ^ 2 + 3 * dirk3Nu ^ 6 * (-z.re) ^ 2 * (z.im ^ 2) ^ 2 +
    (1 - 9 * dirk3Nu + 24 * dirk3Nu ^ 2 + 2 * dirk3Nu ^ 3) * (-z.re) ^ 3 +
    12 * dirk3Nu ^ 5 * (-z.re) ^ 3 * z.im ^ 2 +
    (-(1 / 4 : ℝ) + 3 * dirk3Nu - 12 * dirk3Nu ^ 2 + 18 * dirk3Nu ^ 3 + 6 * dirk3Nu ^ 4) *
      (-z.re) ^ 4 + 3 * dirk3Nu ^ 6 * (-z.re) ^ 4 * z.im ^ 2 +
    6 * dirk3Nu ^ 5 * (-z.re) ^ 5 + dirk3Nu ^ 6 * (-z.re) ^ 6 by positivity]

/-- `dirk3Tableau` is $A$-stable. -/
theorem dirk3Tableau_isAStable : dirk3Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]; intro z hz
  have hre : 0 < (1 - (dirk3Nu : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [dirk3Nu_pos]
  have hlin_ne : 1 - (dirk3Nu : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  refine ⟨by rw [det_dirk3Tableau_stabilityPencil]; exact pow_ne_zero 3 hlin_ne, ?_⟩
  rw [dirk3Tableau_stabilityFunction hlin_ne, norm_div]
  have hden_pos : 0 < ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ := by
    rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr hlin_ne) 3
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
  have he := dirk3_ePoly_ge hz; have hr : 0 ≤ -z.re := neg_nonneg.mpr hz
  change ‖dirk3Num (dirk3Nu : ℂ) z‖ ^ 2 ≤ ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2; linarith

/-- `dirk3Tableau` is $L$-stable. -/
theorem dirk3Tableau_isLStable : dirk3Tableau.IsLStable := by
  refine ⟨dirk3Tableau_isAStable,
    dirk3Tableau.tendsto_stabilityFunction_cobounded_zero ?_ ⟨Fin.last 2, fun j ↦ ?_⟩⟩
  · rw [Matrix.det_fin_three]
    simp only [dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
      dirk3Tableau_matrix_zero_two, dirk3Tableau_matrix_one_one, dirk3Tableau_matrix_one_two,
      dirk3Tableau_matrix_two_two, zero_mul, mul_zero, sub_zero, add_zero]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero dirk3Nu_ne_zero dirk3Nu_ne_zero)
      dirk3Nu_ne_zero)
  · fin_cases j <;> rfl

private lemma sq_bounded_deriv_on_Icc :
    Bornology.IsBounded ((fun t : ℝ ↦ (t ^ 2 : ℂ)) '' Set.Icc 0 1) ∧
      Bornology.IsBounded ((fun t : ℝ ↦ (2 * t : ℂ)) '' Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ (x ^ 2 : ℂ)) (2 * t : ℂ) t) := by
  refine ⟨?_, ?_, fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).ofReal_comp⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
    norm_cast; rw [Real.norm_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  · refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
    norm_cast; rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]

/-- Backward Euler fails the uniform-over-`y₀` $S$-stability condition `IsSStable` on
`g(t) = t^2` over `[0, 1]`. -/
theorem not_isSStable_backwardEulerTableau : ¬ backwardEulerTableau.IsSStable := by
  obtain ⟨hg_bnd, hg'_bnd, hg'⟩ := sq_bounded_deriv_on_Icc
  refine ButcherTableau.not_isSStable_of_exists_defect zero_lt_one hg_bnd hg'_bnd hg' zero_lt_one ?_
  intro h0 hh0
  set h : ℝ := min h0 1 / 2
  have hh_pos : 0 < h := half_pos (lt_min hh0 zero_lt_one)
  have hh_lt : h < h0 := (half_lt_self (lt_min hh0 zero_lt_one)).trans_le (min_le_left _ _)
  have hh_le_one : h ≤ 1 := (half_lt_self (lt_min hh0 zero_lt_one)).le.trans (min_le_right _ _)
  have hne : (1 : ℂ) + (h : ℂ) ≠ 0 := fun h0_eq ↦ by
    have hre := congrArg Complex.re h0_eq; simp at hre; linarith
  have hdet : (backwardEulerTableau.stabilityPencil ((h : ℂ) * (-1))).det ≠ 0 := by
    rw [det_backwardEulerTableau_stabilityPencil]; simpa [sub_eq_add_neg] using hne
  refine ⟨0, h, -1, ⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩, hh_pos, hh_lt,
    by simp, hdet, ?_⟩
  have hinv : (backwardEulerTableau.stabilityPencil ((h : ℂ) * (-1)))⁻¹ =
      Matrix.of fun _ _ ↦ ((1 + (h : ℂ))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, ButcherTableau.stabilityPencil_apply,
      Matrix.one_apply, ↓reduceIte, backwardEulerTableau_matrix_apply, Complex.ofReal_one,
      mul_one, Matrix.of_apply]
    calc (1 - (h : ℂ) * (-1)) * (1 + (h : ℂ))⁻¹ = (1 + (h : ℂ)) * (1 + (h : ℂ))⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hne
  rw [backwardEulerTableau.protheroRobinsonDefect_of_det_ne_zero _ _ hdet, hinv]
  simp only [ButcherTableau.protheroRobinsonStepResidual_apply,
    ButcherTableau.protheroRobinsonStageResidual_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_one, ButcherTableau.complexWeights_apply, backwardEulerTableau_weights_apply,
    backwardEulerTableau_nodes_apply, backwardEulerTableau_matrix_apply, Complex.ofReal_one,
    mul_one, zero_add, Matrix.of_apply]
  push_cast
  rw [show -(((h : ℂ) ^ 2 - (0 : ℂ) ^ 2) - (h : ℂ) * (1 * (2 * (h : ℂ)))) -
      (h : ℂ) * (-1) * (1 * ((1 + (h : ℂ))⁻¹ *
        (((h : ℂ) ^ 2 - (0 : ℂ) ^ 2) - (h : ℂ) * (1 * (2 * (h : ℂ)))))) =
      (h : ℂ) ^ 2 / (1 + (h : ℂ)) by field_simp [hne]; ring]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh_pos.ne')) hne

/-- Alexander's 3-stage, 3rd-order SDIRK tableau fails the uniform-over-`y₀` $S$-stability
condition `IsSStable` on `g(t) = t^2` over `[0, 1]`. -/
theorem not_isSStable_dirk3Tableau : ¬ dirk3Tableau.IsSStable := by
  obtain ⟨hg_bnd, hg'_bnd, hg'⟩ := sq_bounded_deriv_on_Icc
  refine ButcherTableau.not_isSStable_of_exists_defect zero_lt_one hg_bnd hg'_bnd hg' zero_lt_one ?_
  intro h0 hh0
  set h : ℝ := min h0 1 / 2
  have hh_pos : 0 < h := half_pos (lt_min hh0 zero_lt_one)
  have hh_lt : h < h0 := (half_lt_self (lt_min hh0 zero_lt_one)).trans_le (min_le_left _ _)
  have hh_le_one : h ≤ 1 := (half_lt_self (lt_min hh0 zero_lt_one)).le.trans (min_le_right _ _)
  have hden_pos : 0 < 1 + h * dirk3Nu := by nlinarith [dirk3Nu_pos]
  have hden_ne : (1 : ℂ) + (h : ℂ) * (dirk3Nu : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hdet : (dirk3Tableau.stabilityPencil ((h : ℂ) * (-1))).det ≠ 0 := by
    rw [det_dirk3Tableau_stabilityPencil,
      show 1 - (dirk3Nu : ℂ) * ((h : ℂ) * (-1)) = 1 + (h : ℂ) * (dirk3Nu : ℂ) by ring]
    exact pow_ne_zero 3 hden_ne
  refine ⟨0, h, -1, ⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩, hh_pos, hh_lt,
    by simp, hdet, ?_⟩
  have ho2C : (dirk3Beta1 : ℂ) * (dirk3Nu : ℂ) +
      (dirk3Beta2 : ℂ) * ((1 + (dirk3Nu : ℂ)) / 2) + (dirk3Nu : ℂ) = 1 / 2 := by
    have h2 := (ButcherTableau.isOrderTwo_iff.mp dirk3Tableau_isOrderThree.isOrderTwo).2
    rw [Fin.sum_univ_three] at h2
    simp only [dirk3Tableau_weights_zero, dirk3Tableau_weights_one, dirk3Tableau_weights_two,
      dirk3Tableau_nodes_zero, dirk3Tableau_nodes_one, dirk3Tableau_nodes_two, mul_one] at h2
    have h1 := congrArg Complex.ofReal h2; push_cast at h1; exact h1
  rw [dirk3Tableau.protheroRobinsonDefect_of_det_ne_zero _ _ hdet]
  have hstep_res : dirk3Tableau.protheroRobinsonStepResidual
      (fun t : ℝ ↦ (t ^ 2 : ℂ)) (fun t : ℝ ↦ (2 * t : ℂ)) 0 h = 0 := by
    rw [ButcherTableau.protheroRobinsonStepResidual_apply, Fin.sum_univ_three]
    simp only [zero_add, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, dirk3Tableau_weights_zero, dirk3Tableau_weights_one,
      dirk3Tableau_weights_two, dirk3Tableau_nodes_zero, dirk3Tableau_nodes_one,
      dirk3Tableau_nodes_two]
    push_cast; linear_combination -2 * (h : ℂ) ^ 2 * ho2C
  set u := (dirk3Tableau.stabilityPencil ((h : ℂ) * (-1)))⁻¹ *ᵥ
    dirk3Tableau.protheroRobinsonStageResidual
      (fun t : ℝ ↦ (t ^ 2 : ℂ)) (fun t : ℝ ↦ (2 * t : ℂ)) 0 h
  have hPu : dirk3Tableau.stabilityPencil ((h : ℂ) * (-1)) *ᵥ u =
      dirk3Tableau.protheroRobinsonStageResidual
        (fun t : ℝ ↦ (t ^ 2 : ℂ)) (fun t : ℝ ↦ (2 * t : ℂ)) 0 h := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hr0 := congrFun hPu 0; have hr1 := congrFun hPu 1; have hr2 := congrFun hPu 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ButcherTableau.stabilityPencil_apply,
    Matrix.one_apply, Fin.isValue, dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
    dirk3Tableau_matrix_zero_two, dirk3Tableau_matrix_one_zero, dirk3Tableau_matrix_one_one,
    dirk3Tableau_matrix_one_two, dirk3Tableau_matrix_two_zero, dirk3Tableau_matrix_two_one,
    dirk3Tableau_matrix_two_two, ButcherTableau.protheroRobinsonStageResidual_apply,
    dirk3Tableau_nodes_zero, dirk3Tableau_nodes_one, dirk3Tableau_nodes_two, zero_add]
    at hr0 hr1 hr2
  push_cast at hr0 hr1 hr2
  set D : ℂ := 1 + (h : ℂ) * (dirk3Nu : ℂ)
  have hDu0 : D * u 0 = -(dirk3Nu : ℂ) ^ 2 * (h : ℂ) ^ 2 := by dsimp [D]; linear_combination hr0
  have hD2u1 : D ^ 2 * u 1 = D * ((h : ℂ) ^ 2 * ((1 + (dirk3Nu : ℂ)) ^ 2 / 4 -
      (1 - (dirk3Nu : ℂ)) * (dirk3Nu : ℂ) - (dirk3Nu : ℂ) * (1 + (dirk3Nu : ℂ)))) -
      (h : ℂ) * ((1 - (dirk3Nu : ℂ)) / 2) * (-(dirk3Nu : ℂ) ^ 2 * (h : ℂ) ^ 2) := by
    dsimp [D]; linear_combination (1 + (h : ℂ) * (dirk3Nu : ℂ)) * hr1 -
      (h : ℂ) * ((1 - (dirk3Nu : ℂ)) / 2) * hDu0
  have hD3u2 : D ^ 3 * u 2 = -(h : ℂ) * ((dirk3Beta1 : ℂ) * D * (-(dirk3Nu : ℂ) ^ 2 * (h : ℂ) ^ 2) +
      (dirk3Beta2 : ℂ) * (D * ((h : ℂ) ^ 2 * ((1 + (dirk3Nu : ℂ)) ^ 2 / 4 -
        (1 - (dirk3Nu : ℂ)) * (dirk3Nu : ℂ) - (dirk3Nu : ℂ) * (1 + (dirk3Nu : ℂ)))) -
        (h : ℂ) * ((1 - (dirk3Nu : ℂ)) / 2) * (-(dirk3Nu : ℂ) ^ 2 * (h : ℂ) ^ 2))) := by
    dsimp [D]
    linear_combination (1 + (h : ℂ) * (dirk3Nu : ℂ)) ^ 2 * (hr2 - 2 * (h : ℂ) ^ 2 * ho2C) -
      (h : ℂ) * (dirk3Beta1 : ℂ) * (1 + (h : ℂ) * (dirk3Nu : ℂ)) * hDu0 -
      (h : ℂ) * (dirk3Beta2 : ℂ) * hD2u1
  have hb1 : (dirk3Beta1 : ℂ) = -(3 / 2) * (dirk3Nu : ℂ) ^ 2 + 4 * (dirk3Nu : ℂ) - 1 / 4 := by
    have h1 := congrArg Complex.ofReal dirk3Beta1_def; push_cast at h1; exact h1
  have hb2 : (dirk3Beta2 : ℂ) = (3 / 2) * (dirk3Nu : ℂ) ^ 2 - 5 * (dirk3Nu : ℂ) + 5 / 4 := by
    have h1 := congrArg Complex.ofReal dirk3Beta2_def; push_cast at h1; exact h1
  have hpolyC : 6 * (dirk3Nu : ℂ) ^ 3 - 18 * (dirk3Nu : ℂ) ^ 2 + 9 * (dirk3Nu : ℂ) - 1 = 0 := by
    exact_mod_cast dirk3Nu_poly
  have hdot_eq : D ^ 3 * dotProduct dirk3Tableau.complexWeights u =
      (h : ℂ) ^ 3 * (2 * (dirk3Nu : ℂ) ^ 2 - (4 / 3 : ℂ) * (dirk3Nu : ℂ) + 1 / 6) := by
    simp only [dotProduct, Fin.sum_univ_three, ButcherTableau.complexWeights_apply,
      dirk3Tableau_weights_zero, dirk3Tableau_weights_one, dirk3Tableau_weights_two]
    rw [show D ^ 3 * ((dirk3Beta1 : ℂ) * u 0 + (dirk3Beta2 : ℂ) * u 1 + (dirk3Nu : ℂ) * u 2) =
      (dirk3Beta1 : ℂ) * D ^ 2 * (D * u 0) + (dirk3Beta2 : ℂ) * D * (D ^ 2 * u 1) +
        (dirk3Nu : ℂ) * (D ^ 3 * u 2) by ring, hDu0, hD2u1, hD3u2, hb1, hb2]
    dsimp [D]
    linear_combination ((h : ℂ) ^ 2 * (-(5 / 16 : ℂ) + (5 / 16 : ℂ) * (dirk3Nu : ℂ)) +
      (h : ℂ) ^ 3 * ((1 / 6 : ℂ) - (7 / 48 : ℂ) * (dirk3Nu : ℂ) +
        (3 / 16 : ℂ) * (dirk3Nu : ℂ) ^ 2)) * hpolyC
  have hc_neg : 2 * dirk3Nu ^ 2 - 4 / 3 * dirk3Nu + 1 / 6 < 0 := by
    rw [show 2 * dirk3Nu ^ 2 - 4 / 3 * dirk3Nu + 1 / 6 =
      (2 * dirk3Nu - 1) * (dirk3Nu - 1 / 6) by ring]
    exact mul_neg_of_neg_of_pos (by linarith [dirk3Nu_lt]) (by linarith [dirk3Nu_mem_Icc.1])
  have hc_ne : (2 * (dirk3Nu : ℂ) ^ 2 - (4 / 3 : ℂ) * (dirk3Nu : ℂ) + 1 / 6) ≠ 0 := by
    rw [show (2 * (dirk3Nu : ℂ) ^ 2 - (4 / 3 : ℂ) * (dirk3Nu : ℂ) + 1 / 6) =
      ((2 * dirk3Nu ^ 2 - 4 / 3 * dirk3Nu + 1 / 6 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hc_neg.ne
  rw [hstep_res, neg_zero, zero_sub]; intro hzero
  have hmul0 : D ^ 3 * (-((h : ℂ) * (-1) * dotProduct dirk3Tableau.complexWeights u)) = 0 := by
    rw [hzero, mul_zero]
  have heq0 : (h : ℂ) ^ 4 * (2 * (dirk3Nu : ℂ) ^ 2 - (4 / 3 : ℂ) * (dirk3Nu : ℂ) + 1 / 6) = 0 := by
    linear_combination hmul0 - (h : ℂ) * hdot_eq
  rcases mul_eq_zero.mp heq0 with hh0' | hc0
  · exact hh_pos.ne' (Complex.ofReal_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hh0'))
  · exact hc_ne hc0

/-- Backward Euler is strongly $S$-stable. -/
theorem backwardEulerTableau_isStronglySStable : backwardEulerTableau.IsStronglySStable := by
  have hdet : IsUnit backwardEulerTableau.matrix.det := by
    rw [Matrix.det_unique]; simp [backwardEulerTableau_matrix_apply]
  exact backwardEulerTableau.isStronglySStable_of_isStifflyAccurate_of_isOrderOne (s := 0)
    backwardEulerTableau_isStifflyAccurate hdet backwardEulerTableau_isNodeConsistent
    backwardEulerTableau_isOrderOne

/-- Alexander's 3-stage, 3rd-order SDIRK tableau `dirk3Tableau` is strongly $S$-stable. -/
theorem dirk3Tableau_isStronglySStable : dirk3Tableau.IsStronglySStable := by
  refine dirk3Tableau.isStronglySStable_of_isStifflyAccurate_of_isOrderOne
    dirk3Tableau_isStifflyAccurate ?_ dirk3Tableau_isNodeConsistent
    dirk3Tableau_isOrderThree.isOrderOne
  rw [Matrix.det_fin_three]
  simp only [dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
    dirk3Tableau_matrix_zero_two, dirk3Tableau_matrix_one_one, dirk3Tableau_matrix_one_two,
    dirk3Tableau_matrix_two_two, zero_mul, mul_zero, sub_zero, add_zero]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero dirk3Nu_ne_zero dirk3Nu_ne_zero) dirk3Nu_ne_zero)

private lemma dirk3_deriv_sub_bound {g g' : ℝ → ℂ} {T_end M₂ : ℝ}
    (hT_end : 0 < T_end) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 T_end))
    (hg' : ∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 T_end, ‖iteratedDerivWithin 2 g (Set.Icc 0 T_end) t‖ ≤ M₂)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T_end) (hb : b ∈ Set.Icc 0 T_end) (hab : a ≤ b) :
    ‖g' b - g' a‖ ≤ M₂ * (b - a) ∧ ‖g b - g a - ((b - a : ℝ) : ℂ) * g' a‖ ≤ M₂ * (b - a) ^ 2 := by
  let I := Set.Icc (0 : ℝ) T_end; have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT_end
  have hg'_eq : ∀ t ∈ I, iteratedDerivWithin 1 g I t = g' t := fun t ht ↦ by
    rw [iteratedDerivWithin_one]; exact (hg' t ht).hasDerivWithinAt.derivWithin (hU t ht)
  have hderiv1 : ∀ t ∈ I, HasDerivWithinAt (iteratedDerivWithin 1 g I)
      (iteratedDerivWithin 2 g I t) I t := fun t ht ↦ by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact (hg.differentiableOn_iteratedDerivWithin (m := 1) (by norm_cast) hU t ht).hasDerivWithinAt
  have hg'_bound : ∀ x ∈ Set.Icc a b, ‖g' x - g' a‖ ≤ M₂ * (x - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht ↦ by
      have htI : t ∈ I := ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
      exact ((hderiv1 t htI).congr (fun x hx ↦ (hg'_eq x hx).symm)
        (hg'_eq t htI).symm).mono (Set.Icc_subset_Icc ha.1 hb.2)) fun t ht ↦
      hM₂ t ⟨le_trans ha.1 ht.1, le_trans ht.2.le hb.2⟩
  let ψ : ℝ → ℂ := fun u ↦ g u - (u : ℂ) * g' a
  have hψ_deriv : ∀ u ∈ Set.Icc a b, HasDerivWithinAt ψ (g' u - g' a) (Set.Icc a b) u :=
    fun u hu ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * g' a) ((1 : ℂ) * g' a) u :=
        ((hasDerivAt_id u).ofReal_comp.mul_const (g' a) : _)
      rw [one_mul] at hlin
      exact ((hg' u ⟨le_trans ha.1 hu.1, le_trans hu.2 hb.2⟩).sub hlin).hasDerivWithinAt
  have hψ_bound : ∀ u ∈ Set.Ico a b, ‖g' u - g' a‖ ≤ M₂ * (b - a) := fun u hu ↦
    (hg'_bound u ⟨hu.1, hu.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu.2]) ((norm_nonneg _).trans (hM₂ a ha)))
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' hψ_deriv hψ_bound b ⟨hab, le_rfl⟩
  rw [show ψ b - ψ a = g b - g a - ((b - a : ℝ) : ℂ) * g' a by dsimp [ψ]; push_cast; ring] at h2
  exact ⟨hg'_bound b ⟨hab, le_rfl⟩, h2.trans_eq (by ring)⟩

private lemma quad_weighted_residual_bound {g g' : ℝ → ℂ} {T_end M₂ t_n h c_tgt : ℝ}
    (hT_end : 0 < T_end) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 T_end))
    (hg' : ∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 T_end, ‖iteratedDerivWithin 2 g (Set.Icc 0 T_end) t‖ ≤ M₂)
    (htn : t_n ∈ Set.Icc 0 T_end) (hth : t_n + h ∈ Set.Icc 0 T_end) (hh : 0 < h)
    {nodes w : Fin 3 → ℝ} (hc_sum : c_tgt = ∑ j : Fin 3, w j)
    (hc_tgt : c_tgt ∈ Set.Icc 0 1) (hnodes : ∀ j : Fin 3, nodes j ∈ Set.Icc 0 1) :
    ‖(g (t_n + h * c_tgt) - g t_n) - (h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * g' (t_n + h * nodes j)‖ ≤
      (1 + ∑ j : Fin 3, |w j|) * M₂ * h ^ 2 := by
  have hM2_nonneg : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t_n htn)
  have htgt_mem : t_n + h * c_tgt ∈ Set.Icc 0 T_end :=
    ⟨by nlinarith [htn.1, hc_tgt.1], by nlinarith [hth.2, hc_tgt.2]⟩
  have hquad : ‖g (t_n + h * c_tgt) - g t_n - ((h * c_tgt : ℝ) : ℂ) * g' t_n‖ ≤ M₂ * h ^ 2 := by
    have hb := dirk3_deriv_sub_bound hT_end hg hg' hM₂ htn htgt_mem (by nlinarith [hc_tgt.1])
    rw [show t_n + h * c_tgt - t_n = h * c_tgt by ring] at hb
    exact hb.2.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by nlinarith [hc_tgt.1]) (mul_le_of_le_one_right hh.le hc_tgt.2)) hM2_nonneg)
  have hcC : (c_tgt : ℂ) = ∑ j : Fin 3, (w j : ℂ) := by exact_mod_cast hc_sum
  have hsplit : (g (t_n + h * c_tgt) - g t_n) -
      (h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * g' (t_n + h * nodes j) =
      (g (t_n + h * c_tgt) - g t_n - ((h * c_tgt : ℝ) : ℂ) * g' t_n) +
        (h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * (g' t_n - g' (t_n + h * nodes j)) := by
    have h1 : ((h * c_tgt : ℝ) : ℂ) * g' t_n = ∑ j : Fin 3, (h : ℂ) * ((w j : ℂ) * g' t_n) := by
      rw [Complex.ofReal_mul, hcC, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    have h2 : (h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * g' (t_n + h * nodes j) =
        ∑ j : Fin 3, (h : ℂ) * ((w j : ℂ) * g' (t_n + h * nodes j)) := Finset.mul_sum _ _ _
    have h3 : (h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * (g' t_n - g' (t_n + h * nodes j)) =
        ∑ j : Fin 3, (h : ℂ) * ((w j : ℂ) * g' t_n) -
          ∑ j : Fin 3, (h : ℂ) * ((w j : ℂ) * g' (t_n + h * nodes j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h3, ← h1]; ring
  have hsum_bd : ‖(h : ℂ) * ∑ j : Fin 3, (w j : ℂ) * (g' t_n - g' (t_n + h * nodes j))‖ ≤
      (∑ j : Fin 3, |w j|) * M₂ * h ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc h * ‖∑ j : Fin 3, (w j : ℂ) * (g' t_n - g' (t_n + h * nodes j))‖
        ≤ h * ∑ j : Fin 3, ‖(w j : ℂ) * (g' t_n - g' (t_n + h * nodes j))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh.le
      _ = h * ∑ j : Fin 3, |w j| * ‖g' (t_n + h * nodes j) - g' t_n‖ := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
      _ ≤ h * ∑ j : Fin 3, |w j| * (M₂ * h) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hh.le
          have hj_mem : t_n + h * nodes j ∈ Set.Icc 0 T_end :=
            ⟨by nlinarith [htn.1, (hnodes j).1], by nlinarith [hth.2, (hnodes j).2]⟩
          have hj := (dirk3_deriv_sub_bound hT_end hg hg' hM₂ htn hj_mem
            (by nlinarith [(hnodes j).1])).1
          exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left
            (by nlinarith [(hnodes j).2]) hM2_nonneg)) (abs_nonneg _)
      _ = (∑ j : Fin 3, |w j|) * M₂ * h ^ 2 := by rw [← Finset.sum_mul]; ring
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add hquad hsum_bd).trans_eq (by ring))

private lemma dirk3_defect_bound {g g' : ℝ → ℂ} {T_end M₂ : ℝ}
    (hT_end : 0 < T_end) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 T_end))
    (hg' : ∀ t ∈ Set.Icc 0 T_end, HasDerivAt g (g' t) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 T_end, ‖iteratedDerivWithin 2 g (Set.Icc 0 T_end) t‖ ≤ M₂) :
    ∃ C_def : ℝ, 0 ≤ C_def ∧ ∀ t_n h : ℝ, ∀ lam : ℂ,
      t_n ∈ Set.Icc 0 T_end → t_n + h ∈ Set.Icc 0 T_end → 0 < h → lam.re ≤ 0 →
      ‖dirk3Tableau.protheroRobinsonDefect g g' t_n h lam‖ ≤ C_def * M₂ * h ^ 2 := by
  let c0 := dirk3Nu⁻¹; let c1 := c0 * (1 + |dirk3Tableau.matrix 1 0| * c0)
  let c2 := c0 * (1 + |dirk3Tableau.matrix 2 0| * c0 + |dirk3Tableau.matrix 2 1| * c1)
  let C_res := 1 + dirk3Tableau.rowSumNorm
  let C_def := (1 + dirk3Tableau.weightNorm) +
    (|dirk3Tableau.weights 0| * c0 + |dirk3Tableau.weights 1| * c1 +
      |dirk3Tableau.weights 2| * c2) * C_res
  have hc0_pos : 0 ≤ c0 := inv_nonneg.mpr dirk3Nu_pos.le
  have hC_def_pos : 0 ≤ C_def := by
    have h1 := dirk3Tableau.rowSumNorm_nonneg; have h2 := dirk3Tableau.weightNorm_nonneg; positivity
  refine ⟨C_def, hC_def_pos, fun t_n h lam htn hth hh hlam ↦ ?_⟩
  have hnodes_Icc : ∀ i : Fin 3, dirk3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i
    · exact ⟨dirk3Nu_pos.le, dirk3Nu_mem_Icc.2.trans (by norm_num)⟩
    · simp only [Fin.mk_one, Fin.isValue]; rw [dirk3Tableau_nodes_one]
      exact ⟨by linarith [dirk3Nu_pos], by linarith [dirk3Nu_mem_Icc.2]⟩
    · simp
  have hres_bound : ∀ i : Fin 3,
      ‖dirk3Tableau.protheroRobinsonStageResidual g g' t_n h i‖ ≤ C_res * M₂ * h ^ 2 := fun i ↦ by
    have hb := quad_weighted_residual_bound hT_end hg hg' hM₂ htn hth hh
      (dirk3Tableau_isNodeConsistent i) (hnodes_Icc i) hnodes_Icc
    have hM2_nonneg : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t_n htn)
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM2_nonneg)
      (sq_nonneg h))
    linarith [dirk3Tableau.sum_abs_matrix_le_rowSumNorm i]
  have hstep_res : ‖dirk3Tableau.protheroRobinsonStepResidual g g' t_n h‖ ≤
      (1 + dirk3Tableau.weightNorm) * M₂ * h ^ 2 := by
    simpa [ButcherTableau.protheroRobinsonStepResidual_apply, ButcherTableau.weightNorm_def] using
      quad_weighted_residual_bound hT_end hg hg' hM₂ htn hth hh
        dirk3Tableau_isOrderThree.isOrderOne.symm ⟨zero_le_one, le_rfl⟩ hnodes_Icc
  set z : ℂ := (h : ℂ) * lam
  have hz_re : z.re ≤ 0 := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hh.le hlam
  have hlin_ne : 1 - (dirk3Nu : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre; nlinarith [dirk3Nu_pos]
  have hdet : (dirk3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_dirk3Tableau_stabilityPencil]; exact pow_ne_zero 3 hlin_ne
  set u := (dirk3Tableau.stabilityPencil z)⁻¹ *ᵥ
    dirk3Tableau.protheroRobinsonStageResidual g g' t_n h
  have hPu : dirk3Tableau.stabilityPencil z *ᵥ u =
      dirk3Tableau.protheroRobinsonStageResidual g g' t_n h := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hw_bound : ‖z / (1 - (dirk3Nu : ℂ) * z)‖ ≤ c0 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hlin_ne)]
    have hsq : (dirk3Nu * ‖z‖) ^ 2 ≤ ‖1 - (dirk3Nu : ℂ) * z‖ ^ 2 := by
      calc (dirk3Nu * ‖z‖) ^ 2 = dirk3Nu ^ 2 * Complex.normSq z := by rw [mul_pow, Complex.sq_norm]
        _ ≤ Complex.normSq (1 - (dirk3Nu : ℂ) * z) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]; nlinarith [dirk3Nu_pos]
        _ = ‖1 - (dirk3Nu : ℂ) * z‖ ^ 2 := (Complex.sq_norm _).symm
    rw [show ‖z‖ = c0 * (dirk3Nu * ‖z‖) by
      dsimp only [c0]; rw [← mul_assoc, inv_mul_cancel₀ dirk3Nu_ne_zero, one_mul]]
    exact mul_le_mul_of_nonneg_left ((abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2) hc0_pos
  have hr0 := congrFun hPu 0; have hr1 := congrFun hPu 1; have hr2 := congrFun hPu 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ButcherTableau.stabilityPencil_apply,
    Matrix.one_apply, Fin.isValue, dirk3Tableau_matrix_zero_one, dirk3Tableau_matrix_zero_two,
    dirk3Tableau_matrix_one_two, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub, zero_mul,
    add_zero, ↓reduceIte, one_ne_zero, Fin.reduceEq, dirk3Tableau_matrix_zero_zero,
    dirk3Tableau_matrix_one_one, dirk3Tableau_matrix_two_two] at hr0 hr1 hr2
  set d := dirk3Tableau.protheroRobinsonStageResidual g g' t_n h
  set w := z / (1 - (dirk3Nu : ℂ) * z)
  have hmul_abs (a : ℝ) {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : ‖(a : ℂ) * x‖ ≤ |a| * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hzu0 : z * u 0 = w * d 0 := by
    rw [eq_div_of_mul_eq hlin_ne (by linear_combination hr0 : u 0 * (1 - (dirk3Nu : ℂ) * z) = d 0)]
    dsimp [w]; ring
  have hzu1 : z * u 1 = w * (d 1 + (dirk3Tableau.matrix 1 0 : ℂ) * (z * u 0)) := by
    rw [eq_div_of_mul_eq hlin_ne (by linear_combination hr1 :
      u 1 * (1 - (dirk3Nu : ℂ) * z) = d 1 + (dirk3Tableau.matrix 1 0 : ℂ) * (z * u 0))]
    dsimp [w]; ring
  have hzu2 : z * u 2 = w * (d 2 + (dirk3Tableau.matrix 2 0 : ℂ) * (z * u 0) +
      (dirk3Tableau.matrix 2 1 : ℂ) * (z * u 1)) := by
    rw [eq_div_of_mul_eq hlin_ne (by linear_combination hr2 : u 2 * (1 - (dirk3Nu : ℂ) * z) =
      d 2 + (dirk3Tableau.matrix 2 0 : ℂ) * (z * u 0) + (dirk3Tableau.matrix 2 1 : ℂ) * (z * u 1))]
    dsimp [w]; ring
  set B := C_res * M₂ * h ^ 2
  have hzu0_bd : ‖z * u 0‖ ≤ c0 * B := by
    rw [hzu0, norm_mul]; exact mul_le_mul hw_bound (hres_bound 0) (norm_nonneg _) hc0_pos
  have hzu1_bd : ‖z * u 1‖ ≤ c1 * B := by
    rw [hzu1, norm_mul]
    have h1 : ‖d 1 + (dirk3Tableau.matrix 1 0 : ℂ) * (z * u 0)‖ ≤
        (1 + |dirk3Tableau.matrix 1 0| * c0) * B :=
      ((norm_add_le _ _).trans (add_le_add (hres_bound 1)
        (hmul_abs (dirk3Tableau.matrix 1 0) hzu0_bd))).trans_eq (by ring)
    exact (mul_le_mul hw_bound h1 (norm_nonneg _) hc0_pos).trans_eq (by dsimp [c1]; ring)
  have hzu2_bd : ‖z * u 2‖ ≤ c2 * B := by
    rw [hzu2, norm_mul]
    have h1 : ‖d 2 + (dirk3Tableau.matrix 2 0 : ℂ) * (z * u 0) +
        (dirk3Tableau.matrix 2 1 : ℂ) * (z * u 1)‖ ≤
        (1 + |dirk3Tableau.matrix 2 0| * c0 + |dirk3Tableau.matrix 2 1| * c1) * B :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hres_bound 2) (hmul_abs (dirk3Tableau.matrix 2 0) hzu0_bd)))
        (hmul_abs (dirk3Tableau.matrix 2 1) hzu1_bd))).trans_eq (by ring)
    exact (mul_le_mul hw_bound h1 (norm_nonneg _) hc0_pos).trans_eq (by dsimp [c2]; ring)
  have hdot_bd : ‖z * dotProduct dirk3Tableau.complexWeights u‖ ≤
      (|dirk3Tableau.weights 0| * c0 + |dirk3Tableau.weights 1| * c1 +
        |dirk3Tableau.weights 2| * c2) * B := by
    rw [show z * dotProduct dirk3Tableau.complexWeights u =
      (dirk3Tableau.weights 0 : ℂ) * (z * u 0) + (dirk3Tableau.weights 1 : ℂ) * (z * u 1) +
        (dirk3Tableau.weights 2 : ℂ) * (z * u 2) by simp [dotProduct, Fin.sum_univ_three]; ring]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hmul_abs (dirk3Tableau.weights 0) hzu0_bd)
        (hmul_abs (dirk3Tableau.weights 1) hzu1_bd)))
      (hmul_abs (dirk3Tableau.weights 2) hzu2_bd)).trans_eq (by ring))
  rw [dirk3Tableau.protheroRobinsonDefect_of_det_ne_zero g g' hdet]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]; exact (add_le_add hstep_res hdot_bd).trans_eq (by dsimp only [C_def, B]; ring)

/-- Alexander's 3-stage, 3rd-order SDIRK tableau `dirk3Tableau` satisfies pointwise $S$-stability
`IsSStableAt` on $C^2$ forcing functions. -/
theorem dirk3Tableau_isSStableAt : dirk3Tableau.IsSStableAt := by
  intro T_end hT_end g g' hg hg' lam0 hlam0 δ hδ
  have hU : UniqueDiffOn ℝ (Set.Icc 0 T_end) := uniqueDiffOn_Icc hT_end
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hU)
  set M₂ := max B2 0
  have hM₂ : ∀ t ∈ Set.Icc 0 T_end, ‖iteratedDerivWithin 2 g (Set.Icc 0 T_end) t‖ ≤ M₂ :=
    fun t ht ↦ (hB2 t ht).trans (le_max_left _ _)
  have hM2_nonneg : 0 ≤ M₂ := le_max_right _ _
  obtain ⟨C_def, hC_def_pos, hdef_bd⟩ := dirk3_defect_bound hT_end hg hg' hM₂
  have hev := (Metric.tendsto_nhds.mp dirk3Tableau_isLStable.2) (1 / 2) (by norm_num)
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R, _, hR_half⟩ := hev; set R₀ := max R 1
  have hden_pos : 0 < (1 + dirk3Nu * R₀) ^ 6 := by positivity [dirk3Nu_pos]
  set κ : ℝ := min (1 / 2) (lam0 / (1 + dirk3Nu * R₀) ^ 6)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (div_pos hlam0 hden_pos)
  set h0 : ℝ := min 1 (κ * δ / (C_def * M₂ + 1))
  have hh0_pos : 0 < h0 := lt_min zero_lt_one (div_pos (mul_pos hκ_pos hδ) (by positivity))
  refine ⟨h0, hh0_pos, fun t_n h lam y_n htn hth hh_pos hh_lt hlam hy_ge ↦ ?_⟩
  have hlam_neg : lam.re ≤ -lam0 := by simp only [Complex.neg_re] at hlam; linarith
  have hlam_re0 : lam.re ≤ 0 := hlam_neg.trans (neg_nonpos.mpr hlam0.le)
  set z : ℂ := (h : ℂ) * lam
  have hz_re : z.re ≤ -(h * lam0) := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hz_le0 : z.re ≤ 0 := hz_re.trans (neg_nonpos.mpr (mul_nonneg hh_pos.le hlam0.le))
  have hA := dirk3Tableau_isAStable z hz_le0; refine ⟨hA.1, ?_⟩
  have hR_contr : ‖dirk3Tableau.stabilityFunction z‖ ≤ 1 - κ * h := by
    by_cases hnormR : R ≤ ‖z‖
    · have hhalf : ‖dirk3Tableau.stabilityFunction z‖ < 1 / 2 := by
        simpa [dist_zero_right] using hR_half hnormR
      have hκ_half : κ ≤ 1 / 2 := min_le_left _ _; have : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
      nlinarith
    · push Not at hnormR; have hnormR₀ : ‖z‖ ≤ R₀ := hnormR.le.trans (le_max_left _ _)
      have hlin_ne : 1 - (dirk3Nu : ℂ) * z ≠ 0 := by
        rw [det_dirk3Tableau_stabilityPencil] at hA; exact pow_ne_zero_iff (by norm_num) |>.mp hA.1
      have hden_le : ‖1 - (dirk3Nu : ℂ) * z‖ ≤ 1 + dirk3Nu * R₀ := by
        calc ‖1 - (dirk3Nu : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(dirk3Nu : ℂ) * z‖ := norm_sub_le _ _
          _ = 1 + dirk3Nu * ‖z‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg dirk3Nu_pos.le]
          _ ≤ 1 + dirk3Nu * R₀ := by gcongr; exact dirk3Nu_pos.le
      have hden6_le : ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 ≤ (1 + dirk3Nu * R₀) ^ 6 := by
        rw [norm_pow, ← pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hden_le 6
      have hden6_pos : 0 < ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 := by
        rw [norm_pow]; exact pow_pos (pow_pos (norm_pos_iff.mpr hlin_ne) 3) 2
      have he := dirk3_ePoly_ge hz_le0; have hR_eq := dirk3Tableau_stabilityFunction hlin_ne
      change dirk3Tableau.stabilityFunction z =
          dirk3Num (dirk3Nu : ℂ) z / (1 - (dirk3Nu : ℂ) * z) ^ 3 at hR_eq
      have hsq_gap : 2 * (h * lam0) / (1 + dirk3Nu * R₀) ^ 6 ≤
          1 - ‖dirk3Tableau.stabilityFunction z‖ ^ 2 := by
        rw [hR_eq, norm_div, div_pow, one_sub_div hden6_pos.ne']
        calc 2 * (h * lam0) / (1 + dirk3Nu * R₀) ^ 6
            ≤ 2 * (-z.re) / (1 + dirk3Nu * R₀) ^ 6 :=
              div_le_div_of_nonneg_right (by linarith) hden_pos.le
          _ ≤ 2 * (-z.re) / ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 :=
              div_le_div_of_nonneg_left (by linarith) hden6_pos hden6_le
          _ ≤ (‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 - ‖dirk3Num (dirk3Nu : ℂ) z‖ ^ 2) /
                ‖(1 - (dirk3Nu : ℂ) * z) ^ 3‖ ^ 2 :=
              div_le_div_of_nonneg_right he hden6_pos.le
      have hκ_lam : κ ≤ lam0 / (1 + dirk3Nu * R₀) ^ 6 := min_le_right _ _
      have h2κ : 2 * (κ * h) ≤ 1 - ‖dirk3Tableau.stabilityFunction z‖ ^ 2 := by
        calc 2 * (κ * h) ≤ 2 * (lam0 / (1 + dirk3Nu * R₀) ^ 6 * h) := by gcongr
          _ = 2 * (h * lam0) / (1 + dirk3Nu * R₀) ^ 6 := by ring
          _ ≤ 1 - ‖dirk3Tableau.stabilityFunction z‖ ^ 2 := hsq_gap
      nlinarith [hA.2]
  have hdef := hdef_bd t_n h lam htn hth hh_pos hlam_re0
  have hh_bound : h < κ * δ / (C_def * M₂ + 1) := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have hCdef_lt : C_def * M₂ * h ^ 2 < κ * h * ‖y_n - g t_n‖ := by
    have hmul1 : h * (C_def * M₂ + 1) < κ * δ := (lt_div_iff₀ (by positivity)).mp hh_bound
    have hmul2 : C_def * M₂ * h ^ 2 < κ * δ * h := by nlinarith [hh_pos]
    have hle4 : κ * δ * h ≤ κ * h * ‖y_n - g t_n‖ := by
      rw [show κ * δ * h = κ * h * δ by ring]; exact mul_le_mul_of_nonneg_left hy_ge (by positivity)
    exact lt_of_lt_of_le hmul2 hle4
  rw [dirk3Tableau.protheroRobinsonStep_sub_eq g g' y_n hA.1]
  have htri : ‖dirk3Tableau.stabilityFunction z * (y_n - g t_n) +
      dirk3Tableau.protheroRobinsonDefect g g' t_n h lam‖ ≤
      ‖dirk3Tableau.stabilityFunction z‖ * ‖y_n - g t_n‖ +
        ‖dirk3Tableau.protheroRobinsonDefect g g' t_n h lam‖ := by
    simpa [norm_mul] using norm_add_le
      (dirk3Tableau.stabilityFunction z * (y_n - g t_n))
      (dirk3Tableau.protheroRobinsonDefect g g' t_n h lam)
  have hlin1 : ‖dirk3Tableau.stabilityFunction z‖ * ‖y_n - g t_n‖ +
      ‖dirk3Tableau.protheroRobinsonDefect g g' t_n h lam‖ ≤
      (1 - κ * h) * ‖y_n - g t_n‖ + C_def * M₂ * h ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_right hR_contr (norm_nonneg _)) hdef
  linarith

private lemma alexander_dirk3_tableau_equations {T : ButcherTableau 3} {α : ℝ}
    (hDIRK : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin 3, T.matrix i i = α)
    (hSA : T.IsStifflyAccurate) (hNC : T.IsNodeConsistent) (hO3 : T.IsOrderThree) :
    6 * α ^ 3 - 18 * α ^ 2 + 9 * α - 1 = 0 ∧
      T.matrix 0 0 = α ∧ T.matrix 0 1 = 0 ∧ T.matrix 0 2 = 0 ∧
      T.matrix 1 0 = (1 - α) / 2 ∧ T.matrix 1 1 = α ∧ T.matrix 1 2 = 0 ∧
      T.matrix 2 0 = -(3 / 2) * α ^ 2 + 4 * α - 1 / 4 ∧
      T.matrix 2 1 = (3 / 2) * α ^ 2 - 5 * α + 5 / 4 ∧ T.matrix 2 2 = α ∧
      T.weights 0 = -(3 / 2) * α ^ 2 + 4 * α - 1 / 4 ∧
      T.weights 1 = (3 / 2) * α ^ 2 - 5 * α + 5 / 4 ∧ T.weights 2 = α ∧
      T.nodes 0 = α ∧ T.nodes 1 = (1 + α) / 2 ∧ T.nodes 2 = 1 := by
  have ha00 := hdiag 0; have ha11 := hdiag 1; have ha22 := hdiag 2
  have ha01 := hDIRK 0 1 (by decide); have ha02 := hDIRK 0 2 (by decide)
  have ha12 := hDIRK 1 2 (by decide)
  have hsa0 : T.matrix 2 0 = T.weights 0 := hSA 0
  have hsa1 : T.matrix 2 1 = T.weights 1 := hSA 1
  have hsa2 : T.matrix 2 2 = T.weights 2 := hSA 2
  have hb2 : T.weights 2 = α := hsa2.symm.trans ha22
  have hc0 : T.nodes 0 = α := by have h := hNC 0; rw [Fin.sum_univ_three] at h; linarith
  have hc1 : T.nodes 1 = T.matrix 1 0 + α := by
    have h := hNC 1; rw [Fin.sum_univ_three] at h; linarith
  have ho1 : T.weights 0 + T.weights 1 + T.weights 2 = 1 := by
    have h := hO3.isOrderOne; rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_three] at h; exact h
  have hc2 : T.nodes 2 = 1 := by have h := hNC 2; rw [Fin.sum_univ_three] at h; linarith
  have ho2 : T.weights 0 * T.nodes 0 + T.weights 1 * T.nodes 1 +
      T.weights 2 * T.nodes 2 = 1 / 2 := by
    have h := (ButcherTableau.isOrderTwo_iff.mp hO3.isOrderTwo).2
    rw [Fin.sum_univ_three] at h; exact h
  have ho3a : T.weights 0 * T.nodes 0 ^ 2 + T.weights 1 * T.nodes 1 ^ 2 +
      T.weights 2 * T.nodes 2 ^ 2 = 1 / 3 := by
    have h := (ButcherTableau.isOrderThree_iff.mp hO3).2.1; rw [Fin.sum_univ_three] at h; exact h
  have ho3b : (∑ i : Fin 3, ∑ j : Fin 3, T.weights i * T.matrix i j * T.nodes j) = 1 / 6 :=
    (ButcherTableau.isOrderThree_iff.mp hO3).2.2
  rw [Fin.sum_univ_three] at ho3b
  simp only [Fin.sum_univ_three, ha00, ha01, ha02, ha11, ha12, ha22, hsa0, hsa1, hb2, hc0, hc2,
    zero_mul, mul_zero, add_zero, mul_one] at ho3b ho2 ho3a ho1
  have hsum_b : T.weights 0 + T.weights 1 = 1 - α := by linarith
  have hprod_b : T.weights 0 * α + T.weights 1 * T.nodes 1 = 1 / 2 - α := by linarith
  have hsq_b : T.weights 0 * α ^ 2 + T.weights 1 * T.nodes 1 ^ 2 = 1 / 3 - α := by linarith
  have hb1_lin : T.weights 1 * T.matrix 1 0 = α ^ 2 - 2 * α + 1 / 2 := by
    linear_combination hprod_b - α * hsum_b - T.weights 1 * hc1
  have hcubic : 6 * α ^ 3 - 18 * α ^ 2 + 9 * α - 1 = 0 := by
    linear_combination 6 * ho3b - 6 * α * ho2 - 6 * α * hprod_b - 6 * α * hb1_lin
  have hq_ne : α ^ 2 - 2 * α + 1 / 2 ≠ 0 := fun hq0 ↦ by
    have h3 : α = 1 / 3 := by
      have : α - 1 / 3 = 0 := by linear_combination (α - 1) * hq0 - (1 / 6) * hcubic
      linarith
    rw [h3] at hq0; norm_num at hq0
  have hquad_c1 : (α ^ 2 - 2 * α + 1 / 2) * (2 * T.nodes 1 - (1 + α)) = 0 := by
    have hb1_c1_sub : T.weights 1 * (T.nodes 1 - α) = α ^ 2 - 2 * α + 1 / 2 := by
      linear_combination hb1_lin + T.weights 1 * hc1
    have hb1_c1_sq : T.weights 1 * T.nodes 1 * (T.nodes 1 - α) = α ^ 2 - 3 / 2 * α + 1 / 3 := by
      linear_combination hsq_b - α * hprod_b
    linear_combination 2 * hb1_c1_sq - (1 + α) * hb1_c1_sub -
      (2 * T.nodes 1 - (1 + α)) * hb1_c1_sub - (1 / 6) * hcubic
  have hc1_eq : T.nodes 1 = (1 + α) / 2 := by
    have h2 : 2 * T.nodes 1 - (1 + α) = 0 := (mul_eq_zero.mp hquad_c1).resolve_left hq_ne; linarith
  have ha10_eq : T.matrix 1 0 = (1 - α) / 2 := by linarith
  have h1_sub_ne : 1 - α ≠ 0 := fun h10 ↦ by
    have hα1 : α = 1 := by linarith
    rw [hα1] at hcubic; norm_num at hcubic
  have hb1_eq : T.weights 1 = (3 / 2) * α ^ 2 - 5 * α + 5 / 4 := by
    have hdiff : (1 - α) * (T.weights 1 - ((3 / 2) * α ^ 2 - 5 * α + 5 / 4)) = 0 := by
      linear_combination 2 * hb1_lin - 2 * T.weights 1 * ha10_eq + (1 / 4) * hcubic
    have h0 := (mul_eq_zero.mp hdiff).resolve_left h1_sub_ne; linarith
  have hb0_eq : T.weights 0 = -(3 / 2) * α ^ 2 + 4 * α - 1 / 4 := by linarith
  exact ⟨hcubic, ha00, ha01, ha02, ha10_eq, ha11, ha12, hsa0.trans hb0_eq, hsa1.trans hb1_eq,
    ha22, hb0_eq, hb1_eq, hb2, hc0, hc1_eq, hc2⟩

/-- **Alexander DIRK3 Cubic Condition**: any 3-stage stiffly accurate, node-consistent,
order-3 diagonally implicit Runge–Kutta tableau with constant diagonal `α` satisfies
`6 α^3 - 18 α^2 + 9 α - 1 = 0`. -/
theorem alexander_dirk3_cubic {T : ButcherTableau 3} {α : ℝ}
    (hDIRK : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin 3, T.matrix i i = α)
    (hSA : T.IsStifflyAccurate) (hNC : T.IsNodeConsistent) (hO3 : T.IsOrderThree) :
    6 * α ^ 3 - 18 * α ^ 2 + 9 * α - 1 = 0 :=
  (alexander_dirk3_tableau_equations hDIRK hdiag hSA hNC hO3).1

/-- **Alexander DIRK3 Interval Selection**: adding $A$-stability forces `α ∈ [1/3, 1/2]`. -/
theorem alexander_dirk3_mem_Icc {T : ButcherTableau 3} {α : ℝ}
    (hDIRK : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin 3, T.matrix i i = α)
    (hSA : T.IsStifflyAccurate) (hNC : T.IsNodeConsistent) (hO3 : T.IsOrderThree)
    (hA : T.IsAStable) : α ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
  obtain ⟨hpoly, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22,
    hb0, hb1, hb2, _, _, _⟩ :=
    alexander_dirk3_tableau_equations hDIRK hdiag hSA hNC hO3
  have hE_nonneg : ∀ y : ℝ,
      (-(3 : ℝ) * α ^ 2 + 2 * α - 1 / 4) * y ^ 4 + α ^ 6 * y ^ 6 ≥ 0 := fun y ↦ by
    set z : ℂ := Complex.I * y; have hAz := hA z (by simp [z])
    have hlin_ne : 1 - (α : ℂ) * z ≠ 0 := by
      rw [stabilityPencil_det_of_dirk3_shape ha00 ha01 ha02 ha11 ha12 ha22 z] at hAz
      exact pow_ne_zero_iff (by norm_num) |>.mp hAz.1
    have hR := stabilityFunction_of_dirk3_shape ha00 ha01 ha02 ha10 ha11 ha12
      ha20 ha21 ha22 hb0 hb1 hb2 hpoly hlin_ne
    have hnorm := hAz.2; rw [hR, norm_div] at hnorm
    have hden_pos : 0 < ‖(1 - (α : ℂ) * z) ^ 3‖ := by
      rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr hlin_ne) 3
    have hle : ‖dirk3Num (α : ℂ) z‖ ^ 2 ≤ ‖(1 - (α : ℂ) * z) ^ 3‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hden_pos.le).mpr ((div_le_one hden_pos).mp hnorm)
    have hdiff := norm_sq_cube_sub_dirk3Num_sq α z
    rw [show z.re = 0 by simp [z], show z.im = y by simp [z], neg_zero] at hdiff
    have heq : (-(3 : ℝ) * α ^ 2 + 2 * α - 1 / 4) * y ^ 4 + α ^ 6 * y ^ 6 =
        ‖(1 - (α : ℂ) * z) ^ 3‖ ^ 2 - ‖dirk3Num (α : ℂ) z‖ ^ 2 := by
      rw [hdiff]; linear_combination α * y ^ 4 * hpoly
    linarith
  have hc4_nonneg : 0 ≤ -(3 : ℝ) * α ^ 2 + 2 * α - 1 / 4 := by
    by_contra hc4_neg; push Not at hc4_neg
    set c4 : ℝ := -(3 : ℝ) * α ^ 2 + 2 * α - 1 / 4
    set y : ℝ := Real.sqrt (-c4 / (2 * (α ^ 6 + 1)))
    have hy_sq : y ^ 2 = -c4 / (2 * (α ^ 6 + 1)) :=
      Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hc4_neg.le) (by positivity))
    have hy4_pos : 0 < y ^ 4 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy_sq]
      exact pow_pos (div_pos (neg_pos.mpr hc4_neg) (by positivity)) 2
    have hE := hE_nonneg y
    have hE_eq : c4 * y ^ 4 + α ^ 6 * y ^ 6 = y ^ 4 * (c4 * (α ^ 6 + 2) / (2 * (α ^ 6 + 1))) := by
      rw [show y ^ 6 = y ^ 4 * y ^ 2 by ring, hy_sq]
      field_simp [show (α ^ 6 + 1 : ℝ) ≠ 0 by positivity]; ring
    have hfac_neg : c4 * (α ^ 6 + 2) / (2 * (α ^ 6 + 1)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc4_neg (by positivity)) (by positivity)
    linarith [mul_neg_of_pos_of_neg hy4_pos hfac_neg]
  have hprod_le : (6 * α - 1) * (2 * α - 1) ≤ 0 := by linarith
  have h16 : 1 / 6 ≤ α := by
    by_contra hlt; push Not at hlt
    linarith [mul_pos_of_neg_of_neg (by linarith : 6 * α - 1 < 0) (by linarith : 2 * α - 1 < 0)]
  have h12 : α ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    linarith [mul_pos (by linarith : 0 < 6 * α - 1) (by linarith : 0 < 2 * α - 1)]
  have h13 : 1 / 3 ≤ α := by
    by_contra hlt; push Not at hlt; set u := 6 * α - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 < 1 - u := by dsimp [u]; linarith
    have hid : 36 * (6 * α ^ 3 - 18 * α ^ 2 + 9 * α - 1) =
        u ^ 3 + 15 * u * (1 - u) + 6 * u + 1 := by dsimp [u]; ring
    linarith [show 0 < u ^ 3 + 15 * u * (1 - u) + 6 * u + 1 by positivity]
  exact ⟨h13, h12⟩

/-- **Alexander DIRK3 Uniqueness Theorem**: the unique $A$-stable, stiffly accurate,
node-consistent, order-3, 3-stage diagonally implicit Runge–Kutta tableau with constant diagonal
`α` is `dirk3Tableau` with `α = dirk3Nu`. -/
theorem alexander_dirk3_uniqueness {T : ButcherTableau 3} {α : ℝ}
    (hDIRK : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin 3, T.matrix i i = α)
    (hSA : T.IsStifflyAccurate) (hNC : T.IsNodeConsistent) (hO3 : T.IsOrderThree)
    (hA : T.IsAStable) : α = dirk3Nu ∧ T = dirk3Tableau := by
  have hmem := alexander_dirk3_mem_Icc hDIRK hdiag hSA hNC hO3 hA
  obtain ⟨hpoly, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, hb0, hb1, hb2,
    hc0, hc1, hc2⟩ := alexander_dirk3_tableau_equations hDIRK hdiag hSA hNC hO3
  have hα : α = dirk3Nu := dirk3Nu_eq_of_mem_Icc hmem hpoly
  refine ⟨hα, ?_⟩; subst hα; ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, dirk3Beta1_def, dirk3Beta2_def]
  · fin_cases i <;> simp [hb0, hb1, hb2, dirk3Beta1_def, dirk3Beta2_def]
  · fin_cases i <;> simp [hc0, hc1, hc2]

end DIRK3StabilityAndSStability

end NumericalAnalysis

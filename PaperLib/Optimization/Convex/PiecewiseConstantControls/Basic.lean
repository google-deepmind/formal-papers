module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.SpecialFunctions.LogSumExpActivation.Activations
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Piecewise-Constant Controls and Single-Layer Neural ODE Vector Fields

This module develops universe-polymorphic Euclidean coordinate maps, entrywise $\ell^1$
operator-norm bounds for matrices acting on `EuclideanSpace ℝ ι`, unit-interval sigmoidal
activations, single-layer neural ordinary differential equation vector fields
$x \mapsto A \Sigma(W x + \theta)$, piecewise-constant control schedules on $[0, T]$, and their
induced time-dependent vector fields with uniform Lipschitz and closed-ball boundedness guarantees.

## Main declarations

* `Optimization.coordMap`, `Optimization.coordMap_def`, `Optimization.coordMap_apply`,
  `Optimization.lipschitzWith_coordMap`, `Optimization.continuous_coordMap`: coordinatewise
  lifting of a scalar activation map to `EuclideanSpace ℝ ι`.
* `Optimization.norm_toEuclideanLin_le_sum_abs`, `Optimization.lipschitzWith_toEuclideanLin`:
  entrywise $\ell^1$ operator-norm and global Lipschitz bounds for `Matrix.toEuclideanLin`.
* `Optimization.IsUnitSigmoidal`, `Optimization.isUnitSigmoidal_def`,
  `Optimization.isUnitSigmoidal_iff`, `Optimization.isUnitSigmoidal_sigmoid`,
  `Optimization.lipschitzWith_one_sigmoid`, `Optimization.not_isUnitSigmoidal_const`:
  unit-interval sigmoidal activation predicate, `Real.sigmoid` verification and `1`-Lipschitz
  bound via `SpecialActivation.lipschitzWith_logisticSigmoid`, and constant-function witness.
* `Optimization.neuralODEField`, `Optimization.neuralODEField_def`,
  `Optimization.neuralODEField_zero_left`, `Optimization.neuralODEField_smul_left`,
  `Optimization.continuous_neuralODEField`, `Optimization.lipschitzWith_neuralODEField`,
  `Optimization.exists_lipschitzWith_neuralODEField`: single-layer neural ODE vector fields
  $x \mapsto A \Sigma(W x + \theta)$, continuity, and explicit/existential Lipschitz bounds.
* `Optimization.IsPiecewiseConstantOn`, `Optimization.isPiecewiseConstantOn_def`,
  `Optimization.isPiecewiseConstantOn_iff`, `Optimization.IsPiecewiseConstantOn.pos_horizon`,
  `Optimization.isPiecewiseConstantOn_const`, `Optimization.IsPiecewiseConstantOn.comp`,
  `Optimization.IsPiecewiseConstantOn.exists_norm_le`, `Optimization.not_isPiecewiseConstantOn_id`:
  piecewise-constant functions on $[0, T]$, horizon positivity, constant and post-composition
  closure, uniform norm bounds, and identity non-membership.
* `Optimization.PiecewiseConstantControls`, `Optimization.controlVectorField`,
  `Optimization.controlVectorField_def`, `Optimization.controlVectorField_apply`,
  `Optimization.PiecewiseConstantControls.vectorField`,
  `Optimization.PiecewiseConstantControls.vectorField_def`,
  `Optimization.PiecewiseConstantControls.vectorField_apply`,
  `Optimization.PiecewiseConstantControls.const`,
  `Optimization.PiecewiseConstantControls.const_A`,
  `Optimization.PiecewiseConstantControls.const_W`,
  `Optimization.PiecewiseConstantControls.const_θ`,
  `Optimization.PiecewiseConstantControls.vectorField_const`,
  `Optimization.PiecewiseConstantControls.pos_horizon`,
  `Optimization.PiecewiseConstantControls.exists_uniform_lipschitzWith`,
  `Optimization.PiecewiseConstantControls.exists_norm_le_on_closedBall`,
  `Optimization.piecewiseConstantControls_witness_fin_two`: piecewise-constant neural ODE control
  schedules, uniform spatial Lipschitz and closed-ball growth bounds on $[0, T]$, and a concrete
  $\mathbb{R}^2$ witness.

## References

* Karthik Elamvazhuthi, Bahman Gharesifard, Andrea Bertozzi, Stanley Osher, *Neural ODE Control
  for Trajectory Approximation of Continuity Equation*, arXiv:2205.09241 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Optimization

/-! ### Coordinatewise Maps and Euclidean Matrix Bounds -/

section CoordinateAndMatrix

/-- Coordinatewise application `x ↦ (σ (x i))_i` of a scalar function `σ : ℝ → ℝ` on
`EuclideanSpace ℝ ι`. -/
@[expose] def coordMap {ι : Type*} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ σ (x.ofLp i))

/-- Definitional formula for `coordMap`. -/
theorem coordMap_def {ι : Type*} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    coordMap σ x = WithLp.toLp 2 (fun i ↦ σ (x.ofLp i)) :=
  rfl

/-- Evaluation of `coordMap σ x` at coordinate `i`. -/
@[simp, grind =] theorem coordMap_apply {ι : Type*} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (coordMap σ x).ofLp i = σ (x.ofLp i) :=
  rfl

/-- Coordinatewise application of a `K`-Lipschitz scalar function is `K`-Lipschitz on
`EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_coordMap {ι : Type*} [Fintype ι] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) :
    LipschitzWith K (coordMap σ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Real.sqrt_sq K.coe_nonneg,
    ← Real.sqrt_mul (sq_nonneg (K : ℝ))]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : dist (σ (x.ofLp i)) (σ (y.ofLp i)) ^ 2 ≤
      ((K : ℝ) * dist (x.ofLp i) (y.ofLp i)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hσ.dist_le_mul _ _) 2
  simpa [coordMap_apply, mul_pow] using hsq

/-- Coordinatewise application of a continuous scalar function is continuous on
`EuclideanSpace ℝ ι`. -/
theorem continuous_coordMap {ι : Type*} [Finite ι] {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (coordMap σ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i))

/-- Euclidean norm bound `‖M.toEuclideanLin x‖ ≤ (∑ i, ∑ j, |M i j|) * ‖x‖` via the entrywise
`ℓ¹` matrix norm. -/
theorem norm_toEuclideanLin_le_sum_abs {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖Matrix.toEuclideanLin M x‖ ≤ (∑ i : ι, ∑ j : κ, |M i j|) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hcoord (i : ι) :
      ‖(Matrix.toEuclideanLin M x).ofLp i‖ ≤
        (∑ j : κ, |M i j|) * Real.sqrt (∑ j : κ, ‖x.ofLp j‖ ^ 2) := by
    rw [Matrix.toLpLin_apply]
    calc |(M *ᵥ x.ofLp) i|
        = |∑ j : κ, M i j * x.ofLp j| := rfl
      _ ≤ ∑ j : κ, |M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : κ, |M i j| * Real.sqrt (∑ k : κ, ‖x.ofLp k‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hxj : ‖x.ofLp j‖ ^ 2 ≤ ∑ k : κ, ‖x.ofLp k‖ ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖x.ofLp k‖)) (Finset.mem_univ j)
          rw [← Real.sqrt_sq (abs_nonneg (x.ofLp j))]
          exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs] using hxj)
      _ = (∑ j : κ, |M i j|) * Real.sqrt (∑ k : κ, ‖x.ofLp k‖ ^ 2) := (Finset.sum_mul _ _ _).symm
  have hsum : ∑ i : ι, ‖(Matrix.toEuclideanLin M x).ofLp i‖ ^ 2 ≤
      ((∑ i : ι, ∑ j : κ, |M i j|) * Real.sqrt (∑ j : κ, ‖x.ofLp j‖ ^ 2)) ^ 2 := by
    calc ∑ i : ι, ‖(Matrix.toEuclideanLin M x).ofLp i‖ ^ 2
        ≤ ∑ i : ι, ((∑ j : κ, |M i j|) * Real.sqrt (∑ j : κ, ‖x.ofLp j‖ ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ ≤ (∑ i : ι, (∑ j : κ, |M i j|) * Real.sqrt (∑ j : κ, ‖x.ofLp j‖ ^ 2)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
      _ = ((∑ i : ι, ∑ j : κ, |M i j|) * Real.sqrt (∑ j : κ, ‖x.ofLp j‖ ^ 2)) ^ 2 := by
          rw [← Finset.sum_mul]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Global Lipschitz bound for `Matrix.toEuclideanLin M` with constant `∑ i, ∑ j, |M i j|`. -/
theorem lipschitzWith_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) :
    LipschitzWith ⟨∑ i : ι, ∑ j : κ, |M i j|, by positivity⟩ (Matrix.toEuclideanLin M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_toEuclideanLin_le_sum_abs M (x - y)

end CoordinateAndMatrix

/-! ### Unit-Interval Sigmoidal Activations -/

section UnitSigmoidal

/-- A scalar activation `σ : ℝ → ℝ` is *unit-interval sigmoidal* if `σ x ∈ [0, 1]` for all
`x : ℝ`, `σ x → 0` as `x → -∞`, and `σ x → 1` as `x → +∞`. -/
@[expose] def IsUnitSigmoidal (σ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, σ x ∈ Icc (0 : ℝ) 1) ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1)

/-- Definitional characterization of `IsUnitSigmoidal`. -/
theorem isUnitSigmoidal_def (σ : ℝ → ℝ) :
    IsUnitSigmoidal σ ↔
      (∀ x : ℝ, σ x ∈ Icc (0 : ℝ) 1) ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1) :=
  Iff.rfl

/-- Unfolding equivalence for `IsUnitSigmoidal`. -/
@[simp, grind =] theorem isUnitSigmoidal_iff {σ : ℝ → ℝ} :
    IsUnitSigmoidal σ ↔
      (∀ x : ℝ, σ x ∈ Icc (0 : ℝ) 1) ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1) :=
  Iff.rfl

/-- `Real.sigmoid` is unit-interval sigmoidal. -/
theorem isUnitSigmoidal_sigmoid : IsUnitSigmoidal Real.sigmoid :=
  ⟨fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩,
    Real.tendsto_sigmoid_atBot, Real.tendsto_sigmoid_atTop⟩

/-- `Real.sigmoid` is `1`-Lipschitz on `ℝ` (weakened from the sharp `1/4`-Lipschitz constant of
`SpecialActivation.lipschitzWith_logisticSigmoid`). -/
theorem lipschitzWith_one_sigmoid : LipschitzWith 1 Real.sigmoid := by
  have hquarter : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid :=
    (funext SpecialActivation.logisticSigmoid_eq_sigmoid :
      SpecialActivation.logisticSigmoid = Real.sigmoid) ▸
      SpecialActivation.lipschitzWith_logisticSigmoid
  exact hquarter.weaken (by rw [← NNReal.coe_le_coe]; norm_num)

/-- Negative witness: no constant function `x ↦ c` is unit-interval sigmoidal, since
`Tendsto (fun _ ↦ c) atBot (𝓝 0)` forces `c = 0` whereas `Tendsto (fun _ ↦ c) atTop (𝓝 1)`
forces `c = 1`. -/
theorem not_isUnitSigmoidal_const (c : ℝ) : ¬ IsUnitSigmoidal (fun _ ↦ c) := by
  rintro ⟨_, hbot, htop⟩
  have hc0 : c = 0 := tendsto_const_nhds_iff.mp hbot
  have hc1 : c = 1 := tendsto_const_nhds_iff.mp htop
  linarith

end UnitSigmoidal

/-! ### Single-Layer Neural ODE Vector Fields -/

section NeuralODEField

/-- Single-layer neural ODE vector field `x ↦ A (coordMap σ (W x + θ))` mapping
`EuclideanSpace ℝ ι` to `EuclideanSpace ℝ ι` through hidden layer `EuclideanSpace ℝ κ`. -/
@[expose] def neuralODEField {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanLin A (coordMap σ (Matrix.toEuclideanLin W x + θ))

/-- Definitional formula for `neuralODEField`. -/
theorem neuralODEField_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    neuralODEField σ A W θ x =
      Matrix.toEuclideanLin A (coordMap σ (Matrix.toEuclideanLin W x + θ)) :=
  rfl

/-- Vanishing of `neuralODEField` when the output weight matrix is zero. -/
@[simp, grind =] theorem neuralODEField_zero_left {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    neuralODEField σ (0 : Matrix ι κ ℝ) W θ x = 0 := by
  simp [neuralODEField_def]

/-- Scalar homogeneity of `neuralODEField` in the output weight matrix `A`. -/
theorem neuralODEField_smul_left {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : ℝ) (σ : ℝ → ℝ) (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    neuralODEField σ (c • A) W θ x = c • neuralODEField σ A W θ x := by
  simp [neuralODEField_def, map_smul]

/-- Continuity of `neuralODEField σ A W θ` when `σ : ℝ → ℝ` is continuous. -/
theorem continuous_neuralODEField {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σ : ℝ → ℝ} (hσ : Continuous σ) (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ)
    (θ : EuclideanSpace ℝ κ) :
    Continuous (neuralODEField σ A W θ) := by
  have hA : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have hW : Continuous (Matrix.toEuclideanLin W) :=
    (Matrix.toEuclideanLin W).continuous_of_finiteDimensional
  exact hA.comp ((continuous_coordMap hσ).comp (hW.add continuous_const))

/-- Explicit global Lipschitz constant for `neuralODEField σ A W θ` when `σ` is `K`-Lipschitz. -/
theorem lipschitzWith_neuralODEField {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ) :
    LipschitzWith
      ⟨(∑ i : ι, ∑ j : κ, |A i j|) * (K : ℝ) * (∑ i : κ, ∑ j : ι, |W i j|), by positivity⟩
      (neuralODEField σ A W θ) := by
  set cA : ℝ := ∑ i : ι, ∑ j : κ, |A i j|
  set cW : ℝ := ∑ i : κ, ∑ j : ι, |W i j|
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖neuralODEField σ A W θ x - neuralODEField σ A W θ y‖
      = ‖Matrix.toEuclideanLin A (coordMap σ (Matrix.toEuclideanLin W x + θ) -
          coordMap σ (Matrix.toEuclideanLin W y + θ))‖ := by
        rw [neuralODEField_def, neuralODEField_def, ← map_sub]
    _ ≤ cA * ‖coordMap σ (Matrix.toEuclideanLin W x + θ) -
          coordMap σ (Matrix.toEuclideanLin W y + θ)‖ := norm_toEuclideanLin_le_sum_abs A _
    _ ≤ cA * ((K : ℝ) * ‖(Matrix.toEuclideanLin W x + θ) -
          (Matrix.toEuclideanLin W y + θ)‖) := by
        gcongr
        simpa [dist_eq_norm] using (lipschitzWith_coordMap hσ).dist_le_mul
          (Matrix.toEuclideanLin W x + θ) (Matrix.toEuclideanLin W y + θ)
    _ = cA * (K : ℝ) * ‖Matrix.toEuclideanLin W (x - y)‖ := by
        rw [add_sub_add_right_eq_sub, ← map_sub]
        ring
    _ ≤ cA * (K : ℝ) * (cW * ‖x - y‖) := by
        gcongr
        exact norm_toEuclideanLin_le_sum_abs W (x - y)
    _ = (cA * (K : ℝ) * cW) * ‖x - y‖ := by ring

/-- Existence of a global Lipschitz constant for `neuralODEField σ A W θ` when `σ` is
`K`-Lipschitz. -/
theorem exists_lipschitzWith_neuralODEField {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (A : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (θ : EuclideanSpace ℝ κ) :
    ∃ L : ℝ≥0, LipschitzWith L (neuralODEField σ A W θ) :=
  ⟨_, lipschitzWith_neuralODEField hσ A W θ⟩

end NeuralODEField

/-! ### Piecewise-Constant Functions on `[0, T]` -/

section PiecewiseConstantOn

/-- A function `u : ℝ → α` is *piecewise constant on `[0, T]`* if there exist `M ≥ 1`, a strictly
increasing partition `0 = t 0 < t 1 < ⋯ < t M = T`, and values `c : Fin M → α` such that `u` equals
`c k` on `[t k, t (k + 1))` for `k + 1 < M` and on `[t (M - 1), t M]` on the final piece. -/
@[expose] def IsPiecewiseConstantOn {α : Type*} (u : ℝ → α) (T : ℝ) : Prop :=
  ∃ (M : ℕ) (t : Fin (M + 1) → ℝ) (c : Fin M → α),
    0 < M ∧ t 0 = 0 ∧ t (Fin.last M) = T ∧ StrictMono t ∧
      ∀ (k : Fin M) (s : ℝ),
        (k.val + 1 < M → s ∈ Ico (t k.castSucc) (t k.succ) → u s = c k) ∧
        (k.val + 1 = M → s ∈ Icc (t k.castSucc) (t k.succ) → u s = c k)

/-- Definitional characterization of `IsPiecewiseConstantOn`. -/
theorem isPiecewiseConstantOn_def {α : Type*} (u : ℝ → α) (T : ℝ) :
    IsPiecewiseConstantOn u T ↔
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ) (c : Fin M → α),
        0 < M ∧ t 0 = 0 ∧ t (Fin.last M) = T ∧ StrictMono t ∧
          ∀ (k : Fin M) (s : ℝ),
            (k.val + 1 < M → s ∈ Ico (t k.castSucc) (t k.succ) → u s = c k) ∧
            (k.val + 1 = M → s ∈ Icc (t k.castSucc) (t k.succ) → u s = c k) :=
  Iff.rfl

/-- Unfolding equivalence for `IsPiecewiseConstantOn`. -/
@[simp, grind =] theorem isPiecewiseConstantOn_iff {α : Type*} {u : ℝ → α} {T : ℝ} :
    IsPiecewiseConstantOn u T ↔
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ) (c : Fin M → α),
        0 < M ∧ t 0 = 0 ∧ t (Fin.last M) = T ∧ StrictMono t ∧
          ∀ (k : Fin M) (s : ℝ),
            (k.val + 1 < M → s ∈ Ico (t k.castSucc) (t k.succ) → u s = c k) ∧
            (k.val + 1 = M → s ∈ Icc (t k.castSucc) (t k.succ) → u s = c k) :=
  Iff.rfl

/-- Any function satisfying `IsPiecewiseConstantOn u T` has strictly positive horizon `0 < T`. -/
theorem IsPiecewiseConstantOn.pos_horizon {α : Type*} {u : ℝ → α} {T : ℝ}
    (hu : IsPiecewiseConstantOn u T) : 0 < T := by
  obtain ⟨M, t, _, hM, ht0, htT, hmono, _⟩ := hu
  have hlt : (0 : Fin (M + 1)) < Fin.last M := Fin.mk_lt_mk.2 hM
  calc (0 : ℝ) = t 0 := ht0.symm
    _ < t (Fin.last M) := hmono hlt
    _ = T := htT

/-- Every constant function `t ↦ c` is piecewise constant on `[0, T]` for `0 < T`. -/
theorem isPiecewiseConstantOn_const {α : Type*} (c : α) {T : ℝ} (hT : 0 < T) :
    IsPiecewiseConstantOn (fun _ ↦ c) T := by
  refine ⟨1, ![0, T], fun _ ↦ c, Nat.zero_lt_one, rfl, rfl, ?_, fun _ _ ↦ ⟨fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact hT
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- Post-composition preserves `IsPiecewiseConstantOn u T`. -/
theorem IsPiecewiseConstantOn.comp {α β : Type*} {u : ℝ → α} {T : ℝ}
    (hu : IsPiecewiseConstantOn u T) (g : α → β) :
    IsPiecewiseConstantOn (fun t ↦ g (u t)) T := by
  obtain ⟨M, t, c, hM, ht0, htT, hmono, hp⟩ := hu
  refine ⟨M, t, fun k ↦ g (c k), hM, ht0, htT, hmono, fun k s ↦ ?_⟩
  exact ⟨fun hk hs ↦ congrArg g ((hp k s).1 hk hs), fun hk hs ↦ congrArg g ((hp k s).2 hk hs)⟩

/-- Any piecewise-constant function `u : ℝ → α` into a normed group is uniformly bounded in norm
on `[0, T]`. -/
theorem IsPiecewiseConstantOn.exists_norm_le {α : Type*} [NormedAddCommGroup α]
    {u : ℝ → α} {T : ℝ} (hu : IsPiecewiseConstantOn u T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ C := by
  obtain ⟨M, t, c, hM, ht0, htT, _, hp⟩ := hu
  refine ⟨∑ k : Fin M, ‖c k‖, Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k), fun s hs ↦ ?_⟩
  let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ t k.castSucc ≤ s
  have h0_mem : (⟨0, hM⟩ : Fin M) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ht0 ▸ hs.1 : t (⟨0, hM⟩ : Fin M).castSucc ≤ s)
  let k := S.max' ⟨⟨0, hM⟩, h0_mem⟩
  have hk_le : t k.castSucc ≤ s := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
  have huk : u s = c k := by
    by_cases hk1 : k.val + 1 < M
    · refine (hp k s).1 hk1 ⟨hk_le, ?_⟩
      by_contra hnot
      push Not at hnot
      have hk1_mem : (⟨k.val + 1, hk1⟩ : Fin M) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnot
      exact Nat.not_succ_le_self k.val (Fin.le_iff_val_le_val.1 (Finset.le_max' S _ hk1_mem))
    · have hk_eq : k.val + 1 = M := by omega
      have hlast : k.succ = Fin.last M := by ext; simp; omega
      exact (hp k s).2 hk_eq ⟨hk_le, hlast ▸ htT ▸ hs.2⟩
  rw [huk]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (c j)) (Finset.mem_univ k)

/-- Negative witness: the identity function `t ↦ t` is not piecewise constant on `[0, T]` for any
`T : ℝ`. -/
theorem not_isPiecewiseConstantOn_id (T : ℝ) : ¬ IsPiecewiseConstantOn (fun t : ℝ ↦ t) T := by
  rintro ⟨M, t, c, hM, _, _, hmono, hp⟩
  let k₀ : Fin M := ⟨0, hM⟩
  have hlt : t k₀.castSucc < t k₀.succ := hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self 0))
  let s₂ : ℝ := (t k₀.castSucc + t k₀.succ) / 2
  by_cases hk1 : k₀.val + 1 < M
  · have h1 := (hp k₀ (t k₀.castSucc)).1 hk1 ⟨le_rfl, hlt⟩
    have h2 := (hp k₀ s₂).1 hk1 ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
    dsimp [s₂] at h1 h2; linarith
  · have hk_eq : k₀.val + 1 = M := by omega
    have h1 := (hp k₀ (t k₀.castSucc)).2 hk_eq ⟨le_rfl, hlt.le⟩
    have h2 := (hp k₀ s₂).2 hk_eq ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
    dsimp [s₂] at h1 h2; linarith

end PiecewiseConstantOn

/-! ### Piecewise-Constant Control Schedules and Vector Fields -/

section ControlSchedules

/-- Piecewise-constant neural ODE control schedule `(A, W, θ)` on `[0, T]`, where
`A(t) : Matrix ι κ ℝ`, `W(t) : Matrix κ ι ℝ`, and `θ(t) : EuclideanSpace ℝ κ` are piecewise
constant on `[0, T]`. -/
structure PiecewiseConstantControls (ι κ : Type*) (T : ℝ) where
  /-- Time-dependent output weight matrix `A : ℝ → Matrix ι κ ℝ`. -/
  A : ℝ → Matrix ι κ ℝ
  /-- Time-dependent input weight matrix `W : ℝ → Matrix κ ι ℝ`. -/
  W : ℝ → Matrix κ ι ℝ
  /-- Time-dependent bias vector `θ : ℝ → EuclideanSpace ℝ κ`. -/
  θ : ℝ → EuclideanSpace ℝ κ
  /-- `A` is piecewise constant on `[0, T]`. -/
  piecewise_A : IsPiecewiseConstantOn A T
  /-- `W` is piecewise constant on `[0, T]`. -/
  piecewise_W : IsPiecewiseConstantOn W T
  /-- `θ` is piecewise constant on `[0, T]`. -/
  piecewise_θ : IsPiecewiseConstantOn θ T

/-- Time-dependent neural ODE vector field `(t, x) ↦ neuralODEField σ (A t) (W t) (θ t) x`. -/
@[expose] def controlVectorField {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (A : ℝ → Matrix ι κ ℝ) (W : ℝ → Matrix κ ι ℝ) (θ : ℝ → EuclideanSpace ℝ κ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  neuralODEField σ (A t) (W t) (θ t) x

/-- Definitional formula for `controlVectorField`. -/
theorem controlVectorField_def {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (A : ℝ → Matrix ι κ ℝ) (W : ℝ → Matrix κ ι ℝ) (θ : ℝ → EuclideanSpace ℝ κ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    controlVectorField σ A W θ t x = neuralODEField σ (A t) (W t) (θ t) x :=
  rfl

/-- Evaluation of `controlVectorField` at `(t, x)`. -/
@[simp, grind =] theorem controlVectorField_apply {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ℝ → ℝ) (A : ℝ → Matrix ι κ ℝ) (W : ℝ → Matrix κ ι ℝ) (θ : ℝ → EuclideanSpace ℝ κ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    controlVectorField σ A W θ t x = neuralODEField σ (A t) (W t) (θ t) x :=
  rfl

/-- Time-dependent neural ODE vector field induced by a `PiecewiseConstantControls` schedule. -/
@[expose] def PiecewiseConstantControls.vectorField {ι κ : Type*} {T : ℝ}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : PiecewiseConstantControls ι κ T) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  controlVectorField σ c.A c.W c.θ t x

/-- Definitional formula for `PiecewiseConstantControls.vectorField`. -/
theorem PiecewiseConstantControls.vectorField_def {ι κ : Type*} {T : ℝ}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : PiecewiseConstantControls ι κ T) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    c.vectorField σ t x = controlVectorField σ c.A c.W c.θ t x :=
  rfl

/-- Evaluation of `PiecewiseConstantControls.vectorField` at `(t, x)`. -/
@[simp, grind =] theorem PiecewiseConstantControls.vectorField_apply {ι κ : Type*} {T : ℝ}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : PiecewiseConstantControls ι κ T) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    c.vectorField σ t x = controlVectorField σ c.A c.W c.θ t x :=
  rfl

/-- Constant control schedule `(A₀, W₀, θ₀)` on `[0, T]` for `0 < T`. -/
@[expose] def PiecewiseConstantControls.const {ι κ : Type*}
    (A₀ : Matrix ι κ ℝ) (W₀ : Matrix κ ι ℝ) (θ₀ : EuclideanSpace ℝ κ)
    {T : ℝ} (hT : 0 < T) : PiecewiseConstantControls ι κ T where
  A := fun _ ↦ A₀
  W := fun _ ↦ W₀
  θ := fun _ ↦ θ₀
  piecewise_A := isPiecewiseConstantOn_const A₀ hT
  piecewise_W := isPiecewiseConstantOn_const W₀ hT
  piecewise_θ := isPiecewiseConstantOn_const θ₀ hT

/-- Output weight evaluation for a constant control schedule `PiecewiseConstantControls.const`. -/
@[simp, grind =] theorem PiecewiseConstantControls.const_A {ι κ : Type*}
    (A₀ : Matrix ι κ ℝ) (W₀ : Matrix κ ι ℝ) (θ₀ : EuclideanSpace ℝ κ)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (PiecewiseConstantControls.const A₀ W₀ θ₀ hT).A t = A₀ :=
  rfl

/-- Input weight evaluation for a constant control schedule `PiecewiseConstantControls.const`. -/
@[simp, grind =] theorem PiecewiseConstantControls.const_W {ι κ : Type*}
    (A₀ : Matrix ι κ ℝ) (W₀ : Matrix κ ι ℝ) (θ₀ : EuclideanSpace ℝ κ)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (PiecewiseConstantControls.const A₀ W₀ θ₀ hT).W t = W₀ :=
  rfl

/-- Bias vector evaluation for a constant control schedule `PiecewiseConstantControls.const`. -/
@[simp, grind =] theorem PiecewiseConstantControls.const_θ {ι κ : Type*}
    (A₀ : Matrix ι κ ℝ) (W₀ : Matrix κ ι ℝ) (θ₀ : EuclideanSpace ℝ κ)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (PiecewiseConstantControls.const A₀ W₀ θ₀ hT).θ t = θ₀ :=
  rfl

/-- Vector field evaluation for a constant control schedule `PiecewiseConstantControls.const`. -/
theorem PiecewiseConstantControls.vectorField_const {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A₀ : Matrix ι κ ℝ) (W₀ : Matrix κ ι ℝ) (θ₀ : EuclideanSpace ℝ κ)
    {T : ℝ} (hT : 0 < T) (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    (PiecewiseConstantControls.const A₀ W₀ θ₀ hT).vectorField σ t x =
      neuralODEField σ A₀ W₀ θ₀ x :=
  rfl

/-- Every `PiecewiseConstantControls ι κ T` schedule has strictly positive horizon `0 < T`. -/
theorem PiecewiseConstantControls.pos_horizon {ι κ : Type*} {T : ℝ}
    (c : PiecewiseConstantControls ι κ T) : 0 < T :=
  c.piecewise_A.pos_horizon

private lemma piecewise_matrix_sum_abs {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ}
    {M : ℝ → Matrix ι κ ℝ} (hM : IsPiecewiseConstantOn M T) :
    IsPiecewiseConstantOn (fun t ↦ ∑ i : ι, ∑ j : κ, |M t i j|) T :=
  hM.comp fun N ↦ ∑ i : ι, ∑ j : κ, |N i j|

/-- Any `PiecewiseConstantControls` schedule with a `K`-Lipschitz activation induces a
time-dependent vector field that is uniformly spatially Lipschitz on `[0, T]`. -/
theorem PiecewiseConstantControls.exists_uniform_lipschitzWith {ι κ : Type*} {T : ℝ}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : PiecewiseConstantControls ι κ T) {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (c.vectorField σ t) := by
  obtain ⟨CA, hCA0, hCA⟩ := (piecewise_matrix_sum_abs c.piecewise_A).exists_norm_le
  obtain ⟨CW, hCW0, hCW⟩ := (piecewise_matrix_sum_abs c.piecewise_W).exists_norm_le
  refine ⟨⟨CA * (K : ℝ) * CW, by positivity⟩, fun t ht ↦ ?_⟩
  have htA : ∑ i : ι, ∑ j : κ, |c.A t i j| ≤ CA := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : κ, |c.A t i j| := by positivity
    simpa [Real.norm_of_nonneg hnn] using hCA t ht
  have htW : ∑ i : κ, ∑ j : ι, |c.W t i j| ≤ CW := by
    have hnn : 0 ≤ ∑ i : κ, ∑ j : ι, |c.W t i j| := by positivity
    simpa [Real.norm_of_nonneg hnn] using hCW t ht
  refine (lipschitzWith_neuralODEField hσ (c.A t) (c.W t) (c.θ t)).weaken ?_
  change (∑ i : ι, ∑ j : κ, |c.A t i j|) * (K : ℝ) * (∑ i : κ, ∑ j : ι, |c.W t i j|) ≤
    CA * (K : ℝ) * CW
  gcongr

/-- For any continuous activation `σ : ℝ → ℝ` and radius `R : ℝ`, the vector field of a
`PiecewiseConstantControls` schedule is uniformly bounded in norm on `[0, T] × closedBall 0 R`. -/
theorem PiecewiseConstantControls.exists_norm_le_on_closedBall {ι κ : Type*} {T : ℝ}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (c : PiecewiseConstantControls ι κ T) {σ : ℝ → ℝ} (hσ : Continuous σ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ ι) R,
      ‖c.vectorField σ t x‖ ≤ B := by
  obtain ⟨CA, hCA0, hCA⟩ := (piecewise_matrix_sum_abs c.piecewise_A).exists_norm_le
  obtain ⟨CW, hCW0, hCW⟩ := (piecewise_matrix_sum_abs c.piecewise_W).exists_norm_le
  obtain ⟨Cθ, hCθ0, hCθ⟩ := c.piecewise_θ.exists_norm_le
  let R' : ℝ := CW * max R 0 + Cθ
  have hR' : 0 ≤ R' := by positivity
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ κ) R').exists_isMaxOn
    ⟨0, mem_closedBall_self hR'⟩ (continuous_coordMap hσ).continuousOn.norm
  set Mσ : ℝ := ‖coordMap σ y₀‖
  have hMσ0 : 0 ≤ Mσ := norm_nonneg _
  refine ⟨CA * Mσ, by positivity, fun t ht x hx ↦ ?_⟩
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hx).trans (le_max_left R 0)
  have htA : ∑ i : ι, ∑ j : κ, |c.A t i j| ≤ CA := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : κ, |c.A t i j| := by positivity
    simpa [Real.norm_of_nonneg hnn] using hCA t ht
  have htW : ∑ i : κ, ∑ j : ι, |c.W t i j| ≤ CW := by
    have hnn : 0 ≤ ∑ i : κ, ∑ j : ι, |c.W t i j| := by positivity
    simpa [Real.norm_of_nonneg hnn] using hCW t ht
  have htθ : ‖c.θ t‖ ≤ Cθ := hCθ t ht
  have hy_mem : Matrix.toEuclideanLin (c.W t) x +
      c.θ t ∈ closedBall (0 : EuclideanSpace ℝ κ) R' := by
    rw [mem_closedBall_zero_iff]
    calc ‖Matrix.toEuclideanLin (c.W t) x + c.θ t‖
        ≤ ‖Matrix.toEuclideanLin (c.W t) x‖ + ‖c.θ t‖ := norm_add_le _ _
      _ ≤ (∑ i : κ, ∑ j : ι, |c.W t i j|) * ‖x‖ + ‖c.θ t‖ :=
          add_le_add (norm_toEuclideanLin_le_sum_abs (c.W t) x) le_rfl
      _ ≤ CW * max R 0 + Cθ := by gcongr
  have hcoord_le : ‖coordMap σ (Matrix.toEuclideanLin (c.W t) x + c.θ t)‖ ≤ Mσ :=
    hy₀ hy_mem
  calc ‖c.vectorField σ t x‖
      = ‖Matrix.toEuclideanLin (c.A t) (coordMap σ (Matrix.toEuclideanLin (c.W t) x + c.θ t))‖ :=
        rfl
    _ ≤ (∑ i : ι, ∑ j : κ, |c.A t i j|) *
          ‖coordMap σ (Matrix.toEuclideanLin (c.W t) x + c.θ t)‖ :=
        norm_toEuclideanLin_le_sum_abs (c.A t) _
    _ ≤ CA * Mσ := by gcongr

end ControlSchedules

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over `[0, 1]`: the constant
control schedule `(1, 1, 0)` with `Real.sigmoid` activation satisfies `0 < T`, admits a uniform
spatial Lipschitz constant on `[0, 1]`, and produces a nonvanishing vector field at `(0, 0)`. -/
theorem piecewiseConstantControls_witness_fin_two :
    ∃ c : PiecewiseConstantControls (Fin 2) (Fin 2) 1,
      0 < (1 : ℝ) ∧
      (∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (c.vectorField Real.sigmoid t)) ∧
      c.vectorField Real.sigmoid 0 (WithLp.toLp 2 ![0, 0]) ≠ 0 := by
  let c : PiecewiseConstantControls (Fin 2) (Fin 2) 1 :=
    PiecewiseConstantControls.const (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  refine ⟨c, c.pos_horizon, c.exists_uniform_lipschitzWith lipschitzWith_one_sigmoid, ?_⟩
  intro hzero
  have hcoord0 : (c.vectorField Real.sigmoid 0 (WithLp.toLp 2 ![0, 0])).ofLp 0 = 0 := by
    rw [hzero]
    rfl
  simp [c, PiecewiseConstantControls.const, controlVectorField, neuralODEField,
    Real.sigmoid_zero] at hcoord0

end Witness

end Optimization

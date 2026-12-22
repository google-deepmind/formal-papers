/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences

/-!
# Variable-Projected Polak–Ribière Conjugate Gradient with Nonmonotone Backtracking

Convergence theory for minimizing composite objectives `h x y = φ x y + r y` on finite-dimensional
real inner product spaces `E₁` and `E₂` via variable-projected Polak–Ribière nonlinear conjugate
gradient updates paired with Zhou's summable-tolerance nonmonotone Armijo backtracking line search.

## Main declarations

- **Core definitions & APIs**: `Optimization.compositeObj`, `Optimization.compositeObj_def`,
  `Optimization.varProjSublevel`, `Optimization.varProjSublevel_def`,
  `Optimization.mem_varProjSublevel_iff`, `Optimization.self_mem_varProjSublevel`,
  `Optimization.IsVarProjStationary`, `Optimization.isVarProjStationary_def`,
  `Optimization.isVarProjStationary_iff`, `Optimization.fletcherReevesBeta`,
  `Optimization.fletcherReevesBeta_def`, `Optimization.fletcherReevesBeta_nonneg`,
  `Optimization.polakRibiereBeta`, `Optimization.polakRibiereBeta_def`,
  `Optimization.hybridFrPrBeta`, `Optimization.hybridFrPrBeta_def`,
  `Optimization.abs_hybridFrPrBeta_le`, `Optimization.IsNonmonotoneArmijoStep`,
  `Optimization.isNonmonotoneArmijoStep_def`, `Optimization.isNonmonotoneArmijoStep_iff`,
  `Optimization.IsBacktrackingNonmonotoneArmijo`,
  `Optimization.isBacktrackingNonmonotoneArmijo_def`,
  `Optimization.isBacktrackingNonmonotoneArmijo_iff`.
- **Main convergence & optimality theorems**:
  `Optimization.exists_backtrackingNonmonotoneArmijo`, `Optimization.isCompact_varProjSublevel`,
  `Optimization.varProj_iterate_mem_sublevelSet`, `Optimization.tendsto_step_smul_dir_zero`,
  `Optimization.tendsto_aux_sub_zero`,
  `Optimization.tendsto_polakRibiereBeta_zero_of_grad_norm_ge`,
  `Optimization.exists_norm_dir_le_of_grad_norm_ge`,
  `Optimization.liminf_grad_norm_eq_zero_of_varProjPR`,
  `Optimization.exists_subseq_tendsto_isVarProjStationary`,
  `Optimization.isMinOn_of_isVarProjStationary`,
  `Optimization.tendsto_unique_min_of_strictConvex`.
- **Witnesses**: `Optimization.varProjPR_quadratic_witness`,
  `Optimization.varProjPR_unbounded_sublevel_neg_witness`.

## References

* Jack Michael Solomon, Rosemary Renaut, Matthias Chung, *Fast $\ell_1$-Regularized EEG Source
  Localization Using Variable Projection*, arXiv:2502.20304 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Optimization

section CoreDefs

/-! ### 1. Composite objective, sublevel sets, stationarity, and CG parameters -/

section CompositeAndSublevel

variable {E₁ E₂ : Type*}

/-- Composite objective function `h x y = φ x y + r y`. -/
def compositeObj (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x : E₁) (y : E₂) : ℝ := φ x y + r y

/-- Definitional unfolding of `Optimization.compositeObj`. -/
@[simp, grind =]
theorem compositeObj_def (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x : E₁) (y : E₂) :
    compositeObj φ r x y = φ x y + r y := rfl

/-- The `ε`-enlarged initial sublevel set `{p : E₁ × E₂ | h p.1 p.2 ≤ h x₀ y₀ + ε}`. -/
def varProjSublevel (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    Set (E₁ × E₂) :=
  {p | compositeObj φ r p.1 p.2 ≤ compositeObj φ r x₀ y₀ + ε}

/-- Definitional unfolding of `Optimization.varProjSublevel`. -/
theorem varProjSublevel_def (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    varProjSublevel φ r x₀ y₀ ε =
      {p | compositeObj φ r p.1 p.2 ≤ compositeObj φ r x₀ y₀ + ε} := rfl

/-- Membership characterization for `Optimization.varProjSublevel`. -/
@[simp, grind =]
theorem mem_varProjSublevel_iff (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ)
    (p : E₁ × E₂) :
    p ∈ varProjSublevel φ r x₀ y₀ ε ↔ φ p.1 p.2 + r p.2 ≤ φ x₀ y₀ + r y₀ + ε := Iff.rfl

/-- Every anchor pair `(x₀, y₀)` lies in `varProjSublevel φ r x₀ y₀ ε` whenever `0 ≤ ε`. -/
theorem self_mem_varProjSublevel (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) {ε : ℝ}
    (hε : 0 ≤ ε) : (x₀, y₀) ∈ varProjSublevel φ r x₀ y₀ ε := by
  rw [mem_varProjSublevel_iff]; linarith

end CompositeAndSublevel

section StationarityDef

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]

/-- Variable-projection stationarity: `∇_x φ(xHat, yHat) = 0` and `yHat` globally minimizes
`y ↦ compositeObj φ r xHat y`. -/
def IsVarProjStationary (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (xHat : E₁) (yHat : E₂) : Prop :=
  gradient (fun x ↦ φ x yHat) xHat = 0 ∧ IsMinOn (fun y ↦ compositeObj φ r xHat y) Set.univ yHat

/-- Definitional unfolding of `Optimization.IsVarProjStationary`. -/
theorem isVarProjStationary_def (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (xHat : E₁) (yHat : E₂) :
    IsVarProjStationary φ r xHat yHat =
      (gradient (fun x ↦ φ x yHat) xHat = 0 ∧
        IsMinOn (fun y ↦ compositeObj φ r xHat y) Set.univ yHat) := rfl

/-- Equivalence characterization of `Optimization.IsVarProjStationary`. -/
@[simp, grind =]
theorem isVarProjStationary_iff (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (xHat : E₁) (yHat : E₂) :
    IsVarProjStationary φ r xHat yHat ↔
      gradient (fun x ↦ φ x yHat) xHat = 0 ∧
        IsMinOn (fun y ↦ φ xHat y + r y) Set.univ yHat := by
  simp only [isVarProjStationary_def, compositeObj_def]

end StationarityDef

section BetaDefs

section NormedBeta

variable {E₁ : Type*} [NormedAddCommGroup E₁]

/-- Fletcher–Reeves conjugate gradient update parameter `‖gCurr‖ ^ 2 / ‖gPrev‖ ^ 2`. -/
noncomputable def fletcherReevesBeta (gPrev gCurr : E₁) : ℝ := ‖gCurr‖ ^ 2 / ‖gPrev‖ ^ 2

/-- Definitional unfolding of `Optimization.fletcherReevesBeta`. -/
@[simp, grind =]
theorem fletcherReevesBeta_def (gPrev gCurr : E₁) :
    fletcherReevesBeta gPrev gCurr = ‖gCurr‖ ^ 2 / ‖gPrev‖ ^ 2 := rfl

/-- Nonnegativity of `Optimization.fletcherReevesBeta`. -/
theorem fletcherReevesBeta_nonneg (gPrev gCurr : E₁) : 0 ≤ fletcherReevesBeta gPrev gCurr := by
  rw [fletcherReevesBeta_def]; positivity

end NormedBeta

section InnerBeta

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]

/-- Polak–Ribière conjugate gradient parameter `⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2`. -/
noncomputable def polakRibiereBeta (gPrev gCurr : E₁) : ℝ :=
  ⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2

/-- Definitional unfolding of `Optimization.polakRibiereBeta`. -/
@[simp, grind =]
theorem polakRibiereBeta_def (gPrev gCurr : E₁) :
    polakRibiereBeta gPrev gCurr = ⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2 := rfl

/-- Hybrid Fletcher–Reeves / Polak–Ribière conjugate gradient parameter clamping `polakRibiereBeta`
to `[-fletcherReevesBeta, fletcherReevesBeta]`. -/
noncomputable def hybridFrPrBeta (gPrev gCurr : E₁) : ℝ :=
  max (-fletcherReevesBeta gPrev gCurr)
    (min (polakRibiereBeta gPrev gCurr) (fletcherReevesBeta gPrev gCurr))

/-- Definitional unfolding of `Optimization.hybridFrPrBeta`. -/
@[simp, grind =]
theorem hybridFrPrBeta_def (gPrev gCurr : E₁) :
    hybridFrPrBeta gPrev gCurr =
      max (-fletcherReevesBeta gPrev gCurr)
        (min (polakRibiereBeta gPrev gCurr) (fletcherReevesBeta gPrev gCurr)) := rfl

/-- The hybrid FR–PR parameter is bounded in magnitude by `fletcherReevesBeta`. -/
theorem abs_hybridFrPrBeta_le (gPrev gCurr : E₁) :
    |hybridFrPrBeta gPrev gCurr| ≤ fletcherReevesBeta gPrev gCurr := by
  rw [hybridFrPrBeta_def, abs_le]
  have hfr := fletcherReevesBeta_nonneg gPrev gCurr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

end InnerBeta

end BetaDefs

section LineSearchDefs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- Zhou's summable-tolerance nonmonotone Armijo sufficient-decrease condition at `(x, y)` along
direction `s` with step size `α = ρ ^ m`. -/
def IsNonmonotoneArmijoStep (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂) (α : ℝ) :
    Prop :=
  (∃ m : ℕ, α = ρ ^ m) ∧ φ (x + α • s) y ≤ φ x y - δ * ‖α • s‖ ^ 2 + epsJ

/-- Definitional unfolding of `Optimization.IsNonmonotoneArmijoStep`. -/
theorem isNonmonotoneArmijoStep_def (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (α : ℝ) :
    IsNonmonotoneArmijoStep φ δ ρ epsJ x s y α =
      ((∃ m : ℕ, α = ρ ^ m) ∧ φ (x + α • s) y ≤ φ x y - δ * ‖α • s‖ ^ 2 + epsJ) := rfl

/-- Equivalence characterization of `Optimization.IsNonmonotoneArmijoStep`. -/
@[simp, grind =]
theorem isNonmonotoneArmijoStep_iff (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (α : ℝ) :
    IsNonmonotoneArmijoStep φ δ ρ epsJ x s y α ↔
      (∃ m : ℕ, α = ρ ^ m) ∧ φ (x + α • s) y ≤ φ x y - δ * ‖α • s‖ ^ 2 + epsJ := Iff.rfl

/-- Backtracking nonmonotone Armijo condition selecting the least integer exponent `m : ℕ` such
that `α = ρ ^ m` satisfies `IsNonmonotoneArmijoStep`. -/
def IsBacktrackingNonmonotoneArmijo (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (α : ℝ) : Prop :=
  ∃ m : ℕ, α = ρ ^ m ∧
    φ (x + ρ ^ m • s) y ≤ φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ ∧
    ∀ k < m, φ x y - δ * ‖ρ ^ k • s‖ ^ 2 + epsJ < φ (x + ρ ^ k • s) y

/-- Definitional unfolding of `Optimization.IsBacktrackingNonmonotoneArmijo`. -/
theorem isBacktrackingNonmonotoneArmijo_def (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (α : ℝ) :
    IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α =
      (∃ m : ℕ, α = ρ ^ m ∧
        φ (x + ρ ^ m • s) y ≤ φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ ∧
        ∀ k < m, φ x y - δ * ‖ρ ^ k • s‖ ^ 2 + epsJ < φ (x + ρ ^ k • s) y) := rfl

/-- Equivalence characterization of `Optimization.IsBacktrackingNonmonotoneArmijo`. -/
@[simp, grind =]
theorem isBacktrackingNonmonotoneArmijo_iff (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (α : ℝ) :
    IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α ↔
      ∃ m : ℕ, α = ρ ^ m ∧
        φ (x + ρ ^ m • s) y ≤ φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ ∧
        ∀ k < m, φ x y - δ * ‖ρ ^ k • s‖ ^ 2 + epsJ < φ (x + ρ ^ k • s) y := Iff.rfl

/-- Every backtracking nonmonotone Armijo step satisfies `IsNonmonotoneArmijoStep`. -/
theorem IsBacktrackingNonmonotoneArmijo.isNonmonotoneArmijoStep
    {φ : E₁ → E₂ → ℝ} {δ ρ epsJ : ℝ} {x s : E₁} {y : E₂} {α : ℝ}
    (h : IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α) :
    IsNonmonotoneArmijoStep φ δ ρ epsJ x s y α := by
  rcases h with ⟨m, rfl, hm, _⟩; exact ⟨⟨m, rfl⟩, hm⟩

/-- A backtracking nonmonotone Armijo step size is strictly positive when `0 < ρ`. -/
theorem IsBacktrackingNonmonotoneArmijo.pos
    {φ : E₁ → E₂ → ℝ} {δ ρ epsJ : ℝ} {x s : E₁} {y : E₂} {α : ℝ}
    (h : IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α) (hρ : 0 < ρ) : 0 < α := by
  rcases h with ⟨m, rfl, _, _⟩; exact pow_pos hρ m

/-- A backtracking nonmonotone Armijo step size satisfies `α ≤ 1` when `0 ≤ ρ ≤ 1`. -/
theorem IsBacktrackingNonmonotoneArmijo.le_one
    {φ : E₁ → E₂ → ℝ} {δ ρ epsJ : ℝ} {x s : E₁} {y : E₂} {α : ℝ}
    (h : IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    α ≤ 1 := by
  rcases h with ⟨m, rfl, _, _⟩; exact pow_le_one₀ hρ₀ hρ₁

/-- If a backtracking nonmonotone Armijo step size satisfies `α < 1` (with `0 < ρ < 1`), then the
immediately preceding trial step `α / ρ` violates the nonmonotone Armijo inequality. -/
theorem IsBacktrackingNonmonotoneArmijo.lt_of_lt_one
    {φ : E₁ → E₂ → ℝ} {δ ρ epsJ : ℝ} {x s : E₁} {y : E₂} {α : ℝ}
    (h : IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α) (hρ₀ : 0 < ρ) (hα : α < 1) :
    φ x y - δ * ‖(α / ρ) • s‖ ^ 2 + epsJ < φ (x + (α / ρ) • s) y := by
  rcases h with ⟨m, rfl, _, hmin⟩
  cases m with
  | zero => rw [pow_zero] at hα; exact False.elim (lt_irrefl 1 hα)
  | succ k => rw [pow_succ ρ k, mul_div_cancel_right₀ _ hρ₀.ne']; exact hmin k (Nat.lt_succ_self k)

/-- **Well-definedness of nonmonotone backtracking**: whenever `0 < ρ < 1`, `0 < epsJ`, and
`x' ↦ φ x' y` is continuous, there exists `α ∈ (0, 1]` satisfying
`IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α`. -/
theorem exists_backtrackingNonmonotoneArmijo
    (φ : E₁ → E₂ → ℝ) (δ ρ epsJ : ℝ) (x s : E₁) (y : E₂)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (heps : 0 < epsJ) (hcont : Continuous (fun x' ↦ φ x' y)) :
    ∃ α : ℝ, IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y α ∧ 0 < α ∧ α ≤ 1 := by
  classical
  let P : ℕ → Prop := fun m ↦ φ (x + ρ ^ m • s) y ≤ φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁
  have hx_lim : Tendsto (fun m : ℕ ↦ x + ρ ^ m • s) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := x)).add (hpow.smul tendsto_const_nhds)
  have hlhs := (hcont.tendsto x).comp hx_lim
  have hnorm_sq : Tendsto (fun m : ℕ ↦ ‖ρ ^ m • s‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ‖ρ ^ m • s‖ ^ 2) = fun m : ℕ ↦ (ρ ^ m) ^ 2 * ‖s‖ ^ 2 := by
      ext m; rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ₀.le m), mul_pow]
    rw [heq]; simpa using (hpow.pow 2).mul_const (‖s‖ ^ 2)
  have hrhs : Tendsto (fun m : ℕ ↦ φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ) atTop
      (𝓝 (φ x y + epsJ)) := by
    simpa using
      ((tendsto_const_nhds (x := φ x y)).sub (hnorm_sq.const_mul δ)).add tendsto_const_nhds
  have hdiff_lim : Tendsto
      (fun m : ℕ ↦ (φ x y - δ * ‖ρ ^ m • s‖ ^ 2 + epsJ) - φ (x + ρ ^ m • s) y)
      atTop (𝓝 ((φ x y + epsJ) - φ x y)) := hrhs.sub hlhs
  rw [add_sub_cancel_left] at hdiff_lim
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hdiff_lim.eventually (lt_mem_nhds heps))
  have hex : ∃ m : ℕ, P m := ⟨m₀, by dsimp only [P]; linarith [hm₀ m₀ le_rfl]⟩
  let m : ℕ := Nat.find hex
  refine ⟨ρ ^ m, ⟨m, rfl, Nat.find_spec hex, fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)⟩,
    pow_pos hρ₀ m, pow_le_one₀ hρ₀.le hρ₁.le⟩

end LineSearchDefs

end CoreDefs

section SublevelAndTrajectory

/-! ### 2. Sublevel compactness, trajectory invariance, and vanishing step increments -/

/-- In finite-dimensional real inner product spaces, any bounded sublevel set
`varProjSublevel φ r x₀ y₀ ε` is compact whenever `Function.uncurry φ` is continuous and `r` is
convex on `Set.univ`. -/
theorem isCompact_varProjSublevel {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {x₀ : E₁} {y₀ : E₂} {ε : ℝ}
    (hbdd : Bornology.IsBounded (varProjSublevel φ r x₀ y₀ ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r) :
    IsCompact (varProjSublevel φ r x₀ y₀ ε) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (hφ.add (hr.locallyLipschitz.continuous.comp continuous_snd)) continuous_const)
    hbdd

/-- **Trajectory invariance and telescoping decrease**: along any variable-projected trajectory with
nonmonotone Armijo steps and summable tolerances `∑' j, epsSeq j ≤ ε`, every step satisfies the
composite decrease bound, every iterate stays inside `varProjSublevel φ r (x 0) (y 0) ε`, and the
partial sums of `‖α j • s j‖ ^ 2` obey Zhou's telescoping estimate. -/
theorem varProj_iterate_mem_sublevelSet {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {x s : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    (∀ j, compositeObj φ r (x (j + 1)) (y (j + 1)) ≤
      compositeObj φ r (x j) (y j) - δ * ‖α j • s j‖ ^ 2 + epsSeq j) ∧
    (∀ j, (x j, y j) ∈ varProjSublevel φ r (x 0) (y 0) ε) ∧
    (∀ N, δ * ∑ j ∈ Finset.range N, ‖α j • s j‖ ^ 2 ≤
      compositeObj φ r (x 0) (y 0) - compositeObj φ r (x N) (y N) +
        ∑ j ∈ Finset.range N, epsSeq j) := by
  have hstep_dec : ∀ j, compositeObj φ r (x (j + 1)) (y (j + 1)) ≤
      compositeObj φ r (x j) (y j) - δ * ‖α j • s j‖ ^ 2 + epsSeq j := fun j ↦ by
    have hy_le : compositeObj φ r (x (j + 1)) (y (j + 1)) ≤ compositeObj φ r (x (j + 1)) (y j) :=
      hy j (Set.mem_univ (y j))
    have harm_j := (harm j).2
    rw [← hx j] at harm_j
    simp only [compositeObj_def] at hy_le ⊢; linarith
  have hsum_bound : ∀ N, δ * ∑ j ∈ Finset.range N, ‖α j • s j‖ ^ 2 ≤
      compositeObj φ r (x 0) (y 0) - compositeObj φ r (x N) (y N) +
        ∑ j ∈ Finset.range N, epsSeq j := fun N ↦ by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, δ * ‖α j • s j‖ ^ 2
        ≤ ∑ j ∈ Finset.range N,
            (compositeObj φ r (x j) (y j) - compositeObj φ r (x (j + 1)) (y (j + 1)) +
              epsSeq j) := Finset.sum_le_sum fun j _ ↦ by linarith [hstep_dec j]
      _ = (∑ j ∈ Finset.range N,
            (compositeObj φ r (x j) (y j) - compositeObj φ r (x (j + 1)) (y (j + 1)))) +
            ∑ j ∈ Finset.range N, epsSeq j := Finset.sum_add_distrib
      _ = compositeObj φ r (x 0) (y 0) - compositeObj φ r (x N) (y N) +
            ∑ j ∈ Finset.range N, epsSeq j := by
          rw [Finset.sum_range_sub' (fun j ↦ compositeObj φ r (x j) (y j)) N]
  have hmem : ∀ j, (x j, y j) ∈ varProjSublevel φ r (x 0) (y 0) ε := fun j ↦ by
    have hs := hsum_bound j
    have hquad_nn : 0 ≤ δ * ∑ k ∈ Finset.range j, ‖α k • s k‖ ^ 2 :=
      mul_nonneg hδ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have heps_part : ∑ k ∈ Finset.range j, epsSeq k ≤ ∑' k, epsSeq k :=
      heps_sum.sum_le_tsum (Finset.range j) fun k _ ↦ (heps_pos k).le
    rw [mem_varProjSublevel_iff]
    change φ (x j) (y j) + r (y j) ≤ φ (x 0) (y 0) + r (y 0) + ε
    simp only [compositeObj_def] at hs; linarith
  exact ⟨hstep_dec, hmem, hsum_bound⟩

private lemma summable_norm_step_smul_dir_sq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {x s : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Summable (fun j ↦ ‖α j • s j‖ ^ 2) := by
  have htraj := varProj_iterate_mem_sublevelSet hδ.le hx harm hy heps_pos heps_sum heps_le
  have hcomp := isCompact_varProjSublevel hbdd hφ hr
  obtain ⟨mLow, hmLow⟩ := (hcomp.image
    (hφ.add (hr.locallyLipschitz.continuous.comp continuous_snd))).bddBelow
  refine summable_of_sum_range_le
    (c := (compositeObj φ r (x 0) (y 0) - mLow + ∑' j, epsSeq j) / δ)
    (fun j ↦ sq_nonneg _) fun N ↦ ?_
  have hmN : mLow ≤ compositeObj φ r (x N) (y N) := hmLow ⟨(x N, y N), htraj.2.1 N, rfl⟩
  have heps_part : ∑ j ∈ Finset.range N, epsSeq j ≤ ∑' j, epsSeq j :=
    heps_sum.sum_le_tsum (Finset.range N) fun j _ ↦ (heps_pos j).le
  rw [le_div_iff₀' hδ]; linarith [htraj.2.2 N]

/-- Under sublevel boundedness, joint continuity of `φ`, convexity of `r`, and `δ > 0`, the step
increments `α j • s j` converge to `0`. -/
theorem tendsto_step_smul_dir_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {x s : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Tendsto (fun j ↦ α j • s j) atTop (𝓝 0) := by
  have hsq := (summable_norm_step_smul_dir_sq hδ hbdd hφ hr hx harm hy heps_pos heps_sum
    heps_le).tendsto_atTop_zero
  have hnorm : Tendsto (fun j ↦ ‖α j • s j‖) atTop (𝓝 0) := by
    have heq : (fun j ↦ ‖α j • s j‖) = fun j ↦ Real.sqrt (‖α j • s j‖ ^ 2) := by
      ext j; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [heq]; simpa using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- When `y (j + 1) = Z (x (j + 1))` and `Z` is Lipschitz on `Prod.fst '' N` with
`varProjSublevel φ r (x 0) (y 0) ε ⊆ N`, the auxiliary increments `y (j + 1) - y j` converge
to `0`. -/
theorem tendsto_aux_sub_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ} {Lz : ℝ≥0} (hδ : 0 < δ)
    (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ N) (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Tendsto (fun j ↦ y (j + 1) - y j) atTop (𝓝 0) := by
  have hmem := (varProj_iterate_mem_sublevelSet hδ.le hx harm hy_min heps_pos heps_sum heps_le).2.1
  have hstep := tendsto_step_smul_dir_zero hδ hbdd hφ hr hx harm hy_min heps_pos heps_sum heps_le
  have hbound : ∀ᶠ j in atTop, ‖y (j + 1) - y j‖ ≤ (Lz : ℝ) * ‖α j • s j‖ := by
    rw [eventually_atTop]
    refine ⟨1, fun j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hlip := hZ.dist_le_mul (x (k + 1 + 1))
      ⟨(x (k + 1 + 1), y (k + 1 + 1)), hsub (hmem (k + 1 + 1)), rfl⟩
      (x (k + 1)) ⟨(x (k + 1), y (k + 1)), hsub (hmem (k + 1)), rfl⟩
    rw [dist_eq_norm, dist_eq_norm, hx (k + 1), add_sub_cancel_left] at hlip
    simpa only [hy_eq, hx] using hlip
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hstep.norm.const_mul (Lz : ℝ))
      (Eventually.of_forall fun j ↦ norm_nonneg _) hbound)

end SublevelAndTrajectory

section ConvergenceTheory

/-! ### 3. Polak–Ribière parameter decay, direction boundedness, and global convergence -/

private noncomputable def natSeqRec (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 1
  | k + 1 => f (k + 1) (natSeqRec f k + 1)

private lemma natSeqRec_zero (f : ℕ → ℕ → ℕ) : natSeqRec f 0 = f 0 1 := rfl

private lemma natSeqRec_succ (f : ℕ → ℕ → ℕ) (k : ℕ) :
    natSeqRec f (k + 1) = f (k + 1) (natSeqRec f k + 1) := rfl

private lemma sublevel_compact_and_grad_bound {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ} {Lg : ℝ≥0}
    (hδ : 0 ≤ δ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ N)
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j))
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    IsCompact (varProjSublevel φ r (x 0) (y 0) ε) ∧
      (∀ j, (x j, y j) ∈ varProjSublevel φ r (x 0) (y 0) ε) ∧
      ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ j, ‖g j‖ ≤ Mg := by
  have hmem := (varProj_iterate_mem_sublevelSet hδ hx harm hy_min heps_pos heps_sum heps_le).2.1
  have hcomp := isCompact_varProjSublevel hbdd hφ hr
  obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn ⟨(x 0, y 0), hmem 0⟩
    (hgradLip.continuousOn.mono hsub).norm
  exact ⟨hcomp, hmem, ‖gradient (fun x' ↦ φ x' p₀.2) p₀.1‖, norm_nonneg _,
    fun j ↦ by rw [hg j]; exact hp₀ (hmem j)⟩

private lemma tendsto_polakRibiereBeta_zero_and_bdd_of_eventually {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε τ : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hτ : 0 < τ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ N) (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)) (hg_ev : ∃ j₀, ∀ j ≥ j₀, τ ≤ ‖g j‖)
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Tendsto (fun j ↦ polakRibiereBeta (g j) (g (j + 1))) atTop (𝓝 0) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, ‖s j‖ ≤ R) := by
  obtain ⟨_, hmem, Mg, _, hg_bdd⟩ := sublevel_compact_and_grad_bound hδ.le hbdd hφ hr hsub
    hgradLip hx harm hy_min hg heps_pos heps_sum heps_le
  have hstep := tendsto_step_smul_dir_zero hδ hbdd hφ hr hx harm hy_min heps_pos heps_sum heps_le
  have haux := tendsto_aux_sub_zero hδ hbdd hφ hr hsub hZ hx harm hy_min hy_eq heps_pos heps_sum
    heps_le
  have hg_diff : Tendsto (fun j ↦ ‖g (j + 1) - g j‖) atTop (𝓝 0) := by
    have hle : ∀ j, ‖g (j + 1) - g j‖ ≤ (Lg : ℝ) * max ‖α j • s j‖ ‖y (j + 1) - y j‖ := fun j ↦ by
      rw [hg (j + 1), hg j]
      have hlip := hgradLip.dist_le_mul (x (j + 1), y (j + 1)) (hsub (hmem (j + 1)))
        (x j, y j) (hsub (hmem j))
      dsimp only at hlip
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, hx j, add_sub_cancel_left] at hlip
      simpa only [hx j] using hlip
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hstep.norm.max haux.norm).const_mul (Lg : ℝ))
      (Eventually.of_forall fun j ↦ norm_nonneg _) (Eventually.of_forall hle)
  obtain ⟨j₀, hj₀⟩ := hg_ev
  have hbeta : Tendsto (fun j ↦ polakRibiereBeta (g j) (g (j + 1))) atTop (𝓝 0) := by
    have hbound : ∀ᶠ j in atTop,
        |polakRibiereBeta (g j) (g (j + 1))| ≤ (Mg / τ ^ 2) * ‖g (j + 1) - g j‖ := by
      rw [eventually_atTop]
      refine ⟨j₀, fun j hj ↦ ?_⟩
      rw [polakRibiereBeta_def, abs_div, abs_sq]
      have hcs : |⟪g (j + 1), g (j + 1) - g j⟫_ℝ| ≤ Mg * ‖g (j + 1) - g j‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hg_bdd (j + 1)) (norm_nonneg _))
      have hden : τ ^ 2 ≤ ‖g j‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (g j)]) (hj₀ j hj)
      calc |⟪g (j + 1), g (j + 1) - g j⟫_ℝ| / ‖g j‖ ^ 2
          ≤ (Mg * ‖g (j + 1) - g j‖) / τ ^ 2 :=
            div_le_div₀ (by positivity) hcs (sq_pos_of_pos hτ) hden
        _ = (Mg / τ ^ 2) * ‖g (j + 1) - g j‖ := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hg_diff.const_mul (Mg / τ ^ 2))
        (Eventually.of_forall fun j ↦ norm_nonneg _) hbound)
  have hbeta_abs : Tendsto (fun j ↦ |polakRibiereBeta (g j) (g (j + 1))|) atTop (𝓝 0) := by
    simpa using hbeta.abs
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp
    (hbeta_abs.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let sMax : ℝ := (Finset.range (j₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos j₁)⟩
    fun k ↦ ‖s k‖
  let R : ℝ := max 1 (max (2 * Mg) sMax)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2Mg : 2 * Mg ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hs_le : ∀ j, ‖s j‖ ≤ R := fun j ↦ by
    induction j with
    | zero =>
      exact (Finset.le_sup' (fun k ↦ ‖s k‖) (Finset.mem_range.mpr (Nat.succ_pos j₁))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    | succ k ih =>
      by_cases hk : k + 1 ≤ j₁
      · exact (Finset.le_sup' (fun i ↦ ‖s i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · rw [hs k]
        calc ‖-g (k + 1) + polakRibiereBeta (g k) (g (k + 1)) • s k‖
            ≤ ‖-g (k + 1)‖ + ‖polakRibiereBeta (g k) (g (k + 1)) • s k‖ := norm_add_le _ _
          _ = ‖g (k + 1)‖ + |polakRibiereBeta (g k) (g (k + 1))| * ‖s k‖ := by
              rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ Mg + (1 / 2 : ℝ) * R :=
              add_le_add (hg_bdd (k + 1))
                (mul_le_mul (hj₁ k (by omega)) ih (norm_nonneg _) (by norm_num))
          _ ≤ R := by linarith
  exact ⟨hbeta, ⟨R, hR_pos, hs_le⟩⟩

/-- When gradient norms stay uniformly bounded away from zero (`τ ≤ ‖g j‖`), the Polak–Ribière
parameter `polakRibiereBeta (g j) (g (j + 1))` converges to `0`. -/
theorem tendsto_polakRibiereBeta_zero_of_grad_norm_ge {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε τ : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hτ : 0 < τ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ N) (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)) (hg_ge : ∀ j, τ ≤ ‖g j‖)
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Tendsto (fun j ↦ polakRibiereBeta (g j) (g (j + 1))) atTop (𝓝 0) :=
  (tendsto_polakRibiereBeta_zero_and_bdd_of_eventually hδ hτ hbdd hφ hr hsub hZ hgradLip hx harm
    hy_min hy_eq hg ⟨0, fun j _ ↦ hg_ge j⟩ hs heps_pos heps_sum heps_le).1

/-- When gradient norms stay uniformly bounded away from zero (`τ ≤ ‖g j‖`), the Polak–Ribière
search directions `s j` remain uniformly bounded in norm (`∃ R > 0, ∀ j, ‖s j‖ ≤ R`). -/
theorem exists_norm_dir_le_of_grad_norm_ge {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε τ : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hτ : 0 < τ) (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ N) (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)) (hg_ge : ∀ j, τ ≤ ‖g j‖)
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, ‖s j‖ ≤ R :=
  (tendsto_polakRibiereBeta_zero_and_bdd_of_eventually hδ hτ hbdd hφ hr hsub hZ hgradLip hx harm
    hy_min hy_eq hg ⟨0, fun j _ ↦ hg_ge j⟩ hs heps_pos heps_sum heps_le).2

private lemma step_norm_ge_of_backtracking_descent {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [PseudoMetricSpace E₂] {φ : E₁ → E₂ → ℝ} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ τ Mg R r₀ : ℝ} {Lg : ℝ≥0}
    (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hτ : 0 < τ) (hMg : 0 < Mg) (hR : 0 < R) (hr₀ : 0 < r₀)
    (hdiff : ∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1)
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)) (heps_pos : ∀ j, 0 < epsSeq j)
    (hball_sub : ∀ j, ∀ z ∈ Metric.ball (x j) r₀, (z, y j) ∈ N) {j : ℕ}
    (hdesc : ⟪g j, s j⟫_ℝ ≤ -(τ ^ 2 / 2)) (hs_upper : ‖s j‖ ≤ R)
    (hs_lower : τ ^ 2 / (2 * Mg) ≤ ‖s j‖) (hstep_small : ‖α j • s j‖ < τ ^ 2 / (2 * Mg))
    (hdisp_small : ‖α j • s j‖ < ρ * r₀) :
    (ρ * (τ ^ 2 / 2) / ((δ + (Lg : ℝ) / 2) * R ^ 2)) * (τ ^ 2 / (2 * Mg)) < ‖α j • s j‖ := by
  have hα_lt : α j < 1 := by
    rcases eq_or_lt_of_le ((harm j).le_one hρ₀.le hρ₁.le) with h1 | hlt
    · have hs_lt : ‖s j‖ < τ ^ 2 / (2 * Mg) := by simpa [h1] using hstep_small
      linarith
    · exact hlt
  have hα_pos : 0 < α j := (harm j).pos hρ₀
  have hfail := (harm j).lt_of_lt_one hρ₀ hα_lt
  have hdisp_lt : ‖(α j / ρ) • s j‖ < r₀ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hα_pos hρ₀).le, div_mul_eq_mul_div,
      div_lt_iff₀ hρ₀, show α j * ‖s j‖ = ‖α j • s j‖ from by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le], mul_comm r₀ ρ]
    exact hdisp_small
  have htaylor := sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
    (convex_ball (x j) r₀) (fun z hz ↦ hdiff (z, y j) (hball_sub j z hz))
    (fun u hu v hv ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
        hgradLip.dist_le_mul (u, y j) (hball_sub j u hu) (v, y j) (hball_sub j v hv))
    (Metric.mem_ball_self hr₀) (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left, ← hg j] at htaylor
  set γ : ℝ := α j / ρ
  have hγ_pos : 0 < γ := div_pos hα_pos hρ₀
  have hnorm_γ : ‖γ • s j‖ ^ 2 = γ ^ 2 * ‖s j‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
  rw [inner_smul_right, hnorm_γ] at htaylor
  rw [hnorm_γ] at hfail
  have heps_j := heps_pos j
  have hcomb : -(δ * (γ ^ 2 * ‖s j‖ ^ 2)) <
      γ * ⟪g j, s j⟫_ℝ + ((Lg : ℝ) / 2) * (γ ^ 2 * ‖s j‖ ^ 2) := by linarith
  have hdiv_γ : -⟪g j, s j⟫_ℝ < (δ + (Lg : ℝ) / 2) * γ * ‖s j‖ ^ 2 :=
    lt_of_mul_lt_mul_left (by linarith) hγ_pos.le
  have hs_sq : ‖s j‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (s j)]) hs_upper
  have hγ_lower : τ ^ 2 / 2 < (δ + (Lg : ℝ) / 2) * γ * R ^ 2 :=
    lt_of_le_of_lt (by linarith)
      (hdiv_γ.trans_le (mul_le_mul_of_nonneg_left hs_sq (by positivity)))
  have hα_lower : ρ * (τ ^ 2 / 2) / ((δ + (Lg : ℝ) / 2) * R ^ 2) < α j := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hγ_lower hρ₀
    have hαγ : ρ * γ = α j := mul_div_cancel₀ _ hρ₀.ne'
    calc ρ * (τ ^ 2 / 2) < ρ * ((δ + (Lg : ℝ) / 2) * γ * R ^ 2) := hmul
      _ = (ρ * γ) * ((δ + (Lg : ℝ) / 2) * R ^ 2) := by ring
      _ = α j * ((δ + (Lg : ℝ) / 2) * R ^ 2) := by rw [hαγ]
  rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
  exact mul_lt_mul_of_pos_of_nonneg' hα_lower hs_lower (by positivity) hα_pos.le

/-- **Global convergence of variable-projected Polak–Ribière CG (liminf stationarity)**: when
`varProjSublevel φ r (x 0) (y 0) ε ⊆ interior N`, the partial gradient `∇_x φ` is Lipschitz on `N`,
`Z` is Lipschitz on `Prod.fst '' N`, and step sizes satisfy `IsBacktrackingNonmonotoneArmijo`,
the gradient norm sequence satisfies `Filter.liminf (fun j ↦ ‖g j‖) atTop = 0`. -/
theorem liminf_grad_norm_eq_zero_of_varProjPR {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ interior N)
    (hdiff : ∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1)
    (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j))
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    Filter.liminf (fun j ↦ ‖g j‖) atTop = 0 := by
  have harm' : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j) :=
    fun j ↦ (harm j).isNonmonotoneArmijoStep
  have hsubN := hsub.trans interior_subset
  obtain ⟨hcomp, hmem, Mg, hMg_nn, hg_bdd⟩ := sublevel_compact_and_grad_bound hδ.le hbdd hφ hr
    hsubN hgradLip hx harm' hy_min hg heps_pos heps_sum heps_le
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) (fun j : ℕ ↦ ‖g j‖) :=
    ⟨Mg, show ∀ᶠ j : ℕ in atTop, ‖g j‖ ≤ Mg from Eventually.of_forall hg_bdd⟩
  have hL_nn : 0 ≤ Filter.liminf (fun j : ℕ ↦ ‖g j‖) atTop :=
    le_liminf_of_le hbdd_le.isCoboundedUnder_ge (Eventually.of_forall fun j ↦ norm_nonneg (g j))
  by_contra hne
  have hL_pos : 0 < Filter.liminf (fun j : ℕ ↦ ‖g j‖) atTop := lt_of_le_of_ne hL_nn (Ne.symm hne)
  set τ : ℝ := Filter.liminf (fun j : ℕ ↦ ‖g j‖) atTop / 2
  have hτ : 0 < τ := half_pos hL_pos
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun j : ℕ ↦ ‖g j‖) :=
    ⟨0, show ∀ᶠ j : ℕ in atTop, 0 ≤ ‖g j‖ from Eventually.of_forall fun j ↦ norm_nonneg (g j)⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf (half_lt_self hL_pos) hbdd_ge)
  obtain ⟨hbeta, ⟨R, hR_pos, hs_le⟩⟩ := tendsto_polakRibiereBeta_zero_and_bdd_of_eventually hδ hτ
    hbdd hφ hr hsubN hZ hgradLip hx harm' hy_min hy_eq hg ⟨j₀, fun j hj ↦ (hj₀ j hj).le⟩
    hs heps_pos heps_sum heps_le
  have hMg_pos : 0 < Mg := lt_of_lt_of_le hτ ((hj₀ j₀ le_rfl).le.trans (hg_bdd j₀))
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp
    ((by simpa using hbeta.abs.mul_const (Mg * R) :
      Tendsto (fun j ↦ |polakRibiereBeta (g j) (g (j + 1))| * (Mg * R)) atTop (𝓝 0)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < τ ^ 2 / 2)))
  let jMax : ℕ := max j₀ (j₁ + 1)
  have hdesc : ∀ j ≥ jMax, ⟪g j, s j⟫_ℝ ≤ -(τ ^ 2 / 2) := fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [hs k, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, inner_smul_right]
    have hg_sq : τ ^ 2 ≤ ‖g (k + 1)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g (k + 1))]) (hj₀ (k + 1) (by omega)).le
    have hcross : polakRibiereBeta (g k) (g (k + 1)) * ⟪g (k + 1), s k⟫_ℝ ≤ τ ^ 2 / 2 := by
      have h1 : polakRibiereBeta (g k) (g (k + 1)) * ⟪g (k + 1), s k⟫_ℝ ≤
          |polakRibiereBeta (g k) (g (k + 1))| * |⟪g (k + 1), s k⟫_ℝ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |⟪g (k + 1), s k⟫_ℝ| ≤ Mg * R := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hg_bdd (k + 1)) (hs_le k) (norm_nonneg _) hMg_nn)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (hj₁ k (by omega)))
    linarith
  have hs_lower : ∀ j ≥ jMax, τ ^ 2 / (2 * Mg) ≤ ‖s j‖ := fun j hj ↦ by
    have hd := hdesc j hj
    have hcs : τ ^ 2 / 2 ≤ Mg * ‖s j‖ := calc
      τ ^ 2 / 2 ≤ -⟪g j, s j⟫_ℝ := by linarith
      _ ≤ |⟪g j, s j⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g j‖ * ‖s j‖ := abs_real_inner_le_norm _ _
      _ ≤ Mg * ‖s j‖ := mul_le_mul_of_nonneg_right (hg_bdd j) (norm_nonneg _)
    rw [div_le_iff₀' (by positivity)]; linarith
  have hstep := tendsto_step_smul_dir_zero hδ hbdd hφ hr hx harm' hy_min heps_pos heps_sum heps_le
  obtain ⟨r₀, hr₀, hthick⟩ := hcomp.exists_thickening_subset_open isOpen_interior hsub
  have hball_sub : ∀ j, ∀ z ∈ Metric.ball (x j) r₀, (z, y j) ∈ N := fun j z hz ↦ by
    have hdist : dist (z, y j) (x j, y j) < r₀ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hz) hr₀
    exact hthick.trans interior_subset (Metric.ball_subset_thickening (hmem j) r₀ hdist)
  have hlim_lt : ∀ ε' > 0, ∀ᶠ j in atTop, ‖α j • s j‖ < ε' := fun ε' hε' ↦
    (Metric.tendsto_nhds.mp hstep ε' hε').mono fun j hj ↦ by rwa [dist_zero_right] at hj
  obtain ⟨j₂, hj₂⟩ := eventually_atTop.mp
    ((hlim_lt _ (by positivity : (0 : ℝ) < τ ^ 2 / (2 * Mg))).and
      ((hlim_lt _ (mul_pos hρ₀ hr₀)).and (hlim_lt _
        (by positivity : (0 : ℝ) <
          (ρ * (τ ^ 2 / 2) / ((δ + (Lg : ℝ) / 2) * R ^ 2)) * (τ ^ 2 / (2 * Mg))))))
  let jStar : ℕ := max jMax j₂
  have hlow := step_norm_ge_of_backtracking_descent hδ hρ₀ hρ₁ hτ hMg_pos hR_pos hr₀ hdiff
    hgradLip harm hg heps_pos hball_sub (hdesc jStar (le_max_left _ _)) (hs_le jStar)
    (hs_lower jStar (le_max_left _ _)) (hj₂ jStar (le_max_right _ _)).1
    (hj₂ jStar (le_max_right _ _)).2.1
  linarith [(hj₂ jStar (le_max_right _ _)).2.2]

/-- **Existence of convergent stationary subsequence**: under the hypotheses of
`liminf_grad_norm_eq_zero_of_varProjPR`, there exist a strictly monotone subsequence `sub : ℕ → ℕ`
and a limit pair `(xHat, yHat) ∈ varProjSublevel φ r (x 0) (y 0) ε` such that
`(x (sub k), y (sub k)) → (xHat, yHat)` and `IsVarProjStationary φ r xHat yHat`. -/
theorem exists_subseq_tendsto_isVarProjStationary {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ interior N)
    (hdiff : ∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1)
    (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j))
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    ∃ (sub : ℕ → ℕ) (xHat : E₁) (yHat : E₂),
      StrictMono sub ∧
      (xHat, yHat) ∈ varProjSublevel φ r (x 0) (y 0) ε ∧
      Tendsto (fun k ↦ (x (sub k), y (sub k))) atTop (𝓝 (xHat, yHat)) ∧
      IsVarProjStationary φ r xHat yHat := by
  classical
  have harm' : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j) :=
    fun j ↦ (harm j).isNonmonotoneArmijoStep
  have hsubN := hsub.trans interior_subset
  obtain ⟨hcomp, hmem, Mg, _, hg_bdd⟩ := sublevel_compact_and_grad_bound hδ.le hbdd hφ hr
    hsubN hgradLip hx harm' hy_min hg heps_pos heps_sum heps_le
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) (fun j : ℕ ↦ ‖g j‖) :=
    ⟨Mg, show ∀ᶠ j : ℕ in atTop, ‖g j‖ ≤ Mg from Eventually.of_forall hg_bdd⟩
  have hliminf := liminf_grad_norm_eq_zero_of_varProjPR hδ hρ₀ hρ₁ hbdd hφ hr hsub hdiff hZ
    hgradLip hx harm hy_min hy_eq hg hs heps_pos heps_sum heps_le
  have hfreq : ∀ k M : ℕ, ∃ j ≥ M, ‖g j‖ < 1 / ((k : ℝ) + 1) := fun k M ↦
    frequently_atTop.mp (frequently_lt_of_liminf_lt hbdd_le.isCoboundedUnder_ge
      (by rw [hliminf]; positivity)) M
  let chooseIdx : ℕ → ℕ → ℕ := fun k M ↦ Nat.find (hfreq k M)
  let sub₁ : ℕ → ℕ := natSeqRec chooseIdx
  have hsub₁_zero : sub₁ 0 = chooseIdx 0 1 := rfl
  have hsub₁_succ : ∀ k, sub₁ (k + 1) = chooseIdx (k + 1) (sub₁ k + 1) := fun _ ↦ rfl
  have hsub₁_ge_one : ∀ k : ℕ, 1 ≤ sub₁ k := fun k ↦ by
    induction k with
    | zero => rw [hsub₁_zero]; exact (Nat.find_spec (hfreq 0 1)).1
    | succ k ih =>
      rw [hsub₁_succ]
      exact le_trans (by omega) (Nat.find_spec (hfreq (k + 1) (sub₁ k + 1))).1
  have hsub₁_mono : StrictMono sub₁ := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hsub₁_succ]
    exact Nat.lt_of_succ_le (Nat.find_spec (hfreq (k + 1) (sub₁ k + 1))).1
  have hsub₁_bound : ∀ k : ℕ, ‖g (sub₁ k)‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => rw [hsub₁_zero]; dsimp only [chooseIdx]; simpa using (Nat.find_spec (hfreq 0 1)).2
    | succ k =>
      rw [hsub₁_succ]; dsimp only [chooseIdx]
      simpa using (Nat.find_spec (hfreq (k + 1) (sub₁ k + 1))).2
  have hg_sub₁ : Tendsto (fun k ↦ ‖g (sub₁ k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ (hsub₁_bound k).le)
  obtain ⟨pHat, hpHat_mem, ψ, hψ_mono, hpHat_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ hmem (sub₁ k))
  let sub : ℕ → ℕ := sub₁ ∘ ψ
  have hgrad_lim : Tendsto
      (fun k ↦ gradient (fun x' ↦ φ x' (y (sub k))) (x (sub k))) atTop
      (𝓝 (gradient (fun x' ↦ φ x' pHat.2) pHat.1)) :=
    (hgradLip.continuousOn.continuousWithinAt (hsubN hpHat_mem)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpHat_lim
        (Eventually.of_forall fun k ↦ hsubN (hmem (sub k))))
  have hgrad_norm_lim : Tendsto (fun k ↦ ‖g (sub k)‖) atTop
      (𝓝 ‖gradient (fun x' ↦ φ x' pHat.2) pHat.1‖) := by
    have heq : (fun k ↦ ‖g (sub k)‖) =
        fun k ↦ ‖gradient (fun x' ↦ φ x' (y (sub k))) (x (sub k))‖ := by
      ext k; rw [hg (sub k)]
    rw [heq]; exact hgrad_lim.norm
  have hgrad_zero : gradient (fun x' ↦ φ x' pHat.2) pHat.1 = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hgrad_norm_lim (hg_sub₁.comp hψ_mono.tendsto_atTop))
  have hy_stat : IsMinOn (fun y' ↦ compositeObj φ r pHat.1 y') Set.univ pHat.2 := by
    intro y' _
    have hr_cont : Continuous r := hr.locallyLipschitz.continuous
    have hlhs_lim : Tendsto (fun k ↦ compositeObj φ r (x (sub k)) (y (sub k))) atTop
        (𝓝 (compositeObj φ r pHat.1 pHat.2)) :=
      (hφ.continuousAt.tendsto.comp hpHat_lim).add
        (hr_cont.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hpHat_lim))
    have hx_lim : Tendsto (fun k ↦ (x (sub k), y')) atTop (𝓝 (pHat.1, y')) := by
      rw [nhds_prod_eq]
      exact (continuous_fst.continuousAt.tendsto.comp hpHat_lim).prodMk
        (tendsto_const_nhds (x := y'))
    have hrhs_lim : Tendsto (fun k ↦ compositeObj φ r (x (sub k)) y') atTop
        (𝓝 (compositeObj φ r pHat.1 y')) :=
      (hφ.continuousAt.tendsto.comp hx_lim).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hsub₁_ge_one (ψ k)))
    change compositeObj φ r (x (sub₁ (ψ k))) (y (sub₁ (ψ k))) ≤ compositeObj φ r (x (sub₁ (ψ k))) y'
    rw [hm]; exact hy_min m (Set.mem_univ y')
  exact ⟨sub, pHat.1, pHat.2, hsub₁_mono.comp hψ_mono, hpHat_mem, hpHat_lim, ⟨hgrad_zero, hy_stat⟩⟩

end ConvergenceTheory

section ConvexGlobalOptimality

/-! ### 4. Global optimality under convexity and unique full-sequence convergence -/

/-- **Global optimality of variable-projection stationary points under joint convexity**: if
`Function.uncurry φ` is convex on `Set.univ`, `r` is convex on `Set.univ`,
`x' ↦ φ x' yHat` is differentiable at `xHat`, and `IsVarProjStationary φ r xHat yHat`, then
`(xHat, yHat)` is a global minimizer of `(x, y) ↦ compositeObj φ r x y`. -/
theorem isMinOn_of_isVarProjStationary {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {xHat : E₁} {yHat : E₂}
    (hφ : ConvexOn ℝ Set.univ (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hdiff : DifferentiableAt ℝ (fun x' ↦ φ x' yHat) xHat)
    (hstat : IsVarProjStationary φ r xHat yHat) :
    IsMinOn (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) Set.univ (xHat, yHat) := by
  rintro ⟨x, y⟩ _
  set Δx : E₁ := x - xHat
  set Δy : E₂ := y - yHat
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ (xHat + t • (-Δx)) yHat)
      ⟪gradient (fun x' ↦ φ x' yHat) xHat, -Δx⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_line_eq_inner_gradient (x := xHat) (d := -Δx) (t := 0) (by simpa using hdiff)
  rw [hstat.1, inner_zero_left] at hderiv
  have hslope : Tendsto
      (fun u : ℝ ↦ compositeObj φ r x y +
        u⁻¹ • (φ (xHat + (0 + u) • (-Δx)) yHat - φ (xHat + (0 : ℝ) • (-Δx)) yHat))
      (𝓝[>] 0) (𝓝 (compositeObj φ r x y)) := by
    simpa using tendsto_const_nhds.add hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
  let α : ℝ := u / (1 / 2 + u)
  let β : ℝ := (1 / 2 : ℝ) / (1 / 2 + u)
  have hden : 0 < 1 / 2 + u := by linarith
  have hα_pos : 0 < α := div_pos hu hden
  have hβ_pos : 0 < β := div_pos (by norm_num) hden
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp; ring
  have hmid : (xHat + (1 / 2 : ℝ) • Δx, yHat + (1 / 2 : ℝ) • Δy) =
      (1 / 2 : ℝ) • (xHat, yHat) + (1 / 2 : ℝ) • (x, y) := by
    ext <;> dsimp only [Δx, Δy] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_sub] <;> module
  have hcomb_pt : (xHat, yHat + (α / 2) • Δy) =
      α • (xHat + (1 / 2 : ℝ) • Δx, yHat + (1 / 2 : ℝ) • Δy) +
        β • (xHat - u • Δx, yHat) := by
    have h1 : α * (1 / 2 : ℝ) - β * u = 0 := by dsimp only [α, β]; field_simp; ring
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_sub, smul_smul]
      calc xHat = (α + β) • xHat + (α * (1 / 2 : ℝ) - β * u) • Δx := by
            rw [hαβ, h1, one_smul, zero_smul, add_zero]
        _ = α • xHat + (α * (1 / 2 : ℝ)) • Δx + (β • xHat - (β * u) • Δx) := by module
    · simp only [Prod.snd_add, Prod.smul_snd, smul_add, smul_smul]
      calc yHat + (α / 2) • Δy
          = (α + β) • yHat + (α * (1 / 2 : ℝ)) • Δy := by rw [hαβ, one_smul, mul_one_div]
        _ = α • yHat + (α * (1 / 2 : ℝ)) • Δy + β • yHat := by module
  have hφ_mid : φ (xHat + (1 / 2 : ℝ) • Δx) (yHat + (1 / 2 : ℝ) • Δy) ≤
      (1 / 2 : ℝ) * φ xHat yHat + (1 / 2 : ℝ) * φ x y := by
    simpa only [Function.uncurry_apply_pair, ← hmid, smul_eq_mul] using
      hφ.2 (Set.mem_univ (xHat, yHat)) (Set.mem_univ (x, y))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hφ_comb : φ xHat (yHat + (α / 2) • Δy) ≤
      α * φ (xHat + (1 / 2 : ℝ) • Δx) (yHat + (1 / 2 : ℝ) • Δy) +
        β * φ (xHat - u • Δx) yHat := by
    simpa only [Function.uncurry_apply_pair, ← hcomb_pt, smul_eq_mul] using
      hφ.2 (Set.mem_univ (xHat + (1 / 2 : ℝ) • Δx, yHat + (1 / 2 : ℝ) • Δy))
        (Set.mem_univ (xHat - u • Δx, yHat)) hα_pos.le hβ_pos.le hαβ
  have hr_comb : r (yHat + (α / 2) • Δy) ≤ (1 - α / 2) * r yHat + (α / 2) * r y := by
    rw [show yHat + (α / 2) • Δy = (1 - α / 2) • yHat + (α / 2) • y from by
      dsimp only [Δy]; module]
    exact hr.2 (Set.mem_univ yHat) (Set.mem_univ y) (by linarith) (by linarith) (by ring)
  have hy_min : compositeObj φ r xHat yHat ≤ compositeObj φ r xHat (yHat + (α / 2) • Δy) :=
    hstat.2 (Set.mem_univ (yHat + (α / 2) • Δy))
  have hφ_mid' : α * φ (xHat + (1 / 2 : ℝ) • Δx) (yHat + (1 / 2 : ℝ) • Δy) ≤
      (α / 2) * φ xHat yHat + (α / 2) * φ x y := by
    calc α * φ (xHat + (1 / 2 : ℝ) • Δx) (yHat + (1 / 2 : ℝ) • Δy)
        ≤ α * ((1 / 2 : ℝ) * φ xHat yHat + (1 / 2 : ℝ) * φ x y) :=
          mul_le_mul_of_nonneg_left hφ_mid hα_pos.le
      _ = (α / 2) * φ xHat yHat + (α / 2) * φ x y := by ring
  have hφ_coef : (1 - α / 2) * φ xHat yHat = (α / 2) * φ xHat yHat + β * φ xHat yHat := by
    rw [← hαβ]; ring
  have hr_coef : (1 - α / 2) * r yHat = r yHat - (α / 2) * r yHat := by ring
  have hmul_ineq : (α / 2) * compositeObj φ r xHat yHat ≤
      (α / 2) * compositeObj φ r x y + β * (φ (xHat - u • Δx) yHat - φ xHat yHat) := by
    simp only [compositeObj_def] at hy_min ⊢
    have h1 : (1 - α / 2) * φ xHat yHat = φ xHat yHat - (α / 2) * φ xHat yHat := by ring
    have h2 : (α / 2) * (φ xHat yHat + r yHat) = (α / 2) * φ xHat yHat + (α / 2) * r yHat := by
      ring
    have h3 : (α / 2) * (φ x y + r y) = (α / 2) * φ x y + (α / 2) * r y := by ring
    have h4 : β * (φ (xHat - u • Δx) yHat - φ xHat yHat) =
        β * φ (xHat - u • Δx) yHat - β * φ xHat yHat := by ring
    linarith
  have hα2 : 0 < α / 2 := half_pos hα_pos
  have hdiv_ineq : compositeObj φ r xHat yHat ≤ compositeObj φ r x y +
      (β / (α / 2)) * (φ (xHat - u • Δx) yHat - φ xHat yHat) := by
    refine (mul_le_mul_iff_left₀ hα2).mp ?_
    calc compositeObj φ r xHat yHat * (α / 2)
        = (α / 2) * compositeObj φ r xHat yHat := by ring
      _ ≤ (α / 2) * compositeObj φ r x y + β * (φ (xHat - u • Δx) yHat - φ xHat yHat) :=
          hmul_ineq
      _ = (compositeObj φ r x y +
            (β / (α / 2)) * (φ (xHat - u • Δx) yHat - φ xHat yHat)) * (α / 2) := by
          field_simp [hα2.ne']
  have hratio : β / (α / 2) = u⁻¹ := by dsimp only [α, β]; field_simp
  have hslope_eq : u⁻¹ • (φ (xHat + (0 + u) • (-Δx)) yHat - φ (xHat + (0 : ℝ) • (-Δx)) yHat) =
      (β / (α / 2)) * (φ (xHat - u • Δx) yHat - φ xHat yHat) := by
    rw [zero_add, zero_smul, add_zero, smul_neg, ← sub_eq_add_neg, smul_eq_mul, hratio]
  rwa [hslope_eq]

private lemma strictConvexOn_compositeObj {E₁ E₂ : Type*}
    [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r) :
    StrictConvexOn ℝ Set.univ (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ hp a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 (Set.mem_univ p₁) (Set.mem_univ p₂) hp ha hb hab
  have h2 := hr.2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) ha.le hb.le hab
  dsimp only [Function.uncurry] at h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, compositeObj_def,
    smul_eq_mul] at h1 h2 ⊢
  linarith

/-- **Unique global minimizer and full-sequence convergence under strict convexity**: when
`Function.uncurry φ` is strictly convex on `Set.univ` and `r` is convex on `Set.univ`, there exists
a unique global minimizer `(xHat, yHat)` of `compositeObj φ r` (which is variable-projection
stationary), and the entire iterate sequence `(x j, y j)` converges to `(xHat, yHat)`. -/
theorem tendsto_unique_min_of_strictConvex {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {N : Set (E₁ × E₂)}
    {x s g : ℕ → E₁} {y : ℕ → E₂} {α epsSeq : ℕ → ℝ} {δ ρ ε : ℝ} {Lz Lg : ℝ≥0}
    (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) ε))
    (hφ : StrictConvexOn ℝ Set.univ (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (hsub : varProjSublevel φ r (x 0) (y 0) ε ⊆ interior N)
    (hdiff : ∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1)
    (hZ : LipschitzOnWith Lz Z (Prod.fst '' N))
    (hgradLip : LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N)
    (hx : ∀ j, x (j + 1) = x j + α j • s j)
    (harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j))
    (hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)))
    (hy_eq : ∀ j, y (j + 1) = Z (x (j + 1)))
    (hg : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j))
    (hs : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j)
    (heps_pos : ∀ j, 0 < epsSeq j) (heps_sum : Summable epsSeq) (heps_le : ∑' j, epsSeq j ≤ ε) :
    ∃ (xHat : E₁) (yHat : E₂),
      IsVarProjStationary φ r xHat yHat ∧
      IsMinOn (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) Set.univ (xHat, yHat) ∧
      (∀ x' y', IsMinOn (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) Set.univ (x', y') →
        x' = xHat ∧ y' = yHat) ∧
      Tendsto (fun j ↦ (x j, y j)) atTop (𝓝 (xHat, yHat)) := by
  have hφ_cont : Continuous (Function.uncurry φ) := hφ.convexOn.locallyLipschitz.continuous
  obtain ⟨sub, xHat, yHat, hsub_mono, hpHat_mem, hpHat_lim, hstat⟩ :=
    exists_subseq_tendsto_isVarProjStationary hδ hρ₀ hρ₁ hbdd hφ_cont hr hsub hdiff hZ hgradLip
      hx harm hy_min hy_eq hg hs heps_pos heps_sum heps_le
  have hmin := isMinOn_of_isVarProjStationary hφ.convexOn hr
    (hdiff (xHat, yHat) (hsub.trans interior_subset hpHat_mem)) hstat
  have hsc := strictConvexOn_compositeObj hφ hr
  have hlt_of_ne : ∀ p : E₁ × E₂, p ≠ (xHat, yHat) →
      compositeObj φ r xHat yHat < compositeObj φ r p.1 p.2 := by
    intro p hp
    by_contra hle
    push Not at hle
    have hmid_lt := hsc.2 (Set.mem_univ (xHat, yHat)) (Set.mem_univ p) hp.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_min : compositeObj φ r xHat yHat ≤
        compositeObj φ r ((1 / 2 : ℝ) • (xHat, yHat) + (1 / 2 : ℝ) • p).1
          ((1 / 2 : ℝ) • (xHat, yHat) + (1 / 2 : ℝ) • p).2 :=
      hmin (Set.mem_univ ((1 / 2 : ℝ) • (xHat, yHat) + (1 / 2 : ℝ) • p))
    simp only [smul_eq_mul] at hmid_lt; linarith
  have huniq : ∀ x' y', IsMinOn (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) Set.univ (x', y') →
      x' = xHat ∧ y' = yHat := fun x' y' hmin' ↦ by
    by_contra hne
    have h2 : compositeObj φ r x' y' ≤ compositeObj φ r xHat yHat :=
      hmin' (Set.mem_univ (xHat, yHat))
    linarith [hlt_of_ne (x', y') (fun h ↦ hne (Prod.ext_iff.mp h))]
  have harm' : ∀ j, IsNonmonotoneArmijoStep φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j) :=
    fun j ↦ (harm j).isNonmonotoneArmijoStep
  have htraj := varProj_iterate_mem_sublevelSet hδ.le hx harm' hy_min heps_pos heps_sum heps_le
  have hcomp_obj : Continuous (fun p : E₁ × E₂ ↦ compositeObj φ r p.1 p.2) :=
    hφ_cont.add (hr.locallyLipschitz.continuous.comp continuous_snd)
  have hobj_sub := hcomp_obj.continuousAt.tendsto.comp hpHat_lim
  have hobj_all : Tendsto (fun j ↦ compositeObj φ r (x j) (y j)) atTop
      (𝓝 (compositeObj φ r xHat yHat)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have htail : Tendsto (fun m : ℕ ↦ (∑' i, epsSeq i) - ∑ i ∈ Finset.range m, epsSeq i)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' i, epsSeq i)).sub heps_sum.tendsto_sum_tsum_nat
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (half_pos hη)))
    obtain ⟨k, hkN, hk_obj⟩ :=
      ((hsub_mono.tendsto_atTop.eventually (eventually_ge_atTop N₁)).and
        (hobj_sub.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hη))))).exists
    dsimp only [Function.comp_apply] at hk_obj
    rw [eventually_atTop]
    refine ⟨sub k, fun j hj ↦ ?_⟩
    have hlow : compositeObj φ r xHat yHat ≤ compositeObj φ r (x j) (y j) :=
      hmin (Set.mem_univ (x j, y j))
    have htele : compositeObj φ r (x j) (y j) - compositeObj φ r (x (sub k)) (y (sub k)) ≤
        ∑ i ∈ Finset.Ico (sub k) j, epsSeq i := by
      have hsum : ∑ i ∈ Finset.Ico (sub k) j,
          (compositeObj φ r (x (i + 1)) (y (i + 1)) - compositeObj φ r (x i) (y i)) ≤
          ∑ i ∈ Finset.Ico (sub k) j, epsSeq i :=
        Finset.sum_le_sum fun i _ ↦ by
          have : 0 ≤ δ * ‖α i • s i‖ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
          linarith [htraj.1 i]
      rwa [Finset.sum_Ico_eq_sub _ hj,
        Finset.sum_range_sub (fun i ↦ compositeObj φ r (x i) (y i)) j,
        Finset.sum_range_sub (fun i ↦ compositeObj φ r (x i) (y i)) (sub k),
        sub_sub_sub_cancel_right] at hsum
    have hico_le : ∑ i ∈ Finset.Ico (sub k) j, epsSeq i ≤
        (∑' i, epsSeq i) - ∑ i ∈ Finset.range (sub k), epsSeq i := by
      rw [Finset.sum_Ico_eq_sub _ hj]
      linarith [heps_sum.sum_le_tsum (Finset.range j) fun i _ ↦ (heps_pos i).le]
    have htail_k := hN₁ (sub k) hkN
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hcomp_sub := isCompact_varProjSublevel hbdd hφ_cont hr
  have hseq_lim : Tendsto (fun j ↦ (x j, y j)) atTop (𝓝 (xHat, yHat)) := by
    rw [tendsto_nhds]
    intro U hU hpU
    by_contra hnot
    have hfreq_not : ∃ᶠ j in atTop, (x j, y j) ∈ varProjSublevel φ r (x 0) (y 0) ε \ U :=
      (Filter.not_eventually.mp hnot).mono fun j hj ↦ ⟨htraj.2.1 j, hj⟩
    obtain ⟨pStar, hpStar_mem, ψ, hψ_mono, hpStar_lim⟩ :=
      (hcomp_sub.diff hU).tendsto_subseq' hfreq_not
    have heq_val : compositeObj φ r pStar.1 pStar.2 = compositeObj φ r xHat yHat :=
      tendsto_nhds_unique (hcomp_obj.continuousAt.tendsto.comp hpStar_lim)
        (hobj_all.comp hψ_mono.tendsto_atTop)
    linarith [hlt_of_ne pStar (fun h ↦ hpStar_mem.2 (h ▸ hpU))]
  exact ⟨xHat, yHat, hstat, hmin, huniq, hseq_lim⟩

end ConvexGlobalOptimality

section Witnesses

/-! ### 5. Positive non-vacuity witness and negative unbounded-sublevel witness -/

private lemma hasGradientAt_quad_slice (x y : ℝ) :
    HasGradientAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x' ^ 2 + (1 / 2 : ℝ) * y ^ 2) x x := by
  have hd : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * x' ^ 2 + (1 / 2 : ℝ) * y ^ 2) x x := by
    simpa using ((hasDerivAt_const x (1 / 2 : ℝ)).mul (hasDerivAt_pow 2 x)).add_const
      ((1 / 2 : ℝ) * y ^ 2)
  exact hd.hasGradientAt'

/-- **Positive strictly convex witness on `ℝ × ℝ`**: for `φ x y = (1 / 2) * x ^ 2 + (1 / 2) * y ^ 2`
and `r y = 0` starting from `(x 0, y 0) = (1, 1)`, the variable-projected Polak–Ribière trajectory
with `α j = 1`, `δ = 1 / 4`, `ρ = 1 / 2`, and `epsSeq j = (1 / 2) ^ (j + 1)` satisfies every
hypothesis of `tendsto_unique_min_of_strictConvex` and converges to the unique global minimizer
`(0, 0)`. -/
theorem varProjPR_quadratic_witness :
    let φ : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2
    let r : ℝ → ℝ := fun _ ↦ 0
    let x : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    let y : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    let g : ℕ → ℝ := fun j ↦ gradient (fun x' ↦ φ x' (y j)) (x j)
    let s : ℕ → ℝ := fun j ↦ if j = 0 then -1 else 0
    let α : ℕ → ℝ := fun _ ↦ 1
    let epsSeq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
    Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) 1) ∧
      StrictConvexOn ℝ Set.univ (Function.uncurry φ) ∧ ConvexOn ℝ Set.univ r ∧
      (∀ j, x (j + 1) = x j + α j • s j) ∧
      (∀ j, IsBacktrackingNonmonotoneArmijo φ (1 / 4) (1 / 2) (epsSeq j) (x j) (s j) (y j)
        (α j)) ∧
      (∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1))) ∧
      (∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j) ∧
      Summable epsSeq ∧ ∑' j, epsSeq j ≤ 1 ∧ IsVarProjStationary φ r 0 0 ∧
      Tendsto (fun j ↦ (x j, y j)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
  dsimp only
  let φ : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2
  let r : ℝ → ℝ := fun _ ↦ 0
  let Z : ℝ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  let y : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  let g : ℕ → ℝ := fun j ↦ gradient (fun x' ↦ φ x' (y j)) (x j)
  let s : ℕ → ℝ := fun j ↦ if j = 0 then -1 else 0
  let α : ℕ → ℝ := fun _ ↦ 1
  let epsSeq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hgrad : ∀ u v : ℝ, gradient (fun x' ↦ φ x' v) u = u :=
    fun u v ↦ (hasGradientAt_quad_slice u v).gradient
  have hbdd : Bornology.IsBounded (varProjSublevel φ r (x 0) (y 0) 1) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨2, fun p hp ↦ ?_⟩
    rw [mem_varProjSublevel_iff] at hp
    change φ p.1 p.2 + r p.2 ≤ φ 1 1 + r 1 + 1 at hp
    have hsq1 : p.1 ^ 2 ≤ (2 : ℝ) ^ 2 := by dsimp [φ, r] at hp; nlinarith [sq_nonneg p.2]
    have hsq2 : p.2 ^ 2 ≤ (2 : ℝ) ^ 2 := by dsimp [φ, r] at hp; nlinarith [sq_nonneg p.1]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by norm_num)))
      (abs_le.mpr (abs_le_of_sq_le_sq' hsq2 (by norm_num)))
  have hφ_sc : StrictConvexOn ℝ Set.univ (Function.uncurry φ) := by
    refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
    have hdiff_pos : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
      by_cases h1 : p.1 = q.1
      · have : 0 < (p.2 - q.2) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hpq (Prod.ext h1 h))
        linarith [sq_nonneg (p.1 - q.1)]
      · have : 0 < (p.1 - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        linarith [sq_nonneg (p.2 - q.2)]
    have ha1 : 1 - a = b := by linarith
    have hb1 : 1 - b = a := by linarith
    have hid : a * ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2) +
        b * ((1 / 2 : ℝ) * q.1 ^ 2 + (1 / 2 : ℝ) * q.2 ^ 2) -
        ((1 / 2 : ℝ) * (a * p.1 + b * q.1) ^ 2 + (1 / 2 : ℝ) * (a * p.2 + b * q.2) ^ 2) =
        (1 / 2 : ℝ) * a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      calc a * ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2) +
            b * ((1 / 2 : ℝ) * q.1 ^ 2 + (1 / 2 : ℝ) * q.2 ^ 2) -
            ((1 / 2 : ℝ) * (a * p.1 + b * q.1) ^ 2 + (1 / 2 : ℝ) * (a * p.2 + b * q.2) ^ 2)
          = (1 / 2 : ℝ) * (a * (1 - a) * p.1 ^ 2 + b * (1 - b) * q.1 ^ 2 -
              2 * a * b * p.1 * q.1 +
              (a * (1 - a) * p.2 ^ 2 + b * (1 - b) * q.2 ^ 2 - 2 * a * b * p.2 * q.2)) := by ring
        _ = (1 / 2 : ℝ) * a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rw [ha1, hb1]; ring
    have hpos : 0 < (1 / 2 : ℝ) * a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    dsimp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, φ]
    linarith
  have hr_cvx : ConvexOn ℝ Set.univ r := convexOn_const 0 convex_univ
  have hx_step : ∀ j, x (j + 1) = x j + α j • s j := fun j ↦ by cases j <;> simp [x, α, s]
  have harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ (1 / 4) (1 / 2) (epsSeq j)
      (x j) (s j) (y j) (α j) := fun j ↦ by
    refine ⟨0, by simp [α], ?_, fun k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩
    cases j with
    | zero => dsimp only [φ, x, s, y, epsSeq]; norm_num
    | succ k =>
      dsimp only [φ, x, s, y, epsSeq]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1 + 1) := by positivity
      norm_num
  have hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)) :=
    fun j y' _ ↦ by dsimp only [compositeObj, φ, r, x, y]; norm_num; positivity
  have hs_step : ∀ j,
      s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j := fun j ↦ by
    have hg_succ : g (j + 1) = 0 := by dsimp only [g]; rw [hgrad]; simp [x]
    simp [s, hg_succ, polakRibiereBeta_def]
  have heps_eq : epsSeq = fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; dsimp only [epsSeq]; rw [pow_succ']
  have heps_sum : Summable epsSeq := heps_eq ▸ summable_geometric_two.mul_left (1 / 2 : ℝ)
  have heps_le : ∑' j, epsSeq j ≤ 1 := by
    rw [heps_eq, tsum_mul_left, tsum_geometric_two]; norm_num
  have hstat : IsVarProjStationary φ r 0 0 := by
    rw [isVarProjStationary_iff, hgrad]
    exact ⟨rfl, fun y' _ ↦ by dsimp only [φ, r]; norm_num; positivity⟩
  have hconv : Tendsto (fun j ↦ (x j, y j)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    obtain ⟨xHat, yHat, _, hmin', _, hlim⟩ := tendsto_unique_min_of_strictConvex
      (N := Set.univ) (Z := Z) (Lz := 0) (Lg := 1) (by norm_num) (by norm_num) (by norm_num)
      hbdd hφ_sc hr_cvx (by rw [interior_univ]; exact Set.subset_univ _)
      (fun p _ ↦ (hasGradientAt_quad_slice p.1 p.2).differentiableAt)
      (LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by simp [Z])
      (LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ by
        rw [hgrad p.1 p.2, hgrad q.1 q.2, NNReal.coe_one, one_mul, Prod.dist_eq]
        exact le_max_left _ _)
      hx_step harm hy_min (fun j ↦ by simp [y, Z]) (fun _ ↦ rfl)
      hs_step (fun j ↦ by dsimp only [epsSeq]; positivity) heps_sum heps_le
    have h00_min := isMinOn_of_isVarProjStationary hφ_sc.convexOn hr_cvx
      (hasGradientAt_quad_slice 0 0).differentiableAt hstat
    have h00_le := hmin' (Set.mem_univ ((0 : ℝ), (0 : ℝ)))
    have hhat_le := h00_min (Set.mem_univ (xHat, yHat))
    rw [Set.mem_ofPred_eq] at h00_le hhat_le
    dsimp only [compositeObj, φ, r] at h00_le hhat_le
    have hx_zero : xHat = 0 := by nlinarith [sq_nonneg xHat, sq_nonneg yHat]
    have hy_zero : yHat = 0 := by nlinarith [sq_nonneg xHat, sq_nonneg yHat]
    rwa [hx_zero, hy_zero] at hlim
  exact ⟨hbdd, hφ_sc, hr_cvx, hx_step, harm, hy_min, hs_step, heps_sum, heps_le, hstat, hconv⟩

/-- **Negative unbounded-sublevel sharpness witness on `ℝ × ℝ`**: for `φ x y = -x + y ^ 2` and
`r y = 0`, every `ε`-sublevel set with `0 ≤ ε` is unbounded, no variable-projection stationary
point exists, and the trajectory `x j = j`, `y j = 0`, `s j = 1`, `α j = 1` satisfies every
variable-projected Polak–Ribière update and nonmonotone backtracking condition while maintaining
`Filter.liminf (fun j ↦ ‖g j‖) atTop = 1 ≠ 0`. -/
theorem varProjPR_unbounded_sublevel_neg_witness :
    let φ : ℝ → ℝ → ℝ := fun x y ↦ -x + y ^ 2
    let r : ℝ → ℝ := fun _ ↦ 0
    let x : ℕ → ℝ := fun j ↦ (j : ℝ)
    let y : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ := fun j ↦ gradient (fun x' ↦ φ x' (y j)) (x j)
    let s : ℕ → ℝ := fun _ ↦ 1
    let α : ℕ → ℝ := fun _ ↦ 1
    let epsSeq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
    (∀ x₀ y₀ ε : ℝ, 0 ≤ ε → ¬ Bornology.IsBounded (varProjSublevel φ r x₀ y₀ ε)) ∧
      (¬ ∃ xHat yHat : ℝ, IsVarProjStationary φ r xHat yHat) ∧
      (∀ j, x (j + 1) = x j + α j • s j) ∧
      (∀ j, IsBacktrackingNonmonotoneArmijo φ (1 / 2) (1 / 2) (epsSeq j) (x j) (s j) (y j)
        (α j)) ∧
      (∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1))) ∧
      (∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j) ∧
      Filter.liminf (fun j ↦ ‖g j‖) atTop = 1 := by
  dsimp only
  let φ : ℝ → ℝ → ℝ := fun x y ↦ -x + y ^ 2
  let r : ℝ → ℝ := fun _ ↦ 0
  let x : ℕ → ℝ := fun j ↦ (j : ℝ)
  let y : ℕ → ℝ := fun _ ↦ 0
  let g : ℕ → ℝ := fun j ↦ gradient (fun x' ↦ φ x' (y j)) (x j)
  let s : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun _ ↦ 1
  let epsSeq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hgrad : ∀ u v : ℝ, gradient (fun x' ↦ φ x' v) u = -1 := fun u v ↦
    ((hasDerivAt_id u).neg.add_const (v ^ 2)).hasGradientAt'.gradient
  have hunbdd : ∀ x₀ y₀ ε : ℝ, 0 ≤ ε → ¬ Bornology.IsBounded (varProjSublevel φ r x₀ y₀ ε) := by
    intro x₀ y₀ ε hε hbdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt (M + |x₀|)
    have hmem : (x₀ + (n : ℝ), y₀) ∈ varProjSublevel φ r x₀ y₀ ε := by
      rw [mem_varProjSublevel_iff]; dsimp only [φ, r]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hnorm := hM (x₀ + (n : ℝ), y₀) hmem
    rw [Prod.norm_def, Real.norm_eq_abs] at hnorm
    have habs : (n : ℝ) - |x₀| ≤ |x₀ + (n : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (n : ℝ) (-x₀)
      simp only [abs_neg, sub_neg_eq_add, add_comm (n : ℝ) x₀, Nat.abs_cast] at h1
      exact h1
    linarith [le_max_left |x₀ + (n : ℝ)| ‖y₀‖]
  have hno_stat : ¬ ∃ xHat yHat : ℝ, IsVarProjStationary φ r xHat yHat := by
    rintro ⟨xHat, yHat, hstat⟩
    rw [isVarProjStationary_iff, hgrad] at hstat
    norm_num at hstat
  have hx_step : ∀ j, x (j + 1) = x j + α j • s j := fun j ↦ by simp [x, α, s]
  have harm : ∀ j, IsBacktrackingNonmonotoneArmijo φ (1 / 2) (1 / 2) (epsSeq j)
      (x j) (s j) (y j) (α j) := fun j ↦ by
    refine ⟨0, by simp [α], ?_, fun k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩
    dsimp only [φ, x, s, y, epsSeq]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
    norm_num; linarith
  have hy_min : ∀ j, IsMinOn (fun y' ↦ compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1)) :=
    fun j y' _ ↦ by dsimp only [compositeObj, φ, r, x, y]; norm_num; exact sq_nonneg y'
  have hs_step : ∀ j, s (j + 1) = -g (j + 1) + polakRibiereBeta (g j) (g (j + 1)) • s j :=
    fun j ↦ by dsimp only [g, s]; rw [hgrad, hgrad]; simp [polakRibiereBeta_def]
  have hliminf : Filter.liminf (fun j ↦ ‖g j‖) atTop = 1 := by
    have hconst : (fun j : ℕ ↦ ‖g j‖) = fun _ ↦ (1 : ℝ) := by
      ext j; dsimp only [g]; rw [hgrad]; norm_num
    rw [hconst, liminf_const]
  exact ⟨hunbdd, hno_stat, hx_step, harm, hy_min, hs_step, hliminf⟩

end Witnesses

end Optimization

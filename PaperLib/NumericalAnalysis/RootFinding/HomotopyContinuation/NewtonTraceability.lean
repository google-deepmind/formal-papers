/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Newton Iteration, Tangent Traceability Radii, and Safeguarded Monotone Correctors

Analytical theory of operator and scalar Newton correctors, tangent predictor convergence radii and
normalized progress metrics along homotopy continuation paths, global monotone convergence of
scalar Newton's method on convex and concave equations versus S-shaped inflection cycling, and
Appleyard step-chopping with box-clamping safeguards.

## Main declarations

* `PaperLib.NumericalAnalysis.HomotopyContinuation.newtonOpStep`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.newtonOpIter`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.ConvergesNewtonOpToRoot`: operator-level Newton
  step, iterates, and root-convergence predicate on normed spaces, with closed-ball and linearized
  contraction theorems (`convergesNewtonOpToRoot_of_contraction`,
  `convergesNewtonOpToRoot_of_norm_id_sub_comp_le`).
* `PaperLib.NumericalAnalysis.HomotopyContinuation.scalarNewtonStep`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.scalarNewtonIter`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.ConvergesScalarNewtonToRoot`: scalar Newton map,
  iterates, and root-convergence predicate on `ℝ`.
* `PaperLib.NumericalAnalysis.HomotopyContinuation.admissibleStepSet`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.maxPredictorStep`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.normalizedConvMetric`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.signedConvMetric`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.literalConvRatio`: admissible tangent step set
  `𝒜(s)`, longest step size `r(s)`, and normalized versus signed/literal progress ratios toward
  `λ = 0`.
* `PaperLib.NumericalAnalysis.HomotopyContinuation.tendsto_scalarNewtonIter_of_convexOn`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.tendsto_scalarNewtonIter_of_concaveOn`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.sShapedFluxWitness`: global monotone scalar
  Newton convergence on convex/concave equations versus period-`2` cycling on
  `g(x) = x / √(1 + x²)`.
* `PaperLib.NumericalAnalysis.HomotopyContinuation.chopStep`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.clampInterval`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.safeguardedUpdate`: maximum-step Appleyard
  damping, `1`-Lipschitz interval projection onto `[a, b]`, and non-expansive safeguarded updates.

## References

* Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, Tor Harald Sandve,
  *Efficient design of continuation methods for hyperbolic transport problems in porous media*,
  arXiv:2603.10730 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set

namespace PaperLib.NumericalAnalysis.HomotopyContinuation

/-! ### 1. Operator and Scalar Newton Iteration -/

section OperatorNewton

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Operator-level Newton update `Φ(x) = x - J⁻¹(x) F(x)` on a real normed space `E`. -/
def newtonOpStep (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x : E) : E := x - Jinv x (F x)

theorem newtonOpStep_def (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x : E) :
    newtonOpStep F Jinv x = x - Jinv x (F x) := by rfl

/-- Every root `xStar` satisfying `F xStar = 0` is a fixed point of `newtonOpStep F Jinv`. -/
theorem newtonOpStep_of_root {F : E → V} (Jinv : E → (V →L[ℝ] E)) {xStar : E}
    (hroot : F xStar = 0) : newtonOpStep F Jinv xStar = xStar := by
  rw [newtonOpStep_def, hroot, map_zero, sub_zero]

/-- When `Jinv x` is injective, `x` is a fixed point of `newtonOpStep F Jinv` iff `F x = 0`. -/
theorem newtonOpStep_eq_self_iff {F : E → V} {Jinv : E → (V →L[ℝ] E)} {x : E}
    (hinj : Function.Injective (Jinv x)) : newtonOpStep F Jinv x = x ↔ F x = 0 := by
  rw [newtonOpStep_def, sub_eq_self, ← map_zero (Jinv x)]; exact hinj.eq_iff

/-- Operator-level Newton iterate sequence starting from `x₀ : E`. -/
def newtonOpIter (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => newtonOpStep F Jinv (newtonOpIter F Jinv x₀ n)

@[simp, grind =] theorem newtonOpIter_zero (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) :
    newtonOpIter F Jinv x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem newtonOpIter_succ (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) (n : ℕ) :
    newtonOpIter F Jinv x₀ (n + 1) = newtonOpStep F Jinv (newtonOpIter F Jinv x₀ n) := by rfl

theorem newtonOpIter_def (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) (n : ℕ) :
    newtonOpIter F Jinv x₀ n = (newtonOpStep F Jinv)^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [newtonOpIter_succ, ih, Function.iterate_succ_apply']

/-- Starting at a root `F xStar = 0`, every operator Newton iterate remains equal to `xStar`. -/
theorem newtonOpIter_of_root {F : E → V} (Jinv : E → (V →L[ℝ] E)) {xStar : E}
    (hroot : F xStar = 0) (n : ℕ) : newtonOpIter F Jinv xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ n ih => rw [newtonOpIter_succ, ih, newtonOpStep_of_root Jinv hroot]

/-- Predicate asserting that `newtonOpIter F Jinv x₀` converges to a root `F xStar = 0`. -/
def ConvergesNewtonOpToRoot (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) : Prop :=
  ∃ xStar : E, F xStar = 0 ∧ Tendsto (newtonOpIter F Jinv x₀) atTop (nhds xStar)

theorem convergesNewtonOpToRoot_def (F : E → V) (Jinv : E → (V →L[ℝ] E)) (x₀ : E) :
    ConvergesNewtonOpToRoot F Jinv x₀ =
      ∃ xStar : E, F xStar = 0 ∧ Tendsto (newtonOpIter F Jinv x₀) atTop (nhds xStar) := by rfl

@[grind =] theorem convergesNewtonOpToRoot_iff {F : E → V} {Jinv : E → (V →L[ℝ] E)}
    {x₀ : E} : ConvergesNewtonOpToRoot F Jinv x₀ ↔
      ∃ xStar : E, F xStar = 0 ∧ Tendsto (newtonOpIter F Jinv x₀) atTop (nhds xStar) := Iff.rfl

/-- Operator Newton iteration started at a root `F xStar = 0` converges trivially to `xStar`. -/
theorem convergesNewtonOpToRoot_of_root {F : E → V} (Jinv : E → (V →L[ℝ] E)) {xStar : E}
    (hroot : F xStar = 0) : ConvergesNewtonOpToRoot F Jinv xStar :=
  ⟨xStar, hroot, by rw [funext (newtonOpIter_of_root Jinv hroot)]; exact tendsto_const_nhds⟩

/-- Closed-ball invariance and geometric error bound `‖x_n - xStar‖ ≤ q ^ n * ‖x₀ - xStar‖` when
`newtonOpStep F Jinv` contracts toward `xStar` with factor `0 ≤ q < 1` on `closedBall xStar ρ`. -/
theorem newtonOpIter_mem_closedBall_and_norm_sub_le {F : E → V} {Jinv : E → (V →L[ℝ] E)}
    {xStar x₀ : E} {ρ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx₀ : x₀ ∈ closedBall xStar ρ)
    (hstep : ∀ x ∈ closedBall xStar ρ, ‖newtonOpStep F Jinv x - xStar‖ ≤ q * ‖x - xStar‖)
    (n : ℕ) : newtonOpIter F Jinv x₀ n ∈ closedBall xStar ρ ∧
      ‖newtonOpIter F Jinv x₀ n - xStar‖ ≤ q ^ n * ‖x₀ - xStar‖ := by
  induction n with
  | zero => simp [hx₀]
  | succ n ih =>
    rcases ih with ⟨hmem, hbound⟩
    have hnext : ‖newtonOpIter F Jinv x₀ (n + 1) - xStar‖ ≤ q ^ (n + 1) * ‖x₀ - xStar‖ := by
      calc
        ‖newtonOpIter F Jinv x₀ (n + 1) - xStar‖
            ≤ q * ‖newtonOpIter F Jinv x₀ n - xStar‖ := hstep _ hmem
        _ ≤ q * (q ^ n * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left hbound hq0
        _ = q ^ (n + 1) * ‖x₀ - xStar‖ := by ring
    refine ⟨mem_closedBall.mpr ?_, hnext⟩
    rw [dist_eq_norm]
    exact hnext.trans ((mul_le_mul (pow_le_one₀ hq0 hq1.le)
      (by simpa [dist_eq_norm] using mem_closedBall.mp hx₀) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul ρ))

/-- Local geometric convergence of `newtonOpIter F Jinv x₀` to `xStar` on `closedBall xStar ρ`. -/
theorem tendsto_newtonOpIter_of_contraction {F : E → V} {Jinv : E → (V →L[ℝ] E)}
    {xStar x₀ : E} {ρ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx₀ : x₀ ∈ closedBall xStar ρ)
    (hstep : ∀ x ∈ closedBall xStar ρ, ‖newtonOpStep F Jinv x - xStar‖ ≤ q * ‖x - xStar‖) :
    Tendsto (newtonOpIter F Jinv x₀) atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (newtonOpIter_mem_closedBall_and_norm_sub_le hq0 hq1 hx₀ hstep n).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x₀ - xStar‖

/-- `ConvergesNewtonOpToRoot F Jinv x₀` under closed-ball error contraction toward `F xStar = 0`. -/
theorem convergesNewtonOpToRoot_of_contraction {F : E → V} {Jinv : E → (V →L[ℝ] E)}
    {xStar x₀ : E} {ρ q : ℝ} (hroot : F xStar = 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx₀ : x₀ ∈ closedBall xStar ρ)
    (hstep : ∀ x ∈ closedBall xStar ρ, ‖newtonOpStep F Jinv x - xStar‖ ≤ q * ‖x - xStar‖) :
    ConvergesNewtonOpToRoot F Jinv x₀ :=
  ⟨xStar, hroot, tendsto_newtonOpIter_of_contraction hq0 hq1 hx₀ hstep⟩

/-- Mean-value contraction bound for `newtonOpStep F Jinv` when `‖I - Jinv(x) ∘ DF(y)‖ ≤ q`. -/
theorem norm_newtonOpStep_sub_le_of_norm_id_sub_comp_le {F : E → V}
    {DF : E → (E →L[ℝ] V)} {Jinv : E → (V →L[ℝ] E)} {xStar x : E} {ρ q : ℝ}
    (hroot : F xStar = 0) (hx : x ∈ closedBall xStar ρ)
    (hDF : ∀ y ∈ closedBall xStar ρ, HasFDerivAt F (DF y) y)
    (hbound : ∀ y ∈ closedBall xStar ρ,
      ‖ContinuousLinearMap.id ℝ E - (Jinv x).comp (DF y)‖ ≤ q) :
    ‖newtonOpStep F Jinv x - xStar‖ ≤ q * ‖x - xStar‖ := by
  have hxStar : xStar ∈ closedBall xStar ρ :=
    mem_closedBall_self (le_trans dist_nonneg (mem_closedBall.mp hx))
  let Gx : E → E := fun y ↦ y - Jinv x (F y)
  have hGx : ∀ y ∈ closedBall xStar ρ, HasFDerivWithinAt Gx
      (ContinuousLinearMap.id ℝ E - (Jinv x).comp (DF y)) (closedBall xStar ρ) y := fun y hy ↦
    ((hasFDerivAt_id y).sub ((Jinv x).hasFDerivAt.comp y (hDF y hy))).hasFDerivWithinAt
  simpa [Gx, newtonOpStep_def, hroot] using
    (convex_closedBall xStar ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hGx hbound hxStar hx

/-- Local root convergence on `closedBall xStar ρ` when `‖I - Jinv(x) ∘ DF(y)‖ ≤ q < 1`. -/
theorem convergesNewtonOpToRoot_of_norm_id_sub_comp_le {F : E → V}
    {DF : E → (E →L[ℝ] V)} {Jinv : E → (V →L[ℝ] E)} {xStar x₀ : E} {ρ q : ℝ}
    (hroot : F xStar = 0) (hq0 : 0 ≤ q) (hq1 : q < 1) (hx₀ : x₀ ∈ closedBall xStar ρ)
    (hDF : ∀ y ∈ closedBall xStar ρ, HasFDerivAt F (DF y) y)
    (hbound : ∀ x ∈ closedBall xStar ρ, ∀ y ∈ closedBall xStar ρ,
      ‖ContinuousLinearMap.id ℝ E - (Jinv x).comp (DF y)‖ ≤ q) :
    ConvergesNewtonOpToRoot F Jinv x₀ :=
  convergesNewtonOpToRoot_of_contraction hroot hq0 hq1 hx₀ fun x hx ↦
    norm_newtonOpStep_sub_le_of_norm_id_sub_comp_le hroot hx hDF (hbound x hx)

end OperatorNewton

section ScalarNewton

/-- One-dimensional scalar Newton update `N_g(x) = x - g(x) / g'(x)` on `ℝ`. -/
def scalarNewtonStep (g : ℝ → ℝ) (x : ℝ) : ℝ := x - g x / deriv g x

theorem scalarNewtonStep_def (g : ℝ → ℝ) (x : ℝ) :
    scalarNewtonStep g x = x - g x / deriv g x := by rfl

/-- Compatibility of `scalarNewtonStep` with `newtonOpStep` on `ℝ`. -/
theorem scalarNewtonStep_eq_newtonOpStep (g : ℝ → ℝ) (x : ℝ) :
    scalarNewtonStep g x =
      newtonOpStep g (fun y ↦ (deriv g y)⁻¹ • ContinuousLinearMap.id ℝ ℝ) x := by
  rw [scalarNewtonStep_def, newtonOpStep_def]; simp [div_eq_inv_mul, mul_comm]

/-- Every root `g xStar = 0` is a fixed point of `scalarNewtonStep g`. -/
theorem scalarNewtonStep_of_root {g : ℝ → ℝ} {xStar : ℝ} (hroot : g xStar = 0) :
    scalarNewtonStep g xStar = xStar := by rw [scalarNewtonStep_def, hroot, zero_div, sub_zero]

/-- When `deriv g x ≠ 0`, `x` is a fixed point of `scalarNewtonStep g` iff `g x = 0`. -/
theorem scalarNewtonStep_eq_self_iff {g : ℝ → ℝ} {x : ℝ} (hderiv : deriv g x ≠ 0) :
    scalarNewtonStep g x = x ↔ g x = 0 := by
  rw [scalarNewtonStep_def, sub_eq_self, div_eq_zero_iff]; exact or_iff_left hderiv

/-- Sequence of one-dimensional scalar Newton iterates starting at `x₀ : ℝ`. -/
def scalarNewtonIter (g : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => scalarNewtonStep g (scalarNewtonIter g x₀ n)

@[simp, grind =] theorem scalarNewtonIter_zero (g : ℝ → ℝ) (x₀ : ℝ) :
    scalarNewtonIter g x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem scalarNewtonIter_succ (g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter g x₀ (n + 1) = scalarNewtonStep g (scalarNewtonIter g x₀ n) := by rfl

theorem scalarNewtonIter_def (g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter g x₀ n = (scalarNewtonStep g)^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scalarNewtonIter_succ, ih, Function.iterate_succ_apply']

/-- Starting at a root `g xStar = 0`, every scalar Newton iterate remains equal to `xStar`. -/
theorem scalarNewtonIter_of_root {g : ℝ → ℝ} {xStar : ℝ} (hroot : g xStar = 0) (n : ℕ) :
    scalarNewtonIter g xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scalarNewtonIter_succ, ih, scalarNewtonStep_of_root hroot]

/-- Predicate asserting that `scalarNewtonIter g x₀` converges to a root `g xStar = 0`. -/
def ConvergesScalarNewtonToRoot (g : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ xStar : ℝ, g xStar = 0 ∧ Tendsto (scalarNewtonIter g x₀) atTop (nhds xStar)

theorem convergesScalarNewtonToRoot_def (g : ℝ → ℝ) (x₀ : ℝ) :
    ConvergesScalarNewtonToRoot g x₀ =
      ∃ xStar : ℝ, g xStar = 0 ∧ Tendsto (scalarNewtonIter g x₀) atTop (nhds xStar) := by rfl

@[grind =] theorem convergesScalarNewtonToRoot_iff {g : ℝ → ℝ} {x₀ : ℝ} :
    ConvergesScalarNewtonToRoot g x₀ ↔
      ∃ xStar : ℝ, g xStar = 0 ∧ Tendsto (scalarNewtonIter g x₀) atTop (nhds xStar) := Iff.rfl

/-- Scalar Newton iteration started at a root `g xStar = 0` converges trivially to `xStar`. -/
theorem convergesScalarNewtonToRoot_of_root {g : ℝ → ℝ} {xStar : ℝ} (hroot : g xStar = 0) :
    ConvergesScalarNewtonToRoot g xStar :=
  ⟨xStar, hroot, by rw [funext (scalarNewtonIter_of_root hroot)]; exact tendsto_const_nhds⟩

end ScalarNewton

/-! ### 2. Tangent Predictor Admissibility Set, Step Radius, and Normalized Metric -/

section TraceabilityRadius

/-- Admissible predictor step set `𝒜(s) = {r ∈ [0, rMax] | ∀ γ ∈ (0, r], conv γ}`. -/
def admissibleStepSet (conv : ℝ → Prop) (rMax : ℝ) : Set ℝ :=
  {r : ℝ | r ∈ Icc 0 rMax ∧ ∀ γ ∈ Ioc 0 r, conv γ}

theorem admissibleStepSet_def (conv : ℝ → Prop) (rMax : ℝ) :
    admissibleStepSet conv rMax = {r : ℝ | r ∈ Icc 0 rMax ∧ ∀ γ ∈ Ioc 0 r, conv γ} := by rfl

@[simp, grind =] theorem mem_admissibleStepSet {conv : ℝ → Prop} {rMax r : ℝ} :
    r ∈ admissibleStepSet conv rMax ↔ r ∈ Icc 0 rMax ∧ ∀ γ ∈ Ioc 0 r, conv γ := Iff.rfl

/-- Longest admissible predictor step size `r(s) = sup 𝒜(s)`. -/
def maxPredictorStep (conv : ℝ → Prop) (rMax : ℝ) : ℝ := sSup (admissibleStepSet conv rMax)

theorem maxPredictorStep_def (conv : ℝ → Prop) (rMax : ℝ) :
    maxPredictorStep conv rMax = sSup (admissibleStepSet conv rMax) := by rfl

/-- When `0 ≤ rMax`, `0` belongs to `admissibleStepSet conv rMax` since `(0, 0]` is empty. -/
theorem zero_mem_admissibleStepSet {conv : ℝ → Prop} {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    (0 : ℝ) ∈ admissibleStepSet conv rMax :=
  ⟨⟨le_rfl, hrMax⟩, fun _ hγ ↦ False.elim (lt_irrefl (0 : ℝ) (lt_of_lt_of_le hγ.1 hγ.2))⟩

/-- For `0 ≤ rMax`, `admissibleStepSet conv rMax` is nonempty. -/
theorem admissibleStepSet_nonempty {conv : ℝ → Prop} {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    (admissibleStepSet conv rMax).Nonempty := ⟨0, zero_mem_admissibleStepSet hrMax⟩

/-- Downward closure of `admissibleStepSet conv rMax` inside `[0, rMax]`. -/
theorem mem_admissibleStepSet_of_le {conv : ℝ → Prop} {rMax r r' : ℝ}
    (hr' : r' ∈ admissibleStepSet conv rMax) (hr0 : 0 ≤ r) (hrr' : r ≤ r') :
    r ∈ admissibleStepSet conv rMax :=
  ⟨⟨hr0, hrr'.trans hr'.1.2⟩, fun γ hγ ↦ hr'.2 γ ⟨hγ.1, hγ.2.trans hrr'⟩⟩

/-- `admissibleStepSet conv rMax` is bounded above by `rMax`. -/
theorem bddAbove_admissibleStepSet (conv : ℝ → Prop) (rMax : ℝ) :
    BddAbove (admissibleStepSet conv rMax) := ⟨rMax, fun _ hr ↦ hr.1.2⟩

/-- For `0 ≤ rMax`, `0 ≤ maxPredictorStep conv rMax`. -/
theorem maxPredictorStep_nonneg {conv : ℝ → Prop} {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    0 ≤ maxPredictorStep conv rMax :=
  le_csSup (bddAbove_admissibleStepSet conv rMax) (zero_mem_admissibleStepSet hrMax)

/-- For `0 ≤ rMax`, `maxPredictorStep conv rMax ≤ rMax`. -/
theorem maxPredictorStep_le_rMax {conv : ℝ → Prop} {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    maxPredictorStep conv rMax ≤ rMax :=
  csSup_le (admissibleStepSet_nonempty hrMax) fun _ hr ↦ hr.1.2

@[simp, grind =] theorem maxPredictorStep_zero (conv : ℝ → Prop) :
    maxPredictorStep conv 0 = 0 :=
  le_antisymm (maxPredictorStep_le_rMax le_rfl) (maxPredictorStep_nonneg le_rfl)

/-- Every strictly smaller positive step `0 < γ < maxPredictorStep conv rMax` satisfies `conv γ`. -/
theorem conv_of_lt_maxPredictorStep {conv : ℝ → Prop} {rMax γ : ℝ} (hrMax : 0 ≤ rMax)
    (hγ0 : 0 < γ) (hγ : γ < maxPredictorStep conv rMax) : conv γ := by
  rw [maxPredictorStep_def] at hγ
  obtain ⟨r', hr', hγr'⟩ :=
    (lt_csSup_iff (bddAbove_admissibleStepSet conv rMax) (admissibleStepSet_nonempty hrMax)).mp hγ
  exact hr'.2 γ ⟨hγ0, hγr'.le⟩

/-- For `0 ≤ rMax`, `maxPredictorStep conv rMax = rMax` iff `conv γ` holds on `(0, rMax)`. -/
theorem maxPredictorStep_eq_rMax_iff {conv : ℝ → Prop} {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    maxPredictorStep conv rMax = rMax ↔ ∀ γ ∈ Ioo 0 rMax, conv γ := by
  constructor
  · intro heq γ hγ
    exact conv_of_lt_maxPredictorStep hrMax hγ.1 (by rw [heq]; exact hγ.2)
  · intro hIoo
    refine le_antisymm (maxPredictorStep_le_rMax hrMax) ?_
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ maxPredictorStep conv rMax := maxPredictorStep_nonneg hrMax
    let m : ℝ := (maxPredictorStep conv rMax + rMax) / 2
    have hm_mem : m ∈ admissibleStepSet conv rMax :=
      ⟨⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩,
        fun γ hγ ↦ hIoo γ ⟨hγ.1, lt_of_le_of_lt hγ.2 (by dsimp [m]; linarith)⟩⟩
    have hm_le : m ≤ maxPredictorStep conv rMax :=
      le_csSup (bddAbove_admissibleStepSet conv rMax) hm_mem
    dsimp [m] at hm_le; linarith

/-- Right-endpoint attainment at `r(s) = maxPredictorStep conv rMax` when closed on the left. -/
theorem isGreatest_admissibleStepSet_maxPredictorStep {conv : ℝ → Prop} {rMax : ℝ}
    (hrMax : 0 ≤ rMax)
    (hEnd : 0 < maxPredictorStep conv rMax → conv (maxPredictorStep conv rMax)) :
    IsGreatest (admissibleStepSet conv rMax) (maxPredictorStep conv rMax) := by
  refine ⟨⟨⟨maxPredictorStep_nonneg hrMax, maxPredictorStep_le_rMax hrMax⟩, fun γ hγ ↦ ?_⟩,
    fun r hr ↦ le_csSup (bddAbove_admissibleStepSet conv rMax) hr⟩
  rcases hγ.2.lt_or_eq with hlt | rfl
  · exact conv_of_lt_maxPredictorStep hrMax hγ.1 hlt
  · exact hEnd hγ.1

/-- When `conv` holds on `(0, rMax)` and at `rMax` (`0 ≤ rMax`), `rMax` is greatest in `𝒜`. -/
theorem isGreatest_admissibleStepSet_of_conv_rMax {conv : ℝ → Prop} {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (hIoo : ∀ γ ∈ Ioo 0 rMax, conv γ) (hEnd : conv rMax) :
    IsGreatest (admissibleStepSet conv rMax) rMax := by
  refine ⟨⟨⟨hrMax, le_rfl⟩, fun γ hγ ↦ ?_⟩, fun _ hr ↦ hr.1.2⟩
  rcases hγ.2.lt_or_eq with hlt | rfl
  · exact hIoo γ ⟨hγ.1, hlt⟩
  · exact hEnd

/-- Unsigned normalized convergence measure `r̃(s) = r * |λ̇| / λ`. -/
def normalizedConvMetric (r lam lamDot : ℝ) : ℝ := r * |lamDot| / lam

theorem normalizedConvMetric_def (r lam lamDot : ℝ) :
    normalizedConvMetric r lam lamDot = r * |lamDot| / lam := by rfl

@[simp, grind =] theorem normalizedConvMetric_zero_left (lam lamDot : ℝ) :
    normalizedConvMetric 0 lam lamDot = 0 := by simp [normalizedConvMetric_def]

/-- Orientation-signed convergence metric `-r * λ̇ / λ` along branches traced toward `λ = 0`. -/
def signedConvMetric (r lam lamDot : ℝ) : ℝ := -r * lamDot / lam

theorem signedConvMetric_def (r lam lamDot : ℝ) :
    signedConvMetric r lam lamDot = -r * lamDot / lam := by rfl

@[simp, grind =] theorem signedConvMetric_zero_left (lam lamDot : ℝ) :
    signedConvMetric 0 lam lamDot = 0 := by simp [signedConvMetric_def]

/-- Un-negated literal ratio `r * λ̇ / λ` (negative along decreasing-`λ` branches `λ > 0 > λ̇`). -/
def literalConvRatio (r lam lamDot : ℝ) : ℝ := r * lamDot / lam

theorem literalConvRatio_def (r lam lamDot : ℝ) :
    literalConvRatio r lam lamDot = r * lamDot / lam := by rfl

@[simp, grind =] theorem literalConvRatio_zero_left (lam lamDot : ℝ) :
    literalConvRatio 0 lam lamDot = 0 := by simp [literalConvRatio_def]

private lemma target_horizon_pos {lam lamDot : ℝ} (hlam : 0 < lam) (hlamDot : lamDot < 0) :
    0 < -lam / lamDot := by
  rw [show -lam / lamDot = lam / (-lamDot) by ring]; exact div_pos hlam (neg_pos.mpr hlamDot)

private lemma add_target_horizon_mul_eq_zero {lam lamDot : ℝ} (hlamDot : lamDot ≠ 0) :
    lam + (-lam / lamDot) * lamDot = 0 := by rw [div_mul_cancel₀ (-lam) hlamDot, add_neg_cancel]

/-- Along `0 < lam` and `lamDot < 0`, `rMax = -lam / lamDot` is positive, reaches `λ = 0`, and
bounds `maxPredictorStep conv (-lam / lamDot)` in `[0, rMax]`. -/
theorem maxPredictorStep_target_cap_properties (conv : ℝ → Prop) {lam lamDot : ℝ}
    (hlam : 0 < lam) (hlamDot : lamDot < 0) :
    0 < -lam / lamDot ∧ lam + (-lam / lamDot) * lamDot = 0 ∧
      maxPredictorStep conv (-lam / lamDot) ∈ Icc 0 (-lam / lamDot) := by
  have hrMax := target_horizon_pos hlam hlamDot
  exact ⟨hrMax, add_target_horizon_mul_eq_zero hlamDot.ne,
    ⟨maxPredictorStep_nonneg hrMax.le, maxPredictorStep_le_rMax hrMax.le⟩⟩

/-- For `lamDot ≤ 0`, `normalizedConvMetric` coincides identically with `signedConvMetric`. -/
theorem normalizedConvMetric_eq_signedConvMetric_of_nonpos (r lam : ℝ) {lamDot : ℝ}
    (hlamDot : lamDot ≤ 0) :
    normalizedConvMetric r lam lamDot = signedConvMetric r lam lamDot := by
  rw [normalizedConvMetric_def, signedConvMetric_def, abs_of_nonpos hlamDot]; ring

/-- For `lamDot < 0`, `normalizedConvMetric` and `signedConvMetric` agree at `maxPredictorStep`. -/
theorem normalizedConvMetric_eq_signedConvMetric_of_lamDot_neg (conv : ℝ → Prop) (lam : ℝ)
    {lamDot : ℝ} (hlamDot : lamDot < 0) :
    normalizedConvMetric (maxPredictorStep conv (-lam / lamDot)) lam lamDot =
      signedConvMetric (maxPredictorStep conv (-lam / lamDot)) lam lamDot :=
  normalizedConvMetric_eq_signedConvMetric_of_nonpos _ lam hlamDot.le

/-- When `0 < lam`, `lamDot < 0`, and `rMax = -lam / lamDot`, `normalizedConvMetric ∈ [0, 1]`. -/
theorem normalizedConvMetric_mem_Icc_of_target_cap (conv : ℝ → Prop) {lam lamDot : ℝ}
    (hlam : 0 < lam) (hlamDot : lamDot < 0) :
    normalizedConvMetric (maxPredictorStep conv (-lam / lamDot)) lam lamDot ∈ Icc 0 1 := by
  have hrMax := target_horizon_pos hlam hlamDot
  rw [normalizedConvMetric_def, abs_of_neg hlamDot]
  refine ⟨div_nonneg (mul_nonneg (maxPredictorStep_nonneg hrMax.le)
    (neg_nonneg.mpr hlamDot.le)) hlam.le, (div_le_one hlam).mpr ?_⟩
  have hmul := mul_le_mul_of_nonneg_right
    (maxPredictorStep_le_rMax (conv := conv) hrMax.le) (neg_nonneg.mpr hlamDot.le)
  have hcancel : (-lam / lamDot) * (-lamDot) = lam := by
    have hne : lamDot ≠ 0 := hlamDot.ne; field_simp [hne]
  linarith

/-- Single-step target reachability: for `0 < lam` and `lamDot < 0`, `normalizedConvMetric = 1` iff
`maxPredictorStep conv (-lam / lamDot) = -lam / lamDot`. -/
theorem normalizedConvMetric_eq_one_iff (conv : ℝ → Prop) {lam lamDot : ℝ}
    (hlam : 0 < lam) (hlamDot : lamDot < 0) :
    normalizedConvMetric (maxPredictorStep conv (-lam / lamDot)) lam lamDot = 1 ↔
      maxPredictorStep conv (-lam / lamDot) = -lam / lamDot := by
  rw [normalizedConvMetric_def, abs_of_neg hlamDot, div_eq_one_iff_eq hlam.ne']
  have hneg_ne : -lamDot ≠ 0 := neg_ne_zero.mpr hlamDot.ne
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; have hne : lamDot ≠ 0 := hlamDot.ne; field_simp [hne]⟩
  rw [← mul_div_cancel_right₀ (maxPredictorStep conv (-lam / lamDot)) hneg_ne, h]; ring

/-- When `normalizedConvMetric = 1` (`0 < lam`, `lamDot < 0`), `lam + r(s) * lamDot = 0`. -/
theorem add_maxPredictorStep_mul_eq_zero_of_normalizedConvMetric_eq_one {conv : ℝ → Prop}
    {lam lamDot : ℝ} (hlam : 0 < lam) (hlamDot : lamDot < 0)
    (hone : normalizedConvMetric (maxPredictorStep conv (-lam / lamDot)) lam lamDot = 1) :
    lam + maxPredictorStep conv (-lam / lamDot) * lamDot = 0 := by
  rw [(normalizedConvMetric_eq_one_iff conv hlam hlamDot).mp hone]
  exact add_target_horizon_mul_eq_zero hlamDot.ne

/-- For `0 < r`, `0 < lam`, and `lamDot < 0`, `literalConvRatio r lam lamDot < 0` (`∉ [0, 1]`). -/
theorem literalConvRatio_neg_of_lamDot_neg {r lam lamDot : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (hlamDot : lamDot < 0) :
    literalConvRatio r lam lamDot < 0 ∧ literalConvRatio r lam lamDot ∉ Icc 0 1 := by
  have hneg : literalConvRatio r lam lamDot < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hlamDot) hlam
  exact ⟨hneg, fun hmem ↦ (not_le_of_gt hneg) hmem.1⟩

end TraceabilityRadius

/-! ### 3. Global Monotone Scalar Newton Convergence vs. S-Shaped Inflection Cycling -/

section MonotoneScalarNewton

/-- Affine one-step exactness: for `g(x) = a * x + b` (`a ≠ 0`), `N_g(x₀) = -b / a`. -/
theorem scalarNewtonStep_affine {a b : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    scalarNewtonStep (fun x ↦ a * x + b) x₀ = -b / a := by
  have hd : HasDerivAt (fun x : ℝ ↦ a * x + b) a x₀ := by
    convert ((hasDerivAt_id' x₀).const_mul a).add_const b using 1; ring
  rw [scalarNewtonStep_def, hd.deriv]; field_simp [ha]; ring

/-- Evaluating `g(x) = a * x + b` (`a ≠ 0`) at `scalarNewtonStep g x₀` yields `0` in one step. -/
theorem affine_eval_scalarNewtonStep {a b : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    (fun x ↦ a * x + b) (scalarNewtonStep (fun x ↦ a * x + b) x₀) = 0 := by
  rw [scalarNewtonStep_affine ha x₀]; field_simp [ha]; ring

/-- Global convergence of scalar Newton iteration on `g(x) = a * x + b` (`a ≠ 0`). -/
theorem convergesScalarNewtonToRoot_affine {a b : ℝ} (ha : a ≠ 0) (x₀ : ℝ) :
    ConvergesScalarNewtonToRoot (fun x ↦ a * x + b) x₀ := by
  refine ⟨-b / a, by field_simp [ha]; ring, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1,
    show (fun m : ℕ ↦ scalarNewtonIter (fun x ↦ a * x + b) x₀ (m + 1)) = fun _ : ℕ ↦ -b / a from
      funext fun _ ↦ scalarNewtonStep_affine ha _]
  exact tendsto_const_nhds

private lemma add_deriv_mul_sub_le_of_convexOn {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : Differentiable ℝ g) (x y : ℝ) :
    g x + deriv g x * (y - x) ≤ g y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hg_conv.deriv_le_slope (mem_univ x) (mem_univ y) hxy (hg_diff x)
    rw [slope_def_field] at hslope; linarith [(le_div_iff₀ (sub_pos.mpr hxy)).mp hslope]
  · simp
  · have hslope := hg_conv.slope_le_deriv (mem_univ y) (mem_univ x) hyx (hg_diff x)
    rw [slope_def_field] at hslope; linarith [(div_le_iff₀ (sub_pos.mpr hyx)).mp hslope]

private lemma eq_root_iff_of_deriv_pos {g : ℝ → ℝ} {xStar : ℝ} (hg_pos : ∀ x : ℝ, 0 < deriv g x)
    (hroot : g xStar = 0) (y : ℝ) : g y = 0 ↔ y = xStar := by
  rw [← hroot]; exact (strictMono_of_deriv_pos hg_pos).injective.eq_iff

/-- For convex differentiable `g : ℝ → ℝ` with `g' > 0` and `g xStar = 0`, `xStar ≤ N_g(x)`. -/
theorem le_scalarNewtonStep_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x : ℝ) :
    xStar ≤ scalarNewtonStep g x := by
  have htan : g x + deriv g x * (xStar - x) ≤ 0 := by
    simpa [hroot] using add_deriv_mul_sub_le_of_convexOn hg_conv hg_diff x xStar
  have hdiv : g x / deriv g x ≤ x - xStar := (div_le_iff₀ (hg_pos x)).mpr (by linarith)
  rw [scalarNewtonStep_def]; linarith

/-- Under `ConvexOn ℝ univ g`, `Differentiable ℝ g`, `g' > 0`, and `g xStar = 0`, every iterate
from `m = 1` onward satisfies `xStar ≤ scalarNewtonIter g x₀ (m + 1)`. -/
theorem le_scalarNewtonIter_succ_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) (m : ℕ) :
    xStar ≤ scalarNewtonIter g x₀ (m + 1) :=
  le_scalarNewtonStep_of_convexOn hg_conv hg_diff hg_pos hroot (scalarNewtonIter g x₀ m)

/-- Under `ConvexOn ℝ univ g`, `Differentiable ℝ g`, `g' > 0`, and `g xStar = 0`, all post-initial
residuals satisfy `0 ≤ g (scalarNewtonIter g x₀ (m + 1))`. -/
theorem nonneg_eval_scalarNewtonIter_succ_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) (m : ℕ) :
    0 ≤ g (scalarNewtonIter g x₀ (m + 1)) := by
  rw [← hroot]
  exact (strictMono_of_deriv_pos hg_pos).monotone
    (le_scalarNewtonIter_succ_of_convexOn hg_conv hg_diff hg_pos hroot x₀ m)

/-- Under `ConvexOn ℝ univ g`, `Differentiable ℝ g`, `g' > 0`, and `g xStar = 0`, the Newton
sequence decreases monotonically from `m = 1` onward. -/
theorem scalarNewtonIter_succ_le_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) (m : ℕ) :
    scalarNewtonIter g x₀ (m + 2) ≤ scalarNewtonIter g x₀ (m + 1) := by
  have hdiv : 0 ≤ g (scalarNewtonIter g x₀ (m + 1)) / deriv g (scalarNewtonIter g x₀ (m + 1)) :=
    div_nonneg (nonneg_eval_scalarNewtonIter_succ_of_convexOn hg_conv hg_diff hg_pos hroot x₀ m)
      (hg_pos _).le
  rw [scalarNewtonIter_succ, scalarNewtonStep_def]; linarith

/-- **Global monotone scalar Newton convergence (convex case)**: if `g : ℝ → ℝ` is convex on `ℝ`,
differentiable with `0 < deriv g x` everywhere, and `g xStar = 0`, then `scalarNewtonIter g x₀`
converges to `xStar` from every initial guess `x₀ : ℝ`. -/
theorem tendsto_scalarNewtonIter_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) :
    Tendsto (scalarNewtonIter g x₀) atTop (nhds xStar) := by
  let u : ℕ → ℝ := fun m ↦ scalarNewtonIter g x₀ (m + 1)
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun m ↦
    scalarNewtonIter_succ_le_of_convexOn hg_conv hg_diff hg_pos hroot x₀ m
  have hu_bdd : BddBelow (range u) := ⟨xStar, by
    rintro _ ⟨m, rfl⟩; exact le_scalarNewtonIter_succ_of_convexOn hg_conv hg_diff hg_pos hroot x₀ m⟩
  let xBar : ℝ := sInf (range u)
  have hu_tendsto : Tendsto u atTop (nhds xBar) :=
    tendsto_atTop_isGLB hu_anti (isGLB_csInf (range_nonempty u) hu_bdd)
  have hderiv_mono : Monotone (deriv g) :=
    monotoneOn_univ.mp (hg_conv.monotoneOn_deriv fun x _ ↦ hg_diff x)
  have hg_upper : ∀ m : ℕ, g (u m) ≤ deriv g (u 0) * (u m - u (m + 1)) := fun m ↦ by
    have hd_pos : 0 < deriv g (u m) := hg_pos (u m)
    have hstep_eq : u (m + 1) = u m - g (u m) / deriv g (u m) := rfl
    have hsub : u m - u (m + 1) = g (u m) / deriv g (u m) := by linarith
    rw [show g (u m) = deriv g (u m) * (u m - u (m + 1)) by rw [hsub, mul_div_cancel₀ _ hd_pos.ne']]
    exact mul_le_mul_of_nonneg_right (hderiv_mono (hu_anti (Nat.zero_le m)))
      (sub_nonneg.mpr (hu_anti (Nat.le_succ m)))
  have hrhs_tendsto : Tendsto (fun m ↦ deriv g (u 0) * (u m - u (m + 1))) atTop (nhds 0) := by
    have hdiff_zero : Tendsto (fun m ↦ u m - u (m + 1)) atTop (nhds 0) := by
      simpa using hu_tendsto.sub ((tendsto_add_atTop_iff_nat 1).mpr hu_tendsto)
    simpa using hdiff_zero.const_mul (deriv g (u 0))
  have hgu_zero : Tendsto (fun m ↦ g (u m)) atTop (nhds 0) :=
    squeeze_zero (nonneg_eval_scalarNewtonIter_succ_of_convexOn hg_conv hg_diff hg_pos hroot x₀)
      hg_upper hrhs_tendsto
  have hxBar_eq : xBar = xStar := (eq_root_iff_of_deriv_pos hg_pos hroot xBar).mp
    (tendsto_nhds_unique ((hg_diff.continuous.tendsto xBar).comp hu_tendsto) hgu_zero)
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hxBar_eq ▸ hu_tendsto

/-- When `0 < deriv g x` everywhere and `g xStar = 0`, `xStar` is both the unique root of `g` and
the unique fixed point of `scalarNewtonStep g`. -/
theorem scalarNewtonStep_eq_self_iff_eq_root {g : ℝ → ℝ} {xStar : ℝ}
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (y : ℝ) :
    (g y = 0 ↔ y = xStar) ∧ (scalarNewtonStep g y = y ↔ y = xStar) :=
  ⟨eq_root_iff_of_deriv_pos hg_pos hroot y,
    (scalarNewtonStep_eq_self_iff (hg_pos y).ne').trans (eq_root_iff_of_deriv_pos hg_pos hroot y)⟩

/-- Global `ConvergesScalarNewtonToRoot g x₀` for convex differentiable strictly increasing `g`. -/
theorem convergesScalarNewtonToRoot_of_convexOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) :
    ConvergesScalarNewtonToRoot g x₀ :=
  ⟨xStar, hroot, tendsto_scalarNewtonIter_of_convexOn hg_conv hg_diff hg_pos hroot x₀⟩

private lemma hasDerivAt_dual_neg {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) (x : ℝ) :
    HasDerivAt (fun y ↦ -g (-y)) (deriv g (-x)) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := by convert (hasDerivAt_id' x).neg using 1
  have hcomp : HasDerivAt (fun y ↦ g (-y)) (deriv g (-x) * (-1)) x :=
    (hg_diff (-x)).hasDerivAt.comp x hneg
  convert hcomp.neg using 1; ring

private lemma concave_dual_convex {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ univ g)
    (hg_diff : Differentiable ℝ g) (hg_pos : ∀ x : ℝ, 0 < deriv g x) :
    ConvexOn ℝ univ (fun x ↦ -g (-x)) ∧ Differentiable ℝ (fun x ↦ -g (-x)) ∧
      (∀ x : ℝ, 0 < deriv (fun y ↦ -g (-y)) x) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun x ↦ (hasDerivAt_dual_neg hg_diff x).differentiableAt,
    fun x ↦ by rw [(hasDerivAt_dual_neg hg_diff x).deriv]; exact hg_pos (-x)⟩
  have h := hg_conc.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]; linarith

private lemma scalarNewtonStep_dual_neg {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) (x : ℝ) :
    scalarNewtonStep g x = -scalarNewtonStep (fun y ↦ -g (-y)) (-x) := by
  rw [scalarNewtonStep_def, scalarNewtonStep_def, (hasDerivAt_dual_neg hg_diff (-x)).deriv]
  simp only [neg_neg]; ring

private lemma scalarNewtonIter_dual_neg {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter g x₀ n = -scalarNewtonIter (fun y ↦ -g (-y)) (-x₀) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, ih, scalarNewtonStep_dual_neg hg_diff, neg_neg,
      scalarNewtonIter_succ]

/-- For concave differentiable `g : ℝ → ℝ` with `g' > 0` and `g xStar = 0`, `N_g(x) ≤ xStar`. -/
theorem scalarNewtonStep_le_of_concaveOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x : ℝ) :
    scalarNewtonStep g x ≤ xStar := by
  obtain ⟨hconv, hdiff', hpos'⟩ := concave_dual_convex hg_conc hg_diff hg_pos
  have hle := le_scalarNewtonStep_of_convexOn hconv hdiff' hpos'
    (xStar := -xStar) (by simp [hroot]) (-x)
  rw [scalarNewtonStep_dual_neg hg_diff x]; linarith

/-- Under `ConcaveOn ℝ univ g`, `Differentiable ℝ g`, `g' > 0`, and `g xStar = 0`, every post-step
iterate satisfies `x_{m + 1} ≤ xStar`, `g(x_{m + 1}) ≤ 0`, and `x_{m + 1} ≤ x_{m + 2}`. -/
theorem scalarNewtonIter_succ_le_and_mono_of_concaveOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) (m : ℕ) :
    scalarNewtonIter g x₀ (m + 1) ≤ xStar ∧ g (scalarNewtonIter g x₀ (m + 1)) ≤ 0 ∧
      scalarNewtonIter g x₀ (m + 1) ≤ scalarNewtonIter g x₀ (m + 2) := by
  obtain ⟨hconv, hdiff', hpos'⟩ := concave_dual_convex hg_conc hg_diff hg_pos
  have hroot' : (fun y ↦ -g (-y)) (-xStar) = 0 := by simp [hroot]
  have hbound := le_scalarNewtonIter_succ_of_convexOn hconv hdiff' hpos' hroot' (-x₀) m
  have hanti := scalarNewtonIter_succ_le_of_convexOn hconv hdiff' hpos' hroot' (-x₀) m
  have hle : scalarNewtonIter g x₀ (m + 1) ≤ xStar := by
    rw [scalarNewtonIter_dual_neg hg_diff x₀ (m + 1)]; linarith
  have hstep : scalarNewtonIter g x₀ (m + 1) ≤ scalarNewtonIter g x₀ (m + 2) := by
    rw [scalarNewtonIter_dual_neg hg_diff x₀ (m + 1),
      scalarNewtonIter_dual_neg hg_diff x₀ (m + 2)]; linarith
  exact ⟨hle, hroot ▸ (strictMono_of_deriv_pos hg_pos).monotone hle, hstep⟩

/-- **Global monotone scalar Newton convergence (concave case)**: if `g : ℝ → ℝ` is concave on
`ℝ`, differentiable with `0 < deriv g x` everywhere, and `g xStar = 0`, then `scalarNewtonIter g x₀`
converges to `xStar` from every initial guess `x₀ : ℝ`. -/
theorem tendsto_scalarNewtonIter_of_concaveOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) :
    Tendsto (scalarNewtonIter g x₀) atTop (nhds xStar) := by
  obtain ⟨hconv, hdiff', hpos'⟩ := concave_dual_convex hg_conc hg_diff hg_pos
  have ht := tendsto_scalarNewtonIter_of_convexOn hconv hdiff' hpos'
    (xStar := -xStar) (by simp [hroot]) (-x₀)
  have hneg : Tendsto (fun n ↦ -scalarNewtonIter (fun y ↦ -g (-y)) (-x₀) n) atTop (nhds xStar) := by
    simpa using ht.neg
  exact hneg.congr fun n ↦ (scalarNewtonIter_dual_neg hg_diff x₀ n).symm

/-- Global `ConvergesScalarNewtonToRoot g x₀` for concave differentiable strictly increasing `g`. -/
theorem convergesScalarNewtonToRoot_of_concaveOn {g : ℝ → ℝ} {xStar : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg_pos : ∀ x : ℝ, 0 < deriv g x) (hroot : g xStar = 0) (x₀ : ℝ) :
    ConvergesScalarNewtonToRoot g x₀ :=
  ⟨xStar, hroot, tendsto_scalarNewtonIter_of_concaveOn hg_conc hg_diff hg_pos hroot x₀⟩

end MonotoneScalarNewton

/-! ### 4. Smooth S-Shaped Inflection Counterexample (`g(x) = x / √(1 + x²)`) -/

section SShapedCounterexample

/-- Canonical smooth S-shaped strictly increasing scalar flux witness `g_S(x) = x / √(1 + x²)`,
with unique root `0`, inflection point `0`, and Newton map `N_{g_S}(x) = -x³`. -/
def sShapedFluxWitness (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

theorem sShapedFluxWitness_def (x : ℝ) :
    sShapedFluxWitness x = x / Real.sqrt (1 + x ^ 2) := by rfl

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos x)

@[simp, grind =] theorem sShapedFluxWitness_zero : sShapedFluxWitness 0 = 0 := by
  simp [sShapedFluxWitness_def]

@[simp, grind =] theorem sShapedFluxWitness_neg (x : ℝ) :
    sShapedFluxWitness (-x) = -sShapedFluxWitness x := by
  rw [sShapedFluxWitness_def, sShapedFluxWitness_def]; ring_nf

/-- `sShapedFluxWitness` is infinitely smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sShapedFluxWitness : ContDiff ℝ (⊤ : ℕ∞) sShapedFluxWitness :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ (one_add_sq_pos x).ne')
    fun x ↦ (sqrt_one_add_sq_pos x).ne'

/-- `sShapedFluxWitness` is differentiable everywhere on `ℝ`. -/
theorem differentiable_sShapedFluxWitness : Differentiable ℝ sShapedFluxWitness :=
  contDiff_sShapedFluxWitness.differentiable (by decide)

private lemma hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  convert hpoly.sqrt (one_add_sq_pos x).ne' using 1; field_simp [hs_ne]

private lemma hasDerivAt_sShapedFluxWitness (x : ℝ) :
    HasDerivAt sShapedFluxWitness (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
  have hdiv : HasDerivAt sShapedFluxWitness
      ((1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        Real.sqrt (1 + x ^ 2) ^ 2) x :=
    (hasDerivAt_id' x).div (hasDerivAt_sqrt_one_add_sq x) hs_ne
  convert hdiv using 1; field_simp [hs_ne]; linear_combination -hsq

/-- Exact first derivative `g_S'(x) = 1 / √(1 + x²)³` for all `x : ℝ`. -/
theorem deriv_sShapedFluxWitness (x : ℝ) :
    deriv sShapedFluxWitness x = 1 / Real.sqrt (1 + x ^ 2) ^ 3 :=
  (hasDerivAt_sShapedFluxWitness x).deriv

/-- Strict positivity `0 < deriv sShapedFluxWitness x` everywhere on `ℝ`. -/
theorem deriv_sShapedFluxWitness_pos (x : ℝ) : 0 < deriv sShapedFluxWitness x := by
  rw [deriv_sShapedFluxWitness]; have hs := sqrt_one_add_sq_pos x; positivity

/-- `sShapedFluxWitness` is strictly increasing on all of `ℝ`. -/
theorem strictMono_sShapedFluxWitness : StrictMono sShapedFluxWitness :=
  strictMono_of_deriv_pos deriv_sShapedFluxWitness_pos

@[simp, grind =] theorem sShapedFluxWitness_eq_zero_iff {x : ℝ} :
    sShapedFluxWitness x = 0 ↔ x = 0 :=
  eq_root_iff_of_deriv_pos deriv_sShapedFluxWitness_pos sShapedFluxWitness_zero x

/-- Exact second derivative `g_S''(x) = -3 * x / √(1 + x²)⁵`, switching curvature across `0`. -/
theorem deriv_deriv_sShapedFluxWitness (x : ℝ) :
    deriv (deriv sShapedFluxWitness) x = -3 * x / Real.sqrt (1 + x ^ 2) ^ 5 := by
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hpow3 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2) ^ 3)
      (3 * Real.sqrt (1 + x ^ 2) ^ (3 - 1) * (x / Real.sqrt (1 + x ^ 2))) x :=
    (hasDerivAt_sqrt_one_add_sq x).pow 3
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / Real.sqrt (1 + y ^ 2) ^ 3)
      ((0 * Real.sqrt (1 + x ^ 2) ^ 3 -
        1 * (3 * Real.sqrt (1 + x ^ 2) ^ (3 - 1) * (x / Real.sqrt (1 + x ^ 2)))) /
        (Real.sqrt (1 + x ^ 2) ^ 3) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hpow3 (pow_ne_zero 3 hs_ne)
  rw [show deriv sShapedFluxWitness = fun y : ℝ ↦ 1 / Real.sqrt (1 + y ^ 2) ^ 3 from
    funext deriv_sShapedFluxWitness, hinv.deriv]
  field_simp [hs_ne]; norm_num; ring

@[simp, grind =] theorem deriv_deriv_sShapedFluxWitness_zero :
    deriv (deriv sShapedFluxWitness) 0 = 0 := by simp [deriv_deriv_sShapedFluxWitness]

/-- `sShapedFluxWitness` is strictly convex (`deriv² > 0`) on `(-∞, 0)`. -/
theorem deriv_deriv_sShapedFluxWitness_pos_of_neg {x : ℝ} (hx : x < 0) :
    0 < deriv (deriv sShapedFluxWitness) x := by
  rw [deriv_deriv_sShapedFluxWitness]
  exact div_pos (by linarith) (pow_pos (sqrt_one_add_sq_pos x) 5)

/-- `sShapedFluxWitness` is strictly concave (`deriv² < 0`) on `(0, ∞)`. -/
theorem deriv_deriv_sShapedFluxWitness_neg_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv sShapedFluxWitness) x < 0 := by
  rw [deriv_deriv_sShapedFluxWitness]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (sqrt_one_add_sq_pos x) 5)

@[simp, grind =] theorem scalarNewtonStep_sShapedFluxWitness (x : ℝ) :
    scalarNewtonStep sShapedFluxWitness x = -x ^ 3 := by
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
  rw [scalarNewtonStep_def, sShapedFluxWitness_def, deriv_sShapedFluxWitness]
  field_simp [hs_ne]; linear_combination -x * hsq

/-- Closed-form period-`2` alternation `x_n = (-1)^n` from `x₀ = 1` on `sShapedFluxWitness`. -/
theorem scalarNewtonIter_sShapedFluxWitness_one (n : ℕ) :
    scalarNewtonIter sShapedFluxWitness 1 n = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, ih, scalarNewtonStep_sShapedFluxWitness, ← pow_mul, mul_comm,
      pow_mul]
    norm_num; rw [pow_succ, mul_neg_one]

/-- Even iterates from `x₀ = 1` equal `1`. -/
theorem scalarNewtonIter_sShapedFluxWitness_one_even (k : ℕ) :
    scalarNewtonIter sShapedFluxWitness 1 (2 * k) = 1 := by
  rw [scalarNewtonIter_sShapedFluxWitness_one, pow_mul]; norm_num

/-- Odd iterates from `x₀ = 1` equal `-1`. -/
theorem scalarNewtonIter_sShapedFluxWitness_one_odd (k : ℕ) :
    scalarNewtonIter sShapedFluxWitness 1 (2 * k + 1) = -1 := by
  rw [scalarNewtonIter_sShapedFluxWitness_one, pow_add, pow_mul]; norm_num

/-- Starting from `x₀ = 1`, `scalarNewtonIter sShapedFluxWitness 1` has no limit in `ℝ`. -/
theorem not_tendsto_scalarNewtonIter_sShapedFluxWitness_one (L : ℝ) :
    ¬ Tendsto (scalarNewtonIter sShapedFluxWitness 1) atTop (nhds L) := by
  intro ht
  have heven_idx : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ k) (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id
  have hodd_idx : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ k)
      (fun k ↦ le_trans (Nat.le_mul_of_pos_left k two_pos) (Nat.le_succ _)) tendsto_id
  have heven_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds L) :=
    (ht.comp heven_idx).congr scalarNewtonIter_sShapedFluxWitness_one_even
  have hodd_lim : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (nhds L) :=
    (ht.comp hodd_idx).congr scalarNewtonIter_sShapedFluxWitness_one_odd
  linarith [tendsto_nhds_unique heven_lim tendsto_const_nhds,
    tendsto_nhds_unique hodd_lim tendsto_const_nhds]

/-- Raw scalar Newton's method fails to converge to the unique root of `sShapedFluxWitness` from
`x₀ = 1`. -/
theorem not_convergesScalarNewtonToRoot_sShapedFluxWitness_one :
    ¬ ConvergesScalarNewtonToRoot sShapedFluxWitness 1 := by
  rintro ⟨xStar, _, ht⟩; exact not_tendsto_scalarNewtonIter_sShapedFluxWitness_one xStar ht

/-- Superexponential magnitude formula `|x_n| = |x₀| ^ (3 ^ n)` on `sShapedFluxWitness`. -/
theorem abs_scalarNewtonIter_sShapedFluxWitness (x₀ : ℝ) (n : ℕ) :
    |scalarNewtonIter sShapedFluxWitness x₀ n| = |x₀| ^ (3 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, scalarNewtonStep_sShapedFluxWitness, abs_neg, abs_pow, ih,
      ← pow_mul, pow_succ]

/-- For `1 < |x₀|`, Newton iterates on `sShapedFluxWitness` diverge in magnitude to `+∞`. -/
theorem tendsto_abs_scalarNewtonIter_sShapedFluxWitness_atTop {x₀ : ℝ} (hx₀ : 1 < |x₀|) :
    Tendsto (fun n ↦ |scalarNewtonIter sShapedFluxWitness x₀ n|) atTop atTop := by
  simp_rw [abs_scalarNewtonIter_sShapedFluxWitness]
  exact (tendsto_pow_atTop_atTop_of_one_lt hx₀).comp
    (tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun _ ↦ (Nat.lt_pow_self (by decide : 1 < 3)).le) tendsto_id)

end SShapedCounterexample

/-! ### 5. Maximum-Step Damping (Appleyard Chopping) and Box Clamping -/

section DampedCorrector

/-- Appleyard maximum-step chopping `chop_{dMax}(δ) = max(-dMax, min(dMax, δ))`. -/
def chopStep (dMax delta : ℝ) : ℝ := max (-dMax) (min dMax delta)

theorem chopStep_def (dMax delta : ℝ) :
    chopStep dMax delta = max (-dMax) (min dMax delta) := by rfl

@[simp, grind =] theorem chopStep_zero_left (delta : ℝ) : chopStep 0 delta = 0 := by
  simp [chopStep_def]

@[simp, grind =] theorem chopStep_eq_self_of_abs_le {dMax delta : ℝ} (h : |delta| ≤ dMax) :
    chopStep dMax delta = delta := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩; rw [chopStep_def, min_eq_right hhi, max_eq_right hlo]

@[grind =] theorem chopStep_zero_right {dMax : ℝ} (hd : 0 ≤ dMax) : chopStep dMax 0 = 0 :=
  chopStep_eq_self_of_abs_le (by simpa using hd)

/-- Odd symmetry `chopStep dMax (-δ) = -chopStep dMax δ` for `0 ≤ dMax`. -/
theorem chopStep_neg {dMax delta : ℝ} (hd : 0 ≤ dMax) :
    chopStep dMax (-delta) = -chopStep dMax delta := by
  rcases le_total delta (-dMax) with h1 | h1
  · have hmax1 : chopStep dMax delta = -dMax := by
      rw [chopStep_def, min_eq_right (by linarith), max_eq_left h1]
    have hmax2 : chopStep dMax (-delta) = dMax := by
      rw [chopStep_def, min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [hmax1, hmax2, neg_neg]
  · rcases le_total delta dMax with h2 | h2
    · rw [chopStep_eq_self_of_abs_le (abs_le.mpr ⟨h1, h2⟩),
        chopStep_eq_self_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · have hmax1 : chopStep dMax delta = dMax := by
        rw [chopStep_def, min_eq_left h2, max_eq_right (by linarith)]
      have hmax2 : chopStep dMax (-delta) = -dMax := by
        rw [chopStep_def, min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hmax1, hmax2]

/-- For `0 ≤ dMax`, `chopStep dMax delta` lies in `[-dMax, dMax]`. -/
theorem chopStep_mem_Icc {dMax : ℝ} (hd : 0 ≤ dMax) (delta : ℝ) :
    chopStep dMax delta ∈ Icc (-dMax) dMax :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Magnitude bound `|chopStep dMax delta| ≤ dMax` for `0 ≤ dMax`. -/
theorem abs_chopStep_le {dMax : ℝ} (hd : 0 ≤ dMax) (delta : ℝ) :
    |chopStep dMax delta| ≤ dMax := abs_le.mpr (chopStep_mem_Icc hd delta)

/-- Positive-sign preservation: if `0 < dMax` and `0 < delta`, then `0 < chopStep dMax delta`. -/
theorem chopStep_pos_of_pos {dMax delta : ℝ} (hd : 0 < dMax) (hdelta : 0 < delta) :
    0 < chopStep dMax delta := lt_of_lt_of_le (lt_min hd hdelta) (le_max_right _ _)

/-- Negative-sign preservation: if `0 < dMax` and `delta < 0`, then `chopStep dMax delta < 0`. -/
theorem chopStep_neg_of_neg {dMax delta : ℝ} (hd : 0 < dMax) (hdelta : delta < 0) :
    chopStep dMax delta < 0 :=
  max_lt (neg_neg_of_pos hd) (lt_of_le_of_lt (min_le_right _ _) hdelta)

/-- Nonnegative alignment `0 ≤ delta * chopStep dMax delta` for `0 ≤ dMax`. -/
theorem mul_chopStep_nonneg {dMax : ℝ} (hd : 0 ≤ dMax) (delta : ℝ) :
    0 ≤ delta * chopStep dMax delta := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  · rcases lt_trichotomy delta 0 with hneg | rfl | hpos
    · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (chopStep_neg_of_neg hd_pos hneg).le
    · simp
    · exact mul_nonneg hpos.le (chopStep_pos_of_pos hd_pos hpos).le

/-- Strict descent-direction preservation: if `0 < dMax` and `delta ≠ 0`, then
`0 < delta * chopStep dMax delta`. -/
theorem mul_chopStep_pos {dMax delta : ℝ} (hd : 0 < dMax) (hdelta : delta ≠ 0) :
    0 < delta * chopStep dMax delta := by
  rcases hdelta.lt_or_gt with hneg | hpos
  · exact mul_pos_of_neg_of_neg hneg (chopStep_neg_of_neg hd hneg)
  · exact mul_pos hpos (chopStep_pos_of_pos hd hpos)

/-- Interval projection (box clamping) `Π_{[a, b]}(y) = max(a, min(b, y))` onto `[a, b]`. -/
def clampInterval (a b y : ℝ) : ℝ := max a (min b y)

theorem clampInterval_def (a b y : ℝ) : clampInterval a b y = max a (min b y) := by rfl

@[simp, grind =] theorem clampInterval_self (a y : ℝ) : clampInterval a a y = a := by
  simp [clampInterval_def]

@[simp, grind =] theorem clampInterval_eq_self_of_mem {a b y : ℝ} (hy : y ∈ Icc a b) :
    clampInterval a b y = y := by rw [clampInterval_def, min_eq_right hy.2, max_eq_right hy.1]

@[grind =] theorem clampInterval_left {a b : ℝ} (hab : a ≤ b) : clampInterval a b a = a :=
  clampInterval_eq_self_of_mem ⟨le_rfl, hab⟩

@[grind =] theorem clampInterval_right {a b : ℝ} (hab : a ≤ b) : clampInterval a b b = b :=
  clampInterval_eq_self_of_mem ⟨hab, le_rfl⟩

/-- When `a ≤ b`, `clampInterval a b y` always belongs to `[a, b]`. -/
theorem clampInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    clampInterval a b y ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

@[simp, grind =] theorem clampInterval_idem {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    clampInterval a b (clampInterval a b y) = clampInterval a b y :=
  clampInterval_eq_self_of_mem (clampInterval_mem_Icc hab y)

/-- `clampInterval a b` is monotone on `ℝ`. -/
theorem monotone_clampInterval (a b : ℝ) : Monotone (clampInterval a b) :=
  fun _ _ hxy ↦ max_le_max_left a (min_le_min_left b hxy)

/-- `clampInterval a b` is `1`-Lipschitz: `|Π(y₁) - Π(y₂)| ≤ |y₁ - y₂|`. -/
theorem abs_clampInterval_sub_le (a b y₁ y₂ : ℝ) :
    |clampInterval a b y₁ - clampInterval a b y₂| ≤ |y₁ - y₂| := by
  have h1 := abs_max_sub_max_le_max a (min b y₁) a (min b y₂)
  have h2 := abs_min_sub_min_le_max b y₁ b y₂
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg (min b y₁ - min b y₂))] at h1
  rw [max_eq_right (abs_nonneg (y₁ - y₂))] at h2
  exact h1.trans h2

/-- Bundled `LipschitzWith 1` property of `clampInterval a b`. -/
theorem lipschitzWith_clampInterval (a b : ℝ) : LipschitzWith 1 (clampInterval a b) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [Real.dist_eq] using abs_clampInterval_sub_le a b y₁ y₂

/-- `chopStep dMax` is `1`-Lipschitz on `ℝ`. -/
theorem abs_chopStep_sub_le (dMax δ₁ δ₂ : ℝ) :
    |chopStep dMax δ₁ - chopStep dMax δ₂| ≤ |δ₁ - δ₂| :=
  abs_clampInterval_sub_le (-dMax) dMax δ₁ δ₂

/-- Bundled `LipschitzWith 1` property of `chopStep dMax`. -/
theorem lipschitzWith_chopStep (dMax : ℝ) : LipschitzWith 1 (chopStep dMax) :=
  lipschitzWith_clampInterval (-dMax) dMax

/-- Non-expansiveness toward any target `xStar ∈ [a, b]`. -/
theorem abs_clampInterval_sub_le_of_mem {a b xStar : ℝ} (hxStar : xStar ∈ Icc a b) (y : ℝ) :
    |clampInterval a b y - xStar| ≤ |y - xStar| := by
  simpa [clampInterval_eq_self_of_mem hxStar] using abs_clampInterval_sub_le a b y xStar

/-- Safeguarded corrector update `x⁺ = Π_{[a, b]}(x + chop_{dMax}(δ))`. -/
def safeguardedUpdate (a b dMax x delta : ℝ) : ℝ := clampInterval a b (x + chopStep dMax delta)

theorem safeguardedUpdate_def (a b dMax x delta : ℝ) :
    safeguardedUpdate a b dMax x delta = clampInterval a b (x + chopStep dMax delta) := by rfl

@[simp, grind =] theorem safeguardedUpdate_zero_delta {a b dMax x : ℝ} (hd : 0 ≤ dMax)
    (hx : x ∈ Icc a b) : safeguardedUpdate a b dMax x 0 = x := by
  rw [safeguardedUpdate_def, chopStep_zero_right hd, add_zero, clampInterval_eq_self_of_mem hx]

/-- Every safeguarded update lies in `[a, b]` whenever `a ≤ b`. -/
theorem safeguardedUpdate_mem_Icc {a b : ℝ} (hab : a ≤ b) (dMax x delta : ℝ) :
    safeguardedUpdate a b dMax x delta ∈ Icc a b :=
  clampInterval_mem_Icc hab (x + chopStep dMax delta)

/-- Starting at `x ∈ [a, b]` with `0 ≤ dMax`, `|safeguardedUpdate a b dMax x delta - x| ≤ dMax`. -/
theorem abs_safeguardedUpdate_sub_self_le {a b dMax x : ℝ} (hx : x ∈ Icc a b) (hd : 0 ≤ dMax)
    (delta : ℝ) : |safeguardedUpdate a b dMax x delta - x| ≤ dMax := by
  calc
    |safeguardedUpdate a b dMax x delta - x|
        = |clampInterval a b (x + chopStep dMax delta) - clampInterval a b x| := by
          rw [safeguardedUpdate_def, clampInterval_eq_self_of_mem hx]
    _ ≤ |(x + chopStep dMax delta) - x| := abs_clampInterval_sub_le a b _ x
    _ = |chopStep dMax delta| := by ring_nf
    _ ≤ dMax := abs_chopStep_le hd delta

/-- When `|delta| ≤ dMax` and `xStar ∈ [a, b]`, clamping never degrades proximity to `xStar`. -/
theorem abs_safeguardedUpdate_sub_target_le {a b dMax x delta xStar : ℝ}
    (hd : |delta| ≤ dMax) (hxStar : xStar ∈ Icc a b) :
    |safeguardedUpdate a b dMax x delta - xStar| ≤ |x + delta - xStar| := by
  rw [safeguardedUpdate_def, chopStep_eq_self_of_abs_le hd]
  exact abs_clampInterval_sub_le_of_mem hxStar (x + delta)

end DampedCorrector

end PaperLib.NumericalAnalysis.HomotopyContinuation

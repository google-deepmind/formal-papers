/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Mean-Squared $(L_0, L_1)$-Smoothness and Exponential Moment Growth

Stochastic symmetric $(\mathcal{L}_0, \mathcal{L}_1)$-smoothness for random vector fields
`g : Ω → E → E` on a real inner product space `E` measured in an arbitrary dual norm
`StrongDual ℝ F` induced by a continuous linear equivalence `e : E ≃L[ℝ] F` (via
`NonsmoothOptimization.dualOfInner e`). Under `[IsProbabilityMeasure μ]`, Grönwall integration
along line segments yields the exponential growth bound on local second moments and the
quadratic exponential increment estimate of Chen et al. (2023).

## Main declarations (`namespace Optimization`)

- **Elementary scalar bounds**: `Optimization.exp_sub_one_sq_le_four_thirds_mul_sq_exp_twelve_sq`,
  `Optimization.sq_add_le_three_halves_sq_add_three_sq`.
- **Mean-squared relaxed gradient Lipschitzness**:
  `Optimization.IsMeanSquaredRelaxedGradLipschitz` (`_def`, `_iff`, `.nonneg_left`,
  `.nonneg_right`, `.continuous`, `.aestronglyMeasurable`, `.memLp_segment_sSup`,
  `.memLp_dualOfInner`, `.integrable_sq_dualOfInner`, `.integrable_sq_diff`,
  `.integrable_sq_rhs`, `.integral_sub_sq_le`, `.mono`) and constructors
  `Optimization.isMeanSquaredRelaxedGradLipschitz_of_pointwise`,
  `Optimization.isMeanSquaredRelaxedGradLipschitz_of_const`,
  `Optimization.isMeanSquaredRelaxedGradLipschitz_of_lipschitz`.
- **Exponential second-moment & increment bounds**:
  `Optimization.IsMeanSquaredRelaxedGradLipschitz.norm_l2_le_mul_exp`,
  `Optimization.IsMeanSquaredRelaxedGradLipschitz.integral_norm_sq_le_exp`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.exists_isMeanSquaredRelaxedGradLipschitz_bernoulli_witness`,
  `Optimization.exists_isMeanSquaredRelaxedGradLipschitz_exp_witness`.

## References

* Sarit Khirirat, Abdurakhmon Sadiev, Yury Demidovich, Peter Richtárik, *Better LMO-based
  Momentum Methods with Second-Order Information*, arXiv:2512.13227 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Optimization

/-! ### 1. Elementary Exponential and Quadratic Inequalities -/

section ScalarInequalities

/-- Exponential-quadratic domination inequality on `[0, ∞)`:
`(exp u - 1) ^ 2 ≤ (4 / 3) * u ^ 2 * exp (12 * u ^ 2)` for all `u ≥ 0`. -/
theorem exp_sub_one_sq_le_four_thirds_mul_sq_exp_twelve_sq {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp u - 1) ^ 2 ≤ (4 / 3 : ℝ) * u ^ 2 * Real.exp (12 * u ^ 2) := by
  have h1 : Real.exp (u - 6 * u ^ 2) ≤ 24 / 23 := by
    have hpoly : u - 6 * u ^ 2 ≤ 1 / 24 := by nlinarith [sq_nonneg (u - 1 / 12)]
    have h24 : (23 / 24 : ℝ) ≤ Real.exp (-1 / 24) := by
      linarith [Real.add_one_le_exp (-1 / 24 : ℝ)]
    have hexp24 : Real.exp (1 / 24 : ℝ) ≤ 24 / 23 := by
      rw [show (1 / 24 : ℝ) = -(-1 / 24) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by simpa [inv_div] using h24)
    exact (Real.exp_le_exp.2 hpoly).trans hexp24
  have h2 : Real.exp u - 1 ≤ u * Real.exp u := by
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at hmul
    linarith
  have h3 : Real.exp u - 1 ≤ (24 / 23 : ℝ) * u * Real.exp (6 * u ^ 2) := by
    have hexp : Real.exp u ≤ (24 / 23 : ℝ) * Real.exp (6 * u ^ 2) := by
      calc Real.exp u = Real.exp (u - 6 * u ^ 2) * Real.exp (6 * u ^ 2) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ (24 / 23 : ℝ) * Real.exp (6 * u ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc Real.exp u - 1 ≤ u * Real.exp u := h2
      _ ≤ u * ((24 / 23 : ℝ) * Real.exp (6 * u ^ 2)) := mul_le_mul_of_nonneg_left hexp hu
      _ = (24 / 23 : ℝ) * u * Real.exp (6 * u ^ 2) := by ring
  have h0 : 0 ≤ Real.exp u - 1 := sub_nonneg.2 (Real.one_le_exp hu)
  have hsq : (Real.exp u - 1) ^ 2 ≤ ((24 / 23 : ℝ) * u * Real.exp (6 * u ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h0 h3 2
  have hconst : ((24 / 23 : ℝ)) ^ 2 ≤ 4 / 3 := by norm_num
  calc (Real.exp u - 1) ^ 2
      ≤ ((24 / 23 : ℝ) * u * Real.exp (6 * u ^ 2)) ^ 2 := hsq
    _ = (24 / 23 : ℝ) ^ 2 * (u ^ 2 * Real.exp (12 * u ^ 2)) := by
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]; ring_nf
    _ ≤ (4 / 3 : ℝ) * (u ^ 2 * Real.exp (12 * u ^ 2)) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)
    _ = (4 / 3 : ℝ) * u ^ 2 * Real.exp (12 * u ^ 2) := by ring

/-- Quadratic decoupling inequality `(a + b) ^ 2 ≤ (3 / 2) * (a ^ 2 + 2 * b ^ 2)`. -/
theorem sq_add_le_three_halves_sq_add_three_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ (3 / 2 : ℝ) * (a ^ 2 + 2 * b ^ 2) := by
  nlinarith [sq_nonneg (a - 2 * b)]

end ScalarInequalities

/-! ### 2. Mean-Squared Symmetric `(L₀, L₁)`-Lipschitz Stochastic Gradients -/

section DefinitionAndAPI

variable {Ω E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mΩ : MeasurableSpace Ω}

/-- Mean-squared symmetric `(ℒ₀, ℒ₁)`-Lipschitz stochastic gradient predicate on a real inner
product space `E` with dual norm on `StrongDual ℝ F` induced by `e : E ≃L[ℝ] F` via
`NonsmoothOptimization.dualOfInner e`. -/
def IsMeanSquaredRelaxedGradLipschitz (e : E ≃L[ℝ] F) (μ : Measure Ω)
    (ℒ₀ ℒ₁ : ℝ) (g : Ω → E → E) : Prop :=
  0 ≤ ℒ₀ ∧ 0 ≤ ℒ₁ ∧
  (∀ ω, Continuous (g ω)) ∧
  (∀ x : E, AEStronglyMeasurable (fun ω ↦ g ω x) μ) ∧
  (∀ x y : E, MemLp (fun ω ↦
    sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
      (ENNReal.ofReal 2) μ) ∧
  ∀ x y : E,
    ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
      (∫ ω, (ℒ₀ + ℒ₁ *
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ ^ 2

/-- Characterization equivalence for `Optimization.IsMeanSquaredRelaxedGradLipschitz`. -/
@[simp, grind =]
theorem isMeanSquaredRelaxedGradLipschitz_iff (e : E ≃L[ℝ] F) (μ : Measure Ω)
    (ℒ₀ ℒ₁ : ℝ) (g : Ω → E → E) :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g ↔
      0 ≤ ℒ₀ ∧ 0 ≤ ℒ₁ ∧
      (∀ ω, Continuous (g ω)) ∧
      (∀ x : E, AEStronglyMeasurable (fun ω ↦ g ω x) μ) ∧
      (∀ x y : E, MemLp (fun ω ↦
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
          (ENNReal.ofReal 2) μ) ∧
      ∀ x y : E,
        ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
          (∫ ω, (ℒ₀ + ℒ₁ *
            sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
              segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ ^ 2 := Iff.rfl

/-- Definitional unfolding of `Optimization.IsMeanSquaredRelaxedGradLipschitz`. -/
theorem isMeanSquaredRelaxedGradLipschitz_def (e : E ≃L[ℝ] F) (μ : Measure Ω)
    (ℒ₀ ℒ₁ : ℝ) (g : Ω → E → E) :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g =
      (0 ≤ ℒ₀ ∧ 0 ≤ ℒ₁ ∧
      (∀ ω, Continuous (g ω)) ∧
      (∀ x : E, AEStronglyMeasurable (fun ω ↦ g ω x) μ) ∧
      (∀ x y : E, MemLp (fun ω ↦
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
          (ENNReal.ofReal 2) μ) ∧
      ∀ x y : E,
        ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
          (∫ ω, (ℒ₀ + ℒ₁ *
            sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
              segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ ^ 2) :=
  propext (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g)

private lemma bddAbove_norm_dualOfInner_segment (e : E ≃L[ℝ] F) {h : E → E}
    (hh : Continuous h) (x y : E) :
    BddAbove ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (h u)‖) '' segment ℝ x y) := by
  rw [segment_eq_image' ℝ x y, Set.image_image]
  have hcont : Continuous (fun t : ℝ ↦
      ‖NonsmoothOptimization.dualOfInner e (h (x + t • (y - x)))‖) :=
    ((NonsmoothOptimization.continuous_dualOfInner e).comp
      (hh.comp (continuous_const.add (continuous_id.smul continuous_const)))).norm
  exact (isCompact_Icc.image hcont).bddAbove

private lemma sSup_norm_dualOfInner_segment_nonneg (e : E ≃L[ℝ] F) {h : E → E}
    (hh : Continuous h) (x y : E) :
    0 ≤ sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (h u)‖) '' segment ℝ x y) :=
  (norm_nonneg _).trans
    (le_csSup (bddAbove_norm_dualOfInner_segment e hh x y) ⟨x, left_mem_segment ℝ x y, rfl⟩)

private lemma sSup_norm_dualOfInner_segment_mono (e : E ≃L[ℝ] F) {h : E → E}
    (hh : Continuous h) {x y a b : E} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
    sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (h u)‖) '' segment ℝ a b) ≤
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (h u)‖) '' segment ℝ x y) := by
  refine csSup_le_csSup (bddAbove_norm_dualOfInner_segment e hh x y)
    ⟨‖NonsmoothOptimization.dualOfInner e (h a)‖, ⟨a, left_mem_segment ℝ a b, rfl⟩⟩ ?_
  have hconv : Convex ℝ (segment ℝ x y) := convex_segment x y
  exact Set.image_mono (hconv.segment_subset ha hb)

namespace IsMeanSquaredRelaxedGradLipschitz

variable {e : E ≃L[ℝ] F} {μ : Measure Ω} {ℒ₀ ℒ₁ : ℝ} {g : Ω → E → E}

/-- Nonnegativity of `ℒ₀`. -/
theorem nonneg_left (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) : 0 ≤ ℒ₀ :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.1

/-- Nonnegativity of `ℒ₁`. -/
theorem nonneg_right (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) : 0 ≤ ℒ₁ :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.2.1

/-- Sample-wise continuity of `g ω`. -/
theorem continuous (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (ω : Ω) :
    Continuous (g ω) :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.2.2.1 ω

/-- Measurability of `ω ↦ g ω x` at every point `x`. -/
theorem aestronglyMeasurable (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x : E) :
    AEStronglyMeasurable (fun ω ↦ g ω x) μ :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.2.2.2.1 x

/-- Square-integrability of the segment supremum majorant `M_ω(x, y)`. -/
theorem memLp_segment_sSup (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
      (ENNReal.ofReal 2) μ :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.2.2.2.2.1 x y

/-- `L^2(μ)` membership of `ω ↦ dualOfInner e (g ω x)` at every point `x`. -/
theorem memLp_dualOfInner (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x : E) :
    MemLp (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω x)) (ENNReal.ofReal 2) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω x)) μ :=
    (NonsmoothOptimization.continuous_dualOfInner e).comp_aestronglyMeasurable
      (h.aestronglyMeasurable x)
  refine (h.memLp_segment_sSup x x).mono' hm (Eventually.of_forall fun ω ↦ ?_)
  simp [segment_same]

/-- Integrability of `ω ↦ ‖dualOfInner e (g ω x)‖ ^ 2`. -/
theorem integrable_sq_dualOfInner (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g)
    (x : E) :
    Integrable (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (g ω x)‖ ^ 2) μ := by
  have h2 : MemLp (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (g ω x)‖) 2 μ := by
    simpa using (h.memLp_dualOfInner x).norm
  exact h2.integrable_sq

/-- Integrability of `ω ↦ ‖dualOfInner e (g ω x - g ω y)‖ ^ 2`. -/
theorem integrable_sq_diff (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    Integrable (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2) μ := by
  have hsub : MemLp (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖) 2 μ := by
    have hd : MemLp (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω x) -
        NonsmoothOptimization.dualOfInner e (g ω y)) (ENNReal.ofReal 2) μ :=
      (h.memLp_dualOfInner x).sub (h.memLp_dualOfInner y)
    simpa [NonsmoothOptimization.dualOfInner_sub] using hd.norm
  exact hsub.integrable_sq

/-- Integrability of the squared segment-supremum upper bound on finite measure spaces. -/
theorem integrable_sq_rhs [IsFiniteMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    Integrable (fun ω ↦ (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) ^ 2) μ := by
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using h.memLp_segment_sSup x y
  exact ((memLp_const ℒ₀).add (hM.const_mul ℒ₁)).integrable_sq

/-- Mean-squared relaxed Lipschitz gradient inequality between `x` and `y`. -/
theorem integral_sub_sq_le (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
      (∫ ω, (ℒ₀ + ℒ₁ *
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ ^ 2 :=
  (isMeanSquaredRelaxedGradLipschitz_iff e μ ℒ₀ ℒ₁ g).mp h |>.2.2.2.2.2 x y

/-- Parameter monotonicity of `IsMeanSquaredRelaxedGradLipschitz` on finite measure spaces. -/
theorem mono [IsFiniteMeasure μ] (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g)
    {ℒ₀' ℒ₁' : ℝ} (h₀ : ℒ₀ ≤ ℒ₀') (h₁ : ℒ₁ ≤ ℒ₁') :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀' ℒ₁' g := by
  rw [isMeanSquaredRelaxedGradLipschitz_iff]
  refine ⟨h.nonneg_left.trans h₀, h.nonneg_right.trans h₁, h.continuous,
    h.aestronglyMeasurable, h.memLp_segment_sSup, fun x y ↦ ?_⟩
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using h.memLp_segment_sSup x y
  have hint' : Integrable (fun ω ↦ (ℒ₀' + ℒ₁' *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2) μ :=
    ((memLp_const ℒ₀').add (hM.const_mul ℒ₁')).integrable_sq
  have hint_le : ∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2 ∂μ ≤
      ∫ ω, (ℒ₀' + ℒ₁' *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) ^ 2 ∂μ := by
    refine integral_mono (h.integrable_sq_rhs x y) hint' fun ω ↦ ?_
    have hMnn := sSup_norm_dualOfInner_segment_nonneg e (h.continuous ω) x y
    have hlin : ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y) ≤
      ℒ₀' + ℒ₁' * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y) := by gcongr
    have hnn : 0 ≤ ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y) := add_nonneg h.nonneg_left (mul_nonneg h.nonneg_right hMnn)
    exact pow_le_pow_left₀ hnn hlin 2
  exact (h.integral_sub_sq_le x y).trans (mul_le_mul_of_nonneg_right hint_le (sq_nonneg _))

end IsMeanSquaredRelaxedGradLipschitz

/-- Constructor from pointwise deterministic relaxed `(ℒ₀, ℒ₁)`-Lipschitz gradient bounds on a
finite measure space. -/
theorem isMeanSquaredRelaxedGradLipschitz_of_pointwise {μ : Measure Ω} [IsFiniteMeasure μ]
    (e : E ≃L[ℝ] F) {ℒ₀ ℒ₁ : ℝ} {g : Ω → E → E}
    (h₀ : 0 ≤ ℒ₀) (h₁ : 0 ≤ ℒ₁) (hc : ∀ ω, Continuous (g ω))
    (hm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ g ω x) μ)
    (hLp : ∀ x y : E, MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
        (ENNReal.ofReal 2) μ)
    (hpt : ∀ (ω : Ω) (x y : E), ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ≤
      (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) * ‖e (x - y)‖) :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g := by
  rw [isMeanSquaredRelaxedGradLipschitz_iff]
  refine ⟨h₀, h₁, hc, hm, hLp, fun x y ↦ ?_⟩
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using hLp x y
  have hdiff_Lp : MemLp (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖) 2 μ := by
    have hmx : AEStronglyMeasurable (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω x)) μ :=
      (NonsmoothOptimization.continuous_dualOfInner e).comp_aestronglyMeasurable (hm x)
    have hmy : AEStronglyMeasurable (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω y)) μ :=
      (NonsmoothOptimization.continuous_dualOfInner e).comp_aestronglyMeasurable (hm y)
    have hx : MemLp (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω x))
        (ENNReal.ofReal 2) μ := by
      refine (hLp x x).mono' hmx (Eventually.of_forall fun ω ↦ ?_)
      simp [segment_same]
    have hy : MemLp (fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω y))
        (ENNReal.ofReal 2) μ := by
      refine (hLp y y).mono' hmy (Eventually.of_forall fun ω ↦ ?_)
      simp [segment_same]
    simpa [NonsmoothOptimization.dualOfInner_sub] using (hx.sub hy).norm
  have hrhs_int : Integrable (fun ω ↦ (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) ^ 2 * ‖e (x - y)‖ ^ 2) μ :=
    (((memLp_const ℒ₀).add (hM.const_mul ℒ₁)).integrable_sq).mul_const _
  calc ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ
      ≤ ∫ ω, (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 * ‖e (x - y)‖ ^ 2 ∂μ := by
        refine integral_mono hdiff_Lp.integrable_sq hrhs_int fun ω ↦ ?_
        calc ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2
            ≤ ((ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
                segment ℝ x y)) * ‖e (x - y)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hpt ω x y) 2
          _ = (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
                segment ℝ x y)) ^ 2 * ‖e (x - y)‖ ^ 2 := by ring
    _ = (∫ ω, (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ ^ 2 := integral_mul_const _ _

/-- Constructor for spatially constant random fields `fun ω _ ↦ c ω` with finite second moment
in the dual norm. -/
theorem isMeanSquaredRelaxedGradLipschitz_of_const (e : E ≃L[ℝ] F) {μ : Measure Ω}
    {ℒ₀ ℒ₁ : ℝ} {c : Ω → E} (h₀ : 0 ≤ ℒ₀) (h₁ : 0 ≤ ℒ₁)
    (hm : AEStronglyMeasurable c μ)
    (hLp : MemLp (fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (c ω)‖)
      (ENNReal.ofReal 2) μ) :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ (fun ω _ ↦ c ω) := by
  rw [isMeanSquaredRelaxedGradLipschitz_iff]
  refine ⟨h₀, h₁, fun _ ↦ continuous_const, fun _ ↦ hm, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hseg : (fun ω ↦ sSup ((fun _ ↦ ‖NonsmoothOptimization.dualOfInner e (c ω)‖) ''
        segment ℝ x y)) = fun ω ↦ ‖NonsmoothOptimization.dualOfInner e (c ω)‖ := by
      ext ω
      have hne : (segment ℝ x y).Nonempty := ⟨x, left_mem_segment ℝ x y⟩
      simp [hne.image_const]
    simpa [hseg] using hLp
  · simp only [sub_self, NonsmoothOptimization.dualOfInner_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Constructor from mean-squared `ℒ₀`-Lipschitz continuity on a probability space. -/
theorem isMeanSquaredRelaxedGradLipschitz_of_lipschitz {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : E ≃L[ℝ] F) {ℒ₀ ℒ₁ : ℝ} {g : Ω → E → E}
    (h₀ : 0 ≤ ℒ₀) (h₁ : 0 ≤ ℒ₁) (hc : ∀ ω, Continuous (g ω))
    (hm : ∀ x : E, AEStronglyMeasurable (fun ω ↦ g ω x) μ)
    (hLp : ∀ x y : E, MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y))
        (ENNReal.ofReal 2) μ)
    (hlip : ∀ x y : E,
      ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
        ℒ₀ ^ 2 * ‖e (x - y)‖ ^ 2) :
    IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g := by
  rw [isMeanSquaredRelaxedGradLipschitz_iff]
  refine ⟨h₀, h₁, hc, hm, hLp, fun x y ↦ (hlip x y).trans ?_⟩
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using hLp x y
  have hint : Integrable (fun ω ↦ (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2) μ :=
    ((memLp_const ℒ₀).add (hM.const_mul ℒ₁)).integrable_sq
  have hconst_le : ℒ₀ ^ 2 ≤ ∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) ^ 2 ∂μ := by
    calc ℒ₀ ^ 2 = ∫ _ : Ω, ℒ₀ ^ 2 ∂μ := by simp
      _ ≤ ∫ ω, (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ := by
        refine integral_mono (integrable_const _) hint fun ω ↦ ?_
        have hMnn := sSup_norm_dualOfInner_segment_nonneg e (hc ω) x y
        exact pow_le_pow_left₀ h₀ (le_add_of_nonneg_right (mul_nonneg h₁ hMnn)) 2
  exact mul_le_mul_of_nonneg_right hconst_le (sq_nonneg _)

end DefinitionAndAPI

/-! ### 3. Exponential Second-Moment and Increment Bounds (Chen et al., Proposition 5.3) -/

section ExponentialBounds

variable {Ω E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mΩ : MeasurableSpace Ω}

private lemma sqrt_integral_norm_sq_eq_toReal {X : Type*} [NormedAddCommGroup X]
    {μ : Measure Ω} {f : Ω → X} (hf : MemLp f (ENNReal.ofReal 2) μ) :
    Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  have hf2 : MemLp f 2 μ := by simpa using hf
  rw [hf2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma sqrt_integral_norm_add_sq_le {X : Type*} [NormedAddCommGroup X]
    {μ : Measure Ω} {f₁ f₂ : Ω → X}
    (hf₁ : MemLp f₁ (ENNReal.ofReal 2) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal 2) μ) :
    Real.sqrt (∫ ω, ‖f₁ ω + f₂ ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f₁ ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖f₂ ω‖ ^ 2 ∂μ) := by
  have hf₁2 : MemLp f₁ 2 μ := by simpa using hf₁
  have hf₂2 : MemLp f₂ 2 μ := by simpa using hf₂
  have heq : (fun ω ↦ ‖f₁ ω + f₂ ω‖ ^ 2) = fun ω ↦ ‖(f₁ + f₂) ω‖ ^ 2 := rfl
  rw [heq, sqrt_integral_norm_sq_eq_toReal (hf₁.add hf₂),
    sqrt_integral_norm_sq_eq_toReal hf₁, sqrt_integral_norm_sq_eq_toReal hf₂]
  have hle := eLpNorm_add_le (f := f₁) (g := f₂) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf₁2.eLpNorm_ne_top, hf₂2.eLpNorm_ne_top⟩) hle
  rwa [ENNReal.toReal_add hf₁2.eLpNorm_ne_top hf₂2.eLpNorm_ne_top] at hto

private lemma abs_sqrt_integral_norm_sq_sub_le {X : Type*} [NormedAddCommGroup X]
    {μ : Measure Ω} {f₁ f₂ : Ω → X}
    (hf₁ : MemLp f₁ (ENNReal.ofReal 2) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal 2) μ) :
    |Real.sqrt (∫ ω, ‖f₁ ω‖ ^ 2 ∂μ) - Real.sqrt (∫ ω, ‖f₂ ω‖ ^ 2 ∂μ)| ≤
      Real.sqrt (∫ ω, ‖f₁ ω - f₂ ω‖ ^ 2 ∂μ) := by
  have h1 : Real.sqrt (∫ ω, ‖f₁ ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f₂ ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖f₁ ω - f₂ ω‖ ^ 2 ∂μ) := by
    have heq : f₂ + (f₁ - f₂) = f₁ := by ext ω; simp
    have hle := sqrt_integral_norm_add_sq_le hf₂ (hf₁.sub hf₂)
    change Real.sqrt (∫ ω, ‖(f₂ + (f₁ - f₂)) ω‖ ^ 2 ∂μ) ≤ _ at hle
    rwa [heq] at hle
  have h2 : Real.sqrt (∫ ω, ‖f₂ ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f₁ ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖f₁ ω - f₂ ω‖ ^ 2 ∂μ) := by
    have heq : f₁ + (f₂ - f₁) = f₂ := by ext ω; simp
    have hle := sqrt_integral_norm_add_sq_le hf₁ (hf₂.sub hf₁)
    change Real.sqrt (∫ ω, ‖(f₁ + (f₂ - f₁)) ω‖ ^ 2 ∂μ) ≤ _ at hle
    simp_rw [heq, Pi.sub_apply, norm_sub_rev (f₂ _) (f₁ _)] at hle
    exact hle
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private lemma sqrt_integral_norm_sub_gamma_le {e : E ≃L[ℝ] F} {μ : Measure Ω} {ℒ₀ ℒ₁ : ℝ}
    {g : Ω → E → E} [IsFiniteMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    let γ : ℝ → E := fun t ↦ y + t • (x - y)
    Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ t₁) - g ω (γ t₂))‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ) * ‖e (x - y)‖ * |t₁ - t₂| := by
  intro γ
  have hγ₁ : γ t₁ ∈ segment ℝ x y := by
    rw [segment_symm ℝ x y, segment_eq_image' ℝ y x]
    exact ⟨t₁, ht₁, rfl⟩
  have hγ₂ : γ t₂ ∈ segment ℝ x y := by
    rw [segment_symm ℝ x y, segment_eq_image' ℝ y x]
    exact ⟨t₂, ht₂, rfl⟩
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using h.memLp_segment_sSup x y
  have hint_xy : Integrable (fun ω ↦ (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2) μ :=
    ((memLp_const ℒ₀).add (hM.const_mul ℒ₁)).integrable_sq
  have hint_mono : ∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ t₁) (γ t₂))) ^ 2 ∂μ ≤
      ∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y)) ^ 2 ∂μ := by
    refine integral_mono (h.integrable_sq_rhs (γ t₁) (γ t₂)) hint_xy fun ω ↦ ?_
    have hnn : 0 ≤ ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ t₁) (γ t₂)) :=
      add_nonneg h.nonneg_left
        (mul_nonneg h.nonneg_right (sSup_norm_dualOfInner_segment_nonneg e (h.continuous ω) _ _))
    have hle := sSup_norm_dualOfInner_segment_mono e (h.continuous ω) hγ₁ hγ₂
    have hlin : ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ t₁) (γ t₂)) ≤
      ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y) := add_le_add_right (mul_le_mul_of_nonneg_left hle h.nonneg_right) ℒ₀
    exact pow_le_pow_left₀ hnn hlin 2
  have hnorm_γ : ‖e (γ t₁ - γ t₂)‖ = |t₁ - t₂| * ‖e (x - y)‖ := by
    rw [show γ t₁ - γ t₂ = (t₁ - t₂) • (x - y) by simp [γ]; module,
      map_smul, norm_smul, Real.norm_eq_abs]
  have hbound : ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ t₁) - g ω (γ t₂))‖ ^ 2 ∂μ ≤
      (∫ ω, (ℒ₀ + ℒ₁ *
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
          segment ℝ x y)) ^ 2 ∂μ) * (|t₁ - t₂| * ‖e (x - y)‖) ^ 2 := by
    calc ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ t₁) - g ω (γ t₂))‖ ^ 2 ∂μ
        ≤ (∫ ω, (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
            segment ℝ (γ t₁) (γ t₂))) ^ 2 ∂μ) * ‖e (γ t₁ - γ t₂)‖ ^ 2 :=
          h.integral_sub_sq_le (γ t₁) (γ t₂)
      _ ≤ (∫ ω, (ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
            segment ℝ x y)) ^ 2 ∂μ) * (|t₁ - t₂| * ‖e (x - y)‖) ^ 2 := by
          rw [hnorm_γ]
          exact mul_le_mul_of_nonneg_right hint_mono (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at hsqrt
  linarith

private lemma tendsto_sSup_segment_right {e : E ≃L[ℝ] F} {g : E → E} (hg : Continuous g)
    (x y : E) (s : ℝ) :
    let γ : ℝ → E := fun t ↦ y + t • (x - y)
    Tendsto (fun h : ℝ ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g u)‖) ''
        segment ℝ (γ (s + h)) (γ s)))
      (𝓝 (0 : ℝ)) (𝓝 ‖NonsmoothOptimization.dualOfInner e (g (γ s))‖) := by
  intro γ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let f : ℝ → ℝ := fun t ↦ ‖NonsmoothOptimization.dualOfInner e (g (γ t))‖
  have hf_cont : Continuous f :=
    ((NonsmoothOptimization.continuous_dualOfInner e).comp
      (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))).norm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hf_cont.continuousAt (ε / 2) (half_pos hε)
  refine Filter.eventually_iff.2 (mem_nhds_iff.2 ⟨Metric.ball (0 : ℝ) δ, ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩)
  intro h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hlow : f s ≤ sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g u)‖) ''
      segment ℝ (γ (s + h)) (γ s)) :=
    le_csSup (bddAbove_norm_dualOfInner_segment e hg _ _)
      ⟨γ s, right_mem_segment ℝ (γ (s + h)) (γ s), rfl⟩
  have hhigh : sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g u)‖) ''
      segment ℝ (γ (s + h)) (γ s)) ≤ f s + ε / 2 := by
    refine csSup_le ⟨f s, ⟨γ s, right_mem_segment ℝ (γ (s + h)) (γ s), rfl⟩⟩ ?_
    rintro r ⟨u, hu, rfl⟩
    rw [segment_eq_image₂] at hu
    rcases hu with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    have hu_eq : a • γ (s + h) + b • γ s = γ (s + a * h) := by
      have hcoef : a * (s + h) + b * s = s + a * h := by
        calc a * (s + h) + b * s = (a + b) * s + a * h := by ring
          _ = 1 * s + a * h := by rw [hab]
          _ = s + a * h := by ring
      calc a • (y + (s + h) • (x - y)) + b • (y + s • (x - y))
          = (a + b) • y + (a * (s + h) + b * s) • (x - y) := by module
        _ = y + (s + a * h) • (x - y) := by rw [hab, one_smul, hcoef]
    change ‖NonsmoothOptimization.dualOfInner e (g (a • γ (s + h) + b • γ s))‖ ≤ f s + ε / 2
    rw [hu_eq]
    have ha1 : a ≤ 1 := by linarith
    have hdist : dist (s + a * h) s < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
      calc a * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
        _ = |h| := one_mul _
        _ < δ := hh
    have hfd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hfd
    dsimp [f] at hfd ⊢
    linarith
  change dist (sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g u)‖) ''
    segment ℝ (γ (s + h)) (γ s))) (f s) < ε
  rw [Real.dist_eq, abs_lt]
  dsimp [f] at hlow hhigh
  constructor <;> linarith

private lemma tendsto_integral_sq_segment_nhdsGT {e : E ≃L[ℝ] F} {μ : Measure Ω} {ℒ₀ ℒ₁ : ℝ}
    {g : Ω → E → E} [IsFiniteMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let γ : ℝ → E := fun t ↦ y + t • (x - y)
    Tendsto (fun r : ℝ ↦ ∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ (s + r)) (γ s))) ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ω, (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2 ∂μ)) := by
  intro γ
  refine tendsto_iff_seq_tendsto.2 fun seq hseq ↦ ?_
  have hev : ∀ᶠ n in atTop, seq n ∈ Ioo (0 : ℝ) (1 - s) :=
    hseq (Ioo_mem_nhdsGT (sub_pos.2 hs.2))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let seq' : ℕ → ℝ := fun n ↦ seq (n + N)
  have hseq'_mem : ∀ n, seq' n ∈ Ioo (0 : ℝ) (1 - s) := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  let F : ℕ → Ω → ℝ := fun n ω ↦ (ℒ₀ + ℒ₁ *
    sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
      segment ℝ (γ (s + seq' n)) (γ s))) ^ 2
  let f₀ : Ω → ℝ := fun ω ↦ (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2
  let bound : Ω → ℝ := fun ω ↦ (ℒ₀ + ℒ₁ *
    sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2
  have hM : MemLp (fun ω ↦
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) 2 μ := by
    simpa using h.memLp_segment_sSup x y
  have hbound_int : Integrable bound μ := ((memLp_const ℒ₀).add (hM.const_mul ℒ₁)).integrable_sq
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦
    (h.integrable_sq_rhs (γ (s + seq' n)) (γ s)).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ bound ω := fun n ↦ Eventually.of_forall fun ω ↦ by
    have h1 : γ (s + seq' n) ∈ segment ℝ x y := by
      rw [segment_symm ℝ x y, segment_eq_image' ℝ y x]
      exact ⟨s + seq' n, ⟨by linarith [hs.1, (hseq'_mem n).1],
        by linarith [(hseq'_mem n).2]⟩, rfl⟩
    have h2 : γ s ∈ segment ℝ x y := by
      rw [segment_symm ℝ x y, segment_eq_image' ℝ y x]
      exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    have hle := sSup_norm_dualOfInner_segment_mono e (h.continuous ω) h1 h2
    have hnn : 0 ≤ ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ (s + seq' n)) (γ s)) :=
      add_nonneg h.nonneg_left
        (mul_nonneg h.nonneg_right (sSup_norm_dualOfInner_segment_nonneg e (h.continuous ω) _ _))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlin : ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ (s + seq' n)) (γ s)) ≤
      ℒ₀ + ℒ₁ * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ x y) := add_le_add_right (mul_le_mul_of_nonneg_left hle h.nonneg_right) ℒ₀
    exact pow_le_pow_left₀ hnn hlin 2
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F n ω) atTop (𝓝 (f₀ ω)) :=
    Eventually.of_forall fun ω ↦ by
      have hseq'_lim : Tendsto seq' atTop (𝓝 (0 : ℝ)) :=
        ((hseq.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N))
      have hS := (tendsto_sSup_segment_right (e := e) (h.continuous ω) x y s).comp hseq'_lim
      exact ((hS.const_mul ℒ₁).const_add ℒ₀).pow 2
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_bound hF_lim
  exact (tendsto_add_atTop_iff_nat N).1 hDCT

private lemma deriv_scalar_le_of_step {e : E ≃L[ℝ] F} {μ : Measure Ω} {ℒ₀ ℒ₁ : ℝ}
    {g : Ω → E → E} [IsProbabilityMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) {κ : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ κ s)
    (hstep : ∀ r > 0, s + r ≤ 1 →
      κ (s + r) - κ s ≤ Real.sqrt (∫ ω,
        ‖NonsmoothOptimization.dualOfInner e (g ω (y + (s + r) • (x - y)) -
          g ω (y + s • (x - y)))‖ ^ 2 ∂μ)) :
    deriv κ s ≤ ‖e (x - y)‖ *
      (ℒ₀ + ℒ₁ * Real.sqrt (∫ ω,
        ‖NonsmoothOptimization.dualOfInner e (g ω (y + s • (x - y)))‖ ^ 2 ∂μ)) := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hlhs : Tendsto (fun r : ℝ ↦ r⁻¹ * (κ (s + r) - κ s)) (𝓝[>] 0) (𝓝 (deriv κ s)) := by
    simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
  have htend_int := tendsto_integral_sq_segment_nhdsGT h x y hs
  have htend_rhs : Tendsto (fun r : ℝ ↦ ‖e (x - y)‖ * Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
      sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
        segment ℝ (γ (s + r)) (γ s))) ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (‖e (x - y)‖ * Real.sqrt (∫ ω,
        (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2 ∂μ))) :=
    (htend_int.sqrt).const_mul ‖e (x - y)‖
  have hle_lim : deriv κ s ≤ ‖e (x - y)‖ * Real.sqrt (∫ ω,
      (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2 ∂μ) := by
    refine le_of_tendsto_of_tendsto hlhs htend_rhs ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.2 hs.2)] with r hr0 hr1
    have hnorm : ‖e (γ (s + r) - γ s)‖ = r * ‖e (x - y)‖ := by
      rw [show γ (s + r) - γ s = r • (x - y) by simp [γ]; module,
        map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hsub : Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e
        (g ω (γ (s + r)) - g ω (γ s))‖ ^ 2 ∂μ) ≤
        Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
          sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
            segment ℝ (γ (s + r)) (γ s))) ^ 2 ∂μ) * (r * ‖e (x - y)‖) := by
      have hsq := Real.sqrt_le_sqrt (h.integral_sub_sq_le (γ (s + r)) (γ s))
      rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        hnorm] at hsq
    calc r⁻¹ * (κ (s + r) - κ s)
        ≤ r⁻¹ * (Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e
            (g ω (γ (s + r)) - g ω (γ s))‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left (hstep r hr0 (by linarith [hr1.2])) (inv_nonneg.2 hr0.le)
      _ ≤ r⁻¹ * (Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
          sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
            segment ℝ (γ (s + r)) (γ s))) ^ 2 ∂μ) * (r * ‖e (x - y)‖)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hr0.le)
      _ = ‖e (x - y)‖ * Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
          sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) ''
            segment ℝ (γ (s + r)) (γ s))) ^ 2 ∂μ) := by field_simp [hr0.ne']
  have hmink : Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2
      ∂μ) ≤ ℒ₀ + ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖ ^ 2
      ∂μ) := by
    have hf₁ : MemLp (fun _ : Ω ↦ ℒ₀) (ENNReal.ofReal 2) μ := memLp_const ℒ₀
    have hf₂ : MemLp (fun ω ↦ ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖)
        (ENNReal.ofReal 2) μ := (h.memLp_dualOfInner (γ s)).norm.const_mul ℒ₁
    have hm := sqrt_integral_norm_add_sq_le hf₁ hf₂
    have heq1 : Real.sqrt (∫ _ : Ω, ‖ℒ₀‖ ^ 2 ∂μ) = ℒ₀ := by
      simp [Real.norm_of_nonneg h.nonneg_left, Real.sqrt_sq h.nonneg_left]
    have heq2 : Real.sqrt (∫ ω, ‖ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖‖ ^ 2 ∂μ) =
        ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖ ^ 2 ∂μ) := by
      have hsq : (fun ω ↦ ‖ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖‖ ^ 2) =
          fun ω ↦ ℒ₁ ^ 2 * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖ ^ 2 := by
        ext ω
        rw [Real.norm_of_nonneg (mul_nonneg h.nonneg_right (norm_nonneg _)), mul_pow]
      rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.nonneg_right]
    have heq_lhs : (fun ω ↦ (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2) =
        fun ω ↦ ‖ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖‖ ^ 2 := by
      ext ω
      rw [Real.norm_of_nonneg (add_nonneg h.nonneg_left
        (mul_nonneg h.nonneg_right (norm_nonneg _)))]
    calc Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖) ^ 2 ∂μ)
        = Real.sqrt (∫ ω, ‖ℒ₀ + ℒ₁ *
            ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖‖ ^ 2 ∂μ) := by rw [heq_lhs]
      _ ≤ Real.sqrt (∫ _ : Ω, ‖ℒ₀‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖ℒ₁ * ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖‖ ^ 2 ∂μ) := hm
      _ = ℒ₀ + ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖ ^ 2 ∂μ) :=
          by rw [heq1, heq2]
  exact hle_lim.trans (mul_le_mul_of_nonneg_left hmink (norm_nonneg _))

namespace IsMeanSquaredRelaxedGradLipschitz

variable {e : E ≃L[ℝ] F} {μ : Measure Ω} {ℒ₀ ℒ₁ : ℝ} {g : Ω → E → E}

/-- **Chen et al. Proposition 5.3 (exponential local second-moment growth).** Under
`IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g` on a probability space `μ`,
`ℒ₀ + ℒ₁ * √(𝔼 ‖dualOfInner e (g_x)‖²) ≤`
`(ℒ₀ + ℒ₁ * √(𝔼 ‖dualOfInner e (g_y)‖²)) * exp (ℒ₁ * ‖e (x - y)‖)`. -/
theorem norm_l2_le_mul_exp [IsProbabilityMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    ℒ₀ + ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x)‖ ^ 2 ∂μ) ≤
      (ℒ₀ + ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ)) *
        Real.exp (ℒ₁ * ‖e (x - y)‖) := by
  rcases h.nonneg_right.eq_or_lt with hℒ₁0 | hℒ₁_pos
  · simp [← hℒ₁0]
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  let u : ℝ → ℝ := fun t ↦
    Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ t))‖ ^ 2 ∂μ)
  let φ : ℝ → ℝ := fun t ↦ ℒ₀ + ℒ₁ * u t
  let C : ℝ := Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
    sSup ((fun v ↦ ‖NonsmoothOptimization.dualOfInner e (g ω v)‖) '' segment ℝ x y)) ^ 2 ∂μ)
  let K : ℝ≥0 := Real.toNNReal (ℒ₁ * C * ‖e (x - y)‖)
  have hφ_lip : LipschitzOnWith K φ (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : |φ t₁ - φ t₂| = ℒ₁ * |u t₁ - u t₂| := by
      rw [show φ t₁ - φ t₂ = ℒ₁ * (u t₁ - u t₂) by simp only [φ]; ring, abs_mul,
        abs_of_pos hℒ₁_pos]
    have hu_le : |u t₁ - u t₂| ≤ C * ‖e (x - y)‖ * |t₁ - t₂| := by
      have htri := abs_sqrt_integral_norm_sq_sub_le (h.memLp_dualOfInner (γ t₁))
        (h.memLp_dualOfInner (γ t₂))
      simp only [← NonsmoothOptimization.dualOfInner_sub] at htri
      exact htri.trans (sqrt_integral_norm_sub_gamma_le h x y ht₁ ht₂)
    calc |φ t₁ - φ t₂| = ℒ₁ * |u t₁ - u t₂| := hdiff
      _ ≤ ℒ₁ * (C * ‖e (x - y)‖ * |t₁ - t₂|) := mul_le_mul_of_nonneg_left hu_le hℒ₁_pos.le
      _ = (K : ℝ) * |t₁ - t₂| := by
          dsimp only [K]; rw [Real.coe_toNNReal _ (by positivity)]; ring
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    simpa only [uIcc_of_le zero_le_one] using hφ_lip
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hφ_ac.continuousOn
  have hderiv_le : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → deriv φ s ≤ ℒ₁ * ‖e (x - y)‖ * φ s := by
    filter_upwards [hφ_ac.ae_differentiableAt, Measure.ae_ne (volume : Measure ℝ) 0,
      Measure.ae_ne (volume : Measure ℝ) 1] with s hds hs0 hs1 hsI
    have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hsI.1 hs0.symm, lt_of_le_of_ne hsI.2 hs1⟩
    have hd_φ : DifferentiableAt ℝ φ s := hds (by simpa [uIcc_of_le zero_le_one] using hsI)
    have hd_u : DifferentiableAt ℝ u s := by
      have heq : u = fun t ↦ ℒ₁⁻¹ * (φ t - ℒ₀) := by
        ext t; simp only [φ]; field_simp [hℒ₁_pos.ne']; ring
      rw [heq]
      exact (hd_φ.sub_const ℒ₀).const_mul ℒ₁⁻¹
    have hdu := deriv_scalar_le_of_step h x y hs_oo hd_u fun r _ _ ↦ by
      have htri := abs_sqrt_integral_norm_sq_sub_le (h.memLp_dualOfInner (γ (s + r)))
        (h.memLp_dualOfInner (γ s))
      simp only [← NonsmoothOptimization.dualOfInner_sub] at htri
      exact (le_abs_self _).trans htri
    have hderiv_eq : deriv φ s = ℒ₁ * deriv u s := by
      have heq : φ = fun t ↦ ℒ₀ + ℒ₁ * u t := rfl
      rw [heq, deriv_const_add, deriv_const_mul _ hd_u]
    rw [hderiv_eq]
    calc ℒ₁ * deriv u s
        ≤ ℒ₁ * (‖e (x - y)‖ * φ s) := mul_le_mul_of_nonneg_left hdu hℒ₁_pos.le
      _ = ℒ₁ * ‖e (x - y)‖ * φ s := by ring
  have hint_ineq : ∀ t ∈ Icc (0 : ℝ) 1,
      φ t ≤ φ 0 + (ℒ₁ * ‖e (x - y)‖) * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2
    have hle_int := intervalIntegral.integral_mono_ae_restrict (μ := volume) ht.1
      (hφ_ac.mono hsub).intervalIntegrable_deriv
      (((hφ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul _)
      (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hderiv_le] with s hs hsI
        exact hs (Icc_subset_Icc_right ht.2 hsI))
    rw [(hφ_ac.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hle_int
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc (by positivity)
    (ae_restrict_of_forall_mem measurableSet_Icc hint_ineq) (right_mem_Icc.2 zero_le_one)
    (hint_ineq 1 (right_mem_Icc.2 zero_le_one))
  simpa [φ, u, γ] using hgron

/-- **Chen et al. Proposition 5.3 (quadratic exponential increment bound).** Under
`IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g` on a probability space `μ`,
`𝔼 ‖dualOfInner e (g_x - g_y)‖² ≤`
`2 (ℒ₀² + 2 ℒ₁² 𝔼 ‖dualOfInner e (g_y)‖²) exp (12 ℒ₁² ‖e (x - y)‖²) ‖e (x - y)‖²`. -/
theorem integral_norm_sq_le_exp [IsProbabilityMeasure μ]
    (h : IsMeanSquaredRelaxedGradLipschitz e μ ℒ₀ ℒ₁ g) (x y : E) :
    ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ ≤
      2 * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 * ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ) *
        Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2 := by
  rcases h.nonneg_right.eq_or_lt with hℒ₁0 | hℒ₁_pos
  · have hsub := h.integral_sub_sq_le x y
    have hconst : ∫ ω : Ω, (ℒ₀ + ℒ₁ *
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g ω u)‖) '' segment ℝ x y)) ^ 2 ∂μ =
        ℒ₀ ^ 2 := by
      simp [← hℒ₁0]
    rw [hconst] at hsub
    have hnn : 0 ≤ ℒ₀ ^ 2 * ‖e (x - y)‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ
        ≤ ℒ₀ ^ 2 * ‖e (x - y)‖ ^ 2 := hsub
      _ ≤ 2 * ℒ₀ ^ 2 * ‖e (x - y)‖ ^ 2 := by linarith
      _ = 2 * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 * ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ) *
            Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2 := by
          simp [← hℒ₁0]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have he_pos : 0 < ‖e (x - y)‖ := norm_pos_iff.2 (e.map_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  let ψ : ℝ → ℝ := fun t ↦
    Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ t) - g ω y)‖ ^ 2 ∂μ)
  let C : ℝ := Real.sqrt (∫ ω, (ℒ₀ + ℒ₁ *
    sSup ((fun v ↦ ‖NonsmoothOptimization.dualOfInner e (g ω v)‖) '' segment ℝ x y)) ^ 2 ∂μ)
  let K : ℝ≥0 := Real.toNNReal (C * ‖e (x - y)‖)
  have hmem : ∀ t : ℝ, MemLp (fun ω ↦
      NonsmoothOptimization.dualOfInner e (g ω (γ t) - g ω y)) (ENNReal.ofReal 2) μ := fun t ↦ by
    have heq : ((fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω (γ t))) -
        fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω y)) =
        fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω (γ t) - g ω y) := by
      ext ω; simp [NonsmoothOptimization.dualOfInner_sub]
    simpa [heq] using (h.memLp_dualOfInner (γ t)).sub (h.memLp_dualOfInner y)
  have hsub_eq : ∀ a b : ℝ, ((fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω (γ a) - g ω y)) -
      fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω (γ b) - g ω y)) =
      fun ω ↦ NonsmoothOptimization.dualOfInner e (g ω (γ a) - g ω (γ b)) := fun a b ↦ by
    funext ω
    change NonsmoothOptimization.dualOfInner e (g ω (γ a) - g ω y) -
      NonsmoothOptimization.dualOfInner e (g ω (γ b) - g ω y) = _
    rw [← NonsmoothOptimization.dualOfInner_sub]; congr 1; abel
  have hψ_lip : LipschitzOnWith K ψ (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have htri := abs_sqrt_integral_norm_sq_sub_le (hmem t₁) (hmem t₂)
    change |ψ t₁ - ψ t₂| ≤ Real.sqrt (∫ ω, ‖((fun ω ↦ NonsmoothOptimization.dualOfInner e
      (g ω (γ t₁) - g ω y)) - fun ω ↦ NonsmoothOptimization.dualOfInner e
        (g ω (γ t₂) - g ω y)) ω‖ ^ 2 ∂μ) at htri
    rw [hsub_eq t₁ t₂] at htri
    refine htri.trans ((sqrt_integral_norm_sub_gamma_le h x y ht₁ ht₂).trans_eq ?_)
    dsimp only [K]; rw [Real.coe_toNNReal _ (by positivity)]
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    simpa only [uIcc_of_le zero_le_one] using hψ_lip
  let φ₀ : ℝ := ℒ₀ + ℒ₁ * Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ)
  have hψ_int : ∫ s in (0 : ℝ)..1, deriv ψ s ≤
      ∫ s in (0 : ℝ)..1, ‖e (x - y)‖ * φ₀ * Real.exp (ℒ₁ * ‖e (x - y)‖ * s) := by
    refine intervalIntegral.integral_mono_ae_restrict (μ := volume) zero_le_one
      hψ_ac.intervalIntegrable_deriv
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) (1 : ℝ)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hψ_ac.ae_differentiableAt, Measure.ae_ne (volume : Measure ℝ) 0,
      Measure.ae_ne (volume : Measure ℝ) 1] with s hds hs0 hs1 hsI
    have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hsI.1 hs0.symm, lt_of_le_of_ne hsI.2 hs1⟩
    have hd_ψ : DifferentiableAt ℝ ψ s := hds (by simpa [uIcc_of_le zero_le_one] using hsI)
    have hds_le := deriv_scalar_le_of_step h x y hs_oo hd_ψ fun r _ _ ↦ by
      have htri := abs_sqrt_integral_norm_sq_sub_le (hmem (s + r)) (hmem s)
      change |ψ (s + r) - ψ s| ≤ Real.sqrt (∫ ω, ‖((fun ω ↦ NonsmoothOptimization.dualOfInner e
        (g ω (γ (s + r)) - g ω y)) - fun ω ↦ NonsmoothOptimization.dualOfInner e
          (g ω (γ s) - g ω y)) ω‖ ^ 2 ∂μ) at htri
      rw [hsub_eq (s + r) s] at htri
      exact (le_abs_self _).trans htri
    have hgron := h.norm_l2_le_mul_exp (γ s) y
    rw [show γ s - y = s • (x - y) by simp [γ], map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hsI.1] at hgron
    calc deriv ψ s
        ≤ ‖e (x - y)‖ * (ℒ₀ + ℒ₁ * Real.sqrt
            (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω (γ s))‖ ^ 2 ∂μ)) := hds_le
      _ ≤ ‖e (x - y)‖ * (φ₀ * Real.exp (ℒ₁ * (s * ‖e (x - y)‖))) :=
          mul_le_mul_of_nonneg_left hgron he_pos.le
      _ = ‖e (x - y)‖ * φ₀ * Real.exp (ℒ₁ * ‖e (x - y)‖ * s) := by
          rw [show ℒ₁ * (s * ‖e (x - y)‖) = ℒ₁ * ‖e (x - y)‖ * s by ring]; ring
  have hEval : ∫ s in (0 : ℝ)..1, Real.exp (ℒ₁ * ‖e (x - y)‖ * s) =
      (Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) / (ℒ₁ * ‖e (x - y)‖) := by
    rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) (mul_pos hℒ₁_pos he_pos).ne',
      integral_exp]
    simp [div_eq_inv_mul]
  rw [hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul, hEval] at hψ_int
  have hψ_sub : ψ 1 - ψ 0 =
      Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ) := by
    simp [ψ, γ]
  rw [hψ_sub] at hψ_int
  have hle_prod : Real.sqrt (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ) ≤
      φ₀ * ((Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) / ℒ₁) := by
    refine hψ_int.trans_eq ?_
    field_simp [hℒ₁_pos.ne', he_pos.ne']
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_prod 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, div_pow] at hsq
  have hφ_sq : φ₀ ^ 2 ≤ (3 / 2 : ℝ) *
      (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 * ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ) := by
    calc φ₀ ^ 2
        ≤ (3 / 2 : ℝ) * (ℒ₀ ^ 2 + 2 * (ℒ₁ * Real.sqrt
            (∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ)) ^ 2) :=
          sq_add_le_three_halves_sq_add_three_sq ℒ₀ _
      _ = (3 / 2 : ℝ) * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 *
            ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ) := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
  have hexp_sq : (Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) ^ 2 / ℒ₁ ^ 2 ≤
      (4 / 3 : ℝ) * Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2 := by
    have hu_nn : 0 ≤ ℒ₁ * ‖e (x - y)‖ := mul_nonneg hℒ₁_pos.le he_pos.le
    have hdom := exp_sub_one_sq_le_four_thirds_mul_sq_exp_twelve_sq hu_nn
    calc (Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) ^ 2 / ℒ₁ ^ 2
        ≤ ((4 / 3 : ℝ) * (ℒ₁ * ‖e (x - y)‖) ^ 2 *
            Real.exp (12 * (ℒ₁ * ‖e (x - y)‖) ^ 2)) / ℒ₁ ^ 2 :=
          div_le_div_of_nonneg_right hdom (sq_nonneg _)
      _ = (4 / 3 : ℝ) * Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2 := by
          rw [mul_pow]
          field_simp [hℒ₁_pos.ne']
  have hrhs_nn2 : 0 ≤ (Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) ^ 2 / ℒ₁ ^ 2 := by positivity
  calc ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω x - g ω y)‖ ^ 2 ∂μ
      ≤ φ₀ ^ 2 * ((Real.exp (ℒ₁ * ‖e (x - y)‖) - 1) ^ 2 / ℒ₁ ^ 2) := hsq
    _ ≤ ((3 / 2 : ℝ) * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 *
          ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ)) *
        ((4 / 3 : ℝ) * Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2) :=
        mul_le_mul hφ_sq hexp_sq hrhs_nn2 (by positivity)
    _ = 2 * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 * ∫ ω, ‖NonsmoothOptimization.dualOfInner e (g ω y)‖ ^ 2 ∂μ) *
          Real.exp (12 * ℒ₁ ^ 2 * ‖e (x - y)‖ ^ 2) * ‖e (x - y)‖ ^ 2 := by ring

end IsMeanSquaredRelaxedGradLipschitz

end ExponentialBounds

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma memLp_two_of_finite {Ω : Type*} [MeasurableSpace Ω]
    [Finite Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℝ) : MemLp f (ENNReal.ofReal 2) μ := by
  let _ := Fintype.ofFinite Ω
  have hmeas : AEStronglyMeasurable f μ := (Measurable.of_discrete).aestronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ω : Ω, ‖f ω‖ ≤ C := by
    rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · exact ⟨0, fun ω ↦ (IsEmpty.false ω).elim⟩
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ ‖f ω‖), fun ω ↦ ?_⟩
      exact Finset.le_sup' (fun ω ↦ ‖f ω‖) (Finset.mem_univ ω)
  exact MemLp.of_bound hmeas C (Eventually.of_forall hC)

private lemma integral_bernoulli_half (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool)
        ⟨1 / 2, by norm_num⟩ = (1 / 2 : ℝ) * (f true + f false) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [smul_eq_mul]
  ring

/-- **Stochastic fair-coin non-vacuity and sharpness witness (`ℒ₀ = 1, ℒ₁ = 0`).**
On `Bool` with the fair Bernoulli probability measure, `g b x = x + (if b then 1 else -1)` is
mean-squared `(1, 0)`-smooth, unbiased (`𝔼[g_b(x)] = x`), has unit variance at `0`, and fails
mean-squared `(ℒ₀, 0)`-smoothness for every `ℒ₀ < 1`. -/
theorem exists_isMeanSquaredRelaxedGradLipschitz_bernoulli_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (g : Bool → ℝ → ℝ),
      IsMeanSquaredRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) μ 1 0 g ∧
      (∀ x : ℝ, ∫ b, g b x ∂μ = x) ∧
      (∫ b, ‖NonsmoothOptimization.dualOfInner
        (ContinuousLinearEquiv.refl ℝ ℝ) (g b 0)‖ ^ 2 ∂μ = 1) ∧
      (∀ ℒ₀ < 1, ¬ IsMeanSquaredRelaxedGradLipschitz
        (ContinuousLinearEquiv.refl ℝ ℝ) μ ℒ₀ 0 g) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) ⟨1 / 2, by norm_num⟩
  let e := ContinuousLinearEquiv.refl ℝ ℝ
  let g : Bool → ℝ → ℝ := fun b x ↦ x + if b then (1 : ℝ) else -1
  refine ⟨μ, inferInstance, g, ?_, ?_, ?_, ?_⟩
  · refine isMeanSquaredRelaxedGradLipschitz_of_pointwise e zero_le_one le_rfl
      (fun b ↦ continuous_id.add continuous_const)
      (fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun x y ↦ memLp_two_of_finite _)
      (fun b x y ↦ ?_)
    have hdiff : g b x - g b y = x - y := by simp [g]
    rw [hdiff, NonsmoothOptimization.norm_dualOfInner_refl, zero_mul, add_zero, one_mul]
    rfl
  · intro x
    rw [integral_bernoulli_half (fun b ↦ g b x)]
    simp [g]; ring
  · simp only [NonsmoothOptimization.norm_dualOfInner_refl, g, zero_add, Real.norm_eq_abs, sq_abs]
    rw [integral_bernoulli_half]
    norm_num
  · intro ℒ₀ hℒ₀ hbad
    by_cases hnn : 0 ≤ ℒ₀
    · have hsub := hbad.integral_sub_sq_le 1 0
      have hlhs : ∫ b, ‖NonsmoothOptimization.dualOfInner e (g b 1 - g b 0)‖ ^ 2 ∂μ = 1 := by
        have hpt : (fun b ↦ ‖NonsmoothOptimization.dualOfInner e (g b 1 - g b 0)‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := by
          ext b
          dsimp only [e]
          simp [g, NonsmoothOptimization.norm_dualOfInner_refl]
        rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
      have hrhs : (∫ b, (ℒ₀ + 0 * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e
          (g b u)‖) '' segment ℝ 1 0)) ^ 2 ∂μ) * ‖e (1 - 0)‖ ^ 2 = ℒ₀ ^ 2 := by
        simp_rw [zero_mul, add_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
        simp [e]
      rw [hlhs, hrhs] at hsub
      nlinarith [sq_nonneg (1 - ℒ₀)]
    · exact hnn hbad.nonneg_left

/-- **Stochastic exponential witness requiring `ℒ₁ > 0`.**
On `Bool` with the fair Bernoulli probability measure, `g b x = (if b then 1 else 2) * exp x`
satisfies `IsMeanSquaredRelaxedGradLipschitz` with `(ℒ₀, ℒ₁) = (0, 1)`, has non-degenerate
stochastic variance at `0`, and fails `IsMeanSquaredRelaxedGradLipschitz` with `ℒ₁ = 0` for
every `ℒ₀ : ℝ`. -/
theorem exists_isMeanSquaredRelaxedGradLipschitz_exp_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (g : Bool → ℝ → ℝ),
      IsMeanSquaredRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) μ 0 1 g ∧
      (∫ b, ‖NonsmoothOptimization.dualOfInner
        (ContinuousLinearEquiv.refl ℝ ℝ) (g b 0)‖ ^ 2 ∂μ = 5 / 2) ∧
      (∀ ℒ₀ : ℝ, ¬ IsMeanSquaredRelaxedGradLipschitz
        (ContinuousLinearEquiv.refl ℝ ℝ) μ ℒ₀ 0 g) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure (true : Bool) (false : Bool) ⟨1 / 2, by norm_num⟩
  let e := ContinuousLinearEquiv.refl ℝ ℝ
  let g : Bool → ℝ → ℝ := fun b x ↦ (if b then (1 : ℝ) else 2) * Real.exp x
  refine ⟨μ, inferInstance, g, ?_, ?_, ?_⟩
  · refine isMeanSquaredRelaxedGradLipschitz_of_pointwise e le_rfl zero_le_one
      (fun b ↦ continuous_const.mul Real.continuous_exp)
      (fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun x y ↦ memLp_two_of_finite _)
      (fun b x y ↦ ?_)
    have hc_pos : 0 < (if b then (1 : ℝ) else 2) := by cases b <;> norm_num
    have hexp_lip : ∀ a c : ℝ, |Real.exp a - Real.exp c| ≤
        max (Real.exp a) (Real.exp c) * |a - c| := by
      intro a c
      rcases le_total a c with hac | hca
      · have hle : Real.exp c - Real.exp a ≤ Real.exp c * (c - a) := by
          have h1 : 1 - (c - a) ≤ Real.exp (-(c - a)) := by
            linarith [Real.add_one_le_exp (-(c - a))]
          have h2 : Real.exp c * (1 - (c - a)) ≤ Real.exp c * Real.exp (a - c) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos c).le
            simpa [neg_sub] using h1
          rw [← Real.exp_add, show c + (a - c) = a by ring] at h2
          linarith
        rw [abs_sub_comm (Real.exp a) (Real.exp c),
          abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hac)),
          abs_sub_comm a c, abs_of_nonneg (sub_nonneg.2 hac)]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hac))
      · have hle : Real.exp a - Real.exp c ≤ Real.exp a * (a - c) := by
          have h1 : 1 - (a - c) ≤ Real.exp (-(a - c)) := by
            linarith [Real.add_one_le_exp (-(a - c))]
          have h2 : Real.exp a * (1 - (a - c)) ≤ Real.exp a * Real.exp (c - a) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
            simpa [neg_sub] using h1
          rw [← Real.exp_add, show a + (c - a) = c by ring] at h2
          linarith
        rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hca)),
          abs_of_nonneg (sub_nonneg.2 hca)]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hca))
    have hbdd := bddAbove_norm_dualOfInner_segment e
      (continuous_const.mul Real.continuous_exp : Continuous (g b)) x y
    have hmax_le : (if b then (1 : ℝ) else 2) * max (Real.exp x) (Real.exp y) ≤
        sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g b u)‖) '' segment ℝ x y) := by
      have hx : ‖NonsmoothOptimization.dualOfInner e (g b x)‖ ≤
          sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g b u)‖) '' segment ℝ x y) :=
        le_csSup hbdd ⟨x, left_mem_segment ℝ x y, rfl⟩
      have hy : ‖NonsmoothOptimization.dualOfInner e (g b y)‖ ≤
          sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e (g b u)‖) '' segment ℝ x y) :=
        le_csSup hbdd ⟨y, right_mem_segment ℝ x y, rfl⟩
      dsimp only [e] at hx hy ⊢
      rw [NonsmoothOptimization.norm_dualOfInner_refl, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc_pos (Real.exp_pos x))] at hx
      rw [NonsmoothOptimization.norm_dualOfInner_refl, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc_pos (Real.exp_pos y))] at hy
      rw [mul_max_of_nonneg _ _ hc_pos.le]
      exact max_le hx hy
    dsimp only [e]
    rw [NonsmoothOptimization.norm_dualOfInner_refl, Real.norm_eq_abs,
      show g b x - g b y = (if b then (1 : ℝ) else 2) * (Real.exp x - Real.exp y) by
        simp only [g]; ring,
      abs_mul, abs_of_pos hc_pos, zero_add, one_mul]
    calc (if b then (1 : ℝ) else 2) * |Real.exp x - Real.exp y|
        ≤ (if b then (1 : ℝ) else 2) * (max (Real.exp x) (Real.exp y) * |x - y|) :=
          mul_le_mul_of_nonneg_left (hexp_lip x y) hc_pos.le
      _ = ((if b then (1 : ℝ) else 2) * max (Real.exp x) (Real.exp y)) * |x - y| := by ring
      _ ≤ sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner
            (ContinuousLinearEquiv.refl ℝ ℝ) (g b u)‖) '' segment ℝ x y) *
          ‖(ContinuousLinearEquiv.refl ℝ ℝ) (x - y)‖ := by
          rw [show ‖(ContinuousLinearEquiv.refl ℝ ℝ) (x - y)‖ = |x - y| by
            simp [Real.norm_eq_abs]]
          exact mul_le_mul_of_nonneg_right hmax_le (abs_nonneg (x - y))
  · simp only [NonsmoothOptimization.norm_dualOfInner_refl, g, Real.exp_zero, mul_one,
      Real.norm_eq_abs]
    rw [integral_bernoulli_half]
    norm_num
  · intro ℒ₀ hbad
    let u : ℝ := |ℒ₀| + 2
    let t : ℝ := 3 * u
    have hu_pos : 0 < u := by positivity
    have ht_pos : 0 < t := by positivity
    have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hexp_t : (1 + u) ^ 3 ≤ Real.exp t := by
      have hpow : (1 + u) ^ 3 ≤ (Real.exp u) ^ 3 := pow_le_pow_left₀ (by positivity) hexp_u 3
      rwa [← Real.exp_natCast_mul, show (3 : ℕ) * u = t by norm_num [t]] at hpow
    have hgt : |ℒ₀| * t < Real.exp t - 1 := by
      have h1 : (1 + u) ^ 3 - 1 = 3 * u + 3 * u ^ 2 + u ^ 3 := by ring
      have h2 : |ℒ₀| * t < 3 * u + 3 * u ^ 2 + u ^ 3 := by
        have hlt : |ℒ₀| < u := by dsimp [u]; linarith
        nlinarith [mul_lt_mul_of_pos_right hlt (by positivity : 0 < 3 * u)]
      linarith
    have hsq_lt : ℒ₀ ^ 2 * t ^ 2 < (5 / 2 : ℝ) * (Real.exp t - 1) ^ 2 := by
      have h1 : (|ℒ₀| * t) ^ 2 < (Real.exp t - 1) ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      rw [mul_pow, sq_abs] at h1
      nlinarith [sq_nonneg (Real.exp t - 1)]
    have hsub := hbad.integral_sub_sq_le t 0
    have hlhs : ∫ b, ‖NonsmoothOptimization.dualOfInner e (g b t - g b 0)‖ ^ 2 ∂μ =
        (5 / 2 : ℝ) * (Real.exp t - 1) ^ 2 := by
      have hpt : (fun b ↦ ‖NonsmoothOptimization.dualOfInner e (g b t - g b 0)‖ ^ 2) =
          fun b ↦ ((if b then (1 : ℝ) else 2) * (Real.exp t - 1)) ^ 2 := by
        ext b
        dsimp only [e]
        rw [NonsmoothOptimization.norm_dualOfInner_refl, Real.norm_eq_abs, sq_abs,
          show g b t - g b 0 = (if b then (1 : ℝ) else 2) * (Real.exp t - 1) by
            simp only [g, Real.exp_zero, mul_one]; ring]
      rw [hpt, integral_bernoulli_half]
      norm_num
      ring
    have hrhs : (∫ b, (ℒ₀ + 0 * sSup ((fun u ↦ ‖NonsmoothOptimization.dualOfInner e
        (g b u)‖) '' segment ℝ t 0)) ^ 2 ∂μ) * ‖e (t - 0)‖ ^ 2 = ℒ₀ ^ 2 * t ^ 2 := by
      simp_rw [zero_mul, add_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
      simp [e, Real.norm_eq_abs]
    rw [hlhs, hrhs] at hsub
    linarith

end Witnesses

end Optimization

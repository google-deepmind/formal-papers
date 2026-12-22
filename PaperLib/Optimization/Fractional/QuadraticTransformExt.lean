/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Fractional.LagrangianDualTransform
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic and Lagrangian Dual Transforms for Fractional Programming

This module formalizes the Shen–Yu quadratic transform for complex/real ratio sums, extensions
of the Lagrangian dual transform (`PaperLib.Optimization.lagrangianDualLogTerm`) to `(-1, ∞)` and
`Finset ι` weighted sums (`PaperLib.Optimization.FractionalProgramming.logSinrDualObj`), and
unconstrained Hermitian positive definite quadratic maximization over `RCLike` spaces.

## Main declarations

* **Scalar and sum-of-ratios quadratic transform**:
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_def`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_zero_left`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_zero_right`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_zero_denom`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_eq_sub_sq`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_opt`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_le_div`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_eq_div_iff`,
  `PaperLib.Optimization.FractionalProgramming.isGreatest_range_quadTransformTerm`,
  `PaperLib.Optimization.FractionalProgramming.concaveOn_quadTransformTerm`,
  `PaperLib.Optimization.FractionalProgramming.strictConcaveOn_quadTransformTerm`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformSum`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformSum_def`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformSum_le_sum_div`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformSum_eq_sum_div_iff`,
  `PaperLib.Optimization.FractionalProgramming.isGreatest_range_quadTransformSum`,
  `PaperLib.Optimization.FractionalProgramming.concaveOn_quadTransformSum`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformTerm_real_sqrt`,
  `PaperLib.Optimization.FractionalProgramming.quadTransformSum_real_sqrt`.
* **Lagrangian dual transform extensions for log-ratio sums**:
  `PaperLib.Optimization.lagrangianDualLogTerm_zero_left`,
  `PaperLib.Optimization.lagrangianDualLogTerm_sub_log_eq_of_add_pos`,
  `PaperLib.Optimization.lagrangianDualLogTerm_sub_log_eq`,
  `PaperLib.Optimization.lagrangianDualLogTerm_div`,
  `PaperLib.Optimization.lagrangianDualLogTerm_le_log_of_add_pos`,
  `PaperLib.Optimization.lagrangianDualLogTerm_le_log_of_neg_one_lt`,
  `PaperLib.Optimization.lagrangianDualLogTerm_eq_log_iff_of_add_pos`,
  `PaperLib.Optimization.lagrangianDualLogTerm_eq_log_iff_of_neg_one_lt`,
  `PaperLib.Optimization.isGreatest_Ioi_lagrangianDualLogTerm`,
  `PaperLib.Optimization.isGreatest_Ici_lagrangianDualLogTerm`,
  `PaperLib.Optimization.strictConcaveOn_Ioi_lagrangianDualLogTerm`,
  `PaperLib.Optimization.FractionalProgramming.logSinrDualObj`,
  `PaperLib.Optimization.FractionalProgramming.logSinrDualObj_def`,
  `PaperLib.Optimization.FractionalProgramming.logSinrDualObj_le_sum_log`,
  `PaperLib.Optimization.FractionalProgramming.logSinrDualObj_eq_sum_log_iff_of_nonneg`,
  `PaperLib.Optimization.FractionalProgramming.logSinrDualObj_eq_sum_log_iff`,
  `PaperLib.Optimization.FractionalProgramming.isGreatest_logSinrDualObj`.
* **Unconstrained Hermitian positive definite quadratic maximization**:
  `PaperLib.Matrix.two_re_dot_sub_hermQuadForm_eq`,
  `PaperLib.Matrix.two_re_dot_sub_hermQuadForm_le`,
  `PaperLib.Matrix.two_re_dot_sub_hermQuadForm_eq_iff`,
  `PaperLib.Matrix.isGreatest_range_two_re_dot_sub_hermQuadForm`,
  `PaperLib.Matrix.hermQuadLinearCLM`, `PaperLib.Matrix.hermQuadLinearCLM_apply`,
  `PaperLib.Matrix.hermQuadLinearCLM_eq_zero_iff`,
  `PaperLib.Matrix.hasFDerivAt_two_re_dot_sub_hermQuadForm`,
  `PaperLib.Matrix.hasFDerivAt_zero_iff_eq_inv_mulVec`.

## References

* Hussein A. Ammar, Raviraj Adve, Shahram Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas,
  *Resource Allocation and Scheduling in Non-coherent User-centric Cell-free MIMO*,
  arXiv:2102.02968 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.FractionalProgramming

/-! ### 1. Quadratic transform over `RCLike` -/

section QuadraticTransform

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Quadratic transform auxiliary function `2 * Re(β^* a) - ‖β‖^2 * B` for a numerator
`a : 𝕜`, denominator `B : ℝ`, and auxiliary variable `β : 𝕜`. -/
def quadTransformTerm (a : 𝕜) (B : ℝ) (β : 𝕜) : ℝ :=
  2 * RCLike.re (star β * a) - ‖β‖ ^ 2 * B

/-- Definitional unfolding of `PaperLib.Optimization.FractionalProgramming.quadTransformTerm`. -/
theorem quadTransformTerm_def (a : 𝕜) (B : ℝ) (β : 𝕜) :
    quadTransformTerm a B β = 2 * RCLike.re (star β * a) - ‖β‖ ^ 2 * B := by
  rw [quadTransformTerm]

/-- Evaluating `PaperLib.Optimization.FractionalProgramming.quadTransformTerm` at zero numerator
`a = 0`. -/
@[simp, grind =]
theorem quadTransformTerm_zero_left (B : ℝ) (β : 𝕜) :
    quadTransformTerm (0 : 𝕜) B β = -(‖β‖ ^ 2 * B) := by
  simp [quadTransformTerm_def]

/-- Evaluating `PaperLib.Optimization.FractionalProgramming.quadTransformTerm` at zero auxiliary
variable `β = 0`. -/
@[simp, grind =]
theorem quadTransformTerm_zero_right (a : 𝕜) (B : ℝ) :
    quadTransformTerm a B (0 : 𝕜) = 0 := by
  simp [quadTransformTerm_def]

/-- Evaluating `PaperLib.Optimization.FractionalProgramming.quadTransformTerm` at zero denominator
`B = 0`. -/
@[simp, grind =]
theorem quadTransformTerm_zero_denom (a : 𝕜) (β : 𝕜) :
    quadTransformTerm a 0 β = 2 * RCLike.re (star β * a) := by
  simp [quadTransformTerm_def]

private theorem re_mul_star_eq (x y : 𝕜) :
    RCLike.re (x * star y) = RCLike.re (star x * y) := by
  rw [← RCLike.conj_re (x * star y), map_mul, RCLike.star_def, RCLike.conj_conj]

/-- Exact completion-of-squares identity for
`PaperLib.Optimization.FractionalProgramming.quadTransformTerm` when `B ≠ 0`:
`quadTransformTerm a B β = ‖a‖^2 / B - B * ‖β - a / B‖^2`. -/
theorem quadTransformTerm_eq_sub_sq (a : 𝕜) {B : ℝ} (hB : B ≠ 0) (β : 𝕜) :
    quadTransformTerm a B β = ‖a‖ ^ 2 / B - B * ‖β - a / (B : 𝕜)‖ ^ 2 := by
  rw [quadTransformTerm_def]
  have hnsq : RCLike.normSq (a / (B : 𝕜)) = ‖a‖ ^ 2 / (B * B) := by
    rw [RCLike.normSq_div, RCLike.normSq_eq_def', RCLike.normSq_apply, RCLike.ofReal_re,
      RCLike.ofReal_im, mul_zero, add_zero]
  have hre : RCLike.re (β * star (a / (B : 𝕜))) = RCLike.re (star β * a) / B := by
    have hconj : star (a / (B : 𝕜)) = star a / (B : 𝕜) := by
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal]
    rw [hconj, ← mul_div_assoc, RCLike.div_re_ofReal, re_mul_star_eq]
  have hnorm : ‖β - a / (B : 𝕜)‖ ^ 2 =
      ‖β‖ ^ 2 + ‖a‖ ^ 2 / (B * B) - 2 * (RCLike.re (star β * a) / B) := by
    have hsub := RCLike.normSq_sub β (a / (B : 𝕜))
    rw [← RCLike.normSq_eq_def', hsub, RCLike.normSq_eq_def', hnsq,
      show RCLike.re (β * (starRingEnd 𝕜) (a / (B : 𝕜))) =
        RCLike.re (β * star (a / (B : 𝕜))) from rfl, hre]
  rw [hnorm]
  field_simp
  ring

/-- Evaluating `PaperLib.Optimization.FractionalProgramming.quadTransformTerm` at `β = a / B`
recovers `‖a‖^2 / B` for `B ≠ 0`. -/
theorem quadTransformTerm_opt (a : 𝕜) {B : ℝ} (hB : B ≠ 0) :
    quadTransformTerm a B (a / (B : 𝕜)) = ‖a‖ ^ 2 / B := by
  simp [quadTransformTerm_eq_sub_sq a hB]

/-- Upper bound: for `0 < B`, `quadTransformTerm a B β ≤ ‖a‖^2 / B` for all `β : 𝕜`. -/
theorem quadTransformTerm_le_div (a : 𝕜) {B : ℝ} (hB : 0 < B) (β : 𝕜) :
    quadTransformTerm a B β ≤ ‖a‖ ^ 2 / B := by
  rw [quadTransformTerm_eq_sub_sq a hB.ne' β]
  have hnn : 0 ≤ B * ‖β - a / (B : 𝕜)‖ ^ 2 := by positivity
  linarith

/-- Unique attainment characterization: for `0 < B`, `quadTransformTerm a B β = ‖a‖^2 / B` if and
only if `β = a / B`. -/
theorem quadTransformTerm_eq_div_iff (a : 𝕜) {B : ℝ} (hB : 0 < B) (β : 𝕜) :
    quadTransformTerm a B β = ‖a‖ ^ 2 / B ↔ β = a / (B : 𝕜) := by
  rw [quadTransformTerm_eq_sub_sq a hB.ne' β, sub_eq_self, mul_eq_zero, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, or_iff_right hB.ne']

/-- For `0 < B`, `‖a‖^2 / B` is the greatest value of `β ↦ quadTransformTerm a B β` on `𝕜`. -/
theorem isGreatest_range_quadTransformTerm (a : 𝕜) {B : ℝ} (hB : 0 < B) :
    IsGreatest (Set.range (quadTransformTerm a B)) (‖a‖ ^ 2 / B) := by
  refine ⟨⟨a / (B : 𝕜), quadTransformTerm_opt a hB.ne'⟩, ?_⟩
  rintro y ⟨β, rfl⟩
  exact quadTransformTerm_le_div a hB β

private theorem convex_normSq_combination (t₁ t₂ : ℝ) (ht : t₁ + t₂ = 1) (x y : 𝕜) :
    t₁ * ‖x‖ ^ 2 + t₂ * ‖y‖ ^ 2 - ‖t₁ • x + t₂ • y‖ ^ 2 = t₁ * t₂ * ‖x - y‖ ^ 2 := by
  have h1 : ‖t₁ • x + t₂ • y‖ ^ 2 =
      t₁ ^ 2 * ‖x‖ ^ 2 + 2 * (t₁ * t₂) * RCLike.re (star x * y) + t₂ ^ 2 * ‖y‖ ^ 2 := by
    have hr1 : RCLike.normSq ((t₁ : 𝕜) * x) = t₁ ^ 2 * ‖x‖ ^ 2 := by
      rw [RCLike.normSq_mul, RCLike.normSq_eq_def', RCLike.normSq_eq_def', RCLike.norm_ofReal,
        sq_abs]
    have hr2 : RCLike.normSq ((t₂ : 𝕜) * y) = t₂ ^ 2 * ‖y‖ ^ 2 := by
      rw [RCLike.normSq_mul, RCLike.normSq_eq_def', RCLike.normSq_eq_def', RCLike.norm_ofReal,
        sq_abs]
    have hcross : RCLike.re (((t₁ : 𝕜) * x) * (starRingEnd 𝕜) ((t₂ : 𝕜) * y)) =
        t₁ * t₂ * RCLike.re (star x * y) := by
      have hmul : ((t₁ : 𝕜) * x) * star ((t₂ : 𝕜) * y) =
          ((t₁ * t₂ : ℝ) : 𝕜) * (x * star y) := by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_mul]
        ring
      change RCLike.re (((t₁ : 𝕜) * x) * star ((t₂ : 𝕜) * y)) = _
      rw [hmul, RCLike.re_ofReal_mul, re_mul_star_eq]
    rw [← RCLike.normSq_eq_def', RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.normSq_add, hr1, hr2, hcross]
    ring
  have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re (star x * y) + ‖y‖ ^ 2 := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_sub, RCLike.normSq_eq_def', RCLike.normSq_eq_def',
      show RCLike.re (x * (starRingEnd 𝕜) y) = RCLike.re (x * star y) from rfl, re_mul_star_eq]
    ring
  rw [h1, hxy]
  have ht₁ : t₁ ^ 2 = t₁ - t₁ * t₂ := by linear_combination t₁ * ht
  have ht₂ : t₂ ^ 2 = t₂ - t₁ * t₂ := by linear_combination t₂ * ht
  rw [ht₁, ht₂]
  ring

private theorem re_star_combination (t₁ t₂ : ℝ) (x y a : 𝕜) :
    RCLike.re (star (t₁ • x + t₂ • y) * a) =
      t₁ * RCLike.re (star x * a) + t₂ * RCLike.re (star y * a) := by
  have hx : RCLike.re (star (t₁ • x) * a) = t₁ * RCLike.re (star x * a) := by
    have hmul : star (t₁ • x) * a = (t₁ : 𝕜) * (star x * a) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, star_mul, RCLike.star_def,
        RCLike.conj_ofReal]
      ring
    rw [hmul, RCLike.re_ofReal_mul]
  have hy : RCLike.re (star (t₂ • y) * a) = t₂ * RCLike.re (star y * a) := by
    have hmul : star (t₂ • y) * a = (t₂ : 𝕜) * (star y * a) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, star_mul, RCLike.star_def,
        RCLike.conj_ofReal]
      ring
    rw [hmul, RCLike.re_ofReal_mul]
  rw [star_add, add_mul, map_add, hx, hy]

/-- For `0 ≤ B`, `β ↦ quadTransformTerm a B β` is concave on all of `𝕜`. -/
theorem concaveOn_quadTransformTerm (a : 𝕜) {B : ℝ} (hB : 0 ≤ B) :
    ConcaveOn ℝ Set.univ (quadTransformTerm a B) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [quadTransformTerm_def, smul_eq_mul, re_star_combination]
  have hdiff : (2 * (t₁ * RCLike.re (star x * a) + t₂ * RCLike.re (star y * a)) -
      ‖t₁ • x + t₂ • y‖ ^ 2 * B) -
      (t₁ * (2 * RCLike.re (star x * a) - ‖x‖ ^ 2 * B) +
      t₂ * (2 * RCLike.re (star y * a) - ‖y‖ ^ 2 * B)) =
      (t₁ * ‖x‖ ^ 2 + t₂ * ‖y‖ ^ 2 - ‖t₁ • x + t₂ • y‖ ^ 2) * B := by
    ring
  rw [← sub_nonneg, hdiff, convex_normSq_combination t₁ t₂ hsum x y]
  positivity

/-- For `0 < B`, `β ↦ quadTransformTerm a B β` is strictly concave on all of `𝕜`. -/
theorem strictConcaveOn_quadTransformTerm (a : 𝕜) {B : ℝ} (hB : 0 < B) :
    StrictConcaveOn ℝ Set.univ (quadTransformTerm a B) := by
  refine ⟨convex_univ, fun x _ y _ hxy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [quadTransformTerm_def, smul_eq_mul, re_star_combination]
  have hdiff : (2 * (t₁ * RCLike.re (star x * a) + t₂ * RCLike.re (star y * a)) -
      ‖t₁ • x + t₂ • y‖ ^ 2 * B) -
      (t₁ * (2 * RCLike.re (star x * a) - ‖x‖ ^ 2 * B) +
      t₂ * (2 * RCLike.re (star y * a) - ‖y‖ ^ 2 * B)) =
      (t₁ * ‖x‖ ^ 2 + t₂ * ‖y‖ ^ 2 - ‖t₁ • x + t₂ • y‖ ^ 2) * B := by
    ring
  rw [← sub_pos, hdiff, convex_normSq_combination t₁ t₂ hsum x y]
  have hne : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  positivity

/-- Weighted finite-sum quadratic transform objective
`∑ i ∈ s, w i * quadTransformTerm (a i) (B i) (β i)`. -/
def quadTransformSum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → 𝕜) (B : ι → ℝ)
    (β : ι → 𝕜) : ℝ :=
  ∑ i ∈ s, w i * quadTransformTerm (a i) (B i) (β i)

/-- Definitional unfolding of `PaperLib.Optimization.FractionalProgramming.quadTransformSum`. -/
theorem quadTransformSum_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → 𝕜) (B : ι → ℝ)
    (β : ι → 𝕜) :
    quadTransformSum s w a B β = ∑ i ∈ s, w i * quadTransformTerm (a i) (B i) (β i) := by
  rw [quadTransformSum]

/-- Upper bound for `PaperLib.Optimization.FractionalProgramming.quadTransformSum` under
nonnegative weights `w` and positive denominators `B`. -/
theorem quadTransformSum_le_sum_div {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (a : ι → 𝕜) {B : ι → ℝ} (hB : ∀ i ∈ s, 0 < B i) (β : ι → 𝕜) :
    quadTransformSum s w a B β ≤ ∑ i ∈ s, w i * (‖a i‖ ^ 2 / B i) := by
  rw [quadTransformSum_def]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (quadTransformTerm_le_div (a i) (hB i hi) (β i)) (hw i hi)

/-- Unique attainment on `s` for `PaperLib.Optimization.FractionalProgramming.quadTransformSum`
when `0 < w i` and `0 < B i` on `s`. -/
theorem quadTransformSum_eq_sum_div_iff {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (a : ι → 𝕜) {B : ι → ℝ} (hB : ∀ i ∈ s, 0 < B i) (β : ι → 𝕜) :
    quadTransformSum s w a B β = ∑ i ∈ s, w i * (‖a i‖ ^ 2 / B i) ↔
      ∀ i ∈ s, β i = a i / (B i : 𝕜) := by
  rw [quadTransformSum_def, Finset.sum_eq_sum_iff_of_le (fun i hi ↦
    mul_le_mul_of_nonneg_left (quadTransformTerm_le_div (a i) (hB i hi) (β i)) (hw i hi).le)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hterm := h i hi
    rw [mul_eq_mul_left_iff] at hterm
    exact (quadTransformTerm_eq_div_iff (a i) (hB i hi) (β i)).1
      (hterm.resolve_right (hw i hi).ne')
  · rw [h i hi, quadTransformTerm_opt (a i) (hB i hi).ne']

/-- For `∀ i ∈ s, 0 ≤ w i` and `∀ i ∈ s, 0 < B i`, `∑ i ∈ s, w i * (‖a i‖^2 / B i)` is the
greatest value of `β ↦ quadTransformSum s w a B β`. -/
theorem isGreatest_range_quadTransformSum {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (a : ι → 𝕜) {B : ι → ℝ} (hB : ∀ i ∈ s, 0 < B i) :
    IsGreatest (Set.range (quadTransformSum s w a B)) (∑ i ∈ s, w i * (‖a i‖ ^ 2 / B i)) := by
  refine ⟨⟨fun i ↦ a i / (B i : 𝕜), ?_⟩, ?_⟩
  · rw [quadTransformSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [quadTransformTerm_opt (a i) (hB i hi).ne']
  · rintro y ⟨β, rfl⟩
    exact quadTransformSum_le_sum_div s hw a hB β

/-- For `∀ i ∈ s, 0 ≤ w i` and `∀ i ∈ s, 0 ≤ B i`, `β ↦ quadTransformSum s w a B β` is concave
on all of `ι → 𝕜`. -/
theorem concaveOn_quadTransformSum {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (a : ι → 𝕜) {B : ι → ℝ} (hB : ∀ i ∈ s, 0 ≤ B i) :
    ConcaveOn ℝ Set.univ (quadTransformSum s w a B) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [quadTransformSum_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconc := (concaveOn_quadTransformTerm (a i) (hB i hi)).2
    (Set.mem_univ (β₁ i)) (Set.mem_univ (β₂ i)) ht₁ ht₂ hsum
  have hmul :
      t₁ * (w i * quadTransformTerm (a i) (B i) (β₁ i)) +
        t₂ * (w i * quadTransformTerm (a i) (B i) (β₂ i)) =
      w i * (t₁ * quadTransformTerm (a i) (B i) (β₁ i) +
        t₂ * quadTransformTerm (a i) (B i) (β₂ i)) := by
    ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hconc (hw i hi)

end QuadraticTransform

/-- Specializing `PaperLib.Optimization.FractionalProgramming.quadTransformTerm` to
`a = Real.sqrt r` over `ℝ` recovers `PaperLib.Optimization.quadTransformTerm r b y`. -/
theorem quadTransformTerm_real_sqrt (r b y : ℝ) :
    quadTransformTerm (Real.sqrt r) b y = PaperLib.Optimization.quadTransformTerm r b y := by
  rw [quadTransformTerm_def, PaperLib.Optimization.quadTransformTerm_apply]
  simp only [star_trivial, RCLike.re_to_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Unit-weighted specialization of
`PaperLib.Optimization.FractionalProgramming.quadTransformSum` to real square roots recovers
`PaperLib.Optimization.quadTransformObj`. -/
theorem quadTransformSum_real_sqrt {ι E : Type*} (s : Finset ι) (A B : ι → E → ℝ)
    (x : E) (y : ι → ℝ) :
    quadTransformSum s (fun _ ↦ 1) (fun i ↦ Real.sqrt (A i x)) (fun i ↦ B i x) y =
      PaperLib.Optimization.quadTransformObj s A B x y := by
  rw [quadTransformSum_def, PaperLib.Optimization.quadTransformObj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul, quadTransformTerm_real_sqrt]

end PaperLib.Optimization.FractionalProgramming

/-! ### 2. Lagrangian dual transform for sum-of-log-ratios -/

namespace PaperLib.Optimization

section LagrangianDualTermExtensions

/-- Evaluating `PaperLib.Optimization.lagrangianDualLogTerm` at zero numerator `S = 0`. -/
theorem lagrangianDualLogTerm_zero_left (B γ : ℝ) :
    lagrangianDualLogTerm 0 B γ = Real.log (1 + γ) - γ := by
  simp

/-- Exact logarithmic difference identity for `PaperLib.Optimization.lagrangianDualLogTerm` under
`0 < S + B`, `0 < B`, and `-1 < γ`:
`lagrangianDualLogTerm S B γ - Real.log (1 + S / B) = Real.log u - (u - 1)` where
`u = (1 + γ) * B / (S + B)`. -/
theorem lagrangianDualLogTerm_sub_log_eq_of_add_pos {S B γ : ℝ} (hSB : 0 < S + B) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ - Real.log (1 + S / B) =
      Real.log ((1 + γ) * B / (S + B)) - ((1 + γ) * B / (S + B) - 1) := by
  have h1γ : 0 < 1 + γ := by linarith
  have h1S : 1 + S / B = (S + B) / B := by
    field_simp
    ring
  have hu : (1 + γ) * B / (S + B) = (1 + γ) / ((S + B) / B) := by
    field_simp
  rw [lagrangianDualLogTerm_apply, h1S, hu, Real.log_div h1γ.ne' (div_pos hSB hB).ne']
  have hlin : -γ + (1 + γ) * S / (S + B) = -((1 + γ) * B / (S + B) - 1) := by
    field_simp
    ring
  linarith

/-- Exact logarithmic difference identity for `PaperLib.Optimization.lagrangianDualLogTerm` when
`0 ≤ S`, `0 < B`, and `-1 < γ`:
`lagrangianDualLogTerm S B γ - Real.log (1 + S / B) = Real.log u - (u - 1)` where
`u = (1 + γ) * B / (S + B)`. -/
theorem lagrangianDualLogTerm_sub_log_eq {S B γ : ℝ} (hS : 0 ≤ S) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ - Real.log (1 + S / B) =
      Real.log ((1 + γ) * B / (S + B)) - ((1 + γ) * B / (S + B) - 1) :=
  lagrangianDualLogTerm_sub_log_eq_of_add_pos (by linarith) hB hγ

/-- Evaluating `PaperLib.Optimization.lagrangianDualLogTerm` at `γ = S / B` recovers
`Real.log (1 + S / B)` when `0 ≤ S` and `0 < B`. -/
theorem lagrangianDualLogTerm_div {S B : ℝ} (hS : 0 ≤ S) (hB : 0 < B) :
    lagrangianDualLogTerm S B (S / B) = Real.log (1 + S / B) :=
  (lagrangianDualLogTerm_eq_log_iff hS hB (div_nonneg hS hB.le)).2 rfl

/-- Upper bound for `PaperLib.Optimization.lagrangianDualLogTerm` under `0 < S + B`, `0 < B`, and
`-1 < γ`: `lagrangianDualLogTerm S B γ ≤ Real.log (1 + S / B)`. -/
theorem lagrangianDualLogTerm_le_log_of_add_pos {S B γ : ℝ} (hSB : 0 < S + B) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ ≤ Real.log (1 + S / B) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hu : 0 < (1 + γ) * B / (S + B) := div_pos (mul_pos h1γ hB) hSB
  rw [← sub_nonpos, lagrangianDualLogTerm_sub_log_eq_of_add_pos hSB hB hγ, sub_nonpos]
  exact Real.log_le_sub_one_of_pos hu

/-- Upper bound extending `PaperLib.Optimization.lagrangianDualLogTerm_le_log` to `-1 < γ`: for
`0 ≤ S`, `0 < B`, and `-1 < γ`, `lagrangianDualLogTerm S B γ ≤ Real.log (1 + S / B)`. -/
theorem lagrangianDualLogTerm_le_log_of_neg_one_lt {S B γ : ℝ} (hS : 0 ≤ S) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ ≤ Real.log (1 + S / B) :=
  lagrangianDualLogTerm_le_log_of_add_pos (by linarith) hB hγ

/-- Unique attainment characterization for `PaperLib.Optimization.lagrangianDualLogTerm` under
`0 < S + B`, `0 < B`, and `-1 < γ`: `lagrangianDualLogTerm S B γ = Real.log (1 + S / B)` if and
only if `γ = S / B`. -/
theorem lagrangianDualLogTerm_eq_log_iff_of_add_pos {S B γ : ℝ} (hSB : 0 < S + B) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ = Real.log (1 + S / B) ↔ γ = S / B := by
  constructor
  · intro heq
    have h1γ : 0 < 1 + γ := by linarith
    have hu : 0 < (1 + γ) * B / (S + B) := by positivity
    have hsub := lagrangianDualLogTerm_sub_log_eq_of_add_pos hSB hB hγ
    rw [heq, sub_self, eq_comm, sub_eq_zero] at hsub
    have hu1 : (1 + γ) * B / (S + B) = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos hu hne]
    rw [div_eq_one_iff_eq hSB.ne'] at hu1
    have hmul : γ * B = S := by linarith
    exact (eq_div_iff hB.ne').2 hmul
  · rintro rfl
    have hsub := lagrangianDualLogTerm_sub_log_eq_of_add_pos hSB hB hγ
    have hu1 : (1 + S / B) * B / (S + B) = 1 := by
      field_simp [hB.ne', hSB.ne']
      ring
    rw [hu1, Real.log_one, sub_self, sub_zero] at hsub
    exact sub_eq_zero.1 hsub

/-- Unique attainment characterization extending
`PaperLib.Optimization.lagrangianDualLogTerm_eq_log_iff` to `-1 < γ`: for `0 ≤ S`, `0 < B`, and
`-1 < γ`, `lagrangianDualLogTerm S B γ = Real.log (1 + S / B)` if and only if `γ = S / B`. -/
theorem lagrangianDualLogTerm_eq_log_iff_of_neg_one_lt {S B γ : ℝ} (hS : 0 ≤ S) (hB : 0 < B)
    (hγ : -1 < γ) :
    lagrangianDualLogTerm S B γ = Real.log (1 + S / B) ↔ γ = S / B :=
  lagrangianDualLogTerm_eq_log_iff_of_add_pos (by linarith) hB hγ

/-- Greatest-element characterization on `Set.Ioi (-1 : ℝ)` for
`PaperLib.Optimization.lagrangianDualLogTerm`. -/
theorem isGreatest_Ioi_lagrangianDualLogTerm {S B : ℝ} (hS : 0 ≤ S) (hB : 0 < B) :
    IsGreatest (lagrangianDualLogTerm S B '' Set.Ioi (-1 : ℝ)) (Real.log (1 + S / B)) := by
  have hγ : -1 < S / B := by
    have hnn : 0 ≤ S / B := div_nonneg hS hB.le
    linarith
  refine ⟨⟨S / B, hγ, lagrangianDualLogTerm_div hS hB⟩, ?_⟩
  rintro y ⟨γ, hγ', rfl⟩
  exact lagrangianDualLogTerm_le_log_of_neg_one_lt hS hB hγ'

/-- Greatest-element characterization on `Set.Ici (0 : ℝ)` for
`PaperLib.Optimization.lagrangianDualLogTerm`. -/
theorem isGreatest_Ici_lagrangianDualLogTerm {S B : ℝ} (hS : 0 ≤ S) (hB : 0 < B) :
    IsGreatest (lagrangianDualLogTerm S B '' Set.Ici (0 : ℝ)) (Real.log (1 + S / B)) := by
  refine ⟨⟨S / B, div_nonneg hS hB.le, lagrangianDualLogTerm_div hS hB⟩, ?_⟩
  rintro y ⟨γ, hγ, rfl⟩
  exact lagrangianDualLogTerm_le_log hS hB hγ

/-- Strict concavity of `γ ↦ lagrangianDualLogTerm S B γ` on `Set.Ioi (-1 : ℝ)`, widening
`PaperLib.Optimization.strictConcaveOn_lagrangianDualLogTerm`. -/
theorem strictConcaveOn_Ioi_lagrangianDualLogTerm (S B : ℝ) :
    StrictConcaveOn ℝ (Set.Ioi (-1 : ℝ)) (lagrangianDualLogTerm S B) := by
  refine ⟨convex_Ioi (-1 : ℝ), fun x hx y hy hxy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hx1 : (1 + x) ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
  have hy1 : (1 + y) ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
  have hne1 : 1 + x ≠ 1 + y := fun h ↦ hxy (by linarith)
  have hlog := strictConcaveOn_log_Ioi.2 hx1 hy1 hne1 ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hlog ⊢
  have harg : t₁ * (1 + x) + t₂ * (1 + y) = 1 + (t₁ * x + t₂ * y) := by
    linear_combination hsum
  rw [harg] at hlog
  simp only [lagrangianDualLogTerm_apply]
  have hlin : t₁ * (-x + (1 + x) * S / (S + B)) + t₂ * (-y + (1 + y) * S / (S + B)) =
      -(t₁ * x + t₂ * y) + (1 + (t₁ * x + t₂ * y)) * S / (S + B) := by
    linear_combination (S / (S + B)) * hsum
  linarith

end LagrangianDualTermExtensions

end PaperLib.Optimization

namespace PaperLib.Optimization.FractionalProgramming

section LagrangianDualTransform

/-- Weighted sum of Lagrangian dual terms
`∑ i ∈ s, δ i * PaperLib.Optimization.lagrangianDualLogTerm (S i) (B i) (γ i)`. -/
noncomputable def logSinrDualObj {ι : Type*} (s : Finset ι) (δ S B γ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, δ i * PaperLib.Optimization.lagrangianDualLogTerm (S i) (B i) (γ i)

/-- Definitional unfolding of `PaperLib.Optimization.FractionalProgramming.logSinrDualObj`. -/
theorem logSinrDualObj_def {ι : Type*} (s : Finset ι) (δ S B γ : ι → ℝ) :
    logSinrDualObj s δ S B γ =
      ∑ i ∈ s, δ i * PaperLib.Optimization.lagrangianDualLogTerm (S i) (B i) (γ i) := by
  rw [logSinrDualObj]

/-- Upper bound for `PaperLib.Optimization.FractionalProgramming.logSinrDualObj` under nonnegative
weights `δ`, nonnegative numerators `S`, positive denominators `B`, and `∀ i ∈ s, -1 < γ i`. -/
theorem logSinrDualObj_le_sum_log {ι : Type*} (s : Finset ι) {δ S B γ : ι → ℝ}
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hS : ∀ i ∈ s, 0 ≤ S i) (hB : ∀ i ∈ s, 0 < B i)
    (hγ : ∀ i ∈ s, -1 < γ i) :
    logSinrDualObj s δ S B γ ≤ ∑ i ∈ s, δ i * Real.log (1 + S i / B i) := by
  rw [logSinrDualObj_def]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left
      (PaperLib.Optimization.lagrangianDualLogTerm_le_log_of_neg_one_lt
        (hS i hi) (hB i hi) (hγ i hi))
      (hδ i hi)

/-- Equality characterization on `s` for
`PaperLib.Optimization.FractionalProgramming.logSinrDualObj` under nonnegative weights `0 ≤ δ i`:
equality holds if and only if `γ i = S i / B i` on every positive-weight coordinate `i ∈ s`. -/
theorem logSinrDualObj_eq_sum_log_iff_of_nonneg {ι : Type*} (s : Finset ι) {δ S B γ : ι → ℝ}
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hS : ∀ i ∈ s, 0 ≤ S i) (hB : ∀ i ∈ s, 0 < B i)
    (hγ : ∀ i ∈ s, -1 < γ i) :
    logSinrDualObj s δ S B γ = ∑ i ∈ s, δ i * Real.log (1 + S i / B i) ↔
      ∀ i ∈ s, 0 < δ i → γ i = S i / B i := by
  rw [logSinrDualObj_def, Finset.sum_eq_sum_iff_of_le (fun i hi ↦
    mul_le_mul_of_nonneg_left
      (PaperLib.Optimization.lagrangianDualLogTerm_le_log_of_neg_one_lt
        (hS i hi) (hB i hi) (hγ i hi))
      (hδ i hi))]
  refine ⟨fun h i hi hδi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hterm := h i hi
    rw [mul_eq_mul_left_iff] at hterm
    exact (PaperLib.Optimization.lagrangianDualLogTerm_eq_log_iff_of_neg_one_lt
      (hS i hi) (hB i hi) (hγ i hi)).1 (hterm.resolve_right hδi.ne')
  · rcases eq_or_lt_of_le (hδ i hi) with h0 | hpos
    · simp [← h0]
    · rw [h i hi hpos, PaperLib.Optimization.lagrangianDualLogTerm_div (hS i hi) (hB i hi)]

/-- Unique attainment on `s` for `PaperLib.Optimization.FractionalProgramming.logSinrDualObj` when
`0 < δ i`, `0 ≤ S i`, `0 < B i`, and `-1 < γ i` for all `i ∈ s`. -/
theorem logSinrDualObj_eq_sum_log_iff {ι : Type*} (s : Finset ι) {δ S B γ : ι → ℝ}
    (hδ : ∀ i ∈ s, 0 < δ i) (hS : ∀ i ∈ s, 0 ≤ S i) (hB : ∀ i ∈ s, 0 < B i)
    (hγ : ∀ i ∈ s, -1 < γ i) :
    logSinrDualObj s δ S B γ = ∑ i ∈ s, δ i * Real.log (1 + S i / B i) ↔
      ∀ i ∈ s, γ i = S i / B i := by
  rw [logSinrDualObj_eq_sum_log_iff_of_nonneg s (fun i hi ↦ (hδ i hi).le) hS hB hγ]
  exact ⟨fun h i hi ↦ h i hi (hδ i hi), fun h i hi _ ↦ h i hi⟩

/-- Greatest-element characterization of
`PaperLib.Optimization.FractionalProgramming.logSinrDualObj` over `{γ | ∀ i ∈ s, 0 ≤ γ i}`. -/
theorem isGreatest_logSinrDualObj {ι : Type*} (s : Finset ι) {δ S B : ι → ℝ}
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hS : ∀ i ∈ s, 0 ≤ S i) (hB : ∀ i ∈ s, 0 < B i) :
    IsGreatest (logSinrDualObj s δ S B '' {γ : ι → ℝ | ∀ i ∈ s, 0 ≤ γ i})
      (∑ i ∈ s, δ i * Real.log (1 + S i / B i)) := by
  refine ⟨⟨fun i ↦ S i / B i, fun i hi ↦ div_nonneg (hS i hi) (hB i hi).le, ?_⟩, ?_⟩
  · rw [logSinrDualObj_def]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [PaperLib.Optimization.lagrangianDualLogTerm_div (hS i hi) (hB i hi)]
  · rintro y ⟨γ, hγ, rfl⟩
    exact logSinrDualObj_le_sum_log s hδ hS hB fun i hi ↦ by linarith [hγ i hi]

end LagrangianDualTransform

end PaperLib.Optimization.FractionalProgramming

/-! ### 3. Unconstrained Hermitian positive definite quadratic maximization -/

namespace PaperLib.Matrix

open _root_.Matrix

open scoped ComplexOrder MatrixOrder

section HermQuadMax

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

section PosDefOpt

variable [DecidableEq ι]

/-- Completion-of-squares identity for the concave Hermitian quadratic objective
`2 * Re(xᴴ b) - xᴴ Q x` when `Q` is positive definite:
`2 * Re(xᴴ b) - xᴴ Q x = (Q⁻¹ b)ᴴ Q (Q⁻¹ b) - (x - Q⁻¹ b)ᴴ Q (x - Q⁻¹ b)`. -/
theorem two_re_dot_sub_hermQuadForm_eq {Q : Matrix ι ι 𝕜} (hQ : Q.PosDef) (b x : ι → 𝕜) :
    2 * RCLike.re (star x ⬝ᵥ b) - hermQuadForm Q x =
      hermQuadForm Q (Q⁻¹ *ᵥ b) - hermQuadForm Q (x - Q⁻¹ *ᵥ b) := by
  have hmul : Q *ᵥ (Q⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.one_mulVec]
  have hsub := PaperLib.Matrix.IsHermitian.hermQuadForm_sub_vec hQ.isHermitian x (Q⁻¹ *ᵥ b)
  rw [hmul] at hsub
  linarith

/-- Global upper bound `2 * Re(xᴴ b) - xᴴ Q x ≤ (Q⁻¹ b)ᴴ Q (Q⁻¹ b)` for positive definite `Q`. -/
theorem two_re_dot_sub_hermQuadForm_le {Q : Matrix ι ι 𝕜} (hQ : Q.PosDef) (b x : ι → 𝕜) :
    2 * RCLike.re (star x ⬝ᵥ b) - hermQuadForm Q x ≤ hermQuadForm Q (Q⁻¹ *ᵥ b) := by
  rw [two_re_dot_sub_hermQuadForm_eq hQ b x]
  have hnn := PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg hQ.posSemidef (x - Q⁻¹ *ᵥ b)
  linarith

/-- Unique attainment characterization: for positive definite `Q`,
`2 * Re(xᴴ b) - xᴴ Q x = (Q⁻¹ b)ᴴ Q (Q⁻¹ b)` if and only if `x = Q⁻¹ *ᵥ b`. -/
theorem two_re_dot_sub_hermQuadForm_eq_iff {Q : Matrix ι ι 𝕜} (hQ : Q.PosDef) (b x : ι → 𝕜) :
    2 * RCLike.re (star x ⬝ᵥ b) - hermQuadForm Q x = hermQuadForm Q (Q⁻¹ *ᵥ b) ↔
      x = Q⁻¹ *ᵥ b := by
  rw [two_re_dot_sub_hermQuadForm_eq hQ b x, sub_eq_self]
  constructor
  · intro h0
    by_contra hne
    have hpos := PaperLib.Matrix.PosDef.hermQuadForm_pos hQ (sub_ne_zero.2 hne)
    linarith
  · rintro rfl
    rw [sub_self, hermQuadForm_zero_right]

/-- Greatest-element characterization for `x ↦ 2 * Re(xᴴ b) - xᴴ Q x` when `Q` is
positive definite. -/
theorem isGreatest_range_two_re_dot_sub_hermQuadForm {Q : Matrix ι ι 𝕜} (hQ : Q.PosDef)
    (b : ι → 𝕜) :
    IsGreatest (Set.range fun x : ι → 𝕜 ↦ 2 * RCLike.re (star x ⬝ᵥ b) - hermQuadForm Q x)
      (hermQuadForm Q (Q⁻¹ *ᵥ b)) := by
  refine ⟨⟨Q⁻¹ *ᵥ b, (two_re_dot_sub_hermQuadForm_eq_iff hQ b (Q⁻¹ *ᵥ b)).2 rfl⟩, ?_⟩
  rintro y ⟨x, rfl⟩
  exact two_re_dot_sub_hermQuadForm_le hQ b x

end PosDefOpt

/-- The continuous `ℝ`-linear functional `h ↦ 2 * Re(hᴴ v)` on `ι → 𝕜`. -/
noncomputable def hermQuadLinearCLM (v : ι → 𝕜) : (ι → 𝕜) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ 2 * RCLike.re (star h ⬝ᵥ v)
      map_add' := fun h₁ h₂ ↦ by
        simp only [star_add, add_dotProduct, map_add, mul_add]
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, star_smul, smul_dotProduct, RCLike.smul_re,
          star_trivial]
        ring }

/-- Evaluation of `PaperLib.Matrix.hermQuadLinearCLM`. -/
@[simp, grind =]
theorem hermQuadLinearCLM_apply (v h : ι → 𝕜) :
    hermQuadLinearCLM v h = 2 * RCLike.re (star h ⬝ᵥ v) := by
  rw [hermQuadLinearCLM]
  rfl

/-- `PaperLib.Matrix.hermQuadLinearCLM v` vanishes identically if and only if `v = 0`. -/
theorem hermQuadLinearCLM_eq_zero_iff (v : ι → 𝕜) :
    hermQuadLinearCLM v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro hv
    ext i
    have hi := congrFun (congrArg DFunLike.coe hv) (Pi.single i (1 : 𝕜))
    have hsingle : star (Pi.single i (1 : 𝕜)) ⬝ᵥ v = v i := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    simp only [hermQuadLinearCLM_apply, hsingle, zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hi
    have hi' := congrFun (congrArg DFunLike.coe hv) (Pi.single i (RCLike.I : 𝕜))
    have hsingleI : star (Pi.single i (RCLike.I : 𝕜)) ⬝ᵥ v = star (RCLike.I : 𝕜) * v i := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    simp only [hermQuadLinearCLM_apply, hsingleI, zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hi'
    rw [RCLike.star_def, RCLike.conj_I, neg_mul, map_neg, neg_eq_zero, RCLike.I_mul_re] at hi'
    apply RCLike.ext
    · simpa using hi
    · simpa using hi'
  · rintro rfl
    ext h
    simp

/-- Exact `ℝ`-Fréchet derivative of `x ↦ 2 * Re(xᴴ b) - xᴴ Q x` at `x` for any
Hermitian matrix `Q`. -/
theorem hasFDerivAt_two_re_dot_sub_hermQuadForm {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian)
    (b x : ι → 𝕜) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ 2 * RCLike.re (star z ⬝ᵥ b) - hermQuadForm Q z)
      (hermQuadLinearCLM (b - Q *ᵥ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : ι → 𝕜,
      (2 * RCLike.re (star (x + h) ⬝ᵥ b) - hermQuadForm Q (x + h)) -
        (2 * RCLike.re (star x ⬝ᵥ b) - hermQuadForm Q x) -
        hermQuadLinearCLM (b - Q *ᵥ x) h = -hermQuadForm Q h := by
    intro h
    have hq := PaperLib.Matrix.IsHermitian.hermQuadForm_sub_vec hQ (x + h) x
    simp only [add_sub_cancel_left] at hq
    have hcross : RCLike.re (star (x + h) ⬝ᵥ Q *ᵥ x) =
        hermQuadForm Q x + RCLike.re (star h ⬝ᵥ Q *ᵥ x) := by
      rw [star_add, add_dotProduct, map_add,
        ← PaperLib.Matrix.IsHermitian.ofReal_hermQuadForm_eq hQ x, RCLike.ofReal_re]
    rw [hcross] at hq
    have hb : RCLike.re (star (x + h) ⬝ᵥ b) =
        RCLike.re (star x ⬝ᵥ b) + RCLike.re (star h ⬝ᵥ b) := by
      rw [star_add, add_dotProduct, map_add]
    have hlin : RCLike.re (star h ⬝ᵥ (b - Q *ᵥ x)) =
        RCLike.re (star h ⬝ᵥ b) - RCLike.re (star h ⬝ᵥ Q *ᵥ x) := by
      rw [dotProduct_sub, map_sub]
    simp only [hermQuadLinearCLM_apply, hlin, hb]
    linarith
  simp_rw [hrem]
  let C : ℝ := ∑ i : ι, ∑ j : ι, ‖Q i j‖
  have hCnn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbound : ∀ h : ι → 𝕜, ‖-hermQuadForm Q h‖ ≤ C * ‖h‖ ^ 2 := fun h ↦ by
    rw [norm_neg, Real.norm_eq_abs, hermQuadForm_def]
    calc
      |RCLike.re (star h ⬝ᵥ Q *ᵥ h)|
          ≤ ‖star h ⬝ᵥ Q *ᵥ h‖ := RCLike.abs_re_le_norm _
      _ = ‖∑ i, star (h i) * ∑ j, Q i j * h j‖ := by
            simp only [dotProduct, mulVec, Pi.star_apply]
      _ ≤ ∑ i, ‖star (h i) * ∑ j, Q i j * h j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖Q i j‖ * ‖h‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_star]
            calc
              ‖h i‖ * ‖∑ j, Q i j * h j‖
                  ≤ ‖h i‖ * ∑ j, ‖Q i j * h j‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ = ∑ j, ‖h i‖ * (‖Q i j‖ * ‖h j‖) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul]
              _ ≤ ∑ j, ‖Q i j‖ * ‖h‖ ^ 2 := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    have hi : ‖h i‖ ≤ ‖h‖ := norm_le_pi_norm h i
                    have hj : ‖h j‖ ≤ ‖h‖ := norm_le_pi_norm h j
                    calc
                      ‖h i‖ * (‖Q i j‖ * ‖h j‖)
                          = ‖Q i j‖ * (‖h i‖ * ‖h j‖) := by ring
                      _ ≤ ‖Q i j‖ * (‖h‖ * ‖h‖) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
                      _ = ‖Q i j‖ * ‖h‖ ^ 2 := by ring
      _ = C * ‖h‖ ^ 2 := by
            dsimp only [C]
            simp_rw [← Finset.sum_mul]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    calc
      ‖-hermQuadForm Q h‖ ≤ C * ‖h‖ ^ 2 := hbound h
      _ = 0 := by rw [hC0, zero_mul]
      _ ≤ c * ‖h‖ := mul_nonneg hc.le (norm_nonneg _)
  · have hCpos : 0 < C := lt_of_le_of_ne hCnn (Ne.symm hC0)
    have hδ : 0 < c / C := div_pos hc hCpos
    filter_upwards [Metric.ball_mem_nhds (0 : ι → 𝕜) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    calc
      ‖-hermQuadForm Q h‖ ≤ C * ‖h‖ ^ 2 := hbound h
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hle : C * ‖h‖ ≤ C * (c / C) := mul_le_mul_of_nonneg_left hh.le hCpos.le
            rwa [mul_div_cancel₀ c hCpos.ne'] at hle

/-- First-order stationarity equivalence for positive definite `Q`: the `ℝ`-Fréchet derivative of
`x ↦ 2 * Re(xᴴ b) - xᴴ Q x` vanishes at `x` if and only if `x = Q⁻¹ *ᵥ b`. -/
theorem hasFDerivAt_zero_iff_eq_inv_mulVec [DecidableEq ι] {Q : Matrix ι ι 𝕜} (hQ : Q.PosDef)
    (b x : ι → 𝕜) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ 2 * RCLike.re (star z ⬝ᵥ b) - hermQuadForm Q z)
      (0 : (ι → 𝕜) →L[ℝ] ℝ) x ↔ x = Q⁻¹ *ᵥ b := by
  constructor
  · intro h0
    have heq := h0.unique (hasFDerivAt_two_re_dot_sub_hermQuadForm hQ.isHermitian b x)
    have hzero : b - Q *ᵥ x = 0 := (hermQuadLinearCLM_eq_zero_iff (b - Q *ᵥ x)).1 heq.symm
    have hqx : Q *ᵥ x = b := (sub_eq_zero.1 hzero).symm
    calc
      x = (Q⁻¹ * Q) *ᵥ x := by
            rw [Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
              Matrix.one_mulVec]
      _ = Q⁻¹ *ᵥ b := by rw [← Matrix.mulVec_mulVec, hqx]
  · rintro rfl
    have hmul : Q *ᵥ (Q⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
        Matrix.one_mulVec]
    have hderiv := hasFDerivAt_two_re_dot_sub_hermQuadForm hQ.isHermitian b (Q⁻¹ *ᵥ b)
    have h0 : hermQuadLinearCLM (0 : ι → 𝕜) = (0 : (ι → 𝕜) →L[ℝ] ℝ) := by ext h; simp
    rwa [hmul, sub_self, h0] at hderiv

end HermQuadMax

end PaperLib.Matrix

/-! ### 4. Concrete examples -/

namespace PaperLib.Optimization.FractionalProgramming

section Examples

-- Concrete complex quadratic transform example: for `a = 1 + I` (`‖a‖^2 = 2`) and `B = 2`,
-- the optimal auxiliary `β* = (1 + I) / 2` attains `1 = ‖a‖^2 / B`, while `β = 0` gives `0 < 1`.
example :
    let a : ℂ := 1 + Complex.I
    let B : ℝ := 2
    let βopt : ℂ := a / (B : ℂ)
    quadTransformTerm a B βopt = 1 ∧
      quadTransformTerm a B 0 < quadTransformTerm a B βopt ∧
      ∀ β : ℂ, quadTransformTerm a B β ≤ 1 := by
  have ha : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one, Complex.normSq_I]
    norm_num
  have hopt0 : quadTransformTerm (1 + Complex.I) 2 ((1 + Complex.I) / ((2 : ℝ) : ℂ)) =
      ‖(1 : ℂ) + Complex.I‖ ^ 2 / 2 := by
    simpa using quadTransformTerm_opt ((1 : ℂ) + Complex.I) (by norm_num : (2 : ℝ) ≠ 0)
  have hopt : quadTransformTerm (1 + Complex.I) 2 ((1 + Complex.I) / ((2 : ℝ) : ℂ)) = 1 := by
    rw [hopt0, ha]
    norm_num
  refine ⟨hopt, ?_, fun β ↦ ?_⟩
  · rw [quadTransformTerm_zero_right]
    rw [hopt]
    norm_num
  · have hle := quadTransformTerm_le_div (1 + Complex.I) (by norm_num : (0 : ℝ) < 2) β
    rw [ha] at hle
    norm_num at hle
    exact hle

-- Example showing positivity `0 < B` is essential for boundedness of
-- `PaperLib.Optimization.FractionalProgramming.quadTransformTerm`: when `B = 0` and `a = 1`,
-- `quadTransformTerm 1 0 β` grows unboundedly along real `β`.
example :
    ∀ M : ℝ, ∃ β : ℝ, M < quadTransformTerm (1 : ℝ) 0 β := by
  intro M
  refine ⟨(|M| + 1) / 2, ?_⟩
  rw [quadTransformTerm_zero_denom]
  simp only [star_trivial, mul_one, RCLike.re_to_real]
  have hM : M ≤ |M| := le_abs_self M
  linarith

end Examples

end PaperLib.Optimization.FractionalProgramming

namespace PaperLib.Optimization

-- Concrete example for `PaperLib.Optimization.lagrangianDualLogTerm`: for `S = 3`,
-- `B = 1`, the optimal `γ* = 3` attains `Real.log 4`, while `γ = 0` gives `3 / 4 < Real.log 4`.
example :
    lagrangianDualLogTerm 3 1 3 = Real.log 4 ∧
      lagrangianDualLogTerm 3 1 0 < lagrangianDualLogTerm 3 1 3 := by
  have hopt : lagrangianDualLogTerm 3 1 3 = Real.log 4 := by
    have h := lagrangianDualLogTerm_div (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1)
    simp only [div_one] at h
    rw [h]
    norm_num
  refine ⟨hopt, ?_⟩
  rw [hopt, lagrangianDualLogTerm_apply]
  norm_num
  have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hlog4 : Real.log 4 = -Real.log (1 / 4 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  linarith

end PaperLib.Optimization

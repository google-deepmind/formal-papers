/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Cubic Uniform Convexity and Cubic-Linear Proximal Subproblems

Reusable theory on arbitrary real inner product and Hilbert spaces covering cubic uniform
convexity of the cubed norm (Nesterov's inequality for degree `p = 3`), Fréchet differentiability,
gradients, and global convexity of shifted cubic regularizers `x ↦ 8 * M * ‖x - x₀‖ ^ 3`,
closed-form minimization of cubic-plus-affine estimating sequence functions via
`Optimization.cubicLinearMinimizer`, the exact closed-form lower bound on
`4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ`, and concrete positive and negative sharpness witnesses on
`EuclideanSpace ℝ (Fin 2)`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Optimization.cubicLinearMinimizer`: closed-form global minimizer
  `x₀ - Real.sqrt (1 / (24 * M * ‖s‖)) • s` of `x ↦ 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ`
  (defaulting to `x₀` when `s = 0` or `M ≤ 0`).

## Main results

- **Cubic uniform convexity and calculus**: `Optimization.norm_cube_uniform_convex`,
  `Optimization.mul_norm_sub_cube_uniform_convex`, `Optimization.hasFDerivAt_mul_norm_sub_cube`,
  `Optimization.fderiv_mul_norm_sub_cube`, `Optimization.convexOn_mul_norm_sub_cube`,
  `Optimization.hasGradientAt_mul_norm_sub_cube`, `Optimization.gradient_mul_norm_sub_cube`.
- **Cubic-linear minimization**: `Optimization.cubicLinearMinimizer_def`,
  `Optimization.cubicLinearMinimizer_zero_right`, `Optimization.cubicLinearMinimizer_of_nonpos`,
  `Optimization.cubicLinearMinimizer_zero_left`, `Optimization.cubicLinearMinimizer_sub`,
  `Optimization.norm_cubicLinearMinimizer_sub`, `Optimization.cubicLinearMinimizer_grad_eq`,
  `Optimization.cubicLinearMinimizer_add_quad_le`, `Optimization.cubicLinearMinimizer_isMinOn`,
  `Optimization.cubicLinearMinimizer_unique`, `Optimization.cubicLinearMinimizer_isMinOn_iff`,
  `Optimization.existsUnique_isMinOn_cubicLinear`.
- **Cubic estimating lower bound**: `Optimization.neg_rpow_div_le_four_mul_norm_cube_add_inner`,
  `Optimization.four_mul_norm_cube_add_inner_neg_sqrt_eq`,
  `Optimization.exists_eq_four_mul_norm_cube_add_inner`,
  `Optimization.isMinOn_four_mul_norm_cube_add_inner`.
- **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
  `Optimization.exists_norm_cube_uniform_convex_witness`,
  `Optimization.exists_cubicLinearMinimizer_optimality_witness`,
  `Optimization.exists_cubic_lower_bound_neg_M_counterexample`,
  `Optimization.exists_cubic_coeff_five_counterexample`,
  `Optimization.exists_cubic_est_seq_coeff_three_counterexample`.

## References

- Y. E. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018, Section 4.2.2,
  Lemma 4.2.3 (`p = 3`), `DOI:10.1007/978-3-319-91578-4`.
- Y. E. Nesterov and B. T. Polyak, "Cubic regularization of Newton method and its global
  performance", *Mathematical Programming*, 2006, `DOI:10.1007/s10107-006-0706-8`.
- Y. E. Nesterov, "Accelerating the cubic regularization of Newton's method on convex problems",
  *Mathematical Programming*, 2007, `DOI:10.1007/s10107-006-0089-x`.
- N. Doikov and Y. Nesterov, "Minimizing Uniformly Convex Functions by Cubic Regularization of
  Newton Method", *Journal of Optimization Theory and Applications*, 189 (2021), 317–339,
  `DOI:10.1007/s10957-021-01838-7`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, `DOI:10.1007/978-3-319-48311-5`.
* Yuntian Jiang, Chuwen Zhang, Bo Jiang, Yinyu Ye, *Accelerating Trust-Region Methods: An
  Attempt to Balance Global and Local Efficiency*, arXiv:2511.00680 (2025) (source licensed
  under CC BY 4.0).

## Tags

cubic regularization, uniform convexity, proximal operator, estimating sequence
-/

public section

open Set
open scoped Gradient InnerProductSpace

namespace Optimization

section Helpers

private lemma sqrt_inv_mul_eq_sqrt_div {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Real.sqrt (1 / (c * r)) * r = Real.sqrt (r / c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  rw [show Real.sqrt (1 / (c * r)) * r = Real.sqrt (1 / (c * r)) * Real.sqrt (r ^ 2) by
      rw [Real.sqrt_sq hr],
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hc_pos.ne', hr_pos.ne']

private lemma twelve_mul_sq_sqrt_div {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r) :
    12 * M * (Real.sqrt (r / (12 * M))) ^ 2 = r := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hM.ne']

private lemma mul_sqrt_cube_eq_rpow {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r) :
    8 * M * (Real.sqrt (r / (12 * M))) ^ 3 = r ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  have hrpow : r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt (r / (12 * M))) ^ 2 = r / (12 * M) := Real.sq_sqrt (by positivity)
  have hsqrt_div : Real.sqrt (r / (12 * M)) = Real.sqrt r / (2 * Real.sqrt (3 * M)) := by
    rw [Real.sqrt_div hr, show (12 * M : ℝ) = 2 ^ 2 * (3 * M) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  have h3M_pos : 0 < 3 * M := by positivity
  have hs3M_ne : Real.sqrt (3 * M) ≠ 0 := (Real.sqrt_pos.mpr h3M_pos).ne'
  rw [hrpow]
  calc
    8 * M * (Real.sqrt (r / (12 * M))) ^ 3
        = 8 * M * (Real.sqrt (r / (12 * M))) ^ 2 * Real.sqrt (r / (12 * M)) := by ring
    _ = 8 * M * (r / (12 * M)) * (Real.sqrt r / (2 * Real.sqrt (3 * M))) := by
        rw [hsq, hsqrt_div]
    _ = r * Real.sqrt r / (3 * Real.sqrt (3 * M)) := by
        field_simp [hM.ne', hs3M_ne]
        ring

end Helpers

section CubicUniformConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Cubic uniform convexity of the cubed Hilbert norm (Nesterov Lemma 4.2.3 for `p = 3`)**:
for all `x, y` in a real inner product space,
`‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + (1 / 2) * ‖y - x‖ ^ 3 ≤ ‖y‖ ^ 3`. -/
theorem norm_cube_uniform_convex (x y : E) :
    ‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 3 ≤ ‖y‖ ^ 3 := by
  set a : ℝ := ‖x‖
  set b : ℝ := ‖y‖
  set d : ℝ := ‖y - x‖
  have ha : 0 ≤ a := norm_nonneg x
  -- Step 1: Express `2 * ⟪x, y - x⟫_ℝ` in terms of `a, b, d` and factor the scaled gap.
  have hinner : 2 * ⟪x, y - x⟫_ℝ = b ^ 2 - a ^ 2 - d ^ 2 := by
    have hy : b ^ 2 = a ^ 2 + 2 * ⟪x, y - x⟫_ℝ + d ^ 2 := by
      have hadd : x + (y - x) = y := add_sub_cancel x y
      simpa [a, b, d, hadd] using norm_add_sq_real x (y - x)
    linarith
  have hgap :
      2 * (b ^ 3 - (a ^ 3 + 3 * a * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * d ^ 3)) =
        (b - a) ^ 2 * (2 * b + a) + d ^ 2 * (3 * a - d) := by
    calc
      2 * (b ^ 3 - (a ^ 3 + 3 * a * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * d ^ 3))
          = 2 * b ^ 3 - 2 * a ^ 3 - 3 * a * (2 * ⟪x, y - x⟫_ℝ) - d ^ 3 := by ring
      _ = 2 * b ^ 3 - 2 * a ^ 3 - 3 * a * (b ^ 2 - a ^ 2 - d ^ 2) - d ^ 3 := by rw [hinner]
      _ = (b - a) ^ 2 * (2 * b + a) + d ^ 2 * (3 * a - d) := by ring
  suffices hnonneg : 0 ≤ (b - a) ^ 2 * (2 * b + a) + d ^ 2 * (3 * a - d) by linarith
  -- Step 2: Split on `d ≤ 2 * a` vs. `2 * a < d` using the triangle inequality `d ≤ a + b`.
  by_cases hd2a : d ≤ 2 * a
  · have h3ad : 0 ≤ 3 * a - d := by linarith
    positivity
  · have h2ad : 2 * a ≤ d := le_of_not_ge hd2a
    have htri : d ≤ a + b := by
      calc d = ‖y - x‖ := rfl
        _ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ = a + b := add_comm b a
    have hid :
        (b - a) ^ 2 * (2 * b + a) + d ^ 2 * (3 * a - d) =
          b * ((b - (3 / 2 : ℝ) * a) ^ 2 + (3 / 4 : ℝ) * a ^ 2) + 3 * a ^ 3 +
            (a + b - d) *
              ((d - 2 * a) ^ 2 + (d - 2 * a) * (a + b - 2 * a) + (a + b - 2 * a) ^ 2 +
                3 * a * (d - 2 * a) + 3 * a * (a + b - 2 * a)) := by
      ring
    rw [hid]
    have h3 : 0 ≤ a + b - 2 * a := sub_nonneg.mpr (h2ad.trans htri)
    have h1 : 0 ≤ a + b - d := sub_nonneg.mpr htri
    exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg y) (by positivity)) (by positivity))
      (mul_nonneg h1 (by positivity))

/-- Shifted and scaled cubic uniform convexity of `x ↦ 8 * M * ‖x - x₀‖ ^ 3` for `0 ≤ M`:
`8 * M * ‖x - x₀‖ ^ 3 + ⟪(24 * M * ‖x - x₀‖) • (x - x₀), y - x⟫_ℝ + 4 * M * ‖y - x‖ ^ 3 ≤
8 * M * ‖y - x₀‖ ^ 3`. -/
theorem mul_norm_sub_cube_uniform_convex {M : ℝ} (hM : 0 ≤ M) (x₀ x y : E) :
    8 * M * ‖x - x₀‖ ^ 3 + ⟪(24 * M * ‖x - x₀‖) • (x - x₀), y - x⟫_ℝ +
        4 * M * ‖y - x‖ ^ 3 ≤
      8 * M * ‖y - x₀‖ ^ 3 := by
  have hbase := norm_cube_uniform_convex (x - x₀) (y - x₀)
  have hdiff : (y - x₀) - (x - x₀) = y - x := by abel
  rw [hdiff] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 8 * M)
  have hinner :
      ⟪(24 * M * ‖x - x₀‖) • (x - x₀), y - x⟫_ℝ =
        8 * M * (3 * ‖x - x₀‖ * ⟪x - x₀, y - x⟫_ℝ) := by
    rw [real_inner_smul_left]
    ring
  linarith

/-- Fréchet derivative of `z ↦ 8 * M * ‖z - x₀‖ ^ 3` at `x` is
`innerSL ℝ ((24 * M * ‖x - x₀‖) • (x - x₀))` (including at `x = x₀`, where it vanishes). -/
theorem hasFDerivAt_mul_norm_sub_cube (M : ℝ) (x₀ x : E) :
    HasFDerivAt (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3)
      (innerSL ℝ ((24 * M * ‖x - x₀‖) • (x - x₀))) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hrpow : HasFDerivAt (fun z : E ↦ ‖z - x₀‖ ^ (3 : ℝ))
      (((3 : ℝ) * ‖x - x₀‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ (x - x₀)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_norm_rpow (x - x₀) (by norm_num : (1 : ℝ) < 3)).comp x hsub
  have hcube : HasFDerivAt (fun z : E ↦ ‖z - x₀‖ ^ 3)
      ((3 * ‖x - x₀‖) • innerSL ℝ (x - x₀)) x := by
    convert hrpow using 1
    · ext z
      exact (Real.rpow_natCast ‖z - x₀‖ 3).symm
    · rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  refine (hcube.const_mul (8 * M)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Formula for `fderiv ℝ (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3) x`. -/
theorem fderiv_mul_norm_sub_cube (M : ℝ) (x₀ x : E) :
    fderiv ℝ (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3) x =
      innerSL ℝ ((24 * M * ‖x - x₀‖) • (x - x₀)) :=
  (hasFDerivAt_mul_norm_sub_cube M x₀ x).fderiv

/-- Global convexity of `x ↦ 8 * M * ‖x - x₀‖ ^ 3` on `Set.univ` whenever `0 ≤ M`. -/
theorem convexOn_mul_norm_sub_cube {M : ℝ} (hM : 0 ≤ M) (x₀ : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ 8 * M * ‖x - x₀‖ ^ 3) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  set g : E := (24 * M * ‖z - x₀‖) • (z - x₀)
  -- Step 1: Drop the nonnegative cubic remainder from uniform convexity at `z` to `x` and `y`.
  have hx := mul_norm_sub_cube_uniform_convex hM x₀ z x
  have hy := mul_norm_sub_cube_uniform_convex hM x₀ z y
  have h4x : 0 ≤ 4 * M * ‖x - z‖ ^ 3 := by positivity
  have h4y : 0 ≤ 4 * M * ‖y - z‖ ^ 3 := by positivity
  have hx' : 8 * M * ‖z - x₀‖ ^ 3 + ⟪g, x - z⟫_ℝ ≤ 8 * M * ‖x - x₀‖ ^ 3 := by linarith
  have hy' : 8 * M * ‖z - x₀‖ ^ 3 + ⟪g, y - z⟫_ℝ ≤ 8 * M * ‖y - x₀‖ ^ 3 := by linarith
  have hax := mul_le_mul_of_nonneg_left hx' ha
  have hby := mul_le_mul_of_nonneg_left hy' hb
  -- Step 2: Cancel the weighted inner-product terms via `a • (x - z) + b • (y - z) = 0`.
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    have hz : (a + b) • z = a • x + b • y := by rw [hab, one_smul]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hz, sub_self]
  have hinner_sum : a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ = 0 := by
    calc a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ
        = ⟪g, a • (x - z) + b • (y - z)⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  change 8 * M * ‖z - x₀‖ ^ 3 ≤ a * (8 * M * ‖x - x₀‖ ^ 3) + b * (8 * M * ‖y - x₀‖ ^ 3)
  calc 8 * M * ‖z - x₀‖ ^ 3
      = (a + b) * (8 * M * ‖z - x₀‖ ^ 3) + (a * ⟪g, x - z⟫_ℝ + b * ⟪g, y - z⟫_ℝ) := by
          rw [hab, one_mul, hinner_sum, add_zero]
    _ = a * (8 * M * ‖z - x₀‖ ^ 3 + ⟪g, x - z⟫_ℝ) +
          b * (8 * M * ‖z - x₀‖ ^ 3 + ⟪g, y - z⟫_ℝ) := by ring
    _ ≤ a * (8 * M * ‖x - x₀‖ ^ 3) + b * (8 * M * ‖y - x₀‖ ^ 3) := add_le_add hax hby

section CubicUniformConvexityHilbert

variable [CompleteSpace E]

/-- Gradient of `z ↦ 8 * M * ‖z - x₀‖ ^ 3` at `x` on a real Hilbert space is
`(24 * M * ‖x - x₀‖) • (x - x₀)` (including at `x = x₀`, where it vanishes). -/
theorem hasGradientAt_mul_norm_sub_cube (M : ℝ) (x₀ x : E) :
    HasGradientAt (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3)
      ((24 * M * ‖x - x₀‖) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_mul_norm_sub_cube M x₀ x).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Formula for `∇ (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3) x` on a real Hilbert space. -/
theorem gradient_mul_norm_sub_cube (M : ℝ) (x₀ x : E) :
    ∇ (fun z : E ↦ 8 * M * ‖z - x₀‖ ^ 3) x = (24 * M * ‖x - x₀‖) • (x - x₀) :=
  (hasGradientAt_mul_norm_sub_cube M x₀ x).gradient

end CubicUniformConvexityHilbert

end CubicUniformConvexity

section CubicLinearMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form global minimizer of the cubic-plus-affine estimating sequence model
`x ↦ 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ`, given by `x₀ - √(1 / (24 * M * ‖s‖)) • s`.
Defaults to `x₀` when `s = 0` or `M ≤ 0`. -/
@[expose]
noncomputable def cubicLinearMinimizer (M : ℝ) (x₀ s : E) : E :=
  x₀ - Real.sqrt (1 / (24 * M * ‖s‖)) • s

/-- Definitional unfolding of `Optimization.cubicLinearMinimizer`. -/
lemma cubicLinearMinimizer_def (M : ℝ) (x₀ s : E) :
    cubicLinearMinimizer M x₀ s = x₀ - Real.sqrt (1 / (24 * M * ‖s‖)) • s := rfl

@[simp, grind =]
lemma cubicLinearMinimizer_zero_right (M : ℝ) (x₀ : E) :
    cubicLinearMinimizer M x₀ 0 = x₀ := by
  simp [cubicLinearMinimizer_def]

/-- Totalized-value guard: when `M ≤ 0`, `cubicLinearMinimizer M x₀ s = x₀`. -/
theorem cubicLinearMinimizer_of_nonpos {M : ℝ} (hM : M ≤ 0) (x₀ s : E) :
    cubicLinearMinimizer M x₀ s = x₀ := by
  have hle : 1 / (24 * M * ‖s‖) ≤ 0 :=
    one_div_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg s))
  rw [cubicLinearMinimizer_def, Real.sqrt_eq_zero_of_nonpos hle, zero_smul, sub_zero]

@[simp, grind =]
lemma cubicLinearMinimizer_zero_left (x₀ s : E) :
    cubicLinearMinimizer 0 x₀ s = x₀ :=
  cubicLinearMinimizer_of_nonpos le_rfl x₀ s

/-- Displacement formula
`cubicLinearMinimizer M x₀ s - x₀ = -(Real.sqrt (1 / (24 * M * ‖s‖)) • s)`. -/
lemma cubicLinearMinimizer_sub (M : ℝ) (x₀ s : E) :
    cubicLinearMinimizer M x₀ s - x₀ = -(Real.sqrt (1 / (24 * M * ‖s‖)) • s) := by
  rw [cubicLinearMinimizer_def, sub_sub_cancel_left]

/-- Norm of the displacement `cubicLinearMinimizer M x₀ s - x₀` for `0 ≤ M`:
`‖cubicLinearMinimizer M x₀ s - x₀‖ = Real.sqrt (‖s‖ / (24 * M))`. -/
theorem norm_cubicLinearMinimizer_sub {M : ℝ} (hM : 0 ≤ M) (x₀ s : E) :
    ‖cubicLinearMinimizer M x₀ s - x₀‖ = Real.sqrt (‖s‖ / (24 * M)) := by
  rw [cubicLinearMinimizer_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show 24 * M * ‖s‖ = (24 * M) * ‖s‖ from rfl]
  exact sqrt_inv_mul_eq_sqrt_div (by positivity) (norm_nonneg s)

/-- First-order optimality identity for `v := cubicLinearMinimizer M x₀ s` when `0 < M`:
`(24 * M * ‖v - x₀‖) • (v - x₀) + s = 0` (valid for both `s = 0` and `s ≠ 0`). -/
theorem cubicLinearMinimizer_grad_eq {M : ℝ} (hM : 0 < M) (x₀ s : E) :
    (24 * M * ‖cubicLinearMinimizer M x₀ s - x₀‖) •
        (cubicLinearMinimizer M x₀ s - x₀) + s = 0 := by
  by_cases hs : s = 0
  · subst hs
    simp
  · have hden_pos : 0 < 24 * M * ‖s‖ := by positivity
    set r : ℝ := Real.sqrt (1 / (24 * M * ‖s‖))
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = 1 / (24 * M * ‖s‖) := Real.sq_sqrt (by positivity)
    have hsub : cubicLinearMinimizer M x₀ s - x₀ = -(r • s) := cubicLinearMinimizer_sub M x₀ s
    have hnorm : ‖cubicLinearMinimizer M x₀ s - x₀‖ = r * ‖s‖ := by
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hr_nonneg]
    rw [hnorm, hsub, smul_neg, smul_smul,
      show 24 * M * (r * ‖s‖) * r = (24 * M * ‖s‖) * r ^ 2 by ring, hr_sq,
      mul_one_div_cancel hden_pos.ne', one_smul, neg_add_cancel]

/-- Cubic growth bound around `v := cubicLinearMinimizer M x₀ s` for any `0 < M`, `c : ℝ`, and
`x₀, s, x : E`: `(8 * M * ‖v - x₀‖ ^ 3 + c + ⟪s, v⟫_ℝ) + 4 * M * ‖x - v‖ ^ 3 ≤
8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ`. -/
theorem cubicLinearMinimizer_add_quad_le {M : ℝ} (hM : 0 < M) (c : ℝ) (x₀ s x : E) :
    (8 * M * ‖cubicLinearMinimizer M x₀ s - x₀‖ ^ 3 + c +
        ⟪s, cubicLinearMinimizer M x₀ s⟫_ℝ) + 4 * M * ‖x - cubicLinearMinimizer M x₀ s‖ ^ 3 ≤
      8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ := by
  set v : E := cubicLinearMinimizer M x₀ s
  have huc := mul_norm_sub_cube_uniform_convex hM.le x₀ v x
  have hgrad : (24 * M * ‖v - x₀‖) • (v - x₀) = -s :=
    eq_neg_of_add_eq_zero_left (cubicLinearMinimizer_grad_eq hM x₀ s)
  rw [hgrad, inner_neg_left, inner_sub_right] at huc
  linarith

/-- Global optimality of `cubicLinearMinimizer M x₀ s` for
`x ↦ 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ` on `Set.univ` when `0 < M`. -/
theorem cubicLinearMinimizer_isMinOn {M : ℝ} (hM : 0 < M) (c : ℝ) (x₀ s : E) :
    IsMinOn (fun x : E ↦ 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ) Set.univ
      (cubicLinearMinimizer M x₀ s) := by
  rw [isMinOn_univ_iff]
  intro x
  have hle := cubicLinearMinimizer_add_quad_le hM c x₀ s x
  have hrem : 0 ≤ 4 * M * ‖x - cubicLinearMinimizer M x₀ s‖ ^ 3 := by positivity
  linarith

/-- Uniqueness of the global minimizer of `x ↦ 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ` when
`0 < M`. -/
theorem cubicLinearMinimizer_unique {M : ℝ} (hM : 0 < M) {c : ℝ} {x₀ s x : E}
    (hx : IsMinOn (fun y : E ↦ 8 * M * ‖y - x₀‖ ^ 3 + c + ⟪s, y⟫_ℝ) Set.univ x) :
    x = cubicLinearMinimizer M x₀ s := by
  set v : E := cubicLinearMinimizer M x₀ s
  have hle_min : 8 * M * ‖x - x₀‖ ^ 3 + c + ⟪s, x⟫_ℝ ≤
      8 * M * ‖v - x₀‖ ^ 3 + c + ⟪s, v⟫_ℝ := hx (Set.mem_univ v)
  have hgrowth := cubicLinearMinimizer_add_quad_le hM c x₀ s x
  have hrem_nonpos : 4 * M * ‖x - v‖ ^ 3 ≤ 0 := by linarith
  have hcube_nonpos : ‖x - v‖ ^ 3 ≤ 0 :=
    nonpos_of_mul_nonpos_right hrem_nonpos (by positivity : 0 < 4 * M)
  have hnorm_le : ‖x - v‖ ≤ 0 := by
    by_contra hgt
    have hpos : 0 < ‖x - v‖ := lt_of_not_ge hgt
    exact absurd (pow_pos hpos 3) (not_lt.mpr hcube_nonpos)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_le)

/-- Necessary and sufficient characterization of global minimizers of
`y ↦ 8 * M * ‖y - x₀‖ ^ 3 + c + ⟪s, y⟫_ℝ` when `0 < M`. -/
theorem cubicLinearMinimizer_isMinOn_iff {M : ℝ} (hM : 0 < M) (c : ℝ) (x₀ s x : E) :
    IsMinOn (fun y : E ↦ 8 * M * ‖y - x₀‖ ^ 3 + c + ⟪s, y⟫_ℝ) Set.univ x ↔
      x = cubicLinearMinimizer M x₀ s :=
  ⟨cubicLinearMinimizer_unique hM, fun h ↦ h ▸ cubicLinearMinimizer_isMinOn hM c x₀ s⟩

/-- Existence and uniqueness of the global minimizer of
`y ↦ 8 * M * ‖y - x₀‖ ^ 3 + c + ⟪s, y⟫_ℝ` when `0 < M`. -/
theorem existsUnique_isMinOn_cubicLinear {M : ℝ} (hM : 0 < M) (c : ℝ) (x₀ s : E) :
    ∃! x : E, IsMinOn (fun y : E ↦ 8 * M * ‖y - x₀‖ ^ 3 + c + ⟪s, y⟫_ℝ) Set.univ x :=
  ⟨cubicLinearMinimizer M x₀ s, cubicLinearMinimizer_isMinOn hM c x₀ s,
    fun _ hx ↦ cubicLinearMinimizer_unique hM hx⟩

end CubicLinearMinimizer

section CubicEstimatingLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form lower bound for `4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ` when `0 < M`:
`-(‖g‖ ^ (3 / 2) / (3 * Real.sqrt (3 * M))) ≤ 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ`. -/
theorem neg_rpow_div_le_four_mul_norm_cube_add_inner {M : ℝ} (hM : 0 < M) (g y : E) :
    -(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M))) ≤ 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ := by
  set r : ℝ := ‖g‖
  set t : ℝ := ‖y‖
  set u : ℝ := Real.sqrt (r / (12 * M))
  have hr : 0 ≤ r := norm_nonneg g
  have hcs : -(r * t) ≤ ⟪g, y⟫_ℝ := by
    have h := (abs_le.mp (abs_real_inner_le_norm g y)).1
    linarith
  have hr_eq : r = 12 * M * u ^ 2 := (twelve_mul_sq_sqrt_div hM hr).symm
  have hrhs_eq :
      r ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M)) = 8 * M * u ^ 3 :=
    (mul_sqrt_cube_eq_rpow hM hr).symm
  have hpoly :
      4 * M * t ^ 3 - r * t + 8 * M * u ^ 3 = 4 * M * (t - u) ^ 2 * (t + 2 * u) := by
    rw [hr_eq]
    ring
  have hfactor : 0 ≤ 4 * M * (t - u) ^ 2 * (t + 2 * u) := by positivity
  linarith

/-- Exact attainment of the cubic estimating lower bound at `-Real.sqrt (1 / (12 * M * ‖g‖)) • g`
when `0 < M`. -/
theorem four_mul_norm_cube_add_inner_neg_sqrt_eq {M : ℝ} (hM : 0 < M) (g : E) :
    4 * M * ‖-Real.sqrt (1 / (12 * M * ‖g‖)) • g‖ ^ 3 +
        ⟪g, -Real.sqrt (1 / (12 * M * ‖g‖)) • g⟫_ℝ =
      -(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M))) := by
  set r : ℝ := ‖g‖
  set u : ℝ := Real.sqrt (r / (12 * M))
  have hr : 0 ≤ r := norm_nonneg g
  have hnorm : ‖-Real.sqrt (1 / (12 * M * r)) • g‖ = u := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_inv_mul_eq_sqrt_div (by positivity) hr
  have hinner : ⟪g, -Real.sqrt (1 / (12 * M * r)) • g⟫_ℝ = -(r * u) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, neg_inj,
      show Real.sqrt (1 / (12 * M * r)) * r ^ 2 = r * (Real.sqrt (1 / (12 * M * r)) * r) by
        ring,
      sqrt_inv_mul_eq_sqrt_div (by positivity) hr]
  have hr_eq : r = 12 * M * u ^ 2 := (twelve_mul_sq_sqrt_div hM hr).symm
  rw [hnorm, hinner, ← mul_sqrt_cube_eq_rpow hM hr]
  calc 4 * M * u ^ 3 + -(r * u)
      = 4 * M * u ^ 3 - (12 * M * u ^ 2) * u := by rw [← hr_eq]; ring
    _ = -(8 * M * u ^ 3) := by ring

/-- Exact equality witness for `neg_rpow_div_le_four_mul_norm_cube_add_inner`: for every `M > 0`
and `g : E`, there exists `y : E` (namely `-Real.sqrt (1 / (12 * M * ‖g‖)) • g`) attaining
equality. -/
theorem exists_eq_four_mul_norm_cube_add_inner {M : ℝ} (hM : 0 < M) (g : E) :
    ∃ y : E,
      4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ = -(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M))) :=
  ⟨-Real.sqrt (1 / (12 * M * ‖g‖)) • g, four_mul_norm_cube_add_inner_neg_sqrt_eq hM g⟩

/-- Global minimality of `-Real.sqrt (1 / (12 * M * ‖g‖)) • g` for
`y ↦ 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ` on `Set.univ` when `0 < M`. -/
theorem isMinOn_four_mul_norm_cube_add_inner {M : ℝ} (hM : 0 < M) (g : E) :
    IsMinOn (fun y : E ↦ 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ) Set.univ
      (-Real.sqrt (1 / (12 * M * ‖g‖)) • g) := by
  rw [isMinOn_univ_iff]
  intro y
  rw [four_mul_norm_cube_add_inner_neg_sqrt_eq hM g]
  exact neg_rpow_div_le_four_mul_norm_cube_add_inner hM g y

end CubicEstimatingLowerBound

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_inner (a b c d : ℝ) :
    ⟪mkVec2 a b, mkVec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change c * a + d * b = a * c + b * d
  ring

private lemma mkVec2_sub (a b c d : ℝ) :
    mkVec2 a b - mkVec2 c d = mkVec2 (a - c) (b - d) := by
  ext i
  fin_cases i <;> simp [mkVec2]

private lemma mkVec2_smul (t a b : ℝ) :
    t • mkVec2 a b = mkVec2 (t * a) (t * b) := by
  ext i
  fin_cases i <;> simp [mkVec2]

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkVec2_inner]
  ring

private lemma mkVec2_norm_eq {a b c : ℝ} (hc : 0 ≤ c) (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖mkVec2 a b‖ = c := by
  have h1 : ‖mkVec2 a b‖ ^ 2 = c ^ 2 := by rw [mkVec2_norm_sq, hsq]
  nlinarith [norm_nonneg (mkVec2 a b)]

private lemma mkVec2_ne_zero_of_fst {a b : ℝ} (ha : a ≠ 0) : mkVec2 a b ≠ 0 := fun h ↦ by
  have h0 : a = 0 := by simpa [mkVec2] using congr_fun (congr_arg WithLp.ofLp h) 0
  exact ha h0

private lemma mkVec2_ne_zero_of_snd {a b : ℝ} (hb : b ≠ 0) : mkVec2 a b ≠ 0 := fun h ↦ by
  have h1 : b = 0 := by simpa [mkVec2] using congr_fun (congr_arg WithLp.ofLp h) 1
  exact hb h1

/-- **Positive witness for `norm_cube_uniform_convex` on `EuclideanSpace ℝ (Fin 2)`**:
the non-collinear nonzero orthogonal vectors `x = (3, 0)` and `y = (0, 4)` form a `3`-`4`-`5`
right triangle with `‖x‖ = 3`, `‖y‖ = 4`, `‖y - x‖ = 5`, and strictly satisfy cubic uniform
convexity `17 / 2 < 64`. -/
theorem exists_norm_cube_uniform_convex_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧ (∀ t : ℝ, y ≠ t • x) ∧
      ‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 3 < ‖y‖ ^ 3 ∧
      ‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 3 ≤ ‖y‖ ^ 3 := by
  let x : Vec2 := mkVec2 3 0
  let y : Vec2 := mkVec2 0 4
  have hx_ne : x ≠ 0 := mkVec2_ne_zero_of_fst (by norm_num)
  have hy_ne : y ≠ 0 := mkVec2_ne_zero_of_snd (by norm_num)
  have hnoncol : ∀ t : ℝ, y ≠ t • x := fun t h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [x, y, mkVec2] at h1
  have hnx : ‖x‖ = 3 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hny : ‖y‖ = 4 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hyx : y - x = mkVec2 (0 - 3) (4 - 0) := mkVec2_sub 0 4 3 0
  have hnyx : ‖y - x‖ = 5 := by
    rw [hyx]
    exact mkVec2_norm_eq (by norm_num) (by norm_num)
  have hin : ⟪x, y - x⟫_ℝ = -9 := by
    rw [hyx, mkVec2_inner]
    norm_num
  have hlt : ‖x‖ ^ 3 + 3 * ‖x‖ * ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 3 < ‖y‖ ^ 3 := by
    rw [hnx, hny, hnyx, hin]
    norm_num
  exact ⟨x, y, hx_ne, hy_ne, hnoncol, hlt, norm_cube_uniform_convex x y⟩

/-- **Positive witness for `cubicLinearMinimizer` optimality on `EuclideanSpace ℝ (Fin 2)`**:
for `M = 1`, `x₀ = (0, 1)`, and `s = (6, 0)`, the minimizer is `v = (-1 / 2, 1)` (`v ≠ x₀`,
`v ≠ 0`), satisfies `(24 * M * ‖v - x₀‖) • (v - x₀) + s = 0`, globally minimizes
`x ↦ 8 * M * ‖x - x₀‖ ^ 3 + ⟪s, x⟫_ℝ` uniquely, and strictly improves over `x₀` and `0`. -/
theorem exists_cubicLinearMinimizer_optimality_witness :
    ∃ x₀ s : EuclideanSpace ℝ (Fin 2),
      x₀ ≠ 0 ∧ s ≠ 0 ∧
      let v := cubicLinearMinimizer 1 x₀ s
      v ≠ x₀ ∧ v ≠ 0 ∧
      v = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(1 / 2 : ℝ) else 1) ∧
      (24 * 1 * ‖v - x₀‖) • (v - x₀) + s = 0 ∧
      IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ 8 * 1 * ‖x - x₀‖ ^ 3 + 0 + ⟪s, x⟫_ℝ)
        Set.univ v ∧
      8 * 1 * ‖v - x₀‖ ^ 3 + 0 + ⟪s, v⟫_ℝ < 8 * 1 * ‖x₀ - x₀‖ ^ 3 + 0 + ⟪s, x₀⟫_ℝ ∧
      8 * 1 * ‖v - x₀‖ ^ 3 + 0 + ⟪s, v⟫_ℝ < 8 * 1 * ‖0 - x₀‖ ^ 3 + 0 + ⟪s, 0⟫_ℝ := by
  let x₀ : Vec2 := mkVec2 0 1
  let s : Vec2 := mkVec2 6 0
  let v : Vec2 := cubicLinearMinimizer 1 x₀ s
  have hns : ‖s‖ = 6 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1 / (24 * 1 * ‖s‖)) = 1 / 12 := by
    rw [hns, show (1 / (24 * 1 * 6) : ℝ) = (1 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_eq : v = mkVec2 (-(1 / 2 : ℝ)) 1 := by
    change cubicLinearMinimizer 1 x₀ s = mkVec2 (-(1 / 2 : ℝ)) 1
    rw [cubicLinearMinimizer_def, hsqrt, mkVec2_smul, mkVec2_sub]
    ext i
    fin_cases i
    · simp [mkVec2]; norm_num
    · simp [mkVec2]
  have hnv : ‖v - x₀‖ = 1 / 2 := by
    rw [hv_eq, mkVec2_sub]
    exact mkVec2_norm_eq (by norm_num) (by norm_num)
  have hvx₀ : v ≠ x₀ := by
    intro h
    rw [h, sub_self, norm_zero] at hnv
    norm_num at hnv
  have hv0 : v ≠ 0 := by
    rw [hv_eq]
    exact mkVec2_ne_zero_of_snd one_ne_zero
  have hval_v : 8 * (1 : ℝ) * ‖v - x₀‖ ^ 3 + 0 + ⟪s, v⟫_ℝ = -2 := by
    rw [hnv, hv_eq, mkVec2_inner]
    norm_num
  have hval_x₀ : 8 * (1 : ℝ) * ‖x₀ - x₀‖ ^ 3 + 0 + ⟪s, x₀⟫_ℝ = 0 := by
    rw [sub_self, norm_zero, mkVec2_inner]
    norm_num
  have hval_0 : 8 * (1 : ℝ) * ‖(0 : Vec2) - x₀‖ ^ 3 + 0 + ⟪s, (0 : Vec2)⟫_ℝ = 8 := by
    have h0x : ‖(0 : Vec2) - x₀‖ = 1 := by
      rw [zero_sub, norm_neg]
      exact mkVec2_norm_eq (by norm_num) (by norm_num)
    rw [h0x, inner_zero_right]
    norm_num
  refine ⟨x₀, s, mkVec2_ne_zero_of_snd one_ne_zero, mkVec2_ne_zero_of_fst (by norm_num),
    hvx₀, hv0, hv_eq, cubicLinearMinimizer_grad_eq zero_lt_one x₀ s,
    cubicLinearMinimizer_isMinOn zero_lt_one 0 x₀ s, ?_, ?_⟩
  · rw [hval_v, hval_x₀]; norm_num
  · rw [hval_v, hval_0]; norm_num

/-- **Negative sharpness witness (`M < 0`) on `EuclideanSpace ℝ (Fin 2)`**:
for `M = -1` and `g = (1, 0)`, `y ↦ 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ` is unbounded below (violating
`neg_rpow_div_le_four_mul_norm_cube_add_inner`), and `mul_norm_sub_cube_uniform_convex` fails at
`x₀ = 0`, `x = 0`, `y = (1, 0)`. -/
theorem exists_cubic_lower_bound_neg_M_counterexample :
    ∃ (M : ℝ) (g y₀ : EuclideanSpace ℝ (Fin 2)),
      M < 0 ∧
      ¬ (-(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * M))) ≤ 4 * M * ‖y₀‖ ^ 3 + ⟪g, y₀⟫_ℝ) ∧
      (∀ C : ℝ, ∃ y : EuclideanSpace ℝ (Fin 2), 4 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ < C) ∧
      8 * M * ‖y₀ - 0‖ ^ 3 <
        8 * M * ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 3 +
          ⟪(24 * M * ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖) • (0 - 0), y₀ - 0⟫_ℝ +
          4 * M * ‖y₀ - 0‖ ^ 3 := by
  let g : Vec2 := mkVec2 1 0
  have hng : ‖g‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hsqrt_neg : Real.sqrt (3 * (-1 : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hfail :
      ¬ (-(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * (-1 : ℝ)))) ≤
        4 * (-1 : ℝ) * ‖g‖ ^ 3 + ⟪g, g⟫_ℝ) := by
    rw [hsqrt_neg, mul_zero, div_zero, neg_zero, real_inner_self_eq_norm_sq, hng]
    norm_num
  have hunbdd : ∀ C : ℝ, ∃ y : Vec2, 4 * (-1 : ℝ) * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ < C := by
    intro C
    set t : ℝ := max 1 (|C| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_nonneg : 0 ≤ t := by linarith
    have htC : |C| + 1 ≤ t := le_max_right _ _
    refine ⟨t • g, ?_⟩
    have hnorm_tg : ‖t • g‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, hng, mul_one]
    have hinner_tg : ⟪g, t • g⟫_ℝ = t := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hng]
      ring
    rw [hnorm_tg, hinner_tg]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have ht3 : t ^ 3 ≥ t := by nlinarith
    have hC_le : -|C| ≤ C := neg_abs_le C
    nlinarith
  have huc_fail :
      8 * (-1 : ℝ) * ‖g - 0‖ ^ 3 <
        8 * (-1 : ℝ) * ‖(0 : Vec2) - 0‖ ^ 3 +
          ⟪(24 * (-1 : ℝ) * ‖(0 : Vec2) - 0‖) • (0 - 0), g - 0⟫_ℝ +
          4 * (-1 : ℝ) * ‖g - 0‖ ^ 3 := by
    simp only [sub_zero, norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_smul,
      inner_zero_left, zero_add, hng]
    norm_num
  exact ⟨-1, g, g, by norm_num, hfail, hunbdd, huc_fail⟩

/-- **Negative sharpness witness (coefficient `4` replaced by `5`) on `EuclideanSpace ℝ (Fin 2)`**:
for `M = 1`, `x₀ = 0`, `x = (1, 0)`, `y = (-2, 0)`, and `s = (-24, 0)` (so
`cubicLinearMinimizer 1 0 s = x`), replacing `4` by `5` breaks both
`mul_norm_sub_cube_uniform_convex` (`71 > 64`) and `cubicLinearMinimizer_add_quad_le`
(`119 > 112`). -/
theorem exists_cubic_coeff_five_counterexample :
    ∃ x s y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ s ≠ 0 ∧ y ≠ 0 ∧
      cubicLinearMinimizer 1 0 s = x ∧
      8 * (1 : ℝ) * ‖y - 0‖ ^ 3 <
        8 * (1 : ℝ) * ‖x - 0‖ ^ 3 +
          ⟪(24 * (1 : ℝ) * ‖x - 0‖) • (x - 0), y - x⟫_ℝ +
          5 * (1 : ℝ) * ‖y - x‖ ^ 3 ∧
      8 * (1 : ℝ) * ‖y - 0‖ ^ 3 + 0 + ⟪s, y⟫_ℝ <
        (8 * (1 : ℝ) * ‖cubicLinearMinimizer 1 0 s - 0‖ ^ 3 + 0 +
            ⟪s, cubicLinearMinimizer 1 0 s⟫_ℝ) +
          5 * (1 : ℝ) * ‖y - cubicLinearMinimizer 1 0 s‖ ^ 3 := by
  let x : Vec2 := mkVec2 1 0
  let s : Vec2 := mkVec2 (-24) 0
  let y : Vec2 := mkVec2 (-2) 0
  have hnx : ‖x‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hns : ‖s‖ = 24 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hny : ‖y‖ = 2 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hyx : y - x = mkVec2 (-2 - 1) (0 - 0) := mkVec2_sub (-2) 0 1 0
  have hnyx : ‖y - x‖ = 3 := by
    rw [hyx]
    exact mkVec2_norm_eq (by norm_num) (by norm_num)
  have hmin : cubicLinearMinimizer 1 0 s = x := by
    have hsqrt : Real.sqrt (1 / (24 * 1 * ‖s‖)) = 1 / 24 := by
      rw [hns, show (1 / (24 * 1 * 24) : ℝ) = (1 / 24) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [cubicLinearMinimizer_def, hsqrt, mkVec2_smul, zero_sub]
    ext i
    fin_cases i <;> simp [x, mkVec2]
  have hfail_uc :
      8 * (1 : ℝ) * ‖y - 0‖ ^ 3 <
        8 * (1 : ℝ) * ‖x - 0‖ ^ 3 +
          ⟪(24 * (1 : ℝ) * ‖x - 0‖) • (x - 0), y - x⟫_ℝ +
          5 * (1 : ℝ) * ‖y - x‖ ^ 3 := by
    rw [sub_zero, sub_zero, hny, hnx, hnyx, real_inner_smul_left, hyx, mkVec2_inner]
    norm_num
  have hfail_min :
      8 * (1 : ℝ) * ‖y - 0‖ ^ 3 + 0 + ⟪s, y⟫_ℝ <
        (8 * (1 : ℝ) * ‖cubicLinearMinimizer 1 0 s - 0‖ ^ 3 + 0 +
            ⟪s, cubicLinearMinimizer 1 0 s⟫_ℝ) +
          5 * (1 : ℝ) * ‖y - cubicLinearMinimizer 1 0 s‖ ^ 3 := by
    rw [hmin, sub_zero, sub_zero, hny, hnx, hnyx, mkVec2_inner, mkVec2_inner]
    norm_num
  exact ⟨x, s, y, mkVec2_ne_zero_of_fst one_ne_zero, mkVec2_ne_zero_of_fst (by norm_num),
    mkVec2_ne_zero_of_fst (by norm_num), hmin, hfail_uc, hfail_min⟩

/-- **Negative sharpness witness (coefficient `4` replaced by `3` in the estimating lower bound)
on `EuclideanSpace ℝ (Fin 2)`**: for `M = 1`, `g = (12, 0)`, and `y = (-1, 0)`,
`3 * M * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ = -9 < -8 = -(‖g‖ ^ (3 / 2) / (3 * √(3 * M)))`. -/
theorem exists_cubic_est_seq_coeff_three_counterexample :
    ∃ g y : EuclideanSpace ℝ (Fin 2),
      g ≠ 0 ∧ y ≠ 0 ∧
      3 * (1 : ℝ) * ‖y‖ ^ 3 + ⟪g, y⟫_ℝ <
        -(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * (1 : ℝ)))) := by
  let g : Vec2 := mkVec2 12 0
  let y : Vec2 := mkVec2 (-1) 0
  have hng : ‖g‖ = 12 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hny : ‖y‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hrpow : (12 : ℝ) ^ ((3 : ℝ) / 2) = 24 * Real.sqrt 3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow, show (12 : ℝ) = 2 ^ 2 * 3 by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    ring
  have hs3 : Real.sqrt (3 * (1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbound : -(‖g‖ ^ ((3 : ℝ) / 2) / (3 * Real.sqrt (3 * (1 : ℝ)))) = -8 := by
    rw [hng, hrpow, mul_one]
    field_simp [hs3]
    ring
  refine ⟨g, y, mkVec2_ne_zero_of_fst (by norm_num), mkVec2_ne_zero_of_fst (by norm_num), ?_⟩
  rw [hny, hbound, mkVec2_inner]
  norm_num

end Witnesses

end Optimization

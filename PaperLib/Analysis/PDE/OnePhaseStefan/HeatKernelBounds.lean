/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Bounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Causal Gaussian Heat Kernel Bounds and Jump Integrals

Foundational one-dimensional Gaussian heat kernel calculus, off-diagonal smoothness across `σ = 0`,
singular derivative bounds, `L¹` spatial gradient norm, and flat single-layer jump integrals for the
Volterra thermal layer-potential theory of the one-phase Stefan problem (under standard Lean
axioms):

1. **Causal 1D Gaussian heat kernel** (`causalHeatKernel`, `causalHeatKernelX`,
   `causalHeatKernelXX`): spatial and temporal derivatives, agreement with `TauCeti.heatKernel`, and
   full-line mass normalization.
2. **Off-diagonal smoothness and bounds across `σ = 0`**: super-polynomial vanishing as `σ → 0⁺`
   for `|x| ≥ δ > 0`, joint continuity away from `(0, 0)`, and the global temporal heat equation
   `∂_σ K(x, σ) = K_{xx}(x, σ)` for all `σ ∈ ℝ` whenever `x ≠ 0`.
3. **Singular derivative bounds and jump integrals**: chord-controlled `O(σ^(-1/2))` bound on `K_x`,
   global `O(σ^(-3/2))` bound on `K_{xx}`, exact spatial `L¹` norm `∫ |K_x(·, σ)| = 1 / √(π σ)`,
   and flat jump integral convergence `∫_0^d (-2 K_x(h, σ)) dσ → 1` as `h → 0⁺`.

## Main declarations

- `PaperLib.PDE.causalHeatKernel`, `PaperLib.PDE.causalHeatKernelX`,
  `PaperLib.PDE.causalHeatKernelXX`, `PaperLib.PDE.causalHeatKernel_le_inv_abs_mul`.
- `PaperLib.PDE.exists_causalHeatKernel_offDiag_bounds`,
  `PaperLib.PDE.continuousAt_causalHeatKernel_of_pos`,
  `PaperLib.PDE.continuousAt_causalHeatKernel_offDiag`,
  `PaperLib.PDE.hasDerivAt_causalHeatKernel_t_of_ne_zero`.
- `PaperLib.PDE.abs_causalHeatKernelX_le_of_abs_le`,
  `PaperLib.PDE.abs_causalHeatKernelXX_le`,
  `PaperLib.PDE.integral_abs_causalHeatKernelX`,
  `PaperLib.PDE.causalHeatKernelX_jump_integral_bounds`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Causal 1D Gaussian Heat Kernel and Pointwise Calculus -/

/-- Causal one-dimensional Gaussian heat kernel
`K(x, σ) = (4 π σ)^(-1/2) exp(-x^2 / (4 σ))` for `σ > 0`, and `0` for `σ ≤ 0`. -/
noncomputable def causalHeatKernel (x σ : ℝ) : ℝ :=
  if 0 < σ then (Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) else 0

/-- Definitional unfolding of `causalHeatKernel`. -/
theorem causalHeatKernel_def (x σ : ℝ) :
    causalHeatKernel x σ =
      if 0 < σ then (Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) else 0 := by rfl

/-- `causalHeatKernel` vanishes for nonpositive time `σ ≤ 0`. -/
@[simp]
theorem causalHeatKernel_of_nonpos (x : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    causalHeatKernel x σ = 0 := by
  simp only [causalHeatKernel_def, not_lt.mpr hσ, ↓reduceIte]

/-- Formula for `causalHeatKernel` at positive time `0 < σ`. -/
theorem causalHeatKernel_of_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernel x σ =
      (Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) := by
  simp only [causalHeatKernel_def, hσ, ↓reduceIte]

/-- Spatial evenness `K(-x, σ) = K(x, σ)` of `causalHeatKernel`. -/
@[simp]
theorem causalHeatKernel_neg (x σ : ℝ) :
    causalHeatKernel (-x) σ = causalHeatKernel x σ := by
  simp [causalHeatKernel_def]

/-- Nonnegativity of `causalHeatKernel` for all `(x, σ) ∈ ℝ × ℝ`. -/
theorem causalHeatKernel_nonneg (x σ : ℝ) : 0 ≤ causalHeatKernel x σ := by
  rw [causalHeatKernel_def]
  split_ifs with hσ
  · positivity
  · exact le_rfl

/-- Strict positivity of `causalHeatKernel` for `0 < σ`. -/
theorem causalHeatKernel_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < causalHeatKernel x σ := by
  rw [causalHeatKernel_of_pos x hσ]
  positivity

/-- Pointwise Gaussian peak bound `causalHeatKernel x σ ≤ (√(4 π σ))⁻¹` for `0 < σ`. -/
theorem causalHeatKernel_le (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernel x σ ≤ (Real.sqrt (4 * Real.pi * σ))⁻¹ := by
  rw [causalHeatKernel_of_pos x hσ]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

/-- Uniform spatial kernel bound `causalHeatKernel x σ ≤ (√π * |x|)⁻¹` for `x ≠ 0` and `σ ∈ ℝ`. -/
theorem causalHeatKernel_le_inv_abs_mul {x : ℝ} (hx : x ≠ 0) (σ : ℝ) :
    causalHeatKernel x σ ≤ (Real.sqrt Real.pi * |x|)⁻¹ := by
  by_cases hσ : 0 < σ
  · rw [causalHeatKernel_of_pos x hσ]
    set u : ℝ := x ^ 2 / (4 * σ)
    have hu_pos : 0 < u := div_pos (sq_pos_of_ne_zero hx) (by positivity)
    have hsqrt_u : Real.sqrt u = |x| / (2 * Real.sqrt σ) := by
      dsimp only [u]
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hu_exp : Real.sqrt u * Real.exp (-u) ≤ 1 := by
      have hsu : Real.sqrt u ≤ u + 1 := by
        rcases le_or_gt u 1 with h1 | h1
        · linarith [Real.sqrt_le_one.mpr h1]
        · linarith [(Real.sqrt_le_left hu_pos.le).mpr (by nlinarith : u ≤ u ^ 2)]
      calc
        Real.sqrt u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (hsu.trans (Real.add_one_le_exp u)) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4pi : (Real.sqrt (4 * Real.pi * σ))⁻¹ =
        (Real.sqrt Real.pi * |x|)⁻¹ * Real.sqrt u := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        hsqrt_u]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne',
        (abs_pos.mpr hx).ne']
    have hexp_eq : Real.exp (-x ^ 2 / (4 * σ)) = Real.exp (-u) := by
      congr 1
      dsimp only [u]
      rw [neg_div]
    rw [h4pi, hexp_eq, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hu_exp
  · rw [causalHeatKernel_of_nonpos x (not_lt.mp hσ)]
    positivity

/-- Agreement of `causalHeatKernel x σ` with `TauCeti.heatKernel σ x` on `ℝ` for `0 < σ`. -/
theorem causalHeatKernel_eq_heatKernel (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernel x σ = TauCeti.heatKernel σ x := by
  rw [causalHeatKernel_of_pos x hσ, TauCeti.heatKernel_apply]
  have h4 : 0 ≤ 4 * Real.pi * σ := by positivity
  rw [Module.finrank_self, Nat.cast_one, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg h4, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

/-- Full-line normalization `∫ x, causalHeatKernel x σ = 1` for `0 < σ`. -/
theorem integral_causalHeatKernel {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, causalHeatKernel x σ = 1 := by
  simp_rw [causalHeatKernel_eq_heatKernel _ hσ]
  exact TauCeti.integral_heatKernel hσ

/-- Full-line integrability of `x ↦ causalHeatKernel x σ` for `0 < σ`. -/
theorem integrable_causalHeatKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ ↦ causalHeatKernel x σ) := by
  have heq : (fun x : ℝ ↦ causalHeatKernel x σ) = TauCeti.heatKernel σ :=
    funext fun x ↦ causalHeatKernel_eq_heatKernel x hσ
  rw [heq]
  exact TauCeti.integrable_heatKernel hσ

/-- First spatial derivative `K_x(x, σ) = -(x / (2 σ)) K(x, σ)` for `σ > 0`, and `0` for `σ ≤ 0`. -/
noncomputable def causalHeatKernelX (x σ : ℝ) : ℝ :=
  if 0 < σ then -(x / (2 * σ)) * causalHeatKernel x σ else 0

/-- Definitional unfolding of `causalHeatKernelX`. -/
theorem causalHeatKernelX_def (x σ : ℝ) :
    causalHeatKernelX x σ = if 0 < σ then -(x / (2 * σ)) * causalHeatKernel x σ else 0 := by rfl

/-- `causalHeatKernelX` vanishes for `σ ≤ 0`. -/
@[simp]
theorem causalHeatKernelX_of_nonpos (x : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    causalHeatKernelX x σ = 0 := by
  simp only [causalHeatKernelX_def, not_lt.mpr hσ, ↓reduceIte]

/-- Formula for `causalHeatKernelX` when `0 < σ`. -/
theorem causalHeatKernelX_of_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernelX x σ = -(x / (2 * σ)) * causalHeatKernel x σ := by
  simp only [causalHeatKernelX_def, hσ, ↓reduceIte]

/-- Spatial oddness `K_x(-x, σ) = -K_x(x, σ)`. -/
@[simp]
theorem causalHeatKernelX_neg (x σ : ℝ) :
    causalHeatKernelX (-x) σ = -causalHeatKernelX x σ := by
  by_cases hσ : 0 < σ
  · rw [causalHeatKernelX_of_pos (-x) hσ, causalHeatKernelX_of_pos x hσ, causalHeatKernel_neg]
    ring
  · simp [not_lt.mp hσ]

/-- Vanishing at the origin `K_x(0, σ) = 0`. -/
@[simp]
theorem causalHeatKernelX_zero (σ : ℝ) : causalHeatKernelX 0 σ = 0 := by
  simp [causalHeatKernelX_def]

/-- Second spatial (and first temporal) derivative
`K_{xx}(x, σ) = (x^2 / (4 σ^2) - (2 σ)⁻¹) K(x, σ)` for `σ > 0`, and `0` for `σ ≤ 0`. -/
noncomputable def causalHeatKernelXX (x σ : ℝ) : ℝ :=
  if 0 < σ then (x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹) * causalHeatKernel x σ else 0

/-- Definitional unfolding of `causalHeatKernelXX`. -/
theorem causalHeatKernelXX_def (x σ : ℝ) :
    causalHeatKernelXX x σ =
      if 0 < σ then (x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹) * causalHeatKernel x σ else 0 := by rfl

/-- `causalHeatKernelXX` vanishes for `σ ≤ 0`. -/
@[simp]
theorem causalHeatKernelXX_of_nonpos (x : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    causalHeatKernelXX x σ = 0 := by
  simp only [causalHeatKernelXX_def, not_lt.mpr hσ, ↓reduceIte]

/-- Formula for `causalHeatKernelXX` when `0 < σ`. -/
theorem causalHeatKernelXX_of_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernelXX x σ = (x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹) * causalHeatKernel x σ := by
  simp only [causalHeatKernelXX_def, hσ, ↓reduceIte]

/-- Spatial evenness `K_{xx}(-x, σ) = K_{xx}(x, σ)`. -/
@[simp]
theorem causalHeatKernelXX_neg (x σ : ℝ) :
    causalHeatKernelXX (-x) σ = causalHeatKernelXX x σ := by
  by_cases hσ : 0 < σ
  · rw [causalHeatKernelXX_of_pos (-x) hσ, causalHeatKernelXX_of_pos x hσ, causalHeatKernel_neg]
    ring
  · simp [not_lt.mp hσ]

/-- Spatial derivative of `causalHeatKernel` for arbitrary `σ : ℝ` (including `σ ≤ 0`). -/
theorem hasDerivAt_causalHeatKernel_x (x σ : ℝ) :
    HasDerivAt (fun y ↦ causalHeatKernel y σ) (causalHeatKernelX x σ) x := by
  by_cases hσ : 0 < σ
  · have hfun : (fun y ↦ causalHeatKernel y σ) =
        fun y ↦ (Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-y ^ 2 / (4 * σ)) :=
      funext fun y ↦ causalHeatKernel_of_pos y hσ
    rw [hfun, causalHeatKernelX_of_pos x hσ, causalHeatKernel_of_pos x hσ]
    have hq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * σ)) (-(2 * x) / (4 * σ)) x := by
      simpa using (((hasDerivAt_pow 2 x).neg).div_const (4 * σ))
    refine (((Real.hasDerivAt_exp _).comp x hq).const_mul _).congr_deriv ?_
    have hne : σ ≠ 0 := hσ.ne'
    field_simp
    ring
  · have hle : σ ≤ 0 := not_lt.mp hσ
    have hfun : (fun y ↦ causalHeatKernel y σ) = fun _ ↦ 0 :=
      funext fun y ↦ causalHeatKernel_of_nonpos y hle
    rw [hfun, causalHeatKernelX_of_nonpos x hle]
    exact hasDerivAt_const x 0

/-- Second spatial derivative of `causalHeatKernel` for arbitrary `σ : ℝ` (including `σ ≤ 0`). -/
theorem hasDerivAt_causalHeatKernelX_x (x σ : ℝ) :
    HasDerivAt (fun y ↦ causalHeatKernelX y σ) (causalHeatKernelXX x σ) x := by
  by_cases hσ : 0 < σ
  · have hfun : (fun y ↦ causalHeatKernelX y σ) =
        fun y ↦ -(y / (2 * σ)) * causalHeatKernel y σ :=
      funext fun y ↦ causalHeatKernelX_of_pos y hσ
    rw [hfun, causalHeatKernelXX_of_pos x hσ]
    have hl : HasDerivAt (fun y : ℝ ↦ -(y / (2 * σ))) (-(2 * σ)⁻¹) x := by
      have hlin : (fun y : ℝ ↦ -(y / (2 * σ))) = fun y : ℝ ↦ -(2 * σ)⁻¹ * y :=
        funext fun y ↦ by ring
      rw [hlin]
      exact ((hasDerivAt_id' x).const_mul (-(2 * σ)⁻¹)).congr_deriv (mul_one _)
    refine (hl.mul (hasDerivAt_causalHeatKernel_x x σ)).congr_deriv ?_
    rw [causalHeatKernelX_of_pos x hσ]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp
    ring
  · have hle : σ ≤ 0 := not_lt.mp hσ
    have hfun : (fun y ↦ causalHeatKernelX y σ) = fun _ ↦ 0 :=
      funext fun y ↦ causalHeatKernelX_of_nonpos y hle
    rw [hfun, causalHeatKernelXX_of_nonpos x hle]
    exact hasDerivAt_const x 0

/-- Temporal heat equation `∂_σ K(x, σ) = K_{xx}(x, σ)` at positive time `0 < σ`. -/
theorem hasDerivAt_causalHeatKernel_t_pos (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun τ ↦ causalHeatKernel x τ) (causalHeatKernelXX x σ) σ := by
  have hev : (fun τ ↦ causalHeatKernel x τ) =ᶠ[𝓝 σ]
      fun τ ↦ (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-x ^ 2 / (4 * τ)) := by
    filter_upwards [Ioi_mem_nhds hσ] with τ hτ
    exact causalHeatKernel_of_pos x hτ
  have h4pos : 0 < 4 * Real.pi * σ := by positivity
  have hsq : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (4 * Real.pi * τ))⁻¹)
      (-(2 * σ)⁻¹ * (Real.sqrt (4 * Real.pi * σ))⁻¹) σ := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 4 * Real.pi * τ) (4 * Real.pi) σ := by
      simpa using (hasDerivAt_id σ).const_mul (4 * Real.pi)
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (4 * Real.pi * τ))
        (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * σ))) σ := by
      simpa [mul_comm] using h1.sqrt h4pos.ne'
    refine (h2.inv (Real.sqrt_pos.mpr h4pos).ne').congr_deriv ?_
    have hne_s : Real.sqrt (4 * Real.pi * σ) ≠ 0 := (Real.sqrt_pos.mpr h4pos).ne'
    rw [Real.sq_sqrt h4pos.le]
    field_simp [hσ.ne', Real.pi_pos.ne', hne_s]
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-x ^ 2 / (4 * τ)))
      ((x ^ 2 / (4 * σ ^ 2)) * Real.exp (-x ^ 2 / (4 * σ))) σ := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (-x ^ 2 / 4) * τ⁻¹) ((-x ^ 2 / 4) * (-(σ ^ 2)⁻¹)) σ :=
      (hasDerivAt_inv hσ.ne').const_mul (-x ^ 2 / 4)
    have hfun : (fun τ : ℝ ↦ Real.exp (-x ^ 2 / (4 * τ))) =
        fun τ : ℝ ↦ Real.exp ((-x ^ 2 / 4) * τ⁻¹) := by
      ext τ
      ring_nf
    rw [hfun]
    refine ((Real.hasDerivAt_exp _).comp σ h1).congr_deriv ?_
    field_simp [hσ.ne']
  refine ((hsq.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [causalHeatKernelXX_of_pos x hσ, causalHeatKernel_of_pos x hσ]
  ring

/-! ### 2. Polynomial-Exponential Bounds and Smoothness Across `σ = 0` Away from `x = 0` -/

private theorem pow_mul_exp_neg_le_factorial (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n * Real.exp (-u) ≤ (Nat.factorial n : ℝ) := by
  have hterm : u ^ n / (Nat.factorial n : ℝ) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hle := Finset.single_le_sum (f := fun i ↦ u ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _)) hmem
    exact hle.trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : u ^ n ≤ (Nat.factorial n : ℝ) * Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_right hterm hfac_pos.le
    rwa [div_mul_cancel₀ _ hfac_pos.ne', mul_comm (Real.exp u)] at h1
  calc
    u ^ n * Real.exp (-u) ≤ ((Nat.factorial n : ℝ) * Real.exp u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le
    _ = (Nat.factorial n : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem inv_pow_mul_exp_le_of_abs_ge {δ x σ : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|)
    (hσ : 0 < σ) (k : ℕ) :
    (σ ^ k)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) ≤
      (Nat.factorial k : ℝ) * (4 / δ ^ 2) ^ k := by
  set u : ℝ := x ^ 2 / (4 * σ)
  have hu_nn : 0 ≤ u := by positivity
  have hδ2 : δ ^ 2 ≤ x ^ 2 := by
    have h1 : δ ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ hδ.le hx 2
    rwa [sq_abs] at h1
  have hu_ge : δ ^ 2 / (4 * σ) ≤ u :=
    div_le_div_of_nonneg_right hδ2 (by positivity)
  have hinv_le : σ⁻¹ ≤ (4 / δ ^ 2) * u := by
    have h1 := mul_le_mul_of_nonneg_left hu_ge (by positivity : (0 : ℝ) ≤ 4 / δ ^ 2)
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hlhs : (4 / δ ^ 2) * (δ ^ 2 / (4 * σ)) = σ⁻¹ := by field_simp
    rwa [hlhs] at h1
  have hpow : (σ ^ k)⁻¹ ≤ (4 / δ ^ 2) ^ k * u ^ k := by
    rw [← inv_pow]
    calc
      (σ⁻¹) ^ k ≤ ((4 / δ ^ 2) * u) ^ k := pow_le_pow_left₀ (by positivity) hinv_le k
      _ = (4 / δ ^ 2) ^ k * u ^ k := mul_pow _ _ k
  have hexp_eq : Real.exp (-x ^ 2 / (4 * σ)) = Real.exp (-u) := by
    congr 1
    dsimp [u]
    ring
  rw [hexp_eq]
  calc
    (σ ^ k)⁻¹ * Real.exp (-u) ≤ ((4 / δ ^ 2) ^ k * u ^ k) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u)).le
    _ = (4 / δ ^ 2) ^ k * (u ^ k * Real.exp (-u)) := by ring
    _ ≤ (4 / δ ^ 2) ^ k * (Nat.factorial k : ℝ) :=
      mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_factorial k hu_nn) (by positivity)
    _ = (Nat.factorial k : ℝ) * (4 / δ ^ 2) ^ k := mul_comm _ _

private theorem inv_sqrt_le_one_add_inv {σ : ℝ} (hσ : 0 < σ) :
    (Real.sqrt σ)⁻¹ ≤ 1 + σ⁻¹ := by
  rcases le_or_gt 1 σ with h1 | h1
  · have hs1 : 1 ≤ Real.sqrt σ := Real.one_le_sqrt.mpr h1
    have hle1 : (Real.sqrt σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    linarith [inv_pos.mpr hσ]
  · have hs_gt : σ ≤ Real.sqrt σ := by
      have hsq : σ ^ 2 ≤ σ := by nlinarith
      exact (Real.le_sqrt hσ.le hσ.le).mpr hsq
    have hle_inv : (Real.sqrt σ)⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ hs_gt
    linarith

/-- Uniform bound on `causalHeatKernel x σ`, `|causalHeatKernelX x σ|`, and
`|causalHeatKernelXX x σ|` for all `σ ∈ ℝ` whenever `0 < δ ≤ |x|`. -/
theorem exists_causalHeatKernel_offDiag_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ⦃x : ℝ⦄, δ ≤ |x| → ∀ σ : ℝ,
      causalHeatKernel x σ ≤ B ∧
        |causalHeatKernelX x σ| ≤ B * |x| ∧
        |causalHeatKernelXX x σ| ≤ B * (1 + x ^ 2) := by
  let c0 : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
  let A : ℝ := 4 / δ ^ 2
  let M0 : ℝ := 1 + A
  let M1 : ℝ := A + 2 * A ^ 2
  let M2 : ℝ := 2 * A ^ 2 + 6 * A ^ 3
  let B : ℝ := c0 * (M0 + M1 + M2) + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun x hx σ ↦ ?_⟩
  by_cases hσ : 0 < σ
  · have h4pi : (Real.sqrt (4 * Real.pi * σ))⁻¹ = c0 * (Real.sqrt σ)⁻¹ := by
      rw [Real.sqrt_mul (by positivity), mul_inv]
    have he0 : Real.exp (-x ^ 2 / (4 * σ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity))
    have he1 := inv_pow_mul_exp_le_of_abs_ge hδ hx hσ 1
    have he2 := inv_pow_mul_exp_le_of_abs_ge hδ hx hσ 2
    have he3 := inv_pow_mul_exp_le_of_abs_ge hδ hx hσ 3
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at he1
    have h2fac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    have h3fac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h2fac] at he2
    rw [h3fac] at he3
    have hsqrt_le := inv_sqrt_le_one_add_inv hσ
    have hK_le : causalHeatKernel x σ ≤ B := by
      rw [causalHeatKernel_of_pos x hσ, h4pi, mul_assoc]
      have hprod : (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) ≤ M0 := by
        calc
          (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))
              ≤ (1 + σ⁻¹) * Real.exp (-x ^ 2 / (4 * σ)) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
          _ = Real.exp (-x ^ 2 / (4 * σ)) + σ⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) := by ring
          _ ≤ 1 + A := add_le_add he0 he1
      calc
        c0 * ((Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) ≤ c0 * M0 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ B := by
          dsimp [B]
          nlinarith [show 0 ≤ c0 by positivity, show 0 ≤ M1 by positivity,
            show 0 ≤ M2 by positivity]
    have hKX_le : |causalHeatKernelX x σ| ≤ B * |x| := by
      rw [causalHeatKernelX_of_pos x hσ, abs_mul, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos x hσ),
        causalHeatKernel_of_pos x hσ, h4pi]
      have hprod : (2 * σ)⁻¹ * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) ≤ M1 := by
        calc
          (2 * σ)⁻¹ * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))
              ≤ σ⁻¹ * (1 + σ⁻¹) * Real.exp (-x ^ 2 / (4 * σ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine mul_le_mul ?_ hsqrt_le (by positivity) (by positivity)
            rw [mul_inv]
            nlinarith [inv_pos.mpr hσ]
          _ = σ⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) + (σ ^ 2)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) := by
            rw [show (σ ^ 2)⁻¹ = σ⁻¹ * σ⁻¹ by rw [sq, mul_inv]]
            ring
          _ ≤ A + 2 * A ^ 2 := add_le_add he1 he2
      have hrew : |x| / (2 * σ) * (c0 * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) =
          c0 * ((2 * σ)⁻¹ * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) * |x| := by
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
      calc
        c0 * ((2 * σ)⁻¹ * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) ≤ c0 * M1 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ B := by
          dsimp [B]
          nlinarith [show 0 ≤ c0 by positivity, show 0 ≤ M0 by positivity,
            show 0 ≤ M2 by positivity]
    have hKXX_le : |causalHeatKernelXX x σ| ≤ B * (1 + x ^ 2) := by
      rw [causalHeatKernelXX_of_pos x hσ, abs_mul, abs_of_pos (causalHeatKernel_pos x hσ),
        causalHeatKernel_of_pos x hσ, h4pi]
      have htri : |x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹| ≤
          (1 + x ^ 2) * ((σ ^ 2)⁻¹ + σ⁻¹) := by
        have h1 : |x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹| ≤ x ^ 2 * (σ ^ 2)⁻¹ + σ⁻¹ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          have ha : x ^ 2 / (4 * σ ^ 2) ≤ x ^ 2 * (σ ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]
            nlinarith [sq_nonneg x, inv_pos.mpr (sq_pos_of_pos hσ)]
          have hb : (2 * σ)⁻¹ ≤ σ⁻¹ := by
            rw [mul_inv]
            nlinarith [inv_pos.mpr hσ]
          exact add_le_add ha hb
        exact h1.trans (by nlinarith [sq_nonneg x, inv_pos.mpr hσ, inv_pos.mpr (sq_pos_of_pos hσ)])
      have hprod : ((σ ^ 2)⁻¹ + σ⁻¹) * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) ≤
          M1 + M2 := by
        calc
          ((σ ^ 2)⁻¹ + σ⁻¹) * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))
              ≤ ((σ ^ 2)⁻¹ + σ⁻¹) * (1 + σ⁻¹) * Real.exp (-x ^ 2 / (4 * σ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = σ⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) +
                2 * ((σ ^ 2)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) +
                (σ ^ 3)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)) := by
            have hp2 : (σ ^ 2)⁻¹ = σ⁻¹ * σ⁻¹ := by rw [sq, mul_inv]
            have hp3 : (σ ^ 3)⁻¹ = (σ ^ 2)⁻¹ * σ⁻¹ := by rw [pow_succ, mul_inv]
            rw [hp3, hp2]
            ring
          _ ≤ A + 2 * (2 * A ^ 2) + 6 * A ^ 3 := by linarith
          _ ≤ M1 + M2 := by
            dsimp [M1, M2]
            nlinarith [sq_nonneg A]
      calc
        |x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹| *
            (c0 * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ)))
            ≤ (1 + x ^ 2) * ((σ ^ 2)⁻¹ + σ⁻¹) *
                (c0 * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) :=
          mul_le_mul_of_nonneg_right htri (by positivity)
        _ = c0 * (((σ ^ 2)⁻¹ + σ⁻¹) * (Real.sqrt σ)⁻¹ * Real.exp (-x ^ 2 / (4 * σ))) *
              (1 + x ^ 2) := by ring
        _ ≤ c0 * (M1 + M2) * (1 + x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ B * (1 + x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [B]
          nlinarith [show 0 ≤ c0 by positivity, show 0 ≤ M0 by positivity]
    exact ⟨hK_le, hKX_le, hKXX_le⟩
  · have hle : σ ≤ 0 := not_lt.mp hσ
    rw [causalHeatKernel_of_nonpos x hle, causalHeatKernelX_of_nonpos x hle,
      causalHeatKernelXX_of_nonpos x hle, abs_zero]
    exact ⟨hB_pos.le, by positivity, by positivity⟩

/-- Joint continuity of `causalHeatKernel`, `causalHeatKernelX`, and `causalHeatKernelXX` at every
point `(x₀, σ₀)` with `0 < σ₀`. -/
theorem continuousAt_causalHeatKernel_of_pos (x₀ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) (x₀, σ₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) (x₀, σ₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) (x₀, σ₀) := by
  have hopen : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 (x₀, σ₀) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hσ₀
  let fK : ℝ × ℝ → ℝ :=
    fun p ↦ (Real.sqrt (4 * Real.pi * p.2))⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2))
  have hfK : ContinuousAt fK (x₀, σ₀) := by
    have h4ne : 4 * σ₀ ≠ 0 := by positivity
    have hsne : Real.sqrt (4 * Real.pi * σ₀) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp [fK]
    fun_prop (disch := assumption)
  have hfKX : ContinuousAt (fun p : ℝ × ℝ ↦ -(p.1 / (2 * p.2)) * fK p) (x₀, σ₀) := by
    have h2ne : 2 * σ₀ ≠ 0 := by positivity
    refine ContinuousAt.mul ?_ hfK
    fun_prop (disch := assumption)
  have hfKXX : ContinuousAt
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 / (4 * p.2 ^ 2) - (2 * p.2)⁻¹) * fK p) (x₀, σ₀) := by
    have h4ne : 4 * σ₀ ^ 2 ≠ 0 := by positivity
    have h2ne : 2 * σ₀ ≠ 0 := by positivity
    refine ContinuousAt.mul ?_ hfK
    fun_prop (disch := assumption)
  have hev0 : (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)] fK := by
    filter_upwards [hopen] with p hp
    exact causalHeatKernel_of_pos p.1 hp
  have hev1 : (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)]
      fun p ↦ -(p.1 / (2 * p.2)) * fK p := by
    filter_upwards [hopen] with p hp
    rw [causalHeatKernelX_of_pos p.1 hp, causalHeatKernel_of_pos p.1 hp]
  have hev2 : (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)]
      fun p ↦ (p.1 ^ 2 / (4 * p.2 ^ 2) - (2 * p.2)⁻¹) * fK p := by
    filter_upwards [hopen] with p hp
    rw [causalHeatKernelXX_of_pos p.1 hp, causalHeatKernel_of_pos p.1 hp]
  exact ⟨hfK.congr hev0.symm, hfKX.congr hev1.symm, hfKXX.congr hev2.symm⟩

private theorem tendsto_offDiag_zero_at_zero {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) := by
  set δ : ℝ := |x₀| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hx₀)
  let A : ℝ := 4 / δ ^ 2
  let c0 : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, 0), δ ≤ |p.1| ∧ |p.1| ≤ 2 * |x₀| := by
    have hopen : {p : ℝ × ℝ | |p.1 - x₀| < δ} ∈ 𝓝 (x₀, 0) :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).mem_nhds (by simp [hδ])
    filter_upwards [hopen] with p (hp : |p.1 - x₀| < δ)
    have habs1 := abs_sub_abs_le_abs_sub x₀ p.1
    have habs2 := abs_sub_abs_le_abs_sub p.1 x₀
    rw [abs_sub_comm] at habs1
    constructor
    · dsimp [δ] at hp ⊢
      linarith
    · dsimp [δ] at hp
      linarith
  have ht_lt1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, 0), |p.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by simp)
  have hsigma_lim : Tendsto (fun p : ℝ × ℝ ↦ |p.2|) (𝓝 (x₀, 0)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ |p.2|) := continuous_abs.comp continuous_snd
    simpa only [abs_zero] using hc.tendsto (x₀, (0 : ℝ))
  have hK : Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using Tendsto.const_mul (c0 * (1 + 2 * A ^ 2)) hsigma_lim)
    filter_upwards [hnear, ht_lt1] with p ⟨hp_lo, _⟩ (hp_t : |p.2| < 1)
    rw [Real.norm_of_nonneg (causalHeatKernel_nonneg p.1 p.2)]
    by_cases hσ : 0 < p.2
    · rw [causalHeatKernel_of_pos p.1 hσ]
      have h4pi : (Real.sqrt (4 * Real.pi * p.2))⁻¹ = c0 * (Real.sqrt p.2)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), mul_inv]
      have he2 := inv_pow_mul_exp_le_of_abs_ge hδ hp_lo hσ 2
      have h2fac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [h2fac] at he2
      have hle_inv : (Real.sqrt p.2)⁻¹ ≤ p.2 * (p.2 ^ 2)⁻¹ := by
        have hσ_lt1 : p.2 < 1 := by rwa [abs_of_pos hσ] at hp_t
        have h1 : p.2 ≤ Real.sqrt p.2 := (Real.le_sqrt hσ.le hσ.le).mpr (by nlinarith)
        have h2 : (Real.sqrt p.2)⁻¹ ≤ p.2⁻¹ := inv_anti₀ hσ h1
        have h3 : p.2⁻¹ = p.2 * (p.2 ^ 2)⁻¹ := by field_simp [hσ.ne']
        rwa [← h3]
      rw [h4pi, abs_of_pos hσ]
      calc
        c0 * (Real.sqrt p.2)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2))
            ≤ c0 * (p.2 * (p.2 ^ 2)⁻¹) * Real.exp (-p.1 ^ 2 / (4 * p.2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hle_inv (by positivity)
        _ = c0 * ((p.2 ^ 2)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2))) * p.2 := by ring
        _ ≤ c0 * (1 + 2 * A ^ 2) * p.2 := by
          refine mul_le_mul_of_nonneg_right ?_ hσ.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [causalHeatKernel_of_nonpos p.1 (not_lt.mp hσ)]
      positivity
  have hKX : Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using Tendsto.const_mul (c0 * (2 * |x₀|) * (6 * A ^ 3)) hsigma_lim)
    filter_upwards [hnear, ht_lt1] with p ⟨hp_lo, hp_hi⟩ (hp_t : |p.2| < 1)
    rw [Real.norm_eq_abs]
    by_cases hσ : 0 < p.2
    · rw [causalHeatKernelX_of_pos p.1 hσ, abs_mul, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 2 * p.2), abs_of_pos (causalHeatKernel_pos p.1 hσ),
        causalHeatKernel_of_pos p.1 hσ]
      have h4pi : (Real.sqrt (4 * Real.pi * p.2))⁻¹ = c0 * (Real.sqrt p.2)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), mul_inv]
      have he3 := inv_pow_mul_exp_le_of_abs_ge hδ hp_lo hσ 3
      have h3fac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [h3fac] at he3
      have hσ_lt1 : p.2 < 1 := by rwa [abs_of_pos hσ] at hp_t
      have h1 : p.2 ≤ Real.sqrt p.2 := (Real.le_sqrt hσ.le hσ.le).mpr (by nlinarith)
      have h2 : (2 * p.2)⁻¹ * (Real.sqrt p.2)⁻¹ ≤ p.2 * (p.2 ^ 3)⁻¹ := by
        have ha : (Real.sqrt p.2)⁻¹ ≤ p.2⁻¹ := inv_anti₀ hσ h1
        have hb : (2 * p.2)⁻¹ ≤ p.2⁻¹ := by
          rw [mul_inv]
          nlinarith [inv_pos.mpr hσ]
        calc
          (2 * p.2)⁻¹ * (Real.sqrt p.2)⁻¹ ≤ p.2⁻¹ * p.2⁻¹ :=
            mul_le_mul hb ha (by positivity) (by positivity)
          _ = p.2 * (p.2 ^ 3)⁻¹ := by field_simp [hσ.ne']
      rw [h4pi, abs_of_pos hσ]
      calc
        |p.1| / (2 * p.2) * (c0 * (Real.sqrt p.2)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2)))
            = c0 * |p.1| * ((2 * p.2)⁻¹ * (Real.sqrt p.2)⁻¹) *
                Real.exp (-p.1 ^ 2 / (4 * p.2)) := by ring
        _ ≤ c0 * (2 * |x₀|) * (p.2 * (p.2 ^ 3)⁻¹) * Real.exp (-p.1 ^ 2 / (4 * p.2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_hi (by positivity)) h2
            (by positivity) (by positivity)
        _ = c0 * (2 * |x₀|) * ((p.2 ^ 3)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2))) * p.2 := by ring
        _ ≤ c0 * (2 * |x₀|) * (6 * A ^ 3) * p.2 := by
          refine mul_le_mul_of_nonneg_right ?_ hσ.le
          exact mul_le_mul_of_nonneg_left he3 (by positivity)
    · rw [causalHeatKernelX_of_nonpos p.1 (not_lt.mp hσ), abs_zero]
      positivity
  have hKXX : Tendsto (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) (𝓝 (x₀, 0)) (𝓝 0) := by
    let C4 : ℝ := (1 + (2 * |x₀|) ^ 2) * (24 * A ^ 4)
    refine squeeze_zero_norm' ?_ (by simpa using Tendsto.const_mul (c0 * C4) hsigma_lim)
    filter_upwards [hnear, ht_lt1] with p ⟨hp_lo, hp_hi⟩ (hp_t : |p.2| < 1)
    rw [Real.norm_eq_abs]
    by_cases hσ : 0 < p.2
    · rw [causalHeatKernelXX_of_pos p.1 hσ, abs_mul, abs_of_pos (causalHeatKernel_pos p.1 hσ),
        causalHeatKernel_of_pos p.1 hσ]
      have h4pi : (Real.sqrt (4 * Real.pi * p.2))⁻¹ = c0 * (Real.sqrt p.2)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), mul_inv]
      have he4 := inv_pow_mul_exp_le_of_abs_ge hδ hp_lo hσ 4
      have h4fac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [h4fac] at he4
      have hσ_lt1 : p.2 < 1 := by rwa [abs_of_pos hσ] at hp_t
      have h1 : p.2 ≤ Real.sqrt p.2 := (Real.le_sqrt hσ.le hσ.le).mpr (by nlinarith)
      have ha : (Real.sqrt p.2)⁻¹ ≤ p.2⁻¹ := inv_anti₀ hσ h1
      have htri : |p.1 ^ 2 / (4 * p.2 ^ 2) - (2 * p.2)⁻¹| ≤
          (1 + (2 * |x₀|) ^ 2) * (p.2 ^ 2)⁻¹ := by
        have hsq_hi : p.1 ^ 2 ≤ (2 * |x₀|) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg p.1) hp_hi 2
          rwa [sq_abs] at this
        have hsub_le : |p.1 ^ 2 / (4 * p.2 ^ 2) - (2 * p.2)⁻¹| ≤
            p.1 ^ 2 / (4 * p.2 ^ 2) + (2 * p.2)⁻¹ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hp1_part : p.1 ^ 2 / (4 * p.2 ^ 2) ≤ (2 * |x₀|) ^ 2 * (p.2 ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]
          nlinarith [inv_pos.mpr (sq_pos_of_pos hσ)]
        have hp2_part : (2 * p.2)⁻¹ ≤ (p.2 ^ 2)⁻¹ := by
          have : p.2 ^ 2 ≤ 2 * p.2 := by nlinarith
          exact inv_anti₀ (sq_pos_of_pos hσ) this
        linarith
      have hpow4 : (p.2 ^ 2)⁻¹ * (Real.sqrt p.2)⁻¹ ≤ p.2 * (p.2 ^ 4)⁻¹ := by
        calc
          (p.2 ^ 2)⁻¹ * (Real.sqrt p.2)⁻¹ ≤ (p.2 ^ 2)⁻¹ * p.2⁻¹ :=
            mul_le_mul_of_nonneg_left ha (by positivity)
          _ = p.2 * (p.2 ^ 4)⁻¹ := by field_simp [hσ.ne']
      rw [h4pi, abs_of_pos hσ]
      calc
        |p.1 ^ 2 / (4 * p.2 ^ 2) - (2 * p.2)⁻¹| *
            (c0 * (Real.sqrt p.2)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2)))
            ≤ (1 + (2 * |x₀|) ^ 2) * (p.2 ^ 2)⁻¹ *
                (c0 * (Real.sqrt p.2)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2))) :=
          mul_le_mul_of_nonneg_right htri (by positivity)
        _ = c0 * (1 + (2 * |x₀|) ^ 2) * ((p.2 ^ 2)⁻¹ * (Real.sqrt p.2)⁻¹) *
              Real.exp (-p.1 ^ 2 / (4 * p.2)) := by ring
        _ ≤ c0 * (1 + (2 * |x₀|) ^ 2) * (p.2 * (p.2 ^ 4)⁻¹) *
              Real.exp (-p.1 ^ 2 / (4 * p.2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = c0 * ((1 + (2 * |x₀|) ^ 2) * ((p.2 ^ 4)⁻¹ * Real.exp (-p.1 ^ 2 / (4 * p.2)))) *
              p.2 := by ring
        _ ≤ c0 * C4 * p.2 := by
          refine mul_le_mul_of_nonneg_right ?_ hσ.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left he4 (by positivity)) (by positivity)
    · rw [causalHeatKernelXX_of_nonpos p.1 (not_lt.mp hσ), abs_zero]
      positivity
  exact ⟨hK, hKX, hKXX⟩

/-- Joint continuity of `causalHeatKernel`, `causalHeatKernelX`, and `causalHeatKernelXX` at every
`(x₀, σ₀)` with `x₀ ≠ 0` (including across `σ₀ = 0`). -/
theorem continuousAt_causalHeatKernel_offDiag {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (σ₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) (x₀, σ₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) (x₀, σ₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) (x₀, σ₀) := by
  rcases lt_trichotomy σ₀ 0 with hneg | rfl | hpos
  · have hopen : {p : ℝ × ℝ | p.2 < 0} ∈ 𝓝 (x₀, σ₀) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hneg
    have hev0 : (fun p : ℝ × ℝ ↦ causalHeatKernel p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)] fun _ ↦ 0 := by
      filter_upwards [hopen] with p hp
      exact causalHeatKernel_of_nonpos p.1 hp.le
    have hev1 : (fun p : ℝ × ℝ ↦ causalHeatKernelX p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)] fun _ ↦ 0 := by
      filter_upwards [hopen] with p hp
      exact causalHeatKernelX_of_nonpos p.1 hp.le
    have hev2 : (fun p : ℝ × ℝ ↦ causalHeatKernelXX p.1 p.2) =ᶠ[𝓝 (x₀, σ₀)] fun _ ↦ 0 := by
      filter_upwards [hopen] with p hp
      exact causalHeatKernelXX_of_nonpos p.1 hp.le
    exact ⟨continuousAt_const.congr hev0.symm, continuousAt_const.congr hev1.symm,
      continuousAt_const.congr hev2.symm⟩
  · obtain ⟨h0, h1, h2⟩ := tendsto_offDiag_zero_at_zero hx₀
    rw [ContinuousAt, ContinuousAt, ContinuousAt]
    simp only [causalHeatKernel_of_nonpos x₀ le_rfl, causalHeatKernelX_of_nonpos x₀ le_rfl,
      causalHeatKernelXX_of_nonpos x₀ le_rfl]
    exact ⟨h0, h1, h2⟩
  · exact continuousAt_causalHeatKernel_of_pos x₀ hpos

/-- Global temporal heat equation away from `x = 0`: for every `x ≠ 0` and every `σ : ℝ`
(including `σ ≤ 0`), `HasDerivAt (fun τ ↦ causalHeatKernel x τ) (causalHeatKernelXX x σ) σ`. -/
theorem hasDerivAt_causalHeatKernel_t_of_ne_zero {x : ℝ} (hx : x ≠ 0) (σ : ℝ) :
    HasDerivAt (fun τ ↦ causalHeatKernel x τ) (causalHeatKernelXX x σ) σ := by
  rcases lt_trichotomy σ 0 with hneg | rfl | hpos
  · have hev : (fun τ ↦ causalHeatKernel x τ) =ᶠ[𝓝 σ] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hneg] with τ hτ
      exact causalHeatKernel_of_nonpos x hτ.le
    rw [causalHeatKernelXX_of_nonpos x hneg.le]
    exact (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [causalHeatKernelXX_of_nonpos x le_rfl, hasDerivAt_iff_tendsto_slope]
    let δ : ℝ := |x| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hx)
    have hxδ : δ ≤ |x| := by
      dsimp [δ]
      linarith [abs_pos.mpr hx]
    let A : ℝ := 4 / δ ^ 2
    let c0 : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
    have hlim : Tendsto (fun τ : ℝ ↦ |τ|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun τ : ℝ ↦ |τ|) := continuous_abs
      simpa only [abs_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_
      (by simpa using Tendsto.const_mul (c0 * (6 * A ^ 3)) hlim)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with τ hτ
    rw [slope_def_field, causalHeatKernel_of_nonpos x le_rfl, sub_zero, sub_zero,
      Real.norm_eq_abs]
    by_cases hpos : 0 < τ
    · rw [causalHeatKernel_of_pos x hpos, abs_div, abs_of_pos hpos,
        abs_of_nonneg (by positivity)]
      have h4pi : (Real.sqrt (4 * Real.pi * τ))⁻¹ = c0 * (Real.sqrt τ)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), mul_inv]
      have he3 := inv_pow_mul_exp_le_of_abs_ge hδ hxδ hpos 3
      have h3fac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [h3fac] at he3
      have hτ_lt1 : τ < 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos] at hτ
        exact hτ
      have h1 : τ ≤ Real.sqrt τ := (Real.le_sqrt hpos.le hpos.le).mpr (by nlinarith)
      have ha : (Real.sqrt τ)⁻¹ ≤ τ⁻¹ := inv_anti₀ hpos h1
      rw [h4pi]
      calc
        c0 * (Real.sqrt τ)⁻¹ * Real.exp (-x ^ 2 / (4 * τ)) / τ
            ≤ c0 * τ⁻¹ * Real.exp (-x ^ 2 / (4 * τ)) / τ := by
          refine div_le_div_of_nonneg_right ?_ hpos.le
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        _ = c0 * ((τ ^ 3)⁻¹ * Real.exp (-x ^ 2 / (4 * τ))) * τ := by field_simp [hpos.ne']
        _ ≤ c0 * (6 * A ^ 3) * τ := by
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          exact mul_le_mul_of_nonneg_left he3 (by positivity)
    · rw [causalHeatKernel_of_nonpos x (not_lt.mp hpos), zero_div, abs_zero]
      positivity
  · exact hasDerivAt_causalHeatKernel_t_pos x hpos

/-! ### 3. Global Singular Derivative Bounds and Jump Integrals -/

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem integrable_exp_neg_sq : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := by
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos

/-- Exact magnitude formula for `causalHeatKernelX` when `0 < σ`. -/
theorem abs_causalHeatKernelX_eq (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    |causalHeatKernelX x σ| =
      (|x| / (4 * Real.sqrt Real.pi * σ * Real.sqrt σ)) * Real.exp (-x ^ 2 / (4 * σ)) := by
  rw [causalHeatKernelX_of_pos x hσ, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos x hσ),
    causalHeatKernel_of_pos x hσ]
  have hsqrt : Real.sqrt (4 * Real.pi * σ) = 2 * Real.sqrt Real.pi * Real.sqrt σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_four]
  rw [hsqrt]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne']
  ring

/-- Chord-controlled integrable bound: if `0 < σ` and `|x| ≤ M * σ`, then
`|causalHeatKernelX x σ| ≤ M / (4 * √π * √σ)`. -/
theorem abs_causalHeatKernelX_le_of_abs_le {x σ M : ℝ} (hσ : 0 < σ) (hx : |x| ≤ M * σ) :
    |causalHeatKernelX x σ| ≤ M / (4 * Real.sqrt Real.pi * Real.sqrt σ) := by
  rw [abs_causalHeatKernelX_eq x hσ]
  have hexp : Real.exp (-x ^ 2 / (4 * σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity))
  have _hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ M * σ := (abs_nonneg x).trans hx
    exact nonneg_of_mul_nonneg_left h0 hσ
  calc
    (|x| / (4 * Real.sqrt Real.pi * σ * Real.sqrt σ)) * Real.exp (-x ^ 2 / (4 * σ))
        ≤ |x| / (4 * Real.sqrt Real.pi * σ * Real.sqrt σ) :=
      mul_le_of_le_one_right (by positivity) hexp
    _ ≤ (M * σ) / (4 * Real.sqrt Real.pi * σ * Real.sqrt σ) :=
      div_le_div_of_nonneg_right hx (by positivity)
    _ = M / (4 * Real.sqrt Real.pi * Real.sqrt σ) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne']

/-- Global second-derivative bound: for `0 < σ` and arbitrary `x : ℝ`,
`|causalHeatKernelXX x σ| ≤ 1 / (2 * √π * σ * √σ)`. -/
theorem abs_causalHeatKernelXX_le (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    |causalHeatKernelXX x σ| ≤ 1 / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ) := by
  rw [causalHeatKernelXX_of_pos x hσ, abs_mul, abs_of_pos (causalHeatKernel_pos x hσ),
    causalHeatKernel_of_pos x hσ]
  set u : ℝ := x ^ 2 / (4 * σ)
  have hu : 0 ≤ u := by positivity
  have h1u : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hubound : |2 * u - 1| * Real.exp (-u) ≤ 2 := by
    have hmul : |2 * u - 1| ≤ 2 * Real.exp u := by
      rcases le_or_gt (2 * u) 1 with hle | hgt
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    calc
      |2 * u - 1| * Real.exp (-u) ≤ (2 * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsqrt : Real.sqrt (4 * Real.pi * σ) = 2 * Real.sqrt Real.pi * Real.sqrt σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_four]
  have hrew1 : x ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹ = (2 * σ)⁻¹ * (2 * u - 1) := by
    dsimp [u]
    field_simp [hσ.ne']
  have hexp_eq : Real.exp (-x ^ 2 / (4 * σ)) = Real.exp (-u) := by
    congr 1
    dsimp [u]
    ring
  rw [hrew1, abs_mul, abs_of_pos (by positivity : 0 < (2 * σ)⁻¹), hsqrt, hexp_eq]
  calc
    (2 * σ)⁻¹ * |2 * u - 1| * ((2 * Real.sqrt Real.pi * Real.sqrt σ)⁻¹ * Real.exp (-u))
        = (4 * Real.sqrt Real.pi * σ * Real.sqrt σ)⁻¹ * (|2 * u - 1| * Real.exp (-u)) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne']
      ring
    _ ≤ (4 * Real.sqrt Real.pi * σ * Real.sqrt σ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hubound (by positivity)
    _ = 1 / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne']
      ring

/-- Full-line integrability of `z ↦ |causalHeatKernelX z σ|` for `0 < σ`. -/
theorem integrable_abs_causalHeatKernelX {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ ↦ |causalHeatKernelX z σ|) := by
  let g : ℝ → ℝ := fun z ↦ |z| / (2 * σ) * TauCeti.heatKernel σ z
  have hg_int : Integrable g := by
    obtain ⟨C, _, hC⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hσ 1
    have hdom : Integrable (fun z : ℝ ↦ (2 * σ)⁻¹ * C * TauCeti.heatKernel (2 * σ) z) :=
      (TauCeti.integrable_heatKernel (mul_pos two_pos hσ)).const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · dsimp only [g]
      exact (continuous_abs.div_const (2 * σ)).mul
        (TauCeti.contDiff_heatKernel (k := 0) σ).continuous |>.aestronglyMeasurable
    · dsimp only [g]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hσ z).le)]
      have hz1 := hC z
      rw [pow_one, Real.norm_eq_abs] at hz1
      have hz2 : |z| * TauCeti.heatKernel σ z ≤ C * TauCeti.heatKernel (2 * σ) z := by
        nlinarith [(TauCeti.heatKernel_pos hσ z).le]
      calc
        |z| / (2 * σ) * TauCeti.heatKernel σ z =
            (2 * σ)⁻¹ * (|z| * TauCeti.heatKernel σ z) := by ring
        _ ≤ (2 * σ)⁻¹ * (C * TauCeti.heatKernel (2 * σ) z) :=
          mul_le_mul_of_nonneg_left hz2 (by positivity)
        _ = (2 * σ)⁻¹ * C * TauCeti.heatKernel (2 * σ) z := by ring
  refine hg_int.congr (ae_of_all _ fun z ↦ ?_)
  dsimp [g]
  rw [causalHeatKernelX_of_pos z hσ, causalHeatKernel_eq_heatKernel z hσ,
    abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * σ),
    abs_of_pos (TauCeti.heatKernel_pos hσ z)]

/-- Exact `L¹(ℝ)` norm of the spatial heat-kernel gradient:
`∫ z, |causalHeatKernelX z σ| = 1 / √(π * σ)` for `0 < σ`. -/
theorem integral_abs_causalHeatKernelX {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : ℝ, |causalHeatKernelX z σ| = 1 / Real.sqrt (Real.pi * σ) := by
  have hint_half : ∫ z in Set.Ioi (0 : ℝ), (-causalHeatKernelX z σ) =
      causalHeatKernel 0 σ := by
    have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y ↦ -causalHeatKernel y σ) (-causalHeatKernelX z σ) z :=
      fun z _ ↦ (hasDerivAt_causalHeatKernel_x z σ).neg
    have hnonneg : ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ -causalHeatKernelX z σ := by
      intro z hz
      rw [causalHeatKernelX_of_pos z hσ]
      have hk := (causalHeatKernel_pos z hσ).le
      have hpos : 0 < z / (2 * σ) := div_pos hz (by positivity)
      nlinarith
    have htend : Tendsto (fun y ↦ -causalHeatKernel y σ) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun y : ℝ ↦ ((Real.sqrt (4 * Real.pi * σ))⁻¹ * 4 * σ) * y⁻¹)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          Tendsto.const_mul ((Real.sqrt (4 * Real.pi * σ))⁻¹ * 4 * σ) tendsto_inv_atTop_zero
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (causalHeatKernel_pos y hσ),
        causalHeatKernel_of_pos y hσ]
      have hu : y ^ 2 / (4 * σ) ≤ Real.exp (y ^ 2 / (4 * σ)) := by
        have := Real.add_one_le_exp (y ^ 2 / (4 * σ))
        linarith
      have hexp : Real.exp (-y ^ 2 / (4 * σ)) ≤ (4 * σ) * y⁻¹ := by
        have hy_pos : 0 < y := zero_lt_one.trans_le hy
        have h1 : y / (4 * σ) ≤ y ^ 2 / (4 * σ) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have h2 : y / (4 * σ) ≤ Real.exp (y ^ 2 / (4 * σ)) := h1.trans hu
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-y ^ 2 / (4 * σ))).le
        have hcan : Real.exp (y ^ 2 / (4 * σ)) * Real.exp (-y ^ 2 / (4 * σ)) = 1 := by
          rw [← Real.exp_add, show y ^ 2 / (4 * σ) + -y ^ 2 / (4 * σ) = 0 by ring, Real.exp_zero]
        rw [hcan] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (4 * σ) * y⁻¹)
        have hlhs : (4 * σ) * y⁻¹ * (y / (4 * σ)) = 1 := by field_simp [hσ.ne', hy_pos.ne']
        rwa [← mul_assoc, hlhs, one_mul, mul_one] at h4
      calc
        (Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-y ^ 2 / (4 * σ))
            ≤ (Real.sqrt (4 * Real.pi * σ))⁻¹ * ((4 * σ) * y⁻¹) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.sqrt (4 * Real.pi * σ))⁻¹ * 4 * σ * y⁻¹ := by ring
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    linarith
  have heven : Function.Even (fun z ↦ |causalHeatKernelX z σ|) := fun z ↦ by
    simp [causalHeatKernelX_neg]
  have hint_eq : (∫ z : ℝ, |causalHeatKernelX z σ|) =
      2 * ∫ z in Set.Ioi (0 : ℝ), |causalHeatKernelX z σ| := by
    have hsplit : (∫ z : ℝ, |causalHeatKernelX z σ|) =
        (∫ z in Set.Iic (0 : ℝ), |causalHeatKernelX z σ|) +
          ∫ z in Set.Ioi (0 : ℝ), |causalHeatKernelX z σ| := by
      rw [← integral_add_compl measurableSet_Iic (integrable_abs_causalHeatKernelX hσ),
        Set.compl_Iic]
    have hIic : (∫ z in Set.Iic (0 : ℝ), |causalHeatKernelX z σ|) =
        ∫ z in Set.Ioi (0 : ℝ), |causalHeatKernelX z σ| := by
      have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun z ↦ |causalHeatKernelX z σ|)
      simp only [neg_zero, heven _] at h1
      exact h1.symm
    rw [hsplit, hIic, two_mul]
  have hIoi_congr : (∫ z in Set.Ioi (0 : ℝ), |causalHeatKernelX z σ|) =
      ∫ z in Set.Ioi (0 : ℝ), (-causalHeatKernelX z σ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [causalHeatKernelX_of_pos z hσ]
    have hneg_val : -(z / (2 * σ)) * causalHeatKernel z σ ≤ 0 := by
      have hk := (causalHeatKernel_pos z hσ).le
      have hpos : 0 < z / (2 * σ) := div_pos hz (by positivity)
      nlinarith
    exact abs_of_nonpos hneg_val
  rw [hint_eq, hIoi_congr, hint_half, causalHeatKernel_of_pos 0 hσ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  have hsqrt : Real.sqrt (4 * Real.pi * σ) = 2 * Real.sqrt (Real.pi * σ) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), sqrt_four]
  rw [hsqrt]
  field_simp [(Real.sqrt_pos.mpr (mul_pos Real.pi_pos hσ)).ne']

/-- Explicit substitution identity for the flat single-layer normal derivative kernel:
for `0 < h` and `0 < d`, `∫ σ in 0..d, (-2 * causalHeatKernelX h σ)` equals
`(2 / √π) * ∫ y in Ioi (h / (2 √d)), exp(-y^2)`. -/
theorem integral_neg_two_causalHeatKernelX {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    ∫ σ in (0 : ℝ)..d, (-2 * causalHeatKernelX h σ) =
      (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (h / (2 * Real.sqrt d)), Real.exp (-y ^ 2) := by
  let φ : ℝ → ℝ := fun σ ↦ h / (2 * Real.sqrt σ)
  let φ' : ℝ → ℝ := fun σ ↦ -(h / (4 * σ * Real.sqrt σ))
  have hφ_deriv : ∀ σ ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' σ) σ := by
    intro σ hσ
    have hσ_pos : 0 < σ := hσ
    have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt σ)) σ := Real.hasDerivAt_sqrt hσ_pos.ne'
    have h2s : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) (1 / Real.sqrt σ) σ := by
      refine (hs.const_mul 2).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hσ_pos).ne']
    have hne : 2 * Real.sqrt σ ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hσ_pos).ne'
    have hd1 : HasDerivAt (fun τ ↦ (2 * Real.sqrt τ)⁻¹)
        (-(1 / Real.sqrt σ) / (2 * Real.sqrt σ) ^ 2) σ := h2s.inv hne
    have hfun : φ = fun τ ↦ h * (2 * Real.sqrt τ)⁻¹ := funext fun τ ↦ div_eq_mul_inv h _
    rw [hfun]
    refine (hd1.const_mul h).congr_deriv ?_
    dsimp only [φ']
    rw [mul_pow, Real.sq_sqrt hσ_pos.le]
    field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hσ_pos).ne']
    ring
  have hker_eq : ∀ σ : ℝ, 0 < σ →
      -2 * causalHeatKernelX h σ =
        -(2 / Real.sqrt Real.pi) * Real.exp (-(φ σ) ^ 2) * φ' σ := by
    intro σ hσ
    rw [causalHeatKernelX_of_pos h hσ, causalHeatKernel_of_pos h hσ]
    have hsqrt : Real.sqrt (4 * Real.pi * σ) = 2 * Real.sqrt Real.pi * Real.sqrt σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_four]
    have hφ2 : -(φ σ) ^ 2 = -h ^ 2 / (4 * σ) := by
      dsimp only [φ]
      rw [div_pow, mul_pow, Real.sq_sqrt hσ.le]
      ring
    rw [hsqrt, hφ2]
    dsimp only [φ']
    field_simp [hσ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hσ).ne']
    ring
  let G : ℝ → ℝ := fun a ↦ (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi a, Real.exp (-y ^ 2)
  have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := integrable_exp_neg_sq
  have hG_deriv : ∀ a : ℝ, HasDerivAt G (-(2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2)) a := by
    intro a
    have hcompl : ∀ x : ℝ, (∫ y in Set.Ioi x, Real.exp (-y ^ 2)) =
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) - ∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2) := by
      intro x
      have hsplit : (∫ y : ℝ, Real.exp (-y ^ 2)) =
          (∫ y in Set.Iic x, Real.exp (-y ^ 2)) + ∫ y in Set.Ioi x, Real.exp (-y ^ 2) := by
        rw [← integral_add_compl measurableSet_Iic hg_int, Set.compl_Iic]
      have h0split : (∫ y : ℝ, Real.exp (-y ^ 2)) =
          (∫ y in Set.Iic (0 : ℝ), Real.exp (-y ^ 2)) +
            ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) := by
        rw [← integral_add_compl measurableSet_Iic hg_int, Set.compl_Iic]
      have hadj : (∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2)) =
          (∫ y in Set.Iic x, Real.exp (-y ^ 2)) - ∫ y in Set.Iic (0 : ℝ), Real.exp (-y ^ 2) := by
        rcases le_total 0 x with h0x | hx0
        · rw [intervalIntegral.integral_of_le h0x]
          have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic h0x
          have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
            Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1 hz2.1
          have hsum := setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
            hg_int.integrableOn
          rw [hunion] at hsum
          linarith
        · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx0]
          have hunion : Set.Iic x ∪ Set.Ioc x 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hx0
          have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
            Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1 hz2.1
          have hsum := setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn
            hg_int.integrableOn
          rw [hunion] at hsum
          linarith
      linarith
    have hfunG : G = fun x ↦ (2 / Real.sqrt Real.pi) *
        ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) - ∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2)) :=
      funext fun x ↦ by
        dsimp only [G]
        rw [hcompl x]
    rw [hfunG]
    have hcont_g : Continuous (fun y : ℝ ↦ Real.exp (-y ^ 2)) := by fun_prop
    have hftc0 := intervalIntegral.integral_hasStrictDerivAt_right
      (hcont_g.intervalIntegrable 0 a) (hcont_g.stronglyMeasurableAtFilter volume (𝓝 a))
      hcont_g.continuousAt
    refine (((hasDerivAt_const a _).sub hftc0.hasDerivAt).const_mul
      (2 / Real.sqrt Real.pi)).congr_deriv ?_
    ring
  have hcomp_deriv : ∀ σ ∈ Set.Ioc (0 : ℝ) d,
      HasDerivAt (fun τ ↦ G (φ τ)) (-2 * causalHeatKernelX h σ) σ := by
    intro σ hσ
    refine ((hG_deriv (φ σ)).comp σ (hφ_deriv σ hσ.1)).congr_deriv ?_
    rw [hker_eq σ hσ.1]
  have hker_int : IntervalIntegrable (fun σ ↦ -2 * causalHeatKernelX h σ) volume 0 d := by
    obtain ⟨B, _, hB⟩ := exists_causalHeatKernel_offDiag_bounds hh
    refine (intervalIntegrable_const (c := 2 * (B * |h|))).mono_fun' ?_ ?_
    · have hc_at : ∀ σ : ℝ, ContinuousAt (fun τ : ℝ ↦ causalHeatKernelX h τ) σ := fun σ ↦
        (continuousAt_causalHeatKernel_offDiag hh.ne' σ).2.1.comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact (continuous_const.mul (continuous_iff_continuousAt.mpr hc_at)).aestronglyMeasurable
    · refine ae_of_all _ fun σ ↦ ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left ((hB (by rw [abs_of_pos hh]) σ).2.1) two_pos.le
  have htend0 : Tendsto (fun τ ↦ G (φ τ)) (𝓝[>] 0) (𝓝 0) := by
    have hφ_top : Tendsto φ (𝓝[>] 0) atTop := by
      have hsqrt0 : Tendsto (fun τ : ℝ ↦ 2 * Real.sqrt τ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
          exact mul_pos two_pos (Real.sqrt_pos.mpr hτ)
      exact (Tendsto.const_mul_atTop hh tendsto_inv_nhdsGT_zero).comp hsqrt0
    have hIoi_top : Tendsto (fun a : ℝ ↦ ∫ y in Set.Ioi a, Real.exp (-y ^ 2)) atTop (𝓝 0) := by
      have h_ind : ∀ a : ℝ, (∫ y in Set.Ioi a, Real.exp (-y ^ 2)) =
          ∫ y : ℝ, (Set.Ioi a).indicator (fun z ↦ Real.exp (-z ^ 2)) y :=
        fun a ↦ (integral_indicator measurableSet_Ioi).symm
      simp_rw [h_ind]
      have hlim_zero : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero ℝ ℝ
      rw [← hlim_zero]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ Real.exp (-y ^ 2)) ?_ ?_ hg_int ?_
      · exact Eventually.of_forall fun a ↦
          hg_int.aestronglyMeasurable.indicator measurableSet_Ioi
      · refine Eventually.of_forall fun a ↦ ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ Set.Ioi a
        · simp [Set.indicator_of_mem hy, abs_of_pos (Real.exp_pos _)]
        · simp [Set.indicator_of_notMem hy, (Real.exp_pos _).le]
      · refine ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop y] with a ha
        have hnot : y ∉ Set.Ioi a := not_lt.mpr ha
        exact (Set.indicator_of_notMem hnot _).symm
    have hG_top : Tendsto G atTop (𝓝 0) := by
      simpa only [G, mul_zero] using Tendsto.const_mul (2 / Real.sqrt Real.pi) hIoi_top
    exact hG_top.comp hφ_top
  have htend_d : Tendsto (fun τ ↦ G (φ τ)) (𝓝[<] d) (𝓝 (G (φ d))) :=
    ((hG_deriv (φ d)).comp d (hφ_deriv d hd)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hd
    (fun σ hσ ↦ hcomp_deriv σ ⟨hσ.1, hσ.2.le⟩) hker_int htend0 htend_d
  simpa [G, φ] using hftc

/-- Bounds `[0, 1]` and convergence rate to `1` as `h → 0⁺` for the jump integral:
for `0 < h` and `0 < d₀ ≤ d`, `0 ≤ ∫ σ in 0..d, (-2 * causalHeatKernelX h σ) ≤ 1` and
`1 - ∫ σ in 0..d, (-2 * causalHeatKernelX h σ) ≤ (1 / √(π * d₀)) * h`. -/
theorem causalHeatKernelX_jump_integral_bounds {h d d₀ : ℝ} (hh : 0 < h) (hd₀ : 0 < d₀)
    (hdd : d₀ ≤ d) :
    0 ≤ (∫ σ in (0 : ℝ)..d, (-2 * causalHeatKernelX h σ)) ∧
      (∫ σ in (0 : ℝ)..d, (-2 * causalHeatKernelX h σ)) ≤ 1 ∧
      1 - (∫ σ in (0 : ℝ)..d, (-2 * causalHeatKernelX h σ)) ≤
        (1 / Real.sqrt (Real.pi * d₀)) * h := by
  have hd : 0 < d := hd₀.trans_le hdd
  rw [integral_neg_two_causalHeatKernelX hh hd]
  set a : ℝ := h / (2 * Real.sqrt d)
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := integrable_exp_neg_sq
  have hnn : 0 ≤ (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi a, Real.exp (-y ^ 2) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ (Real.exp_pos _).le)
  have hsplit : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) =
      (∫ y in Set.Ioc 0 a, Real.exp (-y ^ 2)) + ∫ y in Set.Ioi a, Real.exp (-y ^ 2) := by
    have hunion : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha_pos.le
    have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioi a) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge hy1.2 hy2
    have hsum := setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn
    rwa [hunion] at hsum
  have htot : (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) = 1 := by
    have hgi : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    rw [hgi]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hIoc_nn : 0 ≤ ∫ y in Set.Ioc 0 a, Real.exp (-y ^ 2) :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ (Real.exp_pos _).le
  have hle1 : (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioi a, Real.exp (-y ^ 2)) ≤ 1 := by
    rw [← htot]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hIoc_le : (∫ y in Set.Ioc 0 a, Real.exp (-y ^ 2)) ≤ a := by
    rw [← intervalIntegral.integral_of_le ha_pos.le]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a) (C := 1)
      (f := fun y : ℝ ↦ Real.exp (-y ^ 2)) fun y _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha_pos, one_mul] at h1
    exact (le_abs_self _).trans h1
  have ha_le : a ≤ h / (2 * Real.sqrt d₀) := by
    dsimp [a]
    exact div_le_div_of_nonneg_left hh.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdd) two_pos.le)
  refine ⟨hnn, hle1, ?_⟩
  have hrem : 1 - (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioi a, Real.exp (-y ^ 2)) =
      (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioc 0 a, Real.exp (-y ^ 2) := by
    rw [← htot, hsplit]
    ring
  rw [hrem]
  calc
    (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioc 0 a, Real.exp (-y ^ 2))
        ≤ (2 / Real.sqrt Real.pi) * (h / (2 * Real.sqrt d₀)) :=
      mul_le_mul_of_nonneg_left (hIoc_le.trans ha_le) (by positivity)
    _ = (1 / Real.sqrt (Real.pi * d₀)) * h := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hd₀).ne']

end PaperLib.PDE

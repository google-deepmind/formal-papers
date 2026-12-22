/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Regularized Distance Below a Lipschitz Graph

Given an `L`-Lipschitz profile `φ : E → ℝ` on a finite-dimensional real inner product space `E`,
this module constructs a smooth regularized distance `epigraphDist L φ : WithLp 2 (ℝ × E) → ℝ`
on the strict hypograph `{(t, y) | t < φ y}` via the implicit mollified-graph equation

`δ(t, y) = Φ̃(δ(t, y), y) - t`,   `Φ̃(s, y) = ∫_E ρ(z) φ(y - α s z) dz`,

with `α = (2 (L + 1))⁻¹` and a fixed smooth unit-mass bump `ρ`. This avoids Whitney decompositions
while delivering all Nitsche-extension bounds:
- equivalence `(2 / 3) (φ y - t) ≤ δ(t, y) ≤ 2 (φ y - t)`,
- `C²` regularity on `{t < φ y}` with `-2 ≤ ∂_t δ ≤ -2 / 3` and `‖∇ δ‖ ≤ 2 + 2 L`,
- scale-invariant Hessian bound `δ(x) ‖D(∇ δ)(x)‖ ≤ C(L, E)`,
- uniform 1D change-of-variables control for `t ↦ t + λ δ(t, y)` (`λ ∈ [2, 3]`).

## Main declarations

* `TauCeti.PDE.epigraphDist`: regularized distance on `{x | x.fst < φ x.snd}`.
* `TauCeti.PDE.epigraphDist_bounds`: two-sided comparability with `φ x.snd - x.fst`.
* `TauCeti.PDE.hasFDerivAt_epigraphDist`, `TauCeti.PDE.gradient_epigraphDist_fst_bounds`,
  `TauCeti.PDE.norm_gradient_epigraphDist_le`: first-order regularity and bounds.
* `TauCeti.PDE.hasFDerivAt_gradient_epigraphDist`,
  `TauCeti.PDE.exists_epigraphDist_mul_norm_fderiv_gradient_le`: second-order `O(1 / δ)` bound.
* `TauCeti.PDE.lintegral_comp_epigraphReflect_le`: 1D reflection change-of-variables bound.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

section EpigraphRegularizedDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fixed smooth radial bump supported in the unit ball of `E`. -/
private def unitMollifierBump : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Fixed smooth nonnegative mollifier `ρ : E → ℝ` with support in `ball 0 1` and `∫ ρ = 1`. -/
private def unitMollifier : E → ℝ :=
  (unitMollifierBump (E := E)).normed volume

private theorem unitMollifier_nonneg (z : E) : 0 ≤ unitMollifier z :=
  (unitMollifierBump (E := E)).nonneg_normed z

private theorem integral_unitMollifier : ∫ z : E, unitMollifier z = 1 :=
  (unitMollifierBump (E := E)).integral_normed

private theorem contDiff_unitMollifier : ContDiff ℝ (⊤ : ℕ∞) (unitMollifier (E := E)) :=
  (unitMollifierBump (E := E)).contDiff_normed

private theorem unitMollifier_eq_zero_of_one_le {z : E} (hz : 1 ≤ ‖z‖) :
    unitMollifier z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (unitMollifier (E := E)) := hne
  rw [unitMollifier, (unitMollifierBump (E := E)).support_normed_eq, mem_ball_zero_iff] at hmem
  change ‖z‖ < 1 at hmem
  linarith

private theorem hasCompactSupport_unitMollifier : HasCompactSupport (unitMollifier (E := E)) :=
  (unitMollifierBump (E := E)).hasCompactSupport_normed

/-- Contractive smoothing scale `α = (2 * (L + 1))⁻¹` ensuring `α * L < 1 / 2`. -/
def graphScale (L : ℝ≥0) : ℝ :=
  (2 * ((L : ℝ) + 1))⁻¹

theorem graphScale_pos (L : ℝ≥0) : 0 < graphScale L := by
  rw [graphScale]; positivity

theorem graphScale_mul_le_half (L : ℝ≥0) : graphScale L * (L : ℝ) ≤ 1 / 2 := by
  rw [graphScale, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((L : ℝ) + 1))]
  linarith [L.coe_nonneg]

/-- Convolution kernel `K(s, u) = (α s)^{-n} ρ((α s)^{-1} u)` on `ℝ × E`. -/
private def epigraphKernel (L : ℝ≥0) (p : ℝ × E) : ℝ :=
  ((graphScale L * p.1) ^ Module.finrank ℝ E)⁻¹ *
    unitMollifier ((graphScale L * p.1)⁻¹ • p.2)

/-- Mollified graph profile `Φ̃(s, y) = ∫_E ρ(z) φ(y - α s z) dz`. -/
def smoothGraph (L : ℝ≥0) (φ : E → ℝ) (p : ℝ × E) : ℝ :=
  ∫ z : E, unitMollifier z * φ (p.2 - (graphScale L * p.1) • z)

private theorem integrable_unitMollifier_mul_lipschitz {L : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith L φ) (p : ℝ × E) :
    Integrable (fun z : E ↦ unitMollifier z * φ (p.2 - (graphScale L * p.1) • z)) := by
  have hcont : Continuous (fun z : E ↦ unitMollifier z * φ (p.2 - (graphScale L * p.1) • z)) :=
    (contDiff_unitMollifier.continuous).mul
      (hφ.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id)))
  refine hcont.integrable_of_hasCompactSupport ?_
  exact hasCompactSupport_unitMollifier.mul_right

theorem smoothGraph_zero (L : ℝ≥0) (φ : E → ℝ) (y : E) :
    smoothGraph L φ (0, y) = φ y := by
  simp only [smoothGraph, mul_zero, zero_smul, sub_zero, integral_mul_const,
    integral_unitMollifier, one_mul]

/-- Fundamental comparability `|Φ̃(s, y) - φ(y)| ≤ (1 / 2) * s` for `s ≥ 0`. -/
theorem abs_smoothGraph_sub_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {s : ℝ} (hs : 0 ≤ s) (y : E) :
    |smoothGraph L φ (s, y) - φ y| ≤ (1 / 2 : ℝ) * s := by
  have hsub : smoothGraph L φ (s, y) - φ y =
      ∫ z : E, unitMollifier z * (φ (y - (graphScale L * s) • z) - φ y) := by
    rw [smoothGraph]
    have h1 : φ y = ∫ z : E, unitMollifier z * φ y := by
      rw [integral_mul_const, integral_unitMollifier, one_mul]
    have hunit_int : Integrable (fun z : E ↦ unitMollifier z * φ y) :=
      (unitMollifierBump (E := E)).integrable_normed.mul_const (φ y)
    conv_lhs => rw [h1]
    rw [← integral_sub (integrable_unitMollifier_mul_lipschitz hφ (s, y)) hunit_int]
    refine integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [hsub]
  have hbound : ∀ z : E,
      ‖unitMollifier z * (φ (y - (graphScale L * s) • z) - φ y)‖ ≤
        unitMollifier z * ((1 / 2 : ℝ) * s) := fun z ↦ by
    rw [norm_mul, Real.norm_of_nonneg (unitMollifier_nonneg z)]
    by_cases hz : 1 ≤ ‖z‖
    · rw [unitMollifier_eq_zero_of_one_le hz, zero_mul, zero_mul]
    · push Not at hz
      have hlip : ‖φ (y - (graphScale L * s) • z) - φ y‖ ≤ (1 / 2 : ℝ) * s := by
        have h1 := hφ.dist_le_mul (y - (graphScale L * s) • z) y
        have hgs : 0 ≤ graphScale L * s := mul_nonneg (graphScale_pos L).le hs
        rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hgs] at h1
        have h2 : (L : ℝ) * (graphScale L * s * ‖z‖) ≤ (L : ℝ) * (graphScale L * s * 1) := by
          gcongr
        have h3 : (L : ℝ) * (graphScale L * s * 1) = (graphScale L * (L : ℝ)) * s := by ring
        have h4 : (graphScale L * (L : ℝ)) * s ≤ (1 / 2 : ℝ) * s :=
          mul_le_mul_of_nonneg_right (graphScale_mul_le_half L) hs
        simpa [Real.norm_eq_abs] using h1.trans (h2.trans (h3.trans_le h4))
      exact mul_le_mul_of_nonneg_left hlip (unitMollifier_nonneg z)
  have hint_rhs : Integrable (fun z : E ↦ unitMollifier z * ((1 / 2 : ℝ) * s)) :=
    (unitMollifierBump (E := E)).integrable_normed.mul_const _
  calc |∫ z : E, unitMollifier z * (φ (y - (graphScale L * s) • z) - φ y)|
      = ‖∫ z : E, unitMollifier z * (φ (y - (graphScale L * s) • z) - φ y)‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : E, ‖unitMollifier z * (φ (y - (graphScale L * s) • z) - φ y)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, unitMollifier z * ((1 / 2 : ℝ) * s) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_rhs (.of_forall hbound)
    _ = (1 / 2 : ℝ) * s := by rw [integral_mul_const, integral_unitMollifier, one_mul]

/-- Joint Lipschitz estimate on `Φ̃(s, y)`: slope `≤ 1 / 2` in `s` and `≤ L` in `y`. -/
theorem abs_smoothGraph_sub_smoothGraph_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (p₁ p₂ : ℝ × E) :
    |smoothGraph L φ p₁ - smoothGraph L φ p₂| ≤
      (1 / 2 : ℝ) * |p₁.1 - p₂.1| + (L : ℝ) * ‖p₁.2 - p₂.2‖ := by
  have hsub : smoothGraph L φ p₁ - smoothGraph L φ p₂ =
      ∫ z : E, unitMollifier z *
        (φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z)) := by
    rw [smoothGraph, smoothGraph, ← integral_sub (integrable_unitMollifier_mul_lipschitz hφ p₁)
      (integrable_unitMollifier_mul_lipschitz hφ p₂)]
    refine integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [hsub]
  let B : ℝ := (1 / 2 : ℝ) * |p₁.1 - p₂.1| + (L : ℝ) * ‖p₁.2 - p₂.2‖
  have hbound : ∀ z : E,
      ‖unitMollifier z *
          (φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z))‖ ≤
        unitMollifier z * B := fun z ↦ by
    rw [norm_mul, Real.norm_of_nonneg (unitMollifier_nonneg z)]
    by_cases hz : 1 ≤ ‖z‖
    · rw [unitMollifier_eq_zero_of_one_le hz, zero_mul, zero_mul]
    · push Not at hz
      have hlip :
          ‖φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z)‖ ≤ B := by
        have h1 := hφ.dist_le_mul (p₁.2 - (graphScale L * p₁.1) • z)
          (p₂.2 - (graphScale L * p₂.1) • z)
        rw [Real.dist_eq, dist_eq_norm] at h1
        have hdiff : (p₁.2 - (graphScale L * p₁.1) • z) - (p₂.2 - (graphScale L * p₂.1) • z) =
            (p₁.2 - p₂.2) - (graphScale L * (p₁.1 - p₂.1)) • z := by
          rw [mul_sub, sub_smul]; abel
        have hnorm : ‖(p₁.2 - (graphScale L * p₁.1) • z) - (p₂.2 - (graphScale L * p₂.1) • z)‖ ≤
            ‖p₁.2 - p₂.2‖ + graphScale L * |p₁.1 - p₂.1| := by
          rw [hdiff]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (graphScale_pos L)]
          exact mul_le_of_le_one_right (mul_nonneg (graphScale_pos L).le (abs_nonneg _)) hz.le
        have h2 : (L : ℝ) * (‖p₁.2 - p₂.2‖ + graphScale L * |p₁.1 - p₂.1|) ≤ B := by
          have h3 : (L : ℝ) * (graphScale L * |p₁.1 - p₂.1|) =
              (graphScale L * (L : ℝ)) * |p₁.1 - p₂.1| := by ring
          have h4 : (graphScale L * (L : ℝ)) * |p₁.1 - p₂.1| ≤ (1 / 2 : ℝ) * |p₁.1 - p₂.1| :=
            mul_le_mul_of_nonneg_right (graphScale_mul_le_half L) (abs_nonneg _)
          dsimp only [B]; linarith
        have h12 := h1.trans ((mul_le_mul_of_nonneg_left hnorm L.coe_nonneg).trans h2)
        simpa [Real.norm_eq_abs] using h12
      exact mul_le_mul_of_nonneg_left hlip (unitMollifier_nonneg z)
  have hint_rhs : Integrable (fun z : E ↦ unitMollifier z * B) :=
    (unitMollifierBump (E := E)).integrable_normed.mul_const B
  calc |∫ z : E, unitMollifier z *
          (φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z))|
      = ‖∫ z : E, unitMollifier z *
          (φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : E, ‖unitMollifier z *
          (φ (p₁.2 - (graphScale L * p₁.1) • z) - φ (p₂.2 - (graphScale L * p₂.1) • z))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, unitMollifier z * B :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_rhs (.of_forall hbound)
    _ = B := by rw [integral_mul_const, integral_unitMollifier, one_mul]

/-- Change-of-variables rewrite `Φ̃(s, y) = ∫_E K(s, y - w) φ(w) dw` for `s > 0`. -/
private theorem smoothGraph_eq_kernel_integral (L : ℝ≥0) (φ : E → ℝ) {s : ℝ} (hs : 0 < s)
    (y : E) :
    smoothGraph L φ (s, y) = ∫ w : E, epigraphKernel L (s, y - w) * φ w := by
  let r : ℝ := graphScale L * s
  have hr : 0 < r := mul_pos (graphScale_pos L) hs
  have hrn : r ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hr.ne'
  symm
  calc ∫ w : E, epigraphKernel L (s, y - w) * φ w
      = ∫ w : E, (r ^ Module.finrank ℝ E)⁻¹ * (unitMollifier (r⁻¹ • (y - w)) * φ w) := by
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          simp only [epigraphKernel, r]; ring
    _ = (r ^ Module.finrank ℝ E)⁻¹ * ∫ w : E, unitMollifier (r⁻¹ • (y - w)) * φ w :=
          integral_const_mul _ _
    _ = (r ^ Module.finrank ℝ E)⁻¹ * ∫ u : E, unitMollifier (r⁻¹ • u) * φ (y - u) := by
          congr 1
          simpa only [sub_sub_cancel] using
            (integral_sub_left_eq_self (fun u : E ↦ unitMollifier (r⁻¹ • u) * φ (y - u)) volume y)
    _ = (r ^ Module.finrank ℝ E)⁻¹ *
          ((r ^ Module.finrank ℝ E) • ∫ z : E, unitMollifier z * φ (y - r • z)) := by
          congr 1
          simpa only [smul_inv_smul₀ hr.ne'] using
            (Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
              (f := fun z : E ↦ unitMollifier z * φ (y - r • z)) hr.le)
    _ = smoothGraph L φ (s, y) := by
          rw [smul_eq_mul, inv_mul_cancel_left₀ hrn]; rfl

private theorem integral_epigraphKernel (L : ℝ≥0) {s : ℝ} (hs : 0 < s) (y : E) :
    ∫ w : E, epigraphKernel L (s, y - w) = 1 := by
  have h := smoothGraph_eq_kernel_integral L (fun _ ↦ (1 : ℝ)) hs y
  rw [smoothGraph] at h
  simpa only [mul_one, integral_unitMollifier] using h.symm

private theorem epigraphKernel_eq_zero_of_lt {L : ℝ≥0} {s : ℝ} (hs : 0 < s) {u : E}
    (hu : graphScale L * s ≤ ‖u‖) : epigraphKernel L (s, u) = 0 := by
  have hr : 0 < graphScale L * s := mul_pos (graphScale_pos L) hs
  have h1 : 1 ≤ ‖(graphScale L * s)⁻¹ • u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), le_inv_mul_iff₀ hr, mul_one]
    exact hu
  simp only [epigraphKernel, unitMollifier_eq_zero_of_one_le h1, mul_zero]

private theorem contDiffAt_epigraphKernel (L : ℝ≥0) {p : ℝ × E} (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (epigraphKernel L) p := by
  have hr : graphScale L * p.1 ≠ 0 := (mul_pos (graphScale_pos L) hp).ne'
  have hscale : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ graphScale L * q.1) p :=
    contDiffAt_const.mul contDiffAt_fst
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × E ↦ ((graphScale L * q.1) ^ Module.finrank ℝ E)⁻¹) p :=
    (hscale.pow (Module.finrank ℝ E)).inv (pow_ne_zero _ hr)
  have harg : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × E ↦ (graphScale L * q.1)⁻¹ • q.2) p :=
    (hscale.inv hr).smul contDiffAt_snd
  exact hpow.mul ((contDiff_unitMollifier.contDiffAt).comp p harg)

private theorem contDiffOn_epigraphKernel (L : ℝ≥0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (epigraphKernel L) {p : ℝ × E | 0 < p.1} := fun _ hp ↦
  (contDiffAt_epigraphKernel L hp).contDiffWithinAt

/-- Homogeneity `K(r s, r u) = r^{-n} K(s, u)` for `r > 0`. -/
private theorem epigraphKernel_smul (L : ℝ≥0) {r : ℝ} (hr : 0 < r) (p : ℝ × E) :
    epigraphKernel L (r • p) = (r ^ Module.finrank ℝ E)⁻¹ * epigraphKernel L p := by
  simp only [epigraphKernel, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 : graphScale L * (r * p.1) = r * (graphScale L * p.1) := by ring
  rw [h1, mul_pow, mul_inv, mul_inv, mul_smul, smul_comm r⁻¹, inv_smul_smul₀ hr.ne']
  ring

/-- Homogeneity of the first Fréchet derivative of `K`. -/
private theorem fderiv_epigraphKernel_smul (L : ℝ≥0) {r : ℝ} (hr : 0 < r)
    {p : ℝ × E} (hp : 0 < p.1) :
    fderiv ℝ (epigraphKernel L) (r • p) =
      (r ^ (Module.finrank ℝ E + 1))⁻¹ • fderiv ℝ (epigraphKernel L) p := by
  have hdiff : DifferentiableAt ℝ (epigraphKernel L) (r • p) :=
    (contDiffAt_epigraphKernel L (mul_pos hr hp)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun q : ℝ × E ↦ epigraphKernel L (r • q))
      ((fderiv ℝ (epigraphKernel L) (r • p)).comp (r • ContinuousLinearMap.id ℝ (ℝ × E))) p :=
    hdiff.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul r)
  have hR : HasFDerivAt (fun q : ℝ × E ↦ (r ^ Module.finrank ℝ E)⁻¹ * epigraphKernel L q)
      ((r ^ Module.finrank ℝ E)⁻¹ • fderiv ℝ (epigraphKernel L) p) p := by
    have hsm := ((contDiffAt_epigraphKernel L hp).differentiableAt (by simp)).hasFDerivAt.const_smul
      (r ^ Module.finrank ℝ E)⁻¹
    exact hsm
  have heq : (fun q : ℝ × E ↦ epigraphKernel L (r • q)) =
      fun q : ℝ × E ↦ (r ^ Module.finrank ℝ E)⁻¹ * epigraphKernel L q :=
    funext fun q ↦ epigraphKernel_smul L hr q
  rw [heq] at hL
  have huniq := hL.unique hR
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : (ℝ × E) →L[ℝ] ℝ ↦ T v) huniq
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hv ⊢
  rw [pow_succ, mul_inv]
  have hinv := congrArg (fun t : ℝ ↦ r⁻¹ * t) hv
  rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hinv
  linarith

/-- Homogeneity of the second Fréchet derivative of `K`. -/
private theorem fderiv_fderiv_epigraphKernel_smul (L : ℝ≥0) {r : ℝ} (hr : 0 < r)
    {p : ℝ × E} (hp : 0 < p.1) :
    fderiv ℝ (fderiv ℝ (epigraphKernel L)) (r • p) =
      (r ^ (Module.finrank ℝ E + 2))⁻¹ • fderiv ℝ (fderiv ℝ (epigraphKernel L)) p := by
  have hopen : IsOpen {q : ℝ × E | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ (epigraphKernel L)) {q : ℝ × E | 0 < q.1} := by
    have h2 : ContDiffOn ℝ 2 (epigraphKernel L) {q : ℝ × E | 0 < q.1} :=
      (contDiffOn_epigraphKernel L).of_le (by simp)
    exact h2.fderiv_of_isOpen hopen (by norm_num)
  have hdiff_rp : DifferentiableAt ℝ (fderiv ℝ (epigraphKernel L)) (r • p) :=
    (hC1.contDiffAt (hopen.mem_nhds (mul_pos hr hp))).differentiableAt (by simp)
  have hdiff_p : DifferentiableAt ℝ (fderiv ℝ (epigraphKernel L)) p :=
    (hC1.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun q : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (r • q))
      ((fderiv ℝ (fderiv ℝ (epigraphKernel L)) (r • p)).comp
        (r • ContinuousLinearMap.id ℝ (ℝ × E))) p :=
    hdiff_rp.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul r)
  have hR : HasFDerivAt
      (fun q : ℝ × E ↦ (r ^ (Module.finrank ℝ E + 1))⁻¹ • fderiv ℝ (epigraphKernel L) q)
      ((r ^ (Module.finrank ℝ E + 1))⁻¹ • fderiv ℝ (fderiv ℝ (epigraphKernel L)) p) p := by
    exact hdiff_p.hasFDerivAt.const_smul (r ^ (Module.finrank ℝ E + 1))⁻¹
  have hev : (fun q : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (r • q)) =ᶠ[𝓝 p]
      fun q : ℝ × E ↦ (r ^ (Module.finrank ℝ E + 1))⁻¹ • fderiv ℝ (epigraphKernel L) q := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact fderiv_epigraphKernel_smul L hr hq
  have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  apply ContinuousLinearMap.ext; intro v
  apply ContinuousLinearMap.ext; intro w
  have hv := congrArg (fun T : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ ↦ T v w) huniq
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hv ⊢
  rw [pow_succ, mul_inv]
  have hinv := congrArg (fun t : ℝ ↦ r⁻¹ * t) hv
  rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hinv
  linarith

private theorem fderiv_fderiv_epigraphKernel_eq_zero_of_gt {L : ℝ≥0} {s : ℝ} (hs : 0 < s)
    {u : E} (hu : graphScale L * s < ‖u‖) :
    fderiv ℝ (fderiv ℝ (epigraphKernel L)) (s, u) = 0 := by
  have hopen : IsOpen {q : ℝ × E | 0 < q.1 ∧ graphScale L * q.1 < ‖q.2‖} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd.norm)
  have hzero : ∀ q ∈ {q : ℝ × E | 0 < q.1 ∧ graphScale L * q.1 < ‖q.2‖},
      epigraphKernel L q = 0 := fun q hq ↦ epigraphKernel_eq_zero_of_lt hq.1 hq.2.le
  have hfderiv0 : ∀ q ∈ {q : ℝ × E | 0 < q.1 ∧ graphScale L * q.1 < ‖q.2‖},
      fderiv ℝ (epigraphKernel L) q = 0 := fun q hq ↦ by
    have hev : epigraphKernel L =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hq) hzero
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hev2 : fderiv ℝ (epigraphKernel L) =ᶠ[𝓝 (s, u)] fun _ ↦ (0 : (ℝ × E) →L[ℝ] ℝ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hs, hu⟩) hfderiv0
  rw [hev2.fderiv_eq, fderiv_const_apply]

private theorem fderiv_epigraphKernel_sub (L : ℝ≥0) (p : ℝ × E) (w : E) :
    fderiv ℝ (fun q : ℝ × E ↦ epigraphKernel L (q.1, q.2 - w)) p =
      fderiv ℝ (epigraphKernel L) (p.1, p.2 - w) := by
  have hfun : (fun q : ℝ × E ↦ epigraphKernel L (q.1, q.2 - w)) =
      fun q : ℝ × E ↦ epigraphKernel L (q - (0, w)) := by
    funext q; congr 1; apply Prod.ext <;> simp
  rw [hfun, fderiv_comp_sub]
  congr 1; apply Prod.ext <;> simp

private theorem fderiv_fderiv_epigraphKernel_sub (L : ℝ≥0) (p : ℝ × E) (w : E) :
    fderiv ℝ (fun q : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (q.1, q.2 - w)) p =
      fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p.1, p.2 - w) := by
  have hfun : (fun q : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (q.1, q.2 - w)) =
      fun q : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (q - (0, w)) := by
    funext q; congr 1; apply Prod.ext <;> simp
  rw [hfun, fderiv_comp_sub]
  congr 1; apply Prod.ext <;> simp

/-- First Fréchet derivative of `Φ̃` on `{p | 0 < p.1}` via differentiation under the integral. -/
private theorem hasFDerivAt_smoothGraph_sub_const {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {p₀ : ℝ × E} (hp₀ : 0 < p₀.1) (c : ℝ) :
    HasFDerivAt (smoothGraph L φ)
      (∫ w : E, (φ w - c) • fderiv ℝ (epigraphKernel L) (p₀.1, p₀.2 - w)) p₀ := by
  let r : ℝ := min (p₀.1 / 2) 1
  have hr : 0 < r := lt_min (half_pos hp₀) zero_lt_one
  let u : Set (ℝ × E) := ball p₀ r
  let R : ℝ := graphScale L * (p₀.1 + r) + r + 1
  have hR : 0 < R := by have := graphScale_pos L; positivity
  let k : Set E := closedBall p₀.2 R
  have hu_sub : ∀ q ∈ u, 0 < q.1 := fun q hq ↦ by
    have hd : dist q.1 p₀.1 < r :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
    rw [Real.dist_eq] at hd
    have hr1 : r ≤ p₀.1 / 2 := min_le_left _ _
    linarith [(abs_lt.mp hd).1]
  have hsupp : ∀ q ∈ u, ∀ w : E, w ∉ k → epigraphKernel L (q.1, q.2 - w) = 0 := fun q hq w hw ↦ by
    have hq1 : q.1 < p₀.1 + r := by
      have hd : dist q.1 p₀.1 < r :=
        (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hq2 : ‖q.2 - p₀.2‖ < r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
    have hwR : R < ‖w - p₀.2‖ := by
      simpa only [k, mem_closedBall, dist_eq_norm, not_le] using hw
    have hdist : graphScale L * q.1 ≤ ‖q.2 - w‖ := by
      have htri : ‖w - p₀.2‖ ≤ ‖q.2 - p₀.2‖ + ‖q.2 - w‖ := by
        have h := norm_sub_le (w - q.2) (p₀.2 - q.2)
        rw [sub_sub_sub_cancel_right, norm_sub_rev w q.2, norm_sub_rev p₀.2 q.2] at h
        linarith
      have hscale_le : graphScale L * q.1 ≤ graphScale L * (p₀.1 + r) :=
        mul_le_mul_of_nonneg_left hq1.le (graphScale_pos L).le
      linarith
    exact epigraphKernel_eq_zero_of_lt (hu_sub q hq) hdist
  have hsupp_fderiv : ∀ w : E, w ∉ k → fderiv ℝ (epigraphKernel L) (p₀.1, p₀.2 - w) = 0 := by
    intro w hw
    have hev : (fun q : ℝ × E ↦ epigraphKernel L (q.1, q.2 - w)) =ᶠ[𝓝 p₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
        fun q hq ↦ hsupp q hq w hw
    rw [← fderiv_epigraphKernel_sub L p₀ w, hev.fderiv_eq, fderiv_const_apply]
  let F : (ℝ × E) → E → ℝ := fun q w ↦ (φ w - c) * epigraphKernel L (q.1, q.2 - w)
  have hopen : IsOpen {q : ℝ × E | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hC1 : ContDiffOn ℝ 1 (epigraphKernel L) {q : ℝ × E | 0 < q.1} :=
    (contDiffOn_epigraphKernel L).of_le (by simp)
  have hF_eq : ∀ q ∈ u, smoothGraph L φ q = c + ∫ w in k, F q w := fun q hq ↦ by
    have h1 := smoothGraph_eq_kernel_integral L φ (hu_sub q hq) q.2
    have h2 := integral_epigraphKernel L (hu_sub q hq) q.2
    have hsub : smoothGraph L φ q - c = ∫ w : E, F q w := by
      rw [h1, show c = ∫ w : E, c * epigraphKernel L (q.1, q.2 - w) by
        rw [integral_const_mul, h2, mul_one]]
      have hcont_k : Continuous (fun w : E ↦ epigraphKernel L (q.1, q.2 - w)) :=
        continuousOn_univ.mp <|
          (contDiffOn_epigraphKernel L).continuousOn.comp
            (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
            fun _ _ ↦ hu_sub q hq
      have hint1 : Integrable (fun w : E ↦ epigraphKernel L (q.1, q.2 - w) * φ w) := by
        refine (hcont_k.mul hφ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀.2 R)
            (fun w hw ↦ ?_))
        by_contra hwk; exact hw (by simp [hsupp q hq w hwk])
      have hint2 : Integrable (fun w : E ↦ c * epigraphKernel L (q.1, q.2 - w)) := by
        refine (continuous_const.mul hcont_k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀.2 R)
            (fun w hw ↦ ?_))
        by_contra hwk; exact hw (by simp [hsupp q hq w hwk])
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun w ↦ by dsimp only [F]; ring)
    have hset : ∫ w in k, F q w = ∫ w : E, F q w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        simp only [F, hsupp q hq w hw, mul_zero]
    linarith
  have hF1 : ContinuousOn F.uncurry (u ×ˢ k) := by
    refine ((hφ.continuous.sub continuous_const).comp continuous_snd).continuousOn.mul ?_
    exact (contDiffOn_epigraphKernel L).continuousOn.comp
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_snd.comp continuous_fst).continuousOn.sub continuous_snd.continuousOn))
      fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hu_sub q hq
  have hF2 : ∀ w ∈ k, DifferentiableOn ℝ (fun q ↦ F q w) u := fun w _ q hq ↦ by
    have hd : DifferentiableAt ℝ (fun y : ℝ × E ↦ epigraphKernel L (y.1, y.2 - w)) q := by
      change DifferentiableAt ℝ (epigraphKernel L ∘ fun y : ℝ × E ↦ (y.1, y.2 - w)) q
      exact ((contDiffAt_epigraphKernel L (p := (q.1, q.2 - w)) (hu_sub q hq)).differentiableAt
          (by simp)).comp q
        (differentiableAt_fst.prodMk (differentiableAt_snd.sub (differentiableAt_const w)))
    exact (hd.const_mul (φ w - c)).differentiableWithinAt
  have hFderiv_eq : ∀ q ∈ u, ∀ w : E,
      fderiv ℝ (fun y ↦ F y w) q = (φ w - c) • fderiv ℝ (epigraphKernel L) (q.1, q.2 - w) :=
    fun q hq w ↦ by
      have hd : DifferentiableAt ℝ (fun y : ℝ × E ↦ epigraphKernel L (y.1, y.2 - w)) q := by
        change DifferentiableAt ℝ (epigraphKernel L ∘ fun y : ℝ × E ↦ (y.1, y.2 - w)) q
        exact ((contDiffAt_epigraphKernel L (p := (q.1, q.2 - w)) (hu_sub q hq)).differentiableAt
            (by simp)).comp q
          (differentiableAt_fst.prodMk (differentiableAt_snd.sub (differentiableAt_const w)))
      have hfd := (hd.hasFDerivAt.const_smul (φ w - c)).fderiv
      rw [← fderiv_epigraphKernel_sub L q w]
      exact hfd
  have hF3 : ContinuousOn (fun x : (ℝ × E) × E ↦ fderiv ℝ (fun y ↦ F y x.2) x.1) (u ×ˢ k) := by
    have hcont_fd : ContinuousOn (fderiv ℝ (epigraphKernel L)) {q : ℝ × E | 0 < q.1} :=
      hC1.continuousOn_fderiv_of_isOpen hopen le_rfl
    have hcont_rhs : ContinuousOn
        (fun x : (ℝ × E) × E ↦
          (φ x.2 - c) • fderiv ℝ (epigraphKernel L) (x.1.1, x.1.2 - x.2)) (u ×ˢ k) := by
      refine ((hφ.continuous.sub continuous_const).comp continuous_snd).continuousOn.smul ?_
      exact hcont_fd.comp
        ((continuous_fst.comp continuous_fst).continuousOn.prodMk
          ((continuous_snd.comp continuous_fst).continuousOn.sub continuous_snd.continuousOn))
        fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hu_sub q hq
    exact hcont_rhs.congr fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hFderiv_eq q hq w
  have hmain := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (isOpen_ball.mem_nhds (mem_ball_self hr)) (isCompact_closedBall p₀.2 R) measurableSet_closedBall
    measure_closedBall_lt_top.ne Subset.rfl hF1 hF2 hF3
  have hev_eq : smoothGraph L φ =ᶠ[𝓝 p₀] fun q ↦ c + ∫ w in k, F q w :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hF_eq
  have hderiv_set :
      ∫ w in k, fderiv ℝ (fun y ↦ F y w) p₀ =
        ∫ w : E, (φ w - c) • fderiv ℝ (epigraphKernel L) (p₀.1, p₀.2 - w) := by
    rw [setIntegral_congr_fun measurableSet_closedBall fun w _ ↦ hFderiv_eq p₀ (mem_ball_self hr) w]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp [hsupp_fderiv w hw]
  rw [← hderiv_set]
  exact ((hasFDerivAt_const c p₀).add hmain).congr_of_eventuallyEq hev_eq |> fun h ↦ by
    simpa only [zero_add] using h

/-- Second Fréchet derivative of `Φ̃` on `{p | 0 < p.1}` with constant-subtraction identity. -/
private theorem hasFDerivAt_fderiv_smoothGraph_sub_const {L : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith L φ) {p₀ : ℝ × E} (hp₀ : 0 < p₀.1) (c : ℝ) :
    HasFDerivAt (fderiv ℝ (smoothGraph L φ))
      (∫ w : E, (φ w - c) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p₀.1, p₀.2 - w)) p₀ := by
  let r : ℝ := min (p₀.1 / 2) 1
  have hr : 0 < r := lt_min (half_pos hp₀) zero_lt_one
  let u : Set (ℝ × E) := ball p₀ r
  let R : ℝ := graphScale L * (p₀.1 + r) + r + 1
  let k : Set E := closedBall p₀.2 R
  have hu_sub : ∀ q ∈ u, 0 < q.1 := fun q hq ↦ by
    have hd : dist q.1 p₀.1 < r :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
    rw [Real.dist_eq] at hd
    have hr1 : r ≤ p₀.1 / 2 := min_le_left _ _
    linarith [(abs_lt.mp hd).1]
  have hsupp_gt : ∀ q ∈ u, ∀ w : E, w ∉ k → graphScale L * q.1 < ‖q.2 - w‖ := fun q hq w hw ↦ by
    have hq1 : q.1 < p₀.1 + r := by
      have hd : dist q.1 p₀.1 < r :=
        (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have hq2 : ‖q.2 - p₀.2‖ < r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using mem_ball.mp hq)
    have hwR : R < ‖w - p₀.2‖ := by
      simpa only [k, mem_closedBall, dist_eq_norm, not_le] using hw
    have htri : ‖w - p₀.2‖ ≤ ‖q.2 - p₀.2‖ + ‖q.2 - w‖ := by
      have h := norm_sub_le (w - q.2) (p₀.2 - q.2)
      rw [sub_sub_sub_cancel_right, norm_sub_rev w q.2, norm_sub_rev p₀.2 q.2] at h
      linarith
    have hscale_le : graphScale L * q.1 ≤ graphScale L * (p₀.1 + r) :=
      mul_le_mul_of_nonneg_left hq1.le (graphScale_pos L).le
    linarith
  have hopen_pos : IsOpen {q : ℝ × E | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hsupp_fd1 : ∀ q ∈ u, ∀ w : E, w ∉ k →
      fderiv ℝ (epigraphKernel L) (q.1, q.2 - w) = 0 := fun q hq w hw ↦ by
    have hopen' : IsOpen {z : ℝ × E | 0 < z.1 ∧ graphScale L * z.1 < ‖z.2‖} :=
      hopen_pos.inter (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd.norm)
    have hev : epigraphKernel L =ᶠ[𝓝 (q.1, q.2 - w)] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen'.mem_nhds ⟨hu_sub q hq, hsupp_gt q hq w hw⟩) fun z hz ↦
        epigraphKernel_eq_zero_of_lt hz.1 hz.2.le
    rw [hev.fderiv_eq, fderiv_const_apply]
  let G : (ℝ × E) → E → ((ℝ × E) →L[ℝ] ℝ) :=
    fun q w ↦ (φ w - c) • fderiv ℝ (epigraphKernel L) (q.1, q.2 - w)
  have hG_eq : ∀ q ∈ u, fderiv ℝ (smoothGraph L φ) q = ∫ w in k, G q w := fun q hq ↦ by
    rw [(hasFDerivAt_smoothGraph_sub_const hφ (hu_sub q hq) c).fderiv]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp only [hsupp_fd1 q hq w hw, smul_zero]).symm
  have hC2 : ContDiffOn ℝ 2 (epigraphKernel L) {q : ℝ × E | 0 < q.1} :=
    (contDiffOn_epigraphKernel L).of_le (by simp)
  have hC1_fd : ContDiffOn ℝ 1 (fderiv ℝ (epigraphKernel L)) {q : ℝ × E | 0 < q.1} :=
    hC2.fderiv_of_isOpen hopen_pos (by norm_num)
  have hG1 : ContinuousOn G.uncurry (u ×ˢ k) := by
    refine ((hφ.continuous.sub continuous_const).comp continuous_snd).continuousOn.smul ?_
    exact (hC1_fd.continuousOn).comp
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_snd.comp continuous_fst).continuousOn.sub continuous_snd.continuousOn))
      fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hu_sub q hq
  have hG2 : ∀ w ∈ k, DifferentiableOn ℝ (fun q ↦ G q w) u := fun w _ q hq ↦ by
    have hd : DifferentiableAt ℝ (fun y : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (y.1, y.2 - w)) q :=
      ((hC1_fd.contDiffAt (x := (q.1, q.2 - w)) (hopen_pos.mem_nhds (hu_sub q hq))).differentiableAt
          (by simp)).comp q
        (differentiableAt_fst.prodMk (differentiableAt_snd.sub (differentiableAt_const w)))
    exact (hd.const_smul (φ w - c)).differentiableWithinAt
  have hGderiv_eq : ∀ q ∈ u, ∀ w : E,
      fderiv ℝ (fun y ↦ G y w) q =
        (φ w - c) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (q.1, q.2 - w) := fun q hq w ↦ by
    have hd : DifferentiableAt ℝ (fun y : ℝ × E ↦ fderiv ℝ (epigraphKernel L) (y.1, y.2 - w)) q :=
      ((hC1_fd.contDiffAt (x := (q.1, q.2 - w)) (hopen_pos.mem_nhds (hu_sub q hq))).differentiableAt
          (by simp)).comp q
        (differentiableAt_fst.prodMk (differentiableAt_snd.sub (differentiableAt_const w)))
    have hfd := (hd.hasFDerivAt.const_smul (φ w - c)).fderiv
    rw [← fderiv_fderiv_epigraphKernel_sub L q w]
    exact hfd
  have hG3 : ContinuousOn (fun x : (ℝ × E) × E ↦ fderiv ℝ (fun y ↦ G y x.2) x.1) (u ×ˢ k) := by
    have hcont_fd2 : ContinuousOn (fderiv ℝ (fderiv ℝ (epigraphKernel L))) {q : ℝ × E | 0 < q.1} :=
      hC1_fd.continuousOn_fderiv_of_isOpen hopen_pos le_rfl
    have hcont_rhs : ContinuousOn
        (fun x : (ℝ × E) × E ↦
          (φ x.2 - c) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (x.1.1, x.1.2 - x.2)) (u ×ˢ k) := by
      refine ((hφ.continuous.sub continuous_const).comp continuous_snd).continuousOn.smul ?_
      exact hcont_fd2.comp
        ((continuous_fst.comp continuous_fst).continuousOn.prodMk
          ((continuous_snd.comp continuous_fst).continuousOn.sub continuous_snd.continuousOn))
        fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hu_sub q hq
    exact hcont_rhs.congr fun ⟨q, w⟩ ⟨hq, _⟩ ↦ hGderiv_eq q hq w
  have hmain := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (isOpen_ball.mem_nhds (mem_ball_self hr)) (isCompact_closedBall p₀.2 R) measurableSet_closedBall
    measure_closedBall_lt_top.ne Subset.rfl hG1 hG2 hG3
  have hev_eq : fderiv ℝ (smoothGraph L φ) =ᶠ[𝓝 p₀] fun q ↦ ∫ w in k, G q w :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hG_eq
  have hderiv_set :
      ∫ w in k, fderiv ℝ (fun y ↦ G y w) p₀ =
        ∫ w : E, (φ w - c) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p₀.1, p₀.2 - w) := by
    rw [setIntegral_congr_fun measurableSet_closedBall fun w _ ↦ hGderiv_eq p₀ (mem_ball_self hr) w]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      simp [fderiv_fderiv_epigraphKernel_eq_zero_of_gt hp₀ (hsupp_gt p₀ (mem_ball_self hr) w hw)]
  rw [← hderiv_set]
  exact hmain.congr_of_eventuallyEq hev_eq

/-- Uniform first-derivative bounds on `Φ̃`: `|∂_s Φ̃| ≤ 1 / 2` and `‖D_y Φ̃(v)‖ ≤ L ‖v‖`. -/
private theorem abs_fderiv_smoothGraph_fst_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {p : ℝ × E} (hp : 0 < p.1) :
    |fderiv ℝ (smoothGraph L φ) p (1, 0)| ≤ 1 / 2 := by
  have hd : HasDerivAt (fun t : ℝ ↦ smoothGraph L φ (t, p.2))
      (fderiv ℝ (smoothGraph L φ) p (1, 0)) p.1 := by
    have hfd := hasFDerivAt_smoothGraph_sub_const hφ hp 0
    have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
    have hcomp := hfd.comp_hasDerivAt p.1 hline
    rw [hfd.fderiv]
    exact hcomp
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun t : ℝ ↦ smoothGraph L φ (t, p.2)) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      simpa only [sub_self, norm_zero, mul_zero, add_zero, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat] using abs_smoothGraph_sub_smoothGraph_le hφ (t₁, p.2) (t₂, p.2)
  have hbound := norm_deriv_le_of_lipschitz hlip (x₀ := p.1)
  rw [hd.deriv, Real.norm_eq_abs] at hbound
  simpa using hbound

private theorem norm_fderiv_smoothGraph_snd_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {p : ℝ × E} (hp : 0 < p.1) (v : E) :
    |fderiv ℝ (smoothGraph L φ) p (0, v)| ≤ (L : ℝ) * ‖v‖ := by
  have hd : HasFDerivAt (fun y : E ↦ smoothGraph L φ (p.1, y))
      ((fderiv ℝ (smoothGraph L φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
    have hfd := hasFDerivAt_smoothGraph_sub_const hφ hp 0
    have hline : HasFDerivAt (fun y : E ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hfd.comp p.2 hline
    rw [hfd.fderiv]
    exact hcomp
  have hlip : LipschitzWith L (fun y : E ↦ smoothGraph L φ (p.1, y)) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      simpa only [sub_self, abs_zero, mul_zero, zero_add] using
        abs_smoothGraph_sub_smoothGraph_le hφ (p.1, y₁) (p.1, y₂)
  have hnorm : ‖(fderiv ℝ (smoothGraph L φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ (L : ℝ) := by
    simpa [hd.fderiv] using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := p.2)
  simpa [Real.norm_eq_abs] using
    (((fderiv ℝ (smoothGraph L φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))

/-- Scale-invariant second-derivative bound `s * ‖D² Φ̃(s, y)‖ ≤ C(L, E)` for all `s > 0`. -/
private theorem exists_mul_norm_fderiv_fderiv_smoothGraph_le (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : E → ℝ), LipschitzWith L φ → ∀ (p : ℝ × E), 0 < p.1 →
      p.1 * ‖fderiv ℝ (fderiv ℝ (smoothGraph L φ)) p‖ ≤ C := by
  have hopen_pos : IsOpen {q : ℝ × E | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hC2 : ContDiffOn ℝ 2 (epigraphKernel L) {q : ℝ × E | 0 < q.1} :=
    (contDiffOn_epigraphKernel L).of_le (by simp)
  have hC1_fd : ContDiffOn ℝ 1 (fderiv ℝ (epigraphKernel L)) {q : ℝ × E | 0 < q.1} :=
    hC2.fderiv_of_isOpen hopen_pos (by norm_num)
  have hcont2 : ContinuousOn (fun v : E ↦ ‖fderiv ℝ (fderiv ℝ (epigraphKernel L)) (1, v)‖)
      (closedBall (0 : E) (graphScale L)) := by
    refine ContinuousOn.norm ?_
    exact (hC1_fd.continuousOn_fderiv_of_isOpen hopen_pos le_rfl).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E) (graphScale L)).exists_bound_of_continuousOn hcont2
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  let V₁ : ℝ := volume.real (closedBall (0 : E) 1)
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  refine ⟨M' * (L : ℝ) * (graphScale L) ^ (Module.finrank ℝ E + 1) * V₁,
    by have := graphScale_pos L; positivity, fun φ hφ p hp ↦ ?_⟩
  rw [(hasFDerivAt_fderiv_smoothGraph_sub_const hφ hp (φ p.2)).fderiv]
  let B : Set E := closedBall p.2 (graphScale L * p.1)
  have hset :
      ∫ w : E, (φ w - φ p.2) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p.1, p.2 - w) =
        ∫ w in B, (φ w - φ p.2) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p.1, p.2 - w) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_).symm
    have hgt : graphScale L * p.1 < ‖p.2 - w‖ := by
      rw [norm_sub_rev]
      simpa only [B, mem_closedBall, dist_eq_norm, not_le] using hw
    simp [fderiv_fderiv_epigraphKernel_eq_zero_of_gt hp hgt]
  rw [hset]
  have hpt : ∀ w ∈ B,
      ‖(φ w - φ p.2) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p.1, p.2 - w)‖ ≤
        (L : ℝ) * (graphScale L * p.1) * ((p.1 ^ (Module.finrank ℝ E + 2))⁻¹ * M') := fun w hw ↦ by
    have hw_le : ‖w - p.2‖ ≤ graphScale L * p.1 := by
      simpa only [B, mem_closedBall, dist_eq_norm] using hw
    have hφ_le : |φ w - φ p.2| ≤ (L : ℝ) * (graphScale L * p.1) := by
      have h1 := hφ.dist_le_mul w p.2
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hw_le L.coe_nonneg)
    have harg : p.1⁻¹ • (p.2 - w) ∈ closedBall (0 : E) (graphScale L) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        norm_sub_rev, inv_mul_le_iff₀ hp]
      linarith
    have hM_bound : ‖fderiv ℝ (fderiv ℝ (epigraphKernel L)) (1, p.1⁻¹ • (p.2 - w))‖ ≤ M' := by
      have := hM _ harg
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    have hscale := fderiv_fderiv_epigraphKernel_smul L hp (p := (1, p.1⁻¹ • (p.2 - w))) zero_lt_one
    have hprod : p.1 • ((1 : ℝ), p.1⁻¹ • (p.2 - w)) = (p.1, p.2 - w) := by
      ext <;> simp [smul_smul, mul_inv_cancel₀ hp.ne']
    rw [hprod] at hscale
    rw [norm_smul, Real.norm_eq_abs, hscale, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le _))]
    exact mul_le_mul hφ_le (mul_le_mul_of_nonneg_left hM_bound (by positivity))
      (by positivity) (by have := graphScale_pos L; positivity)
  have hnorm_le :=
    norm_setIntegral_le_of_norm_le_const (measure_closedBall_lt_top (μ := volume)) hpt
  have hvol : volume.real B = (graphScale L * p.1) ^ Module.finrank ℝ E * V₁ := by
    have hr : 0 ≤ graphScale L * p.1 := mul_nonneg (graphScale_pos L).le hp.le
    rw [measureReal_def, Measure.addHaar_closedBall' volume p.2 hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _)]
    rfl
  rw [hvol] at hnorm_le
  have hcalc : p.1 * ((L : ℝ) * (graphScale L * p.1) * ((p.1 ^ (Module.finrank ℝ E + 2))⁻¹ * M') *
      ((graphScale L * p.1) ^ Module.finrank ℝ E * V₁)) =
      M' * (L : ℝ) * (graphScale L) ^ (Module.finrank ℝ E + 1) * V₁ := by
    have hpne : p.1 ≠ 0 := hp.ne'
    rw [mul_pow, pow_succ (graphScale L), pow_add p.1 _ 2]
    field_simp [hpne]
  calc p.1 * ‖∫ w in B, (φ w - φ p.2) • fderiv ℝ (fderiv ℝ (epigraphKernel L)) (p.1, p.2 - w)‖
      ≤ p.1 * ((L : ℝ) * (graphScale L * p.1) * ((p.1 ^ (Module.finrank ℝ E + 2))⁻¹ * M') *
          ((graphScale L * p.1) ^ Module.finrank ℝ E * V₁)) :=
        mul_le_mul_of_nonneg_left hnorm_le hp.le
    _ = M' * (L : ℝ) * (graphScale L) ^ (Module.finrank ℝ E + 1) * V₁ := hcalc

/-! ### Implicit Regularized Distance on `{x | x.fst < φ x.snd}` -/

private theorem exists_unique_epigraphDist {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    ∃! s : ℝ, 0 < s ∧ s = smoothGraph L φ (s, x.snd) - x.fst := by
  let g : ℝ → ℝ := fun s ↦ s - smoothGraph L φ (s, x.snd) + x.fst
  have hg_cont : Continuous g := by
    refine continuous_id.sub ?_ |>.add continuous_const
    refine LipschitzWith.continuous (K := (1 / 2 : ℝ≥0)) (LipschitzWith.of_dist_le_mul fun a b ↦ ?_)
    rw [Real.dist_eq, Real.dist_eq]
    simpa only [sub_self, norm_zero, mul_zero, add_zero, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using abs_smoothGraph_sub_smoothGraph_le hφ (a, x.snd) (b, x.snd)
  have hg0 : g 0 < 0 := by
    simp only [g, smoothGraph_zero, zero_sub]; linarith
  have hg_top : 0 ≤ g (2 * (φ x.snd - x.fst)) := by
    have hs : 0 ≤ 2 * (φ x.snd - x.fst) := by linarith
    have habs := abs_smoothGraph_sub_le hφ hs x.snd
    dsimp only [g]
    linarith [(abs_le.mp habs).2]
  have hmem : (0 : ℝ) ∈ Icc (g 0) (g (2 * (φ x.snd - x.fst))) := ⟨hg0.le, hg_top⟩
  obtain ⟨s, hsI, hgs⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * (φ x.snd - x.fst))
    hg_cont.continuousOn hmem
  have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 fun h0 ↦ by
    rw [← h0] at hgs; linarith
  refine ⟨s, ⟨hs_pos, by dsimp only [g] at hgs; linarith⟩, ?_⟩
  rintro s' ⟨_, hs'eq⟩
  have hdiff : |s' - s| ≤ (1 / 2 : ℝ) * |s' - s| := by
    have h1 : s' - s = smoothGraph L φ (s', x.snd) - smoothGraph L φ (s, x.snd) := by
      dsimp only [g] at hgs; linarith
    conv_lhs => rw [h1]
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      abs_smoothGraph_sub_smoothGraph_le hφ (s', x.snd) (s, x.snd)
  have h0 : |s' - s| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- Smooth regularized distance `δ(t, y)` below the graph `t = φ(y)`, extended by `0` elsewhere. -/
def epigraphDist (L : ℝ≥0) (φ : E → ℝ) (x : WithLp 2 (ℝ × E)) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 < s ∧ s = smoothGraph L φ (s, x.snd) - x.fst then h.choose else 0

theorem epigraphDist_spec {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    0 < epigraphDist L φ x ∧
      epigraphDist L φ x = smoothGraph L φ (epigraphDist L φ x, x.snd) - x.fst := by
  classical
  have hex : ∃ s : ℝ, 0 < s ∧ s = smoothGraph L φ (s, x.snd) - x.fst :=
    let ⟨s, hs, _⟩ := exists_unique_epigraphDist hφ hx; ⟨s, hs⟩
  have heq : epigraphDist L φ x = hex.choose := by
    simp [epigraphDist, hex]
  rw [heq]
  exact hex.choose_spec

theorem epigraphDist_pos {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    0 < epigraphDist L φ x :=
  (epigraphDist_spec hφ hx).1

/-- Two-sided comparability `(2 / 3) (φ y - t) ≤ δ(t, y) ≤ 2 (φ y - t)` on `{t < φ y}`. -/
theorem epigraphDist_bounds {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    (2 / 3 : ℝ) * (φ x.snd - x.fst) ≤ epigraphDist L φ x ∧
      epigraphDist L φ x ≤ 2 * (φ x.snd - x.fst) := by
  obtain ⟨hpos, heq⟩ := epigraphDist_spec hφ hx
  have habs := abs_le.mp (abs_smoothGraph_sub_le hφ hpos.le x.snd)
  constructor <;> linarith

/-- Global Lipschitz estimate for `epigraphDist` on the hypograph `{t < φ y}`. -/
theorem abs_epigraphDist_sub_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x₁ x₂ : WithLp 2 (ℝ × E)} (hx₁ : x₁.fst < φ x₁.snd) (hx₂ : x₂.fst < φ x₂.snd) :
    |epigraphDist L φ x₁ - epigraphDist L φ x₂| ≤
      2 * |x₁.fst - x₂.fst| + 2 * (L : ℝ) * ‖x₁.snd - x₂.snd‖ := by
  have h1 := (epigraphDist_spec hφ hx₁).2
  have h2 := (epigraphDist_spec hφ hx₂).2
  have hsub : epigraphDist L φ x₁ - epigraphDist L φ x₂ =
      (smoothGraph L φ (epigraphDist L φ x₁, x₁.snd) -
        smoothGraph L φ (epigraphDist L φ x₂, x₂.snd)) - (x₁.fst - x₂.fst) := by linarith
  have htri : |epigraphDist L φ x₁ - epigraphDist L φ x₂| ≤
      |smoothGraph L φ (epigraphDist L φ x₁, x₁.snd) -
        smoothGraph L φ (epigraphDist L φ x₂, x₂.snd)| + |x₁.fst - x₂.fst| := by
    rw [hsub]; exact abs_sub _ _
  have hlip := abs_smoothGraph_sub_smoothGraph_le hφ
    (epigraphDist L φ x₁, x₁.snd) (epigraphDist L φ x₂, x₂.snd)
  linarith

private theorem continuousAt_epigraphDist {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀.fst < φ x₀.snd) :
    ContinuousAt (epigraphDist L φ) x₀ := by
  have hfst_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hsnd_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hopen : IsOpen {x : WithLp 2 (ℝ × E) | x.fst < φ x.snd} :=
    isOpen_lt hfst_cont (hφ.continuous.comp hsnd_cont)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let C : ℝ := 2 + 2 * (L : ℝ)
  have hC : 0 < C := by positivity
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun x hx ↦ ?_⟩
  have hx_mem : x ∈ {y : WithLp 2 (ℝ × E) | y.fst < φ y.snd} :=
    hball (lt_of_lt_of_le hx (min_le_left _ _))
  have hlip := abs_epigraphDist_sub_le hφ hx_mem hx₀
  have hfst : |x.fst - x₀.fst| ≤ dist x x₀ := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    simpa only [WithLp.sub_fst] using (x - x₀).norm_fst_le
  have hsnd : ‖x.snd - x₀.snd‖ ≤ dist x x₀ := by
    rw [dist_eq_norm]
    simpa only [WithLp.sub_snd] using (x - x₀).norm_snd_le
  have hlt : dist x x₀ < ε / C := lt_of_lt_of_le hx (min_le_right _ _)
  rw [Real.dist_eq]
  have hle : |epigraphDist L φ x - epigraphDist L φ x₀| ≤ C * dist x x₀ := by
    dsimp only [C]; nlinarith [L.coe_nonneg]
  exact hle.trans_lt ((mul_lt_mul_of_pos_left hlt hC).trans_eq (mul_div_cancel₀ ε hC.ne'))

/-- Explicit first derivative `Dδ(x) : WithLp 2 (ℝ × E) →L[ℝ] ℝ` given `(s, y) = (δ(x), x.snd)`. -/
def epigraphDistDerivFormula (L : ℝ≥0) (φ : E → ℝ) (p : ℝ × E) :
    WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  (1 - fderiv ℝ (smoothGraph L φ) p (1, 0))⁻¹ •
    (((fderiv ℝ (smoothGraph L φ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp
        ((ContinuousLinearMap.snd ℝ ℝ E).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap) -
      (ContinuousLinearMap.fst ℝ ℝ E).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap)

theorem epigraphDistDerivFormula_apply (L : ℝ≥0) (φ : E → ℝ) (p : ℝ × E)
    (v : WithLp 2 (ℝ × E)) :
    epigraphDistDerivFormula L φ p v =
      (1 - fderiv ℝ (smoothGraph L φ) p (1, 0))⁻¹ *
        (fderiv ℝ (smoothGraph L φ) p (0, v.snd) - v.fst) := by
  simp [epigraphDistDerivFormula]

/-- First Fréchet differentiability of `epigraphDist` on `{x | x.fst < φ x.snd}` with explicit
derivative formula, proved via `HasFDerivAt.of_local_left_inverse`. -/
theorem hasFDerivAt_epigraphDist {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    HasFDerivAt (epigraphDist L φ)
      (epigraphDistDerivFormula L φ (epigraphDist L φ x, x.snd)) x := by
  let s₀ : ℝ := epigraphDist L φ x
  have hs₀ : 0 < s₀ := epigraphDist_pos hφ hx
  let H : ℝ × E → WithLp 2 (ℝ × E) := fun p ↦ WithLp.toLp 2 (smoothGraph L φ p - p.1, p.2)
  let G : WithLp 2 (ℝ × E) → ℝ × E := fun z ↦ (epigraphDist L φ z, z.snd)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let projSnd : WithLp 2 (ℝ × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ E).comp e.toContinuousLinearMap
  have hΦ : HasFDerivAt (smoothGraph L φ) (fderiv ℝ (smoothGraph L φ) (s₀, x.snd)) (s₀, x.snd) := by
    have h := hasFDerivAt_smoothGraph_sub_const hφ (p₀ := (s₀, x.snd)) hs₀ 0
    rw [h.fderiv]
    exact h
  have hH : HasFDerivAt H
      (e.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (smoothGraph L φ) (s₀, x.snd) - ContinuousLinearMap.fst ℝ ℝ E).prod
          (ContinuousLinearMap.snd ℝ ℝ E))) (s₀, x.snd) := by
    have h1 : HasFDerivAt (fun p : ℝ × E ↦ (smoothGraph L φ p - p.1, p.2))
        ((fderiv ℝ (smoothGraph L φ) (s₀, x.snd) - ContinuousLinearMap.fst ℝ ℝ E).prod
          (ContinuousLinearMap.snd ℝ ℝ E)) (s₀, x.snd) :=
      (hΦ.sub hasFDerivAt_fst).prodMk hasFDerivAt_snd
    exact e.symm.hasFDerivAt.comp (s₀, x.snd) h1
  let a : ℝ := fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (1, 0)
  have ha_le : |a| ≤ 1 / 2 := abs_fderiv_smoothGraph_fst_le hφ (p := (s₀, x.snd)) hs₀
  have h1a : 1 / 2 ≤ 1 - a := by linarith [(abs_le.mp ha_le).2]
  have h1a_ne : 1 - a ≠ 0 := by linarith
  let Lfwd : (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
    e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (smoothGraph L φ) (s₀, x.snd) - ContinuousLinearMap.fst ℝ ℝ E).prod
        (ContinuousLinearMap.snd ℝ ℝ E))
  let Linv : WithLp 2 (ℝ × E) →L[ℝ] (ℝ × E) :=
    (epigraphDistDerivFormula L φ (s₀, x.snd)).prod projSnd
  have hleft : Function.LeftInverse Linv Lfwd := fun ⟨r, w⟩ ↦ by
    apply Prod.ext
    · change (1 - a)⁻¹ *
        (fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (0, w) -
          (fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (r, w) - r)) = r
      have hsplit : fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (r, w) =
          r * a + fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (0, w) := by
        have hdecomp : (r, w) = r • ((1 : ℝ), (0 : E)) + (0, w) := by ext <;> simp
        rw [hdecomp, map_add, map_smul, smul_eq_mul]
      rw [hsplit]
      have hnum : fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (0, w) -
          (r * a + fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (0, w) - r) = (1 - a) * r := by ring
      rw [hnum, inv_mul_cancel_left₀ h1a_ne]
    · rfl
  have hright : Function.RightInverse Linv Lfwd := fun v ↦ by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change fderiv ℝ (smoothGraph L φ) (s₀, x.snd)
          (epigraphDistDerivFormula L φ (s₀, x.snd) v, v.snd) -
        epigraphDistDerivFormula L φ (s₀, x.snd) v = v.fst
      set t := epigraphDistDerivFormula L φ (s₀, x.snd) v
      have hdecomp : (t, v.snd) = t • ((1 : ℝ), (0 : E)) + (0, v.snd) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      have ht : (1 - a) * t = fderiv ℝ (smoothGraph L φ) (s₀, x.snd) (0, v.snd) - v.fst := by
        dsimp only [t, epigraphDistDerivFormula_apply]
        exact mul_inv_cancel_left₀ h1a_ne _
      linarith
    · rfl
  let f' : (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
    ContinuousLinearEquiv.ofContinuousLinearMap Lfwd Linv
      (ContinuousLinearMap.ext hright) (ContinuousLinearMap.ext hleft)
  have hfst_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hsnd_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hopen : IsOpen {z : WithLp 2 (ℝ × E) | z.fst < φ z.snd} :=
    isOpen_lt hfst_cont (hφ.continuous.comp hsnd_cont)
  have hGcont : ContinuousAt G x :=
    (continuousAt_epigraphDist hφ hx).prodMk hsnd_cont.continuousAt
  have hHG : ∀ᶠ z in 𝓝 x, H (G z) = z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change smoothGraph L φ (epigraphDist L φ z, z.snd) - epigraphDist L φ z = z.fst
      linarith [(epigraphDist_spec hφ hz).2]
    · rfl
  have hG_deriv : HasFDerivAt G (f'.symm : WithLp 2 (ℝ × E) →L[ℝ] (ℝ × E)) x :=
    hH.of_local_left_inverse hGcont hHG
  have hfst_G := hasFDerivAt_fst.comp x hG_deriv
  exact hfst_G

/-- Exact normal-component bounds `-2 ≤ (∇ δ(x)).fst ≤ -2 / 3` on `{x | x.fst < φ x.snd}`. -/
theorem gradient_epigraphDist_fst_bounds {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    (-2 : ℝ) ≤ (∇ (epigraphDist L φ) x).fst ∧ (∇ (epigraphDist L φ) x).fst ≤ -(2 / 3 : ℝ) := by
  let e0 : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)
  have hinner : (∇ (epigraphDist L φ) x).fst = ⟪∇ (epigraphDist L φ) x, e0⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp [e0]
  have hgrad : ⟪∇ (epigraphDist L φ) x, e0⟫_ℝ =
      epigraphDistDerivFormula L φ (epigraphDist L φ x, x.snd) e0 := by
    have h1 := congrArg (fun T : StrongDual ℝ (WithLp 2 (ℝ × E)) ↦ T e0)
      (toDual_gradient (f := epigraphDist L φ) (x := x))
    rw [InnerProductSpace.toDual_apply_apply, (hasFDerivAt_epigraphDist hφ hx).fderiv] at h1
    exact h1
  rw [hinner, hgrad, epigraphDistDerivFormula_apply]
  have h0 : fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) ((0 : ℝ), (0 : E)) = 0 :=
    map_zero _
  simp only [e0, WithLp.toLp_snd, WithLp.toLp_fst, h0, zero_sub, mul_neg, mul_one]
  set a := fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (1, 0)
  have ha := abs_le.mp
    (abs_fderiv_smoothGraph_fst_le hφ (p := (epigraphDist L φ x, x.snd)) (epigraphDist_pos hφ hx))
  have hlo : (1 / 2 : ℝ) ≤ 1 - a := by linarith
  have hhi : 1 - a ≤ 3 / 2 := by linarith
  constructor
  · have : (1 - a)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    linarith
  · have : (2 / 3 : ℝ) ≤ (1 - a)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by linarith)]; norm_num; linarith
    linarith

/-- Uniform gradient norm bound `‖∇ δ(x)‖ ≤ 2 + 2 L` on `{x | x.fst < φ x.snd}`. -/
theorem norm_gradient_epigraphDist_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    ‖∇ (epigraphDist L φ) x‖ ≤ 2 + 2 * (L : ℝ) := by
  rw [← (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).norm_map, toDual_gradient,
    (hasFDerivAt_epigraphDist hφ hx).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [epigraphDistDerivFormula_apply, Real.norm_eq_abs, abs_mul]
  set a := fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (1, 0)
  have ha := abs_le.mp
    (abs_fderiv_smoothGraph_fst_le hφ (p := (epigraphDist L φ x, x.snd)) (epigraphDist_pos hφ hx))
  have hinv_le : |(1 - a)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith)), inv_le_comm₀ (by linarith) zero_lt_two]
    linarith
  have hv_snd : |fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (0, v.snd)| ≤
      (L : ℝ) * ‖v‖ :=
    (norm_fderiv_smoothGraph_snd_le hφ (p := (epigraphDist L φ x, x.snd))
        (epigraphDist_pos hφ hx) v.snd).trans
      (mul_le_mul_of_nonneg_left v.norm_snd_le L.coe_nonneg)
  have hv_fst : |v.fst| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using v.norm_fst_le
  have hdiff : |fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (0, v.snd) - v.fst| ≤
      (1 + (L : ℝ)) * ‖v‖ := by
    calc |fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (0, v.snd) - v.fst|
        ≤ |fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (0, v.snd)| + |v.fst| :=
          abs_sub _ _
      _ ≤ (L : ℝ) * ‖v‖ + ‖v‖ := add_le_add hv_snd hv_fst
      _ = (1 + (L : ℝ)) * ‖v‖ := by ring
  calc |(1 - a)⁻¹| * |fderiv ℝ (smoothGraph L φ) (epigraphDist L φ x, x.snd) (0, v.snd) - v.fst|
      ≤ 2 * ((1 + (L : ℝ)) * ‖v‖) :=
        mul_le_mul hinv_le hdiff (abs_nonneg _) zero_le_two
    _ = (2 + 2 * (L : ℝ)) * ‖v‖ := by ring

/-- Differentiability of `∇ δ` and scale-invariant Hessian bound `δ(x) ‖D(∇ δ)(x)‖ ≤ C(L, E)`. -/
theorem exists_gradient_epigraphDist_fderiv_bound (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : E → ℝ), LipschitzWith L φ →
      ∀ x : WithLp 2 (ℝ × E), x.fst < φ x.snd →
        DifferentiableAt ℝ (∇ (epigraphDist L φ)) x ∧
        epigraphDist L φ x * ‖fderiv ℝ (∇ (epigraphDist L φ)) x‖ ≤ C := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_mul_norm_fderiv_fderiv_smoothGraph_le (E := E) L
  let Cg : ℝ := (2 + 2 * (L : ℝ)) + 1
  let K : ℝ := (4 * (1 + (L : ℝ)) + 2) * C₂ * Cg
  refine ⟨K, by positivity, fun φ hφ x hx ↦ ?_⟩
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let projFst : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ E).comp e.toContinuousLinearMap
  let projSnd : WithLp 2 (ℝ × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ E).comp e.toContinuousLinearMap
  let Φ' : (ℝ × E) → ((ℝ × E) →L[ℝ] ℝ) := fderiv ℝ (smoothGraph L φ)
  let inrSnd : WithLp 2 (ℝ × E) →L[ℝ] (ℝ × E) :=
    (ContinuousLinearMap.inr ℝ ℝ E).comp projSnd
  let compL : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (WithLp 2 (ℝ × E) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) (ℝ × E) ℝ).flip inrSnd
  let eval1 : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))
  have hcompL_norm : ‖compL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    have h1 : ‖inrSnd v‖ ≤ ‖v‖ := by
      change ‖((0 : ℝ), v.snd)‖ ≤ ‖v‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact v.norm_snd_le
    exact (T.le_opNorm (inrSnd v)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg T))
  have heval1_norm : ‖eval1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    rw [one_mul]
    have h1 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
    simpa [eval1, h1] using T.le_opNorm ((1 : ℝ), (0 : E))
  let p₀ : ℝ × E := (epigraphDist L φ x, x.snd)
  have hp₀ : 0 < p₀.1 := epigraphDist_pos hφ hx
  have hΦ'_diff : DifferentiableAt ℝ Φ' p₀ :=
    (hasFDerivAt_fderiv_smoothGraph_sub_const hφ hp₀ 0).differentiableAt
  let q : ℝ × E → ℝ := fun p ↦ 1 - eval1 (Φ' p)
  have hq_val : 1 / 2 ≤ q p₀ := by
    have ha := abs_le.mp (abs_fderiv_smoothGraph_fst_le hφ hp₀)
    change 1 / 2 ≤ 1 - fderiv ℝ (smoothGraph L φ) p₀ (1, 0)
    linarith
  have hq_ne : q p₀ ≠ 0 := by linarith
  have hq_inv : |q p₀|⁻¹ ≤ 2 := by
    rw [abs_of_pos (by linarith), inv_le_comm₀ (by linarith) zero_lt_two]; linarith
  have hq_diff : HasFDerivAt q (-(eval1.comp (fderiv ℝ Φ' p₀))) p₀ := by
    have h1 := (hasFDerivAt_const (1 : ℝ) p₀).sub (eval1.hasFDerivAt.comp p₀ hΦ'_diff.hasFDerivAt)
    rw [zero_sub] at h1
    exact h1
  have hqinv_diff : HasFDerivAt (fun p ↦ (q p)⁻¹)
      ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))) p₀ :=
    (hasDerivAt_inv hq_ne).comp_hasFDerivAt p₀ hq_diff
  let B : (ℝ × E) → (WithLp 2 (ℝ × E) →L[ℝ] ℝ) := fun p ↦ compL (Φ' p) - projFst
  have hB_diff : HasFDerivAt B (compL.comp (fderiv ℝ Φ' p₀)) p₀ := by
    have h1 := (compL.hasFDerivAt.comp p₀ hΦ'_diff.hasFDerivAt).sub (hasFDerivAt_const projFst p₀)
    rw [sub_zero] at h1
    exact h1
  have hA_diff : HasFDerivAt (fun p ↦ (q p)⁻¹ • B p)
      ((q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
        ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)) p₀ :=
    hqinv_diff.smul hB_diff
  have hA_eq : (fun p ↦ (q p)⁻¹ • B p) = epigraphDistDerivFormula L φ := by
    funext p; apply ContinuousLinearMap.ext; intro v; rfl
  rw [hA_eq] at hA_diff
  let g : WithLp 2 (ℝ × E) → (ℝ × E) := fun z ↦ (epigraphDist L φ z, z.snd)
  have hg_diff : HasFDerivAt g
      ((epigraphDistDerivFormula L φ p₀).prod projSnd) x :=
    (hasFDerivAt_epigraphDist hφ hx).prodMk projSnd.hasFDerivAt
  have hcomp_diff := hA_diff.comp x hg_diff
  have hfst_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hsnd_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ z.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)
  have hopen : IsOpen {z : WithLp 2 (ℝ × E) | z.fst < φ z.snd} :=
    isOpen_lt hfst_cont (hφ.continuous.comp hsnd_cont)
  have hev : fderiv ℝ (epigraphDist L φ) =ᶠ[𝓝 x] fun z ↦ epigraphDistDerivFormula L φ (g z) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact (hasFDerivAt_epigraphDist hφ hz).fderiv
  have hfd_diff := hcomp_diff.congr_of_eventuallyEq hev
  let toDualInv := (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm
  have hgrad_eq : ∇ (epigraphDist L φ) = fun z ↦ toDualInv (fderiv ℝ (epigraphDist L φ) z) := by
    funext z; rfl
  have hgrad_diff : HasFDerivAt (∇ (epigraphDist L φ))
      (toDualInv.toContinuousLinearMap.comp
        (((q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
          ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)).comp
          ((epigraphDistDerivFormula L φ p₀).prod projSnd))) x := by
    rw [hgrad_eq]
    exact toDualInv.toContinuousLinearMap.hasFDerivAt.comp x hfd_diff
  refine ⟨hgrad_diff.differentiableAt, ?_⟩
  rw [hgrad_diff.fderiv]
  have hBp0_norm : ‖B p₀‖ ≤ 1 + (L : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change |fderiv ℝ (smoothGraph L φ) p₀ (0, v.snd) - v.fst| ≤ (1 + (L : ℝ)) * ‖v‖
    have h1 := (norm_fderiv_smoothGraph_snd_le hφ hp₀ v.snd).trans
      (mul_le_mul_of_nonneg_left v.norm_snd_le L.coe_nonneg)
    have h2 : |v.fst| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using v.norm_fst_le
    calc |fderiv ℝ (smoothGraph L φ) p₀ (0, v.snd) - v.fst|
        ≤ |fderiv ℝ (smoothGraph L φ) p₀ (0, v.snd)| + |v.fst| := abs_sub _ _
      _ ≤ (L : ℝ) * ‖v‖ + ‖v‖ := add_le_add h1 h2
      _ = (1 + (L : ℝ)) * ‖v‖ := by ring
  have hA_norm : ‖(q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
        ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)‖ ≤
      (4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ := by
    have hterm1 : ‖(q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀))‖ ≤ 2 * ‖fderiv ℝ Φ' p₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |q p₀|⁻¹ * ‖compL.comp (fderiv ℝ Φ' p₀)‖
          ≤ 2 * (‖compL‖ * ‖fderiv ℝ Φ' p₀‖) :=
            mul_le_mul hq_inv (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_two
        _ ≤ 2 * (1 * ‖fderiv ℝ Φ' p₀‖) := by gcongr
        _ = 2 * ‖fderiv ℝ Φ' p₀‖ := by ring
    have hterm2 : ‖((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)‖ ≤
        4 * (1 + (L : ℝ)) * ‖fderiv ℝ Φ' p₀‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, norm_neg, Real.norm_eq_abs,
        abs_inv, abs_pow]
      have hq2 : (|q p₀| ^ 2)⁻¹ ≤ 4 := by
        rw [← inv_pow]
        have : |q p₀|⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hq_inv 2
        linarith
      have hev_le : ‖eval1.comp (fderiv ℝ Φ' p₀)‖ ≤ ‖fderiv ℝ Φ' p₀‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right heval1_norm (norm_nonneg _)).trans_eq (one_mul _))
      calc (|q p₀| ^ 2)⁻¹ * ‖eval1.comp (fderiv ℝ Φ' p₀)‖ * ‖B p₀‖
          ≤ 4 * ‖fderiv ℝ Φ' p₀‖ * (1 + (L : ℝ)) := by
            have h12 : (|q p₀| ^ 2)⁻¹ * ‖eval1.comp (fderiv ℝ Φ' p₀)‖ ≤ 4 * ‖fderiv ℝ Φ' p₀‖ :=
              mul_le_mul hq2 hev_le (norm_nonneg _) (by positivity)
            exact mul_le_mul h12 hBp0_norm (norm_nonneg _) (by positivity)
        _ = 4 * (1 + (L : ℝ)) * ‖fderiv ℝ Φ' p₀‖ := by ring
    calc _ ≤ ‖(q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀))‖ +
            ‖((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)‖ :=
          norm_add_le _ _
      _ ≤ 2 * ‖fderiv ℝ Φ' p₀‖ + 4 * (1 + (L : ℝ)) * ‖fderiv ℝ Φ' p₀‖ := add_le_add hterm1 hterm2
      _ = (4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ := by ring
  have hg_norm : ‖(epigraphDistDerivFormula L φ p₀).prod projSnd‖ ≤ Cg := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    have h1 : ‖epigraphDistDerivFormula L φ p₀ v‖ ≤ (2 + 2 * (L : ℝ)) * ‖v‖ := by
      have hfd : epigraphDistDerivFormula L φ p₀ = fderiv ℝ (epigraphDist L φ) x :=
        (hasFDerivAt_epigraphDist hφ hx).fderiv.symm
      rw [hfd]
      have hng := norm_gradient_epigraphDist_le hφ hx
      rw [← (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).norm_map, toDual_gradient] at hng
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hng (norm_nonneg v))
    have h2 : ‖projSnd v‖ ≤ ‖v‖ := v.norm_snd_le
    refine max_le ?_ ?_
    · exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Cg]; linarith) (norm_nonneg v))
    · exact h2.trans (by dsimp only [Cg]; nlinarith [norm_nonneg v, L.coe_nonneg])
  have htoDual_norm : ‖toDualInv.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      rw [one_mul]; exact (toDualInv.norm_map T).le
  have hfull :
      ‖toDualInv.toContinuousLinearMap.comp
          (((q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
            ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)).comp
            ((epigraphDistDerivFormula L φ p₀).prod projSnd))‖ ≤
        (4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ * Cg := by
    calc _ ≤ ‖toDualInv.toContinuousLinearMap‖ *
            ‖((q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
              ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)).comp
              ((epigraphDistDerivFormula L φ p₀).prod projSnd)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ((4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ * Cg) := by
          refine mul_le_mul htoDual_norm
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hA_norm hg_norm (norm_nonneg _) (by positivity)))
            (norm_nonneg _) zero_le_one
      _ = (4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ * Cg := one_mul _
  have hscale_C2 : p₀.1 * ‖fderiv ℝ Φ' p₀‖ ≤ C₂ := hC₂ φ hφ p₀ hp₀
  calc epigraphDist L φ x *
        ‖toDualInv.toContinuousLinearMap.comp
          (((q p₀)⁻¹ • (compL.comp (fderiv ℝ Φ' p₀)) +
            ((-(q p₀ ^ 2)⁻¹) • (-(eval1.comp (fderiv ℝ Φ' p₀)))).smulRight (B p₀)).comp
            ((epigraphDistDerivFormula L φ p₀).prod projSnd))‖
      ≤ p₀.1 * ((4 * (1 + (L : ℝ)) + 2) * ‖fderiv ℝ Φ' p₀‖ * Cg) :=
        mul_le_mul_of_nonneg_left hfull hp₀.le
    _ = (4 * (1 + (L : ℝ)) + 2) * (p₀.1 * ‖fderiv ℝ Φ' p₀‖) * Cg := by ring
    _ ≤ (4 * (1 + (L : ℝ)) + 2) * C₂ * Cg :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale_C2 (by positivity)) (by positivity)

/-! ### 1D Reflection Map and Change-of-Variables Control -/

/-- The Nitsche reflection map `T_λ(x) = x + λ δ(x) e₀` mapping `{t < φ y}` into `{t > φ y}`. -/
def epigraphReflect (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ) (x : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (x.fst + lam * epigraphDist L φ x, x.snd)

@[simp]
theorem epigraphReflect_fst (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ) (x : WithLp 2 (ℝ × E)) :
    (epigraphReflect L φ lam x).fst = x.fst + lam * epigraphDist L φ x := by
  simp [epigraphReflect]

@[simp]
theorem epigraphReflect_snd (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ) (x : WithLp 2 (ℝ × E)) :
    (epigraphReflect L φ lam x).snd = x.snd := by
  simp [epigraphReflect]

theorem epigraphReflect_mem_epigraph {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {lam : ℝ} (hlam : 2 ≤ lam) {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    φ (epigraphReflect L φ lam x).snd < (epigraphReflect L φ lam x).fst := by
  simp only [epigraphReflect, WithLp.toLp_fst, WithLp.toLp_snd]
  have hlo := (epigraphDist_bounds hφ hx).1
  nlinarith

/-- One-dimensional reflection change-of-variables bound on each vertical fiber `y : E`:
for `lam ∈ [2, 3]` and any `g : ℝ → ℝ≥0∞`,
`∫⁻ t in Iio (φ y), g (t + lam * δ(t, y)) ≤ 3 * ∫⁻ r in Ioi (φ y), g r`. -/
theorem lintegral_comp_epigraphReflect_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {lam : ℝ} (hlam : lam ∈ Icc (2 : ℝ) 3) (y : E) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Iio (φ y), g (t + lam * epigraphDist L φ (WithLp.toLp 2 (t, y))) ≤
      3 * ∫⁻ r in Ioi (φ y), g r := by
  let τ : ℝ → ℝ := fun t ↦ t + lam * epigraphDist L φ (WithLp.toLp 2 (t, y))
  let τ' : ℝ → ℝ := fun t ↦ 1 + lam * (∇ (epigraphDist L φ) (WithLp.toLp 2 (t, y))).fst
  have hderiv : ∀ t ∈ Iio (φ y), HasDerivAt τ (τ' t) t := fun t ht ↦ by
    have hlt : (WithLp.toLp 2 (t, y)).fst < φ (WithLp.toLp 2 (t, y)).snd := ht
    have hfd := hasFDerivAt_epigraphDist hφ hlt
    let e0 : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)
    have hline : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) e0 t := by
      have h1 : (fun r : ℝ ↦ WithLp.toLp 2 (r, y)) =
          fun r : ℝ ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (r, y) := rfl
      rw [h1]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y))
    have hδ : HasDerivAt (fun r : ℝ ↦ epigraphDist L φ (WithLp.toLp 2 (r, y)))
        ((∇ (epigraphDist L φ) (WithLp.toLp 2 (t, y))).fst) t := by
      have hcomp := hfd.comp_hasDerivAt t hline
      have heq : epigraphDistDerivFormula L φ
          (epigraphDist L φ (WithLp.toLp 2 (t, y)), (WithLp.toLp 2 (t, y)).snd) e0 =
          (∇ (epigraphDist L φ) (WithLp.toLp 2 (t, y))).fst := by
        have h1 := congrArg (fun T : StrongDual ℝ (WithLp 2 (ℝ × E)) ↦ T e0)
          (toDual_gradient (f := epigraphDist L φ) (x := WithLp.toLp 2 (t, y)))
        rw [InnerProductSpace.toDual_apply_apply, hfd.fderiv] at h1
        rw [← h1, WithLp.prod_inner_apply]
        simp [e0]
      rwa [heq] at hcomp
    exact (hasDerivAt_id t).add (hδ.const_mul lam)
  have hderiv_le : ∀ t ∈ Iio (φ y), τ' t ≤ -(1 / 3 : ℝ) := fun t ht ↦ by
    have hfst := (gradient_epigraphDist_fst_bounds hφ (x := WithLp.toLp 2 (t, y)) ht).2
    dsimp only [τ']
    nlinarith [hlam.1]
  have hanti : StrictAntiOn τ (Iio (φ y)) :=
    strictAntiOn_of_deriv_neg (convex_Iio (φ y))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Iio] at ht
        rw [(hderiv t ht).deriv]
        linarith [hderiv_le t ht]
  have hsub : τ '' Iio (φ y) ⊆ Ioi (φ y) := by
    rintro _ ⟨t, ht, rfl⟩
    exact epigraphReflect_mem_epigraph hφ hlam.1 (x := WithLp.toLp 2 (t, y)) ht
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hanti.injOn g
  have hle1 : ∫⁻ t in Iio (φ y), g (τ t) ≤
      3 * ∫⁻ t in Iio (φ y), ENNReal.ofReal |τ' t| * g (τ t) := by
    rw [← lintegral_const_mul' 3 _ (by simp)]
    refine setLIntegral_mono_ae' measurableSet_Iio (.of_forall fun t ht ↦ ?_)
    have habs : (1 / 3 : ℝ) ≤ |τ' t| := by
      rw [abs_of_neg (by linarith [hderiv_le t ht])]; linarith [hderiv_le t ht]
    have h1 : (1 : ℝ≥0∞) ≤ 3 * ENNReal.ofReal |τ' t| := by
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
    calc g (τ t) = 1 * g (τ t) := (one_mul _).symm
      _ ≤ (3 * ENNReal.ofReal |τ' t|) * g (τ t) := mul_le_mul_left h1 _
      _ = 3 * (ENNReal.ofReal |τ' t| * g (τ t)) := mul_assoc _ _ _
  calc ∫⁻ t in Iio (φ y), g (τ t)
      ≤ 3 * ∫⁻ t in Iio (φ y), ENNReal.ofReal |τ' t| * g (τ t) := hle1
    _ = 3 * ∫⁻ r in τ '' Iio (φ y), g r := by rw [hcov]
    _ ≤ 3 * ∫⁻ r in Ioi (φ y), g r :=
        mul_le_mul_right (lintegral_mono_set hsub) 3

end EpigraphRegularizedDistance

end TauCeti.PDE

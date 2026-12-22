/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.Planar.Poisson

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Wave Duhamel Operator, Inhomogeneous PDE, and Light-Cone Uniqueness

In two spatial dimensions `EuclideanSpace ℝ (Fin 2)`, the inhomogeneous Cauchy problem
`∂ₜ² u - Δₓ u = v` with vanishing initial data at `t = 0` is solved by the planar Duhamel
operator

`waveDuhamel2D v x t = (2π)⁻¹ • ∫ s in 0..t, (t - s) •`
`  ∫ ξ in ball 0 1, (1 - ‖ξ‖²)^(-1/2) • v (x + (t - s) • ξ) s`.

Building on `PlanarWave.wavePoisson2D`, moving-boundary Leibniz differentiation, compact-parameter
differentiation, polar integration, Stokes' theorem on closed discs, and Grönwall's inequality,
this module establishes:

1. **Algebraic API (`PlanarWave.waveDuhamel2D`)**: unfolding, zero-time and zero-source vanishing,
   negation, scaling, additivity, subtraction, Poisson-integral representation, nonnegativity,
   monotonicity, and closed-ball light-cone representation
   (`PlanarWave.waveDuhamel2D_eq_closedBall`).
2. **Regularity, initial velocity, and PDE**: `ContDiffOn ℝ 2` regularity on `univ ×ˢ Ico 0 T`
   (`PlanarWave.contDiffOn_waveDuhamel2D`), vanishing initial velocity
   (`PlanarWave.derivWithin_waveDuhamel2D_zero`), and `∂ₜ² u - Δₓ u = v`
   (`PlanarWave.waveDuhamel2D_waveEq`).
3. **Backward light-cone energy uniqueness (`PlanarWave.eq_zero_of_abs_waveOp_le`)**: energy method
   on shrinking closed discs combining polar coordinates, Stokes' theorem, and Grönwall.
4. **Duhamel representation and finite propagation speed**: full representation
   (`PlanarWave.eq_wavePoisson2D_add_waveDuhamel2D`) and finite propagation speed for
   `∂ₜ² u - Δₓ u = u²` (`PlanarWave.eq_zero_of_waveOp_eq_sq_of_lt`).
5. **Non-vacuity witness** (`PlanarWave.waveDuhamel2D_witness_const_one`): for `v = 1`,
   `waveDuhamel2D (fun _ _ ↦ 1) x t = t ^ 2 / 2` solves `∂ₜ² u - Δₓ u = 1`.

## Main declarations

* `PlanarWave.waveDuhamel2D`, `PlanarWave.waveDuhamel2D_def`, `PlanarWave.waveDuhamel2D_zero_time`,
  `PlanarWave.waveDuhamel2D_zero`, `PlanarWave.waveDuhamel2D_neg`, `PlanarWave.waveDuhamel2D_smul`,
  `PlanarWave.waveDuhamel2D_add`, `PlanarWave.waveDuhamel2D_sub`,
  `PlanarWave.waveDuhamel2D_eq_integral_wavePoisson2D`, `PlanarWave.waveDuhamel2D_nonneg`,
  `PlanarWave.waveDuhamel2D_mono`, `PlanarWave.waveDuhamel2D_eq_closedBall`
* `PlanarWave.contDiffOn_waveDuhamel2D`, `PlanarWave.derivWithin_waveDuhamel2D_zero`,
  `PlanarWave.waveDuhamel2D_waveEq`
* `PlanarWave.eq_zero_of_abs_waveOp_le`, `PlanarWave.eq_wavePoisson2D_add_waveDuhamel2D`,
  `PlanarWave.eq_zero_of_waveOp_eq_sq_of_lt`
* `PlanarWave.waveDuhamel2D_witness_const_one`

## References

* Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa, *A revisit via slicing method on a quadratic
  semilinear wave equation in two space dimensions*, arXiv:2605.07290 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarWave

open TauCeti
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Planar Duhamel operator and algebraic API -/

section Basic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **two-dimensional planar wave Duhamel operator** for an inhomogeneous source
`v : EuclideanSpace ℝ (Fin 2) → ℝ → F`, evaluated at spatial point `x` and time `t`. -/
def waveDuhamel2D (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : F :=
  (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..t, (t - s) •
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s

/-- Definitional unfolding of `PlanarWave.waveDuhamel2D`. -/
theorem waveDuhamel2D_def (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D v x t = (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..t, (t - s) •
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s := by
  rfl

/-- At initial time `t = 0`, the planar Duhamel operator vanishes identically. -/
@[simp, grind =]
theorem waveDuhamel2D_zero_time (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) : waveDuhamel2D v x 0 = 0 := by
  simp [waveDuhamel2D_def]

/-- The planar Duhamel operator vanishes on the zero source function. -/
@[simp, grind =]
theorem waveDuhamel2D_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ → F) x t = 0 := by
  simp [waveDuhamel2D_def]

/-- Negating the source negates the planar Duhamel operator. -/
@[simp]
theorem waveDuhamel2D_neg (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D (-v) x t = -waveDuhamel2D v x t := by
  simp only [waveDuhamel2D_def, Pi.neg_apply, smul_neg, integral_neg, intervalIntegral.integral_neg]

/-- Scalar homogeneity of the planar Duhamel operator. -/
theorem waveDuhamel2D_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D (c • v) x t = c • waveDuhamel2D v x t := by
  simp only [waveDuhamel2D_def, Pi.smul_apply]
  rw [show (fun s : ℝ ↦ (t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • (c • v (x + (t - s) • ξ) s)) =
      fun s ↦ c • ((t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) from
    funext fun s ↦ by simp_rw [smul_comm _ c, integral_smul, smul_comm (t - s) c],
    intervalIntegral.integral_smul, smul_comm]

/-- Time-integral representation of `PlanarWave.waveDuhamel2D` via the planar Poisson operator
`PlanarWave.wavePoisson2D 0 (fun y ↦ v y s) (t - s) x`. -/
theorem waveDuhamel2D_eq_integral_wavePoisson2D (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D v x t = ∫ s in (0 : ℝ)..t, wavePoisson2D 0 (fun y ↦ v y s) (t - s) x := by
  rw [waveDuhamel2D_def, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [wavePoisson2D_def]; congr 1; rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
  rw [smul_comm]; congr 1
  rw [show (0 : EuclideanSpace ℝ (Fin 2) → F) = fun _ ↦ (0 : F) from rfl]; simp

private lemma add_sub_smul_mem_closedBall {x : EuclideanSpace ℝ (Fin 2)} {t s : ℝ}
    (hs : s ∈ uIcc 0 t) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ closedBall 0 1) :
    x + (t - s) • ξ ∈ closedBall x |t| := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hts : |t - s| ≤ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg ht]; linarith [hs.1]
    · rw [uIcc_of_ge ht] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1), abs_of_nonpos ht]; linarith [hs.2]
  exact (mul_le_mul hts (mem_closedBall_zero_iff.mp hξ) (norm_nonneg ξ) (abs_nonneg t)).trans_eq
    (mul_one _)

private lemma continuousOn_waveDuhamel2D_slice {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (closedBall x |t| ×ˢ uIcc 0 t)) :
    ContinuousOn (fun s : ℝ ↦ (t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) (uIcc 0 t) := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x |t|).prod isCompact_uIcc).exists_bound_of_continuousOn hv
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (x, 0) ⟨mem_closedBall_self (abs_nonneg t), left_mem_uIcc⟩)
  have hinner : ContinuousOn (fun s : ℝ ↦ ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) (uIcc 0 t) := by
    refine continuousOn_of_dominated
      (bound := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * C) ?_ ?_
      (integrableOn_ball_inv_sqrt_one_sub_norm_sq.mul_const C) ?_
    · intro s hs
      have hsub : ContinuousOn (fun ξ ↦ v (x + (t - s) • ξ) s) (closedBall 0 1) :=
        hv.comp ((continuous_const.add (continuous_const_smul (t - s))).prodMk
          continuous_const).continuousOn fun ξ hξ ↦
          ⟨add_sub_smul_mem_closedBall hs hξ, hs⟩
      exact (integrableOn_ball_inv_sqrt_smul_of_continuousOn hsub).aestronglyMeasurable
    · intro s hs
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (hC (x + (t - s) • ξ, s) ⟨add_sub_smul_mem_closedBall hs (ball_subset_closedBall hξ), hs⟩)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
      have hmap : ContinuousOn (fun s : ℝ ↦ (x + (t - s) • ξ, s)) (uIcc 0 t) :=
        (continuous_const.add ((continuous_const.sub continuous_id).smul
          continuous_const)).prodMk continuous_id |>.continuousOn
      have hcomp : ContinuousOn (fun s : ℝ ↦ v (x + (t - s) • ξ) s) (uIcc 0 t) :=
        hv.comp hmap fun s hs ↦ ⟨add_sub_smul_mem_closedBall hs (ball_subset_closedBall hξ), hs⟩
      exact continuousOn_const.smul hcomp
  exact (continuousOn_const.sub continuousOn_id).smul hinner

private lemma intervalIntegrable_waveDuhamel2D_slice {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (closedBall x |t| ×ˢ uIcc 0 t)) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) volume 0 t :=
  (continuousOn_waveDuhamel2D_slice hv).intervalIntegrable

private lemma integrableOn_waveDuhamel2D_ball {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin 2)} {t s : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (closedBall x |t| ×ˢ uIcc 0 t)) (hs : s ∈ uIcc 0 t) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) (ball 0 1) := by
  refine integrableOn_ball_inv_sqrt_smul_of_continuousOn ?_
  exact hv.comp ((continuous_const.add (continuous_const_smul (t - s))).prodMk
    continuous_const).continuousOn fun ξ hξ ↦ ⟨add_sub_smul_mem_closedBall hs hξ, hs⟩

/-- Additivity of the planar Duhamel operator for locally continuous sources. -/
theorem waveDuhamel2D_add {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (closedBall x |t| ×ˢ uIcc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (closedBall x |t| ×ˢ uIcc 0 t)) :
    waveDuhamel2D (v₁ + v₂) x t = waveDuhamel2D v₁ x t + waveDuhamel2D v₂ x t := by
  rw [waveDuhamel2D_def, waveDuhamel2D_def, waveDuhamel2D_def, ← smul_add]
  congr 1
  rw [← intervalIntegral.integral_add (intervalIntegrable_waveDuhamel2D_slice hv₁)
    (intervalIntegrable_waveDuhamel2D_slice hv₂)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [← smul_add, ← integral_add (integrableOn_waveDuhamel2D_ball hv₁ hs)
    (integrableOn_waveDuhamel2D_ball hv₂ hs)]
  exact congrArg _ (setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ by simp [smul_add])

/-- Subtraction law for the planar Duhamel operator for locally continuous sources. -/
theorem waveDuhamel2D_sub {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (closedBall x |t| ×ˢ uIcc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (closedBall x |t| ×ˢ uIcc 0 t)) :
    waveDuhamel2D (v₁ - v₂) x t = waveDuhamel2D v₁ x t - waveDuhamel2D v₂ x t := by
  have hneg : ContinuousOn (Function.uncurry (-v₂)) (closedBall x |t| ×ˢ uIcc 0 t) := hv₂.neg
  rw [sub_eq_add_neg, waveDuhamel2D_add hv₁ hneg, waveDuhamel2D_neg, sub_eq_add_neg]

/-- Nonnegativity of the scalar planar Duhamel operator when `t ≥ 0` and the source is
nonnegative on the backward light cone `closedBall x t ×ˢ Icc 0 t`. -/
theorem waveDuhamel2D_nonneg {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ y ∈ closedBall x t, ∀ s ∈ Icc 0 t, 0 ≤ v y s) :
    0 ≤ waveDuhamel2D v x t := by
  rw [waveDuhamel2D_def, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (intervalIntegral.integral_nonneg ht
    fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.2) (setIntegral_nonneg measurableSet_ball fun ξ hξ ↦
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hv _ (by
        have h1 := add_sub_smul_mem_closedBall (x := x) ((uIcc_of_le ht).symm ▸ hs)
          (ball_subset_closedBall hξ)
        rwa [abs_of_nonneg ht] at h1) s hs)))

/-- Monotonicity of the scalar planar Duhamel operator on `closedBall x t ×ˢ Icc 0 t` for
locally continuous sources (`t ≥ 0`). -/
theorem waveDuhamel2D_mono {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hv₁ : ContinuousOn (Function.uncurry v₁) (closedBall x t ×ˢ Icc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (closedBall x t ×ˢ Icc 0 t))
    (hle : ∀ y ∈ closedBall x t, ∀ s ∈ Icc 0 t, v₁ y s ≤ v₂ y s) :
    waveDuhamel2D v₁ x t ≤ waveDuhamel2D v₂ x t := by
  have hsub := waveDuhamel2D_nonneg ht (v := v₂ - v₁) fun y hy s hs ↦ sub_nonneg.mpr (hle y hy s hs)
  rw [waveDuhamel2D_sub (by simpa only [abs_of_nonneg ht, uIcc_of_le ht] using hv₂)
    (by simpa only [abs_of_nonneg ht, uIcc_of_le ht] using hv₁)] at hsub
  linarith

/-- **Closed-ball light-cone representation** of `PlanarWave.waveDuhamel2D`: for `0 ≤ t`,
substituting `y = x + (t - s) • ξ` writes `waveDuhamel2D v x t` as an integral over shrinking
closed discs `closedBall x (t - s)`. -/
theorem waveDuhamel2D_eq_closedBall (v : EuclideanSpace ℝ (Fin 2) → ℝ → F)
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    waveDuhamel2D v x t = (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..t,
      ∫ y in Metric.closedBall x (t - s),
        (Real.sqrt ((t - s) ^ 2 - ‖x - y‖ ^ 2))⁻¹ • v y s := by
  rw [waveDuhamel2D_eq_integral_wavePoisson2D, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ t} = 0)] with s hst hs_mem
  rw [wavePoisson2D_zero_eq_integral_closedBall (fun y ↦ v y s)
    (sub_pos.mpr (lt_of_le_of_ne (uIoc_of_le ht ▸ hs_mem).2 hst)) x]

end Basic

/-! ### Regularity, initial velocity, and the inhomogeneous wave equation -/

section RegularityAndPDE

private lemma volume_restrict_closedBall_eq_ball (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall x r) =
      volume.restrict (ball x r) := by
  rw [show closedBall x r = ball x r ∪ sphere x r from by ext y; simp [le_iff_lt_or_eq],
    Measure.restrict_union (disjoint_left.mpr fun y h1 h2 ↦
      (mem_ball.mp h1).ne (mem_sphere.mp h2)) isClosed_sphere.measurableSet,
    Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume x r), add_zero]

private lemma integrable_comap_closedBall_inv_sqrt :
    Integrable
      (fun ξ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (Real.sqrt (1 - ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).comap Subtype.val) := by
  change Integrable
    ((fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹) ∘ Subtype.val) _
  rw [← integrableOn_iff_comap_subtypeVal isClosed_closedBall.measurableSet, IntegrableOn,
    volume_restrict_closedBall_eq_ball]
  exact integrableOn_ball_inv_sqrt_one_sub_norm_sq

private lemma isFiniteMeasure_comap_Icc :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
  ⟨by rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, image_univ,
    Subtype.range_coe]; exact measure_Icc_lt_top⟩

private lemma isFiniteMeasure_comap_closedBall :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).comap
      (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))) :=
  ⟨by rw [(MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet).comap_apply,
    image_univ, Subtype.range_coe]; exact measure_closedBall_lt_top⟩

private lemma integrable_prod_inv_sqrt :
    let μ₁ : Measure (Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
    let μ₂ : Measure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).comap Subtype.val
    Integrable (fun p : Icc (0 : ℝ) 1 × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹) (μ₁.prod μ₂) := by
  intro μ₁ μ₂
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_comap_Icc
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_comap_closedBall
  simpa only [one_mul] using
    (integrable_const (1 : ℝ)).mul_prod integrable_comap_closedBall_inv_sqrt

private lemma slice_contDiff_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    ContDiff ℝ 2 (fun y ↦ v y s) := by
  rw [← contDiffOn_univ]
  exact hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y _ ↦ ⟨mem_univ y, hs⟩

/-- **Joint `C^2` regularity of the planar Duhamel operator** on `ℝ² × [0, T)`. -/
theorem contDiffOn_waveDuhamel2D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    ContDiffOn ℝ 2 (Function.uncurry (fun x t ↦ waveDuhamel2D v x t))
      (Set.univ ×ˢ Set.Ico 0 T) := by
  let α₁ := Set.Icc (0 : ℝ) 1
  let α₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ₁ : Measure α₁ := (volume : Measure ℝ).comap Subtype.val
  let μ₂ : Measure α₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).comap Subtype.val
  have : CompactSpace α₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace α₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_comap_Icc
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_comap_closedBall
  let g : α₁ × α₂ → ℝ := fun p ↦ (Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹
  let ι : α₁ × α₂ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ ((p.1 : ℝ), (p.2 : EuclideanSpace ℝ (Fin 2)))
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Set.univ ×ˢ Set.Ico 0 T
  let W : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    S ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
  let G : (EuclideanSpace ℝ (Fin 2) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) → F :=
    fun q ↦ (q.1.2 ^ 2 * (1 - q.2.1)) •
      Function.uncurry v (q.1.1 + (q.1.2 * (1 - q.2.1)) • q.2.2, q.1.2 * q.2.1)
  have hg : Integrable g (μ₁.prod μ₂) := integrable_prod_inv_sqrt
  have hι : Continuous ι :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have hS_udiff : UniqueDiffOn ℝ S :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_Ico 0 T) (by simp [interior_Ico, hT]))
  have hG_map : MapsTo (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
      (q.1.1 + (q.1.2 * (1 - q.2.1)) • q.2.2, q.1.2 * q.2.1)) W S := fun _ hq ↦
    ⟨mem_univ _, mul_nonneg hq.1.2.1 hq.2.1.1,
      (mul_le_of_le_one_right hq.1.2.1 hq.2.1.2).trans_lt hq.1.2.2⟩
  have hcoord : ContDiff ℝ 2
      (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
        (q.1.1 + (q.1.2 * (1 - q.2.1)) • q.2.2, q.1.2 * q.2.1)) :=
    ((contDiff_fst.comp contDiff_fst).add (((contDiff_snd.comp contDiff_fst).mul
      (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).smul
      (contDiff_snd.comp contDiff_snd))).prodMk
      ((contDiff_snd.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))
  have hG : ContDiffOn ℝ 2 G W :=
    (((contDiff_snd.comp contDiff_fst).pow 2).mul
      (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).contDiffOn.smul
      (hv.comp hcoord.contDiffOn hG_map)
  have hSW : ∀ p ∈ S, ∀ y : α₁ × α₂, (p, ι y) ∈ W := fun _ hp y ↦ ⟨hp, y.1.property, mem_univ _⟩
  refine (((convex_univ.prod (convex_Ico 0 T)).contDiffOn_integral_smul_of_contDiffOn hg hι hS_udiff
    (hS_udiff.prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)) hG hSW).const_smul
    (2 * Real.pi)⁻¹).congr fun ⟨x, t⟩ hp ↦ ?_
  have ht : t ∈ Set.Ico 0 T := hp.2
  have hprod_eq := integral_prod (fun y : α₁ × α₂ ↦ g y • G ((x, t), ι y))
    (integrable_smul_of_continuousOn hg hι hG.continuousOn (hSW (x, t) hp))
  have houter : (∫ σ : α₁, ∫ ξ : α₂,
      g (σ, ξ) • G ((x, t), ((σ : ℝ), (ξ : EuclideanSpace ℝ (Fin 2)))) ∂μ₂ ∂μ₁) =
      ∫ σ in (0 : ℝ)..1, (t ^ 2 * (1 - σ)) •
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t * (1 - σ)) • ξ) (t * σ) := by
    have hcomap₁ := integral_subtype_comap (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (fun σ : ℝ ↦ ∫ ξ : α₂, (Real.sqrt (1 - ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ •
        ((t ^ 2 * (1 - σ)) • v (x + (t * (1 - σ)) • (ξ : EuclideanSpace ℝ (Fin 2))) (t * σ)) ∂μ₂)
    rw [show (∫ σ : α₁, ∫ ξ : α₂, g (σ, ξ) • G ((x, t), ((σ : ℝ), (ξ : EuclideanSpace ℝ (Fin 2))))
        ∂μ₂ ∂μ₁) = _ from hcomap₁, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hcomap₂ := integral_subtype_comap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).measurableSet
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        ((t ^ 2 * (1 - σ)) • v (x + (t * (1 - σ)) • ξ) (t * σ)))
    rw [show (∫ ξ : α₂, (Real.sqrt (1 - ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ •
        ((t ^ 2 * (1 - σ)) • v (x + (t * (1 - σ)) • (ξ : EuclideanSpace ℝ (Fin 2))) (t * σ))
        ∂μ₂) = _ from hcomap₂, volume_restrict_closedBall_eq_ball, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ smul_comm _ _ _
  dsimp only [Function.uncurry]
  rw [eq_comm, hprod_eq, houter, waveDuhamel2D_def]
  congr 1
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hscale : ∀ σ : ℝ, (t ^ 2 * (1 - σ)) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t * (1 - σ)) • ξ) (t * σ) =
        t • ((t - t * σ) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - t * σ) • ξ) (t * σ)) := fun σ ↦ by
      rw [show t ^ 2 * (1 - σ) = t * (t - t * σ) by ring, ← smul_smul,
        show t * (1 - σ) = t - t * σ by ring]
    simp_rw [hscale, intervalIntegral.integral_smul]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (c := t) (fun s ↦ (t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s) ht_pos.ne'
    simp only [mul_zero, mul_one] at hcomp
    rw [hcomp, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- **Vanishing initial velocity** of the planar Duhamel operator at `t = 0`:
`derivWithin (waveDuhamel2D v x) (Set.Ici 0) 0 = 0`. -/
theorem derivWithin_waveDuhamel2D_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (x : EuclideanSpace ℝ (Fin 2)) :
    derivWithin (waveDuhamel2D v x) (Set.Ici 0) 0 = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · rw [show waveDuhamel2D v x = fun _ ↦ (0 : F) from funext fun t ↦ by
      simp [waveDuhamel2D_def, intervalIntegral, integral_of_not_completeSpace hF]]
    exact (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : F)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
  set T₁ : ℝ := T / 2
  have hT₁ : 0 < T₁ := half_pos hT
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x T₁).prod isCompact_Icc).exists_bound_of_continuousOn
    (hv.continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2.1, hp.2.2.trans_lt (half_lt_self hT)⟩)
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (x, 0) ⟨mem_closedBall_self hT₁.le, left_mem_Icc.mpr hT₁.le⟩)
  have hquad : ∀ t ∈ Ico (0 : ℝ) T₁, ‖waveDuhamel2D v x t‖ ≤ C * t ^ 2 := fun t ht ↦ by
    have hinner : ∀ s ∈ Ioc (0 : ℝ) t, ‖(t - s) • ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s‖ ≤ (2 * Real.pi * C) * t := by
      intro s hs
      have hst : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hdom : ∀ᵐ ξ ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          ‖(Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • v (x + (t - s) • ξ) s‖ ≤
            C * (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
        have hmem_x : x + (t - s) • ξ ∈ closedBall x T₁ := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hst]
          exact (mul_le_mul (by linarith [hs.1]) (mem_ball_zero_iff.mp hξ).le (norm_nonneg _)
            ht.1).trans (by linarith [ht.2])
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hC (x + (t - s) • ξ, s) ⟨hmem_x, hs.1.le, hs.2.trans ht.2.le⟩)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hle := norm_integral_le_of_norm_le
        (integrableOn_ball_inv_sqrt_one_sub_norm_sq.const_mul C) hdom
      rw [integral_const_mul, integral_ball_inv_sqrt_one_sub_norm_sq, mul_comm C] at hle
      rw [norm_smul, Real.norm_of_nonneg hst]
      exact (mul_le_mul (by linarith [hs.1]) hle (norm_nonneg _) ht.1).trans_eq (by ring)
    have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      fun s hs ↦ hinner s ((uIoc_of_le ht.1).symm ▸ hs)
    rw [sub_zero, abs_of_nonneg ht.1] at hout
    rw [waveDuhamel2D_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left hout (inv_nonneg.mpr (by positivity))).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hderiv : HasDerivWithinAt (waveDuhamel2D v x) 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO, waveDuhamel2D_zero_time, Asymptotics.isLittleO_iff]
    intro c hc
    have hmem : Ico 0 (min T₁ (c / (C + 1))) ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      Ici_inter_Iio (b := min T₁ (c / (C + 1))) ▸
        inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_min hT₁ (div_pos hc (by positivity))))
    filter_upwards [hmem] with t ht
    simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hCt : C * t ≤ (C + 1) * (c / (C + 1)) :=
      mul_le_mul (by linarith) (ht.2.trans_le (min_le_right _ _)).le ht.1 (by positivity)
    calc ‖waveDuhamel2D v x t‖ ≤ C * t ^ 2 := hquad t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      _ = (C * t) * t := by ring
      _ ≤ ((C + 1) * (c / (C + 1))) * t := mul_le_mul_of_nonneg_right hCt ht.1
      _ = c * t := by field_simp [show C + 1 ≠ 0 by positivity]
  exact hderiv.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- **Inhomogeneous two-dimensional wave equation** for the planar Duhamel operator: for
`v ∈ C^2(ℝ² × [0, T), F)` with values in a real Banach space `F`, `u(x, t) = waveDuhamel2D v x t`
solves `∂ₜ² u - Δₓ u = v` on `ℝ² × (0, T)`. -/
theorem waveDuhamel2D_waveEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} (hT : 0 < T) {v : EuclideanSpace ℝ (Fin 2) → ℝ → F}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (deriv (waveDuhamel2D v x)) t - Δ (fun y ↦ waveDuhamel2D v y t) x = v x t := by
  set B : ℝ := (t + T) / 2
  have htB : t < B := by dsimp [B]; linarith [ht.2]
  have hBT : B < T := by dsimp [B]; linarith [ht.2]
  have hB0 : 0 < B := ht.1.trans htB
  let α₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ₂ : Measure α₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).comap Subtype.val
  have : CompactSpace α₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_comap_closedBall
  let g₂ : α₂ → ℝ := fun ξ ↦ (Real.sqrt (1 - ‖(ξ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹
  let U₃ : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) B ×ˢ Set.univ
  let W₃ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → F :=
    fun p ↦ wavePoisson2D 0 (fun y ↦ v y p.2.1) (p.2.2 - p.2.1) p.1
  let G₃ : (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) → F :=
    fun q ↦ (q.1.2.2 - q.1.2.1) •
      Function.uncurry v (q.1.1 + (q.1.2.2 - q.1.2.1) • q.2, q.1.2.1)
  have hU₃_udiff : UniqueDiffOn ℝ U₃ :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hB0).prod uniqueDiffOn_univ)
  have hG₃_coord : ContDiff ℝ 2
      (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        (q.1.1 + (q.1.2.2 - q.1.2.1) • q.2, q.1.2.1)) :=
    ((contDiff_fst.comp contDiff_fst).add (((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).sub
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).smul contDiff_snd)).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hG₃ : ContDiffOn ℝ 2 G₃ (U₃ ×ˢ Set.univ) :=
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).sub
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).contDiffOn.smul
      (hv.comp hG₃_coord.contDiffOn fun _ hq ↦ ⟨mem_univ _, hq.1.2.1.1, hq.1.2.1.2.trans_lt hBT⟩)
  have hW₃_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
      W₃ p = (2 * Real.pi)⁻¹ • ∫ ξ : α₂, g₂ ξ • G₃ (p, (ξ : EuclideanSpace ℝ (Fin 2))) ∂μ₂ := by
    intro p
    rw [show W₃ p = wavePoisson2D 0 (fun y ↦ v y p.2.1) (p.2.2 - p.2.1) p.1 from rfl,
      wavePoisson2D_def]
    congr 1
    rw [show (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        ((0 : EuclideanSpace ℝ (Fin 2) → F) (p.1 + (p.2.2 - p.2.1) • ξ) +
          (p.2.2 - p.2.1) • fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → F)
            (p.1 + (p.2.2 - p.2.1) • ξ) ξ +
          (p.2.2 - p.2.1) • v (p.1 + (p.2.2 - p.2.1) • ξ) p.2.1)) =
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
          ((p.2.2 - p.2.1) • v (p.1 + (p.2.2 - p.2.1) • ξ) p.2.1) from
      setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ by
        rw [show (0 : EuclideanSpace ℝ (Fin 2) → F) = fun _ ↦ (0 : F) from rfl]; simp,
      ← volume_restrict_closedBall_eq_ball]
    exact (integral_subtype_comap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).measurableSet
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        ((p.2.2 - p.2.1) • v (p.1 + (p.2.2 - p.2.1) • ξ) p.2.1))).symm
  have hW₃ : ContDiffOn ℝ 2 W₃ U₃ :=
    (((convex_univ.prod ((convex_Icc 0 B).prod convex_univ)).contDiffOn_integral_smul_of_contDiffOn
      integrable_comap_closedBall_inv_sqrt continuous_subtypeVal hU₃_udiff
      (hU₃_udiff.prod uniqueDiffOn_univ) hG₃
      (fun _ hp _ ↦ ⟨hp, mem_univ _⟩)).const_smul (2 * Real.pi)⁻¹).congr fun p _ ↦ hW₃_eq p
  let Wt₃ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → F := fun p ↦ fderivWithin ℝ W₃ U₃ p (0, 0, 1)
  let Wtt₃ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → F := fun p ↦ fderivWithin ℝ Wt₃ U₃ p (0, 0, 1)
  have hWt₃ : ContDiffOn ℝ 1 Wt₃ U₃ :=
    (hW₃.fderivWithin hU₃_udiff (by norm_num)).clm_apply contDiffOn_const
  have hWtt₃ : ContDiffOn ℝ 0 Wtt₃ U₃ :=
    (hWt₃.fderivWithin hU₃_udiff le_rfl).clm_apply contDiffOn_const
  have hW_deriv_t : ∀ {Φ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → F}, ContDiffOn ℝ 1 Φ U₃ →
      ∀ y s τ, s ∈ Icc 0 B →
        HasDerivAt (fun r ↦ Φ (y, s, r)) (fderivWithin ℝ Φ U₃ (y, s, τ) (0, 0, 1)) τ := by
    intro Φ hΦ y s τ hs
    have hmap : ∀ᶠ r : ℝ in 𝓝 τ, (y, s, r) ∈ U₃ :=
      Eventually.of_forall fun _ ↦ ⟨mem_univ _, hs, mem_univ _⟩
    exact (hΦ.differentiableOn one_ne_zero (y, s, τ)
      ⟨mem_univ _, hs, mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ y).prodMk ((hasDerivAt_const τ s).prodMk (hasDerivAt_id' τ))) hmap
  have hWt_deriv : ∀ y s τ, s ∈ Icc 0 B →
      HasDerivAt (fun r ↦ W₃ (y, s, r)) (Wt₃ (y, s, τ)) τ := hW_deriv_t (hW₃.of_le (by norm_num))
  have hWtt_deriv : ∀ y s τ, s ∈ Icc 0 B →
      HasDerivAt (fun r ↦ Wt₃ (y, s, r)) (Wtt₃ (y, s, τ)) τ := hW_deriv_t hWt₃
  set δ : ℝ := min (t / 2) ((B - t) / 2)
  have hδ : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr htB))
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hI_sub : Icc (t - δ) (t + δ) ⊆ Ioo 0 B := fun τ hτ ↦
    ⟨by dsimp [δ] at hτ; linarith [hτ.1, min_le_left (t / 2) ((B - t) / 2), ht.1],
      by dsimp [δ] at hτ; linarith [hτ.2, min_le_right (t / 2) ((B - t) / 2), htB]⟩
  have hcont_xt : ∀ {Φ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → F}, ContinuousOn Φ U₃ →
      ContinuousOn (Function.uncurry fun s τ ↦ Φ (x, s, τ)) (Icc 0 B ×ˢ Icc (t - δ) (t + δ)) :=
    fun hΦ ↦ hΦ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨mem_univ _, hq.1, mem_univ _⟩
  have hW_cont := hcont_xt hW₃.continuousOn
  have hWt_cont := hcont_xt hWt₃.continuousOn
  have hWtt_cont := hcont_xt hWtt₃.continuousOn
  have hderiv1 : ∀ τ₀ ∈ Icc (t - δ') (t + δ'),
      deriv (waveDuhamel2D v x) τ₀ = ∫ s in (0 : ℝ)..τ₀, Wt₃ (x, s, τ₀) := by
    intro τ₀ hτ₀
    have hsub_τ₀ : Icc (τ₀ - δ') (τ₀ + δ') ⊆ Icc (t - δ) (t + δ) := fun τ hτ ↦
      ⟨by dsimp [δ'] at hτ hτ₀ ⊢; linarith [hτ.1, hτ₀.1],
        by dsimp [δ'] at hτ hτ₀ ⊢; linarith [hτ.2, hτ₀.2]⟩
    have hmem_τ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Icc (0 : ℝ) B := by
      filter_upwards [Icc_mem_nhds (by linarith : τ₀ - δ' < τ₀) (by linarith : τ₀ < τ₀ + δ')]
        with τ hτ
      exact Ioo_subset_Icc_self (hI_sub (hsub_τ₀ hτ))
    have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn hδ'
      (hW_cont.mono (prod_mono Subset.rfl hsub_τ₀)) (hWt_cont.mono (prod_mono Subset.rfl hsub_τ₀))
      (fun s hs τ _ ↦ hWt_deriv x s τ hs) ⟨le_rfl, hB0.le⟩ hmem_τ (hasDerivAt_id' τ₀)
    have hτ₀_oo : τ₀ ∈ Ioo 0 B := hI_sub (hsub_τ₀ ⟨by linarith, by linarith⟩)
    have hWself : W₃ (x, τ₀, τ₀) = 0 := by
      change wavePoisson2D 0 (fun y ↦ v y τ₀) (τ₀ - τ₀) x = 0
      rw [sub_self, wavePoisson2D_self (f := (0 : EuclideanSpace ℝ (Fin 2) → F)) contDiff_const
        (slice_contDiff_of_contDiffOn hv ⟨hτ₀_oo.1.le, hτ₀_oo.2.trans hBT⟩).continuous x,
        Pi.zero_apply]
    rw [show (fun τ ↦ ∫ s in (0 : ℝ)..τ, W₃ (x, s, τ)) = waveDuhamel2D v x from
      funext fun τ ↦ (waveDuhamel2D_eq_integral_wavePoisson2D v x τ).symm,
      one_smul, hWself, zero_add] at hleib
    exact hleib.deriv
  have hderiv2 : deriv (deriv (waveDuhamel2D v x)) t =
      Wt₃ (x, t, t) + ∫ s in (0 : ℝ)..t, Wtt₃ (x, s, t) := by
    have hev : deriv (waveDuhamel2D v x) =ᶠ[𝓝 t]
        fun τ₀ ↦ ∫ s in (0 : ℝ)..τ₀, Wt₃ (x, s, τ₀) := by
      filter_upwards [Icc_mem_nhds (by linarith : t - δ' < t) (by linarith : t < t + δ')]
        with τ₀ hτ₀
      exact hderiv1 τ₀ hτ₀
    have hsub_t : Icc (t - δ') (t + δ') ⊆ Icc (t - δ) (t + δ) := fun τ hτ ↦
      ⟨by dsimp [δ'] at hτ ⊢; linarith [hτ.1, hδ], by dsimp [δ'] at hτ ⊢; linarith [hτ.2, hδ]⟩
    have hmem_t : ∀ᶠ τ in 𝓝 t, τ ∈ Icc (0 : ℝ) B := by
      filter_upwards [Icc_mem_nhds (by linarith : t - δ' < t) (by linarith : t < t + δ')]
        with τ hτ
      exact Ioo_subset_Icc_self (hI_sub (hsub_t hτ))
    have hleib := intervalIntegral.hasDerivAt_integral_upper_smul_of_continuousOn hδ'
      (hWt_cont.mono (prod_mono Subset.rfl hsub_t)) (hWtt_cont.mono (prod_mono Subset.rfl hsub_t))
      (fun s hs τ _ ↦ hWtt_deriv x s τ hs) ⟨le_rfl, hB0.le⟩ hmem_t (hasDerivAt_id' t)
    rw [one_smul] at hleib
    rw [hev.deriv_eq]; exact hleib.deriv
  have hWt_self : Wt₃ (x, t, t) = v x t := by
    rw [← (hWt_deriv x t t ⟨ht.1.le, htB.le⟩).deriv, show deriv (fun r ↦ W₃ (x, t, r)) t =
        deriv (fun r ↦ wavePoisson2D 0 (fun y ↦ v y t) r x) 0 by
      simpa only [Function.comp_def, sub_self] using
        deriv_comp_sub_const (f := fun r ↦ wavePoisson2D 0 (fun y ↦ v y t) r x) t t]
    exact deriv_wavePoisson2D_self (f := (0 : EuclideanSpace ℝ (Fin 2) → F)) contDiff_const
      ((slice_contDiff_of_contDiffOn hv ⟨ht.1.le, ht.2⟩).of_le (by norm_num)) x
  have hWtt_eq : ∀ s ∈ Icc (0 : ℝ) t, Wtt₃ (x, s, t) = Δ (fun y ↦ W₃ (y, s, t)) x := by
    intro s hs
    have hvs := slice_contDiff_of_contDiffOn hv ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h1 : (fun τ ↦ Wt₃ (x, s, τ)) =
        fun τ ↦ deriv (fun r ↦ wavePoisson2D 0 (fun y ↦ v y s) r x) (τ - s) := funext fun τ ↦ by
      rw [← (hWt_deriv x s τ ⟨hs.1, hs.2.trans htB.le⟩).deriv]
      exact deriv_comp_sub_const (f := fun r ↦ wavePoisson2D 0 (fun y ↦ v y s) r x) s τ
    rw [← (hWtt_deriv x s t ⟨hs.1, hs.2.trans htB.le⟩).deriv, h1,
      deriv_comp_sub_const (f := deriv (fun r ↦ wavePoisson2D 0 (fun y ↦ v y s) r x)) s t]
    exact sub_eq_zero.mp (wavePoisson2D_zero_waveEq hvs (t - s) x)
  have hlap : Δ (fun y ↦ waveDuhamel2D v y t) x =
      ∫ s in (0 : ℝ)..t, Δ (fun y ↦ W₃ (y, s, t)) x := by
    let U₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Set.univ ×ˢ Set.Icc 0 t
    have hU₂_udiff : UniqueDiffOn ℝ U₂ := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc ht.1)
    have hW₂ : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ W₃ (q.1, q.2, t)) U₂ :=
      hW₃.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun _ hq ↦ ⟨mem_univ _, ⟨hq.2.1, hq.2.2.trans htB.le⟩, mem_univ _⟩
    let pmap : ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] F) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] F) :=
      ContinuousLinearMap.precomp F (.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    let J : EuclideanSpace ℝ (Fin 2) × ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] F) :=
      fun q ↦ (fderivWithin ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ W₃ (p.1, p.2, t)) U₂ q).comp
        (.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    have hJ_cd_U₂ : ContDiffOn ℝ 1 J U₂ :=
      pmap.contDiff.comp_contDiffOn (hW₂.fderivWithin hU₂_udiff (by norm_num))
    have hJ_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ s ∈ Icc (0 : ℝ) t,
        fderiv ℝ (fun y' ↦ W₃ (y', s, t)) y = J (y, s) := by
      intro y s hs
      have hmk : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (y', s))
          (.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) s y)
      exact ((hW₂.differentiableOn (by norm_num) (y, s)
        ⟨mem_univ _, hs⟩).hasFDerivWithinAt.comp_hasFDerivAt y hmk
        (Eventually.of_forall fun y' ↦ (And.intro (mem_univ y') hs : (y', s) ∈ U₂))).fderiv
    have hJ_apply : ∀ v₀ y s, s ∈ Icc (0 : ℝ) t →
        J (y, s) v₀ = fderiv ℝ (fun z ↦ W₃ (z, s, t)) y v₀ := fun v₀ y s hs ↦
      congrArg (fun φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] F ↦ φ v₀) (hJ_eq y s hs).symm
    have hfderiv₁ : ∀ y : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun y' ↦ ∫ s in (0 : ℝ)..t, W₃ (y', s, t)) y = ∫ s in (0 : ℝ)..t, J (y, s) := by
      intro y
      rw [(intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
        (f := fun y' s ↦ W₃ (y', s, t)) (x₀ := y) univ_mem
        (uIcc_of_le ht.1.le ▸ hW₂.of_le (by norm_num))).fderiv]
      exact intervalIntegral.integral_congr fun s hs ↦ hJ_eq y s (uIcc_of_le ht.1.le ▸ hs)
    have hJ_int_y : ∀ y, IntervalIntegrable (fun s ↦ J (y, s)) volume 0 t := fun y ↦
      (uIcc_of_le ht.1.le ▸ hJ_cd_U₂.continuousOn.comp
        ((continuous_const (y := y)).prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨mem_univ _, hs⟩).intervalIntegrable
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hL_fderiv_cont : ∀ v₀ : EuclideanSpace ℝ (Fin 2),
        ContinuousOn (fun s ↦ fderiv ℝ (fun y' ↦ J (y', s) v₀) x) (Icc 0 t) := by
      intro v₀
      have hL_U₂ : ContDiffOn ℝ 1 (fun q ↦ J q v₀) U₂ :=
        (ContinuousLinearMap.apply ℝ F v₀).contDiff.comp_contDiffOn hJ_cd_U₂
      have hL' : ContinuousOn (fun q ↦ (fderivWithin ℝ (fun p ↦ J p v₀) U₂ q).comp
            (.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) U₂ := pmap.continuous.comp_continuousOn
        (hL_U₂.fderivWithin hU₂_udiff (by norm_num : ((0 : ℕ∞) : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
      refine (hL'.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨mem_univ _, hs⟩).congr fun s hs ↦ ?_
      have hmk : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (y', s))
          (.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x)
      have hfd_s := (hL_U₂.differentiableOn one_ne_zero (x, s)
        ⟨mem_univ _, hs⟩).hasFDerivWithinAt.comp_hasFDerivAt x hmk
        (Eventually.of_forall fun y' ↦ (And.intro (mem_univ y') hs : (y', s) ∈ U₂))
      simpa only [Function.comp_def, id_eq] using hfd_s.fderiv
    have hL_fderiv_int : ∀ v₀ : EuclideanSpace ℝ (Fin 2),
        IntervalIntegrable (fun s ↦ fderiv ℝ (fun y' ↦ J (y', s) v₀) x) volume 0 t := fun v₀ ↦
      (uIcc_of_le ht.1.le ▸ hL_fderiv_cont v₀).intervalIntegrable
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ∫ s in (0 : ℝ)..t, W₃ (z, s, t)) y (b i)) x (b i) =
          ∫ s in (0 : ℝ)..t,
            fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ W₃ (z, s, t)) y' (b i)) x (b i) := fun i ↦ by
      have hL_uIcc : ContDiffOn ℝ 1 (Function.uncurry fun y' s ↦ J (y', s) (b i))
          (Set.univ ×ˢ Set.uIcc 0 t) :=
        uIcc_of_le ht.1.le ▸ (ContinuousLinearMap.apply ℝ F (b i)).contDiff.comp_contDiffOn hJ_cd_U₂
      have heq : (fun y ↦ fderiv ℝ (fun z ↦ ∫ s in (0 : ℝ)..t, W₃ (z, s, t)) y (b i)) =
          fun y ↦ ∫ s in (0 : ℝ)..t, J (y, s) (b i) := funext fun y ↦ by
        rw [hfderiv₁ y, ContinuousLinearMap.intervalIntegral_apply (hJ_int_y y) (b i)]
      rw [heq, (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
          (f := fun y' s ↦ J (y', s) (b i)) (x₀ := x) univ_mem hL_uIcc).fderiv,
        ContinuousLinearMap.intervalIntegral_apply (hL_fderiv_int (b i)) (b i)]
      exact intervalIntegral.integral_congr fun s hs ↦ congrArg (fun φ ↦ fderiv ℝ φ x (b i))
        (funext fun y' ↦ hJ_apply (b i) y' s (uIcc_of_le ht.1.le ▸ hs))
    have hx : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..t, W₃ (y, s, t))) x :=
      (((contDiffOn_univ.mp (by
        rw [show (fun y ↦ ∫ s in (0 : ℝ)..t, W₃ (y, s, t)) = fun y ↦ waveDuhamel2D v y t from
          funext fun y ↦ (waveDuhamel2D_eq_integral_wavePoisson2D v y t).symm]
        exact (contDiffOn_waveDuhamel2D hT hv).comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun _ _ ↦ ⟨mem_univ _, ht.1.le, ht.2⟩)).contDiffAt).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hs_diff : ∀ s ∈ Icc (0 : ℝ) t,
        DifferentiableAt ℝ (fderiv ℝ (fun y ↦ W₃ (y, s, t))) x := fun s hs ↦
      (((contDiffOn_univ.mp (hW₂.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨mem_univ _, hs⟩)).contDiffAt).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hint_i : ∀ i : Fin 2, IntervalIntegrable
        (fun s ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ W₃ (z, s, t)) y' (b i)) x (b i))
        volume 0 t := fun i ↦ by
      have hc : ContinuousOn (fun s ↦ fderiv ℝ (fun y' ↦ J (y', s) (b i)) x (b i)) (Icc 0 t) :=
        (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp_continuousOn (hL_fderiv_cont (b i))
      refine (uIcc_of_le ht.1.le ▸ hc.congr fun s hs ↦ ?_).intervalIntegrable
      exact congrArg (fun φ ↦ fderiv ℝ φ x (b i)) (funext fun y' ↦ (hJ_apply (b i) y' s hs).symm)
    rw [show (fun y ↦ waveDuhamel2D v y t) = fun y ↦ ∫ s in (0 : ℝ)..t, W₃ (y, s, t) from
      funext fun y ↦ waveDuhamel2D_eq_integral_wavePoisson2D v y t,
      laplacian_eq_sum_fderiv_fderiv_apply b hx]
    simp_rw [hterm]
    rw [Fin.sum_univ_two, ← intervalIntegral.integral_add (hint_i 0) (hint_i 1)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← Fin.sum_univ_two (f := fun i ↦
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ W₃ (z, s, t)) y' (b i)) x (b i)),
      ← laplacian_eq_sum_fderiv_fderiv_apply b (hs_diff s (uIcc_of_le ht.1.le ▸ hs))]
  rw [hderiv2, hWt_self, hlap, add_sub_assoc,
    intervalIntegral.integral_congr fun s hs ↦ hWtt_eq s (uIcc_of_le ht.1.le ▸ hs),
    sub_self, add_zero]

end RegularityAndPDE

/-! ### Backward light-cone energy uniqueness -/

section LightConeUniqueness

private lemma continuousOn_radial_circleMap_integral
    {H : ℂ × ℝ → ℝ} {z₀ : ℂ} {a b c d : ℝ} (_hab : a ≤ b)
    (hH : ContinuousOn H (Set.univ ×ˢ Set.Icc c d)) :
    ContinuousOn
      (Function.uncurry fun r s ↦ r * ∫ θ in -Real.pi..Real.pi, H (circleMap z₀ r θ, s))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hcm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (circleMap z₀ q.1.1 q.2, q.1.2)) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst.fst).mul
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp)).prodMk
      (continuous_snd.comp continuous_fst)
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
      (hH.comp hcm.continuousOn fun q (hq : q ∈ (Set.Icc a b ×ˢ Set.Icc c d) ×ˢ
        Set.Icc (-Real.pi) Real.pi) ↦ ⟨mem_univ _, hq.1.2⟩)
  have hcont_int : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ θ in -Real.pi..Real.pi, H (circleMap z₀ p.1 θ, p.2))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    refine continuousOn_of_dominated (μ := volume.restrict (Ioc (-Real.pi) Real.pi))
      (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · intro p hp
      have hcont_θ : Continuous (fun θ ↦ (circleMap z₀ p.1 θ, p.2)) :=
        (continuous_const.add (continuous_const.mul
          ((Complex.continuous_ofReal.mul continuous_const).cexp))).prodMk continuous_const
      exact ((hH.comp hcont_θ.continuousOn fun _ _ ↦ ⟨mem_univ _, hp.2⟩).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact fun p hp ↦ (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        hC (p, θ) ⟨hp, Ioc_subset_Icc_self hθ⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun θ _ ↦
        hH.comp (((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
          continuous_const)).prodMk continuous_snd).continuousOn) fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  exact continuous_fst.continuousOn.mul hcont_int

private lemma closedBall_eq_annulus_zero (z₀ : ℂ) {R : ℝ} (_hR : 0 ≤ R) :
    Metric.closedBall z₀ R = {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R} := by
  ext z; simp [Metric.mem_closedBall, dist_eq_norm, norm_nonneg]

private lemma eq_zero_of_integral_closedBall_eq_zero {φ : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hφ : Continuous φ) (hnn : ∀ z, 0 ≤ φ z)
    (hint : ∫ z in Metric.closedBall z₀ R, φ z = 0) :
    φ z₀ = 0 := by
  by_contra hne
  have hpos : 0 < φ z₀ := lt_of_le_of_ne (hnn z₀) (Ne.symm hne)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp hφ.continuousAt (φ z₀ / 2) (half_pos hpos)
  set ρ : ℝ := min r₀ R
  have hρ : 0 < ρ := lt_min hr₀ hR
  have hsub : ball z₀ ρ ⊆ closedBall z₀ R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
  have hint_cb : IntegrableOn φ (closedBall z₀ R) :=
    hφ.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)
  have hle_zero : ∫ z in ball z₀ ρ, φ z ≤ 0 :=
    (setIntegral_mono_set hint_cb (ae_of_all _ hnn) hsub.eventuallySubset).trans_eq hint
  have h_lower : ∀ z ∈ ball z₀ ρ, φ z₀ / 2 ≤ φ z := fun z hz ↦ by
    have hlt := hball ((mem_ball.mp hz).trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt; linarith
  have h_const : (φ z₀ / 2) * volume.real (ball z₀ ρ) ≤ ∫ z in ball z₀ ρ, φ z :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
        (φ z₀ / 2) * volume.real (ball z₀ ρ) = ∫ _ in ball z₀ ρ, (φ z₀ / 2)).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_cb.mono_set hsub) measurableSet_ball h_lower)
  have hvol : 0 < volume.real (ball z₀ ρ) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self hρ⟩).ne' measure_ball_lt_top.ne
  linarith [mul_pos (half_pos hpos) hvol]

private lemma eval_oneForm (a b : ℝ) (v : ℂ) :
    ((a • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM +
      b • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM)
      fun _ ↦ v) = a * v.re + b * v.im := by
  simp

private lemma extDeriv_waveEnergy_form {ut ux uy : ℂ → ℝ}
    (hut : Differentiable ℝ ut) (hux : Differentiable ℝ ux) (huy : Differentiable ℝ uy) (z : ℂ) :
    let dx := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM
    let dy := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM
    extDeriv (fun ζ ↦ (-(ut ζ * uy ζ)) • dx + (ut ζ * ux ζ) • dy) z ![1, Complex.I] =
      ut z * (fderiv ℝ ux z 1 + fderiv ℝ uy z Complex.I) +
        ux z * fderiv ℝ ut z 1 + uy z * fderiv ℝ ut z Complex.I := by
  intro dx dy
  rw [extDeriv_apply_pair_of_differentiableAt
    ((((hut z).mul (huy z)).neg.smul (differentiableAt_const _)).add
      (((hut z).mul (hux z)).smul (differentiableAt_const _)))]
  rw [show (fun ζ ↦ ((-(ut ζ * uy ζ)) • dx + (ut ζ * ux ζ) • dy) fun _ ↦ Complex.I) = ut * ux from
      funext fun ζ ↦ by rw [eval_oneForm]; simp,
    show (fun ζ ↦ ((-(ut ζ * uy ζ)) • dx + (ut ζ * ux ζ) • dy) fun _ ↦ (1 : ℂ)) = -(ut * uy) from
      funext fun ζ ↦ by rw [eval_oneForm]; simp,
    ((hut z).hasFDerivAt.mul (hux z).hasFDerivAt).fderiv,
    ((hut z).hasFDerivAt.mul (huy z).hasFDerivAt).neg.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma waveEnergy_bdry_alg (T A B C S U : ℝ) (hCS : S ^ 2 + C ^ 2 = 1) :
    T * (A * C + B * S) ≤ (1 / 2 : ℝ) * (T ^ 2 + A ^ 2 + B ^ 2 + U ^ 2) := by
  have hcs : (A * C + B * S) ^ 2 ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A * S - B * C)]
  linarith [sq_nonneg (T - (A * C + B * S)), sq_nonneg U]

private lemma waveEnergy_et_bound {M A B C D E F G H : ℝ} (hM : 0 ≤ M) (hp : |B - H| ≤ M * |G|) :
    (A * B + C * D + E * F + G * A) - (A * H + C * D + E * F) ≤
      (M + 1) * ((1 / 2 : ℝ) * (A ^ 2 + C ^ 2 + E ^ 2 + G ^ 2)) := by
  have h1 : A * (B - H) ≤ M * (|A| * |G|) := (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (by ring))
  have h2 : |A| * |G| ≤ (1 / 2 : ℝ) * (A ^ 2 + G ^ 2) := by
    nlinarith [sq_nonneg (|A| - |G|), sq_abs A, sq_abs G]
  nlinarith [h1, mul_le_mul_of_nonneg_left h2 hM, sq_nonneg (A - G), sq_nonneg C, sq_nonneg E, hM]

private lemma sq_eq_zero_of_half_sum_four_sq_eq_zero {a b c d : ℝ}
    (h : (1 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 0) : d = 0 :=
  sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])

private lemma waveEnergy_slice_deriv_le {z₀ : ℂ} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    {ft fx fy ftt ftx fty f₀ lapf : ℂ → ℝ}
    (hft : ContDiff ℝ 1 ft) (hfx : ContDiff ℝ 1 fx) (hfy : ContDiff ℝ 1 fy)
    (hftt_c : Continuous ftt) (hftx_c : Continuous ftx) (hfty_c : Continuous fty)
    (hf₀_c : Continuous f₀) (hlap_c : Continuous lapf)
    (hlap_eq : ∀ z, fderiv ℝ fx z 1 + fderiv ℝ fy z Complex.I = lapf z)
    (hftx_eq : ∀ z, fderiv ℝ ft z 1 = ftx z)
    (hfty_eq : ∀ z, fderiv ℝ ft z Complex.I = fty z)
    (hpde : ∀ z ∈ closedBall z₀ r, |ftt z - lapf z| ≤ M * |f₀ z|) :
    -(r * ∫ θ in -Real.pi..Real.pi, (1 / 2 : ℝ) * (ft (circleMap z₀ r θ) ^ 2 +
        fx (circleMap z₀ r θ) ^ 2 + fy (circleMap z₀ r θ) ^ 2 + f₀ (circleMap z₀ r θ) ^ 2)) +
      ∫ z in closedBall z₀ r, (ft z * ftt z + fx z * ftx z + fy z * fty z + f₀ z * ft z) ≤
      (M + 1) * ∫ z in closedBall z₀ r,
        (1 / 2 : ℝ) * (ft z ^ 2 + fx z ^ 2 + fy z ^ 2 + f₀ z ^ 2) := by
  let dx := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM
  let dy := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM
  let ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ (-(ft z * fy z)) • dx + (ft z * fx z) • dy
  have hω_cd : ContDiff ℝ 1 ω :=
    ((hft.mul hfy).neg.smul contDiff_const).add ((hft.mul hfx).smul contDiff_const)
  have hstokes := integral_extDeriv_closedBall hr (z₀ := z₀) (r := r) (fun _ _ ↦ hω_cd.contDiffAt)
  have hext : ∀ z, extDeriv ω z ![1, Complex.I] =
      ft z * lapf z + fx z * ftx z + fy z * fty z := fun z ↦ by
    rw [show ω = _ from rfl, extDeriv_waveEnergy_form (hft.differentiable one_ne_zero)
      (hfx.differentiable one_ne_zero) (hfy.differentiable one_ne_zero) z,
      hlap_eq z, hftx_eq z, hfty_eq z]
  have hω_val : ∀ θ : ℝ, ω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * Complex.I) =
      r * (ft (circleMap z₀ r θ) *
        (fx (circleMap z₀ r θ) * Real.cos θ + fy (circleMap z₀ r θ) * Real.sin θ)) := fun θ ↦ by
    dsimp only [ω, dx, dy]
    rw [eval_oneForm]
    simp only [circleMap, zero_add, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hbdry_int : (∫ z in closedBall z₀ r, extDeriv ω z ![1, Complex.I]) ≤
      r * ∫ θ in -Real.pi..Real.pi, (1 / 2 : ℝ) * (ft (circleMap z₀ r θ) ^ 2 +
        fx (circleMap z₀ r θ) ^ 2 + fy (circleMap z₀ r θ) ^ 2 + f₀ (circleMap z₀ r θ) ^ 2) := by
    have hcm : Continuous (fun θ ↦ circleMap z₀ r θ) :=
      continuous_const.add (continuous_const.mul
        ((Complex.continuous_ofReal.mul continuous_const).cexp))
    have hcl : Continuous (fun θ ↦ ft (circleMap z₀ r θ) *
        (fx (circleMap z₀ r θ) * Real.cos θ + fy (circleMap z₀ r θ) * Real.sin θ)) :=
      (hft.continuous.comp hcm).mul (((hfx.continuous.comp hcm).mul Real.continuous_cos).add
        ((hfy.continuous.comp hcm).mul Real.continuous_sin))
    have hcr : Continuous (fun θ ↦ (1 / 2 : ℝ) * (ft (circleMap z₀ r θ) ^ 2 +
        fx (circleMap z₀ r θ) ^ 2 + fy (circleMap z₀ r θ) ^ 2 + f₀ (circleMap z₀ r θ) ^ 2)) :=
      continuous_const.mul (((((hft.continuous.comp hcm).pow 2).add
        ((hfx.continuous.comp hcm).pow 2)).add ((hfy.continuous.comp hcm).pow 2)).add
        ((hf₀_c.comp hcm).pow 2))
    have hmono : (∫ θ in -Real.pi..Real.pi, ft (circleMap z₀ r θ) *
          (fx (circleMap z₀ r θ) * Real.cos θ + fy (circleMap z₀ r θ) * Real.sin θ)) ≤
        ∫ θ in -Real.pi..Real.pi, (1 / 2 : ℝ) * (ft (circleMap z₀ r θ) ^ 2 +
          fx (circleMap z₀ r θ) ^ 2 + fy (circleMap z₀ r θ) ^ 2 + f₀ (circleMap z₀ r θ) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcl.intervalIntegrable _ _) (hcr.intervalIntegrable _ _) fun θ _ ↦
        waveEnergy_bdry_alg (ft (circleMap z₀ r θ)) (fx (circleMap z₀ r θ)) (fy (circleMap z₀ r θ))
          (Real.cos θ) (Real.sin θ) (f₀ (circleMap z₀ r θ)) (Real.sin_sq_add_cos_sq θ)
    have hstokes' : (∫ z in closedBall z₀ r, extDeriv ω z ![1, Complex.I]) =
        r * ∫ θ in -Real.pi..Real.pi, ft (circleMap z₀ r θ) *
          (fx (circleMap z₀ r θ) * Real.cos θ + fy (circleMap z₀ r θ) * Real.sin θ) := by
      rw [hstokes, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ hω_val θ
    rw [hstokes']
    exact mul_le_mul_of_nonneg_left hmono hr
  have hint_et : IntegrableOn
      (fun z ↦ ft z * ftt z + fx z * ftx z + fy z * fty z + f₀ z * ft z) (closedBall z₀ r) :=
    ((((hft.continuous.mul hftt_c).add (hfx.continuous.mul hftx_c)).add
      (hfy.continuous.mul hfty_c)).add (hf₀_c.mul hft.continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint_ext : IntegrableOn (fun z ↦ extDeriv ω z ![1, Complex.I]) (closedBall z₀ r) := by
    have hc : Continuous (fun z ↦ extDeriv ω z ![1, Complex.I]) := by
      simp_rw [hext]
      exact ((hft.continuous.mul hlap_c).add (hfx.continuous.mul hftx_c)).add
        (hfy.continuous.mul hfty_c)
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint_ed : IntegrableOn
      (fun z ↦ (1 / 2 : ℝ) * (ft z ^ 2 + fx z ^ 2 + fy z ^ 2 + f₀ z ^ 2)) (closedBall z₀ r) :=
    (continuous_const.mul (((((hft.continuous.pow 2).add (hfx.continuous.pow 2)).add
      (hfy.continuous.pow 2)).add (hf₀_c.pow 2)))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hvol : (∫ z in closedBall z₀ r, (ft z * ftt z + fx z * ftx z + fy z * fty z + f₀ z * ft z) -
        extDeriv ω z ![1, Complex.I]) ≤
      (M + 1) * ∫ z in closedBall z₀ r,
        (1 / 2 : ℝ) * (ft z ^ 2 + fx z ^ 2 + fy z ^ 2 + f₀ z ^ 2) :=
    (setIntegral_mono_on (hint_et.sub hint_ext) (hint_ed.const_mul (M + 1))
      measurableSet_closedBall fun z hz ↦ by
        dsimp only [Pi.sub_apply]; rw [hext z]; exact waveEnergy_et_bound hM (hpde z hz)).trans_eq
      (integral_const_mul _ _)
  rw [integral_sub hint_et hint_ext] at hvol
  linarith

/-- **Backward light-cone energy uniqueness** for the planar wave operator: if
`w ∈ C^2(ℝ² × [0, T))` has vanishing initial data `(w, ∂ₜ w)` on `closedBall x₀ t₀` and satisfies
`|∂ₜ² w - Δₓ w| ≤ M |w|` on `{(y, s) : s ∈ (0, t₀), y ∈ closedBall x₀ (t₀ - s)}`, then
`w x₀ t₀ = 0`. -/
theorem eq_zero_of_abs_waveOp_le {T : ℝ} (hT : 0 < T)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (Set.univ ×ˢ Set.Ico 0 T))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T)
    {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ y ∈ Metric.closedBall x₀ t₀, w y 0 = 0)
    (hw1 : ∀ y ∈ Metric.closedBall x₀ t₀, derivWithin (w y) (Set.Ici 0) 0 = 0)
    (hpde : ∀ s ∈ Set.Ioo 0 t₀, ∀ y ∈ Metric.closedBall x₀ (t₀ - s),
      |deriv (deriv (w y)) s - Δ (fun z ↦ w z s) y| ≤ M * |w y s|) :
    w x₀ t₀ = 0 := by
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact hw0 x₀ (mem_closedBall_self le_rfl)
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let z₀ : ℂ := e x₀
  let u : ℂ → ℝ → ℝ := fun z s ↦ w (e.symm z) s
  let F_u : ℂ × ℝ → ℝ := Function.uncurry u
  let U_co : Set (ℂ × ℝ) := Set.univ ×ˢ Set.Ico 0 T
  let U_oo : Set (ℂ × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hU_co_udiff : UniqueDiffOn ℝ U_co :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_Ico 0 T) (by simp [interior_Ico, hT]))
  have hU_oo_open : IsOpen U_oo := isOpen_univ.prod isOpen_Ioo
  have hU_oo_sub : U_oo ⊆ U_co := prod_mono Subset.rfl Ioo_subset_Ico_self
  have hu : ContDiffOn ℝ 2 F_u U_co :=
    hw.comp ((e.symm.toContinuousLinearEquiv.contDiff.comp
      contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  have hu_oo : ContDiffOn ℝ 2 F_u U_oo := hu.mono hU_oo_sub
  have hu0 : ∀ z ∈ closedBall z₀ t₀, u z 0 = 0 := fun z hz ↦
    hw0 (e.symm z) (by rw [mem_closedBall, ← e.symm_apply_apply x₀, e.symm.dist_map]; exact hz)
  have hu1 : ∀ z ∈ closedBall z₀ t₀, derivWithin (u z) (Ici 0) 0 = 0 := fun z hz ↦
    hw1 (e.symm z) (by rw [mem_closedBall, ← e.symm_apply_apply x₀, e.symm.dist_map]; exact hz)
  have hupde : ∀ s ∈ Ioo 0 t₀, ∀ z ∈ closedBall z₀ (t₀ - s),
      |deriv (deriv (u z)) s - Δ (fun ζ ↦ u ζ s) z| ≤ M * |u z s| := fun s hs z hz ↦ by
    have hlap : Δ (fun ζ ↦ u ζ s) z = Δ (fun y ↦ w y s) (e.symm z) :=
      congrFun (laplacian_comp_linearIsometryEquiv_right e.symm (fun y ↦ w y s)) z
    simpa only [u, hlap] using hpde s hs (e.symm z)
      (by rw [mem_closedBall, ← e.symm_apply_apply x₀, e.symm.dist_map]; exact hz)
  let D_u : ℂ × ℝ → (ℂ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ F_u U_co
  let ut : ℂ × ℝ → ℝ := fun p ↦ D_u p (0, 1)
  let ux : ℂ × ℝ → ℝ := fun p ↦ D_u p (1, 0)
  let uy : ℂ × ℝ → ℝ := fun p ↦ D_u p (Complex.I, 0)
  have hD_u : ContDiffOn ℝ 1 D_u U_co := hu.fderivWithin hU_co_udiff (by norm_num)
  have hut : ContDiffOn ℝ 1 ut U_co := hD_u.clm_apply contDiffOn_const
  have hux : ContDiffOn ℝ 1 ux U_co := hD_u.clm_apply contDiffOn_const
  have huy : ContDiffOn ℝ 1 uy U_co := hD_u.clm_apply contDiffOn_const
  let utt : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ ut p (0, 1)
  let utx : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ ut p (1, 0)
  let uty : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ ut p (Complex.I, 0)
  let uxt : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ ux p (0, 1)
  let uyt : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ uy p (0, 1)
  let uxx : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ ux p (1, 0)
  let uyy : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ uy p (Complex.I, 0)
  have hut_oo : ContDiffOn ℝ 1 ut U_oo := hut.mono hU_oo_sub
  have hux_oo : ContDiffOn ℝ 1 ux U_oo := hux.mono hU_oo_sub
  have huy_oo : ContDiffOn ℝ 1 uy U_oo := huy.mono hU_oo_sub
  have hcont_d1 : ∀ {Φ : ℂ × ℝ → ℝ}, ContDiffOn ℝ 1 Φ U_oo → ∀ v : ℂ × ℝ,
      ContinuousOn (fun p ↦ fderiv ℝ Φ p v) U_oo := fun hΦ _ ↦
    (hΦ.continuousOn_fderiv_of_isOpen hU_oo_open le_rfl).clm_apply continuousOn_const
  have hutt_cont := hcont_d1 hut_oo (0, 1)
  have hutx_cont := hcont_d1 hut_oo (1, 0)
  have huty_cont := hcont_d1 hut_oo (Complex.I, 0)
  have huxx_cont := hcont_d1 hux_oo (1, 0)
  have huyy_cont := hcont_d1 huy_oo (Complex.I, 0)
  have hD_u_eq : ∀ p ∈ U_oo, D_u p = fderiv ℝ F_u p := fun p hp ↦
    fderivWithin_of_mem_nhds (mem_of_superset (hU_oo_open.mem_nhds hp) hU_oo_sub)
  have hsnd : ∀ p ∈ U_oo, ∀ v₁ v₂ : ℂ × ℝ,
      fderiv ℝ (fun q ↦ D_u q v₁) p v₂ = fderiv ℝ (fderiv ℝ F_u) p v₂ v₁ := fun p hp v₁ v₂ ↦ by
    have hev : (fun q ↦ D_u q v₁) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F_u q v₁ :=
      Filter.eventually_of_mem (hU_oo_open.mem_nhds hp) fun q hq ↦ by dsimp only; rw [hD_u_eq q hq]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F_u) p :=
      ((hu_oo.contDiffAt (hU_oo_open.mem_nhds hp)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hfd := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ ↦ L v₂) hfd
  have hutx_symm : ∀ p ∈ U_oo, uxt p = utx p := fun p hp ↦ by
    change fderiv ℝ (fun q ↦ D_u q (1, 0)) p (0, 1) = fderiv ℝ (fun q ↦ D_u q (0, 1)) p (1, 0)
    rw [hsnd p hp (1, 0) (0, 1), hsnd p hp (0, 1) (1, 0),
      ((hu_oo.contDiffAt (hU_oo_open.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)).eq]
  have huty_symm : ∀ p ∈ U_oo, uyt p = uty p := fun p hp ↦ by
    change fderiv ℝ (fun q ↦ D_u q (Complex.I, 0)) p (0, 1) =
      fderiv ℝ (fun q ↦ D_u q (0, 1)) p (Complex.I, 0)
    rw [hsnd p hp (Complex.I, 0) (0, 1), hsnd p hp (0, 1) (Complex.I, 0),
      ((hu_oo.contDiffAt (hU_oo_open.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)).eq]
  have hfderiv_space : ∀ {Φ : ℂ × ℝ → ℝ}, ContDiffOn ℝ 1 Φ U_oo →
      ∀ z : ℂ, ∀ s ∈ Ioo 0 T, ∀ v : ℂ,
        fderiv ℝ Φ (z, s) (v, 0) = fderiv ℝ (fun ζ ↦ Φ (ζ, s)) z v := fun {Φ} hΦ z s hs v ↦ by
    have hdiff := (hΦ.differentiableOn one_ne_zero (z, s) ⟨mem_univ _, hs⟩).differentiableAt
      (hU_oo_open.mem_nhds ⟨mem_univ _, hs⟩)
    have hfd' : fderiv ℝ (fun ζ ↦ Φ (ζ, s)) z =
        (fderiv ℝ Φ (z, s)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0) := by
      simpa only [Function.comp_def, id_eq] using (hdiff.hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) s z))).fderiv
    rw [hfd']; rfl
  have hux_slice : ∀ z : ℂ, ∀ s ∈ Ioo 0 T,
      ux (z, s) = fderiv ℝ (fun ζ ↦ u ζ s) z 1 := fun z s hs ↦ by
    dsimp only [ux]
    rw [hD_u_eq (z, s) ⟨mem_univ _, hs⟩, hfderiv_space (hu_oo.of_le (by norm_num)) z s hs 1]; rfl
  have huy_slice : ∀ z : ℂ, ∀ s ∈ Ioo 0 T,
      uy (z, s) = fderiv ℝ (fun ζ ↦ u ζ s) z Complex.I := fun z s hs ↦ by
    dsimp only [uy]
    rw [hD_u_eq (z, s) ⟨mem_univ _, hs⟩,
      hfderiv_space (hu_oo.of_le (by norm_num)) z s hs Complex.I]; rfl
  have huxx_slice : ∀ z : ℂ, ∀ s ∈ Ioo 0 T, uxx (z, s) = fderiv ℝ (fun ζ ↦ ux (ζ, s)) z 1 :=
    fun z s hs ↦ hfderiv_space hux_oo z s hs 1
  have huyy_slice : ∀ z : ℂ, ∀ s ∈ Ioo 0 T,
      uyy (z, s) = fderiv ℝ (fun ζ ↦ uy (ζ, s)) z Complex.I :=
    fun z s hs ↦ hfderiv_space huy_oo z s hs Complex.I
  have hut_deriv_t : ∀ z : ℂ, ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ u z τ) (ut (z, s)) s := fun z s hs ↦ by
    have hdiff := (hu_oo.differentiableOn (by norm_num) (z, s) ⟨mem_univ _, hs⟩).differentiableAt
      (hU_oo_open.mem_nhds ⟨mem_univ _, hs⟩)
    simpa only [ut, hD_u_eq (z, s) ⟨mem_univ _, hs⟩, Function.comp_def, F_u,
      Function.uncurry_apply_pair] using
      hdiff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))
  have hutt_deriv_t : ∀ z : ℂ, ∀ s ∈ Ioo 0 T, HasDerivAt (fun τ ↦ ut (z, τ)) (utt (z, s)) s :=
    fun z s hs ↦ ((hut_oo.differentiableOn one_ne_zero (z, s) ⟨mem_univ _, hs⟩).differentiableAt
      (hU_oo_open.mem_nhds ⟨mem_univ _, hs⟩)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))
  have hlap_u : ∀ z : ℂ, ∀ s ∈ Ioo 0 T, Δ (fun ζ ↦ u ζ s) z = uxx (z, s) + uyy (z, s) := by
    intro z s hs
    have hcd2 : ContDiff ℝ 2 (fun ζ ↦ u ζ s) := by
      rw [← contDiffOn_univ]
      exact hu_oo.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, hs⟩
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun ζ ↦ u ζ s)) z :=
      (hcd2.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff,
      huxx_slice z s hs, huyy_slice z s hs]
    congr 1
    · exact congrArg (fun φ ↦ fderiv ℝ φ z 1) (funext fun ζ ↦ (hux_slice ζ s hs).symm)
    · exact congrArg (fun φ ↦ fderiv ℝ φ z Complex.I) (funext fun ζ ↦ (huy_slice ζ s hs).symm)
  have hutt_eq : ∀ z : ℂ, ∀ s ∈ Ioo 0 T, utt (z, s) = deriv (deriv (fun τ ↦ u z τ)) s := by
    intro z s hs
    have hev : deriv (fun τ ↦ u z τ) =ᶠ[𝓝 s] fun τ ↦ ut (z, τ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ (hut_deriv_t z τ hτ).deriv
    rw [hev.deriv_eq]; exact (hutt_deriv_t z s hs).deriv.symm
  have hut_zero : ∀ z ∈ closedBall z₀ t₀, ut (z, 0) = 0 := fun z hz ↦ by
    have hIco : Set.Ico (0 : ℝ) T ∈ 𝓝[Ici 0] 0 := by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds hT)
    have hd_ico : HasDerivWithinAt (u z) (ut (z, 0)) (Ico 0 T) 0 := by
      simpa only [Function.comp_def, F_u, Function.uncurry_apply_pair] using
        (hu.differentiableOn (by norm_num) (z, 0)
          ⟨mem_univ _, le_rfl, hT⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0
          ((hasDerivWithinAt_const 0 (Ico 0 T) z).prodMk (hasDerivWithinAt_id 0 (Ico 0 T)))
          fun _ hτ ↦ ⟨mem_univ _, hτ⟩
    have hd : HasDerivWithinAt (u z) (ut (z, 0)) (Ici 0) 0 := hd_ico.mono_of_mem_nhdsWithin hIco
    rw [← hd.derivWithin (uniqueDiffWithinAt_Ici 0), hu1 z hz]
  have hux_ball_zero : ∀ z ∈ ball z₀ t₀, ux (z, 0) = 0 ∧ uy (z, 0) = 0 := fun z hz ↦ by
    have hev : (fun ζ ↦ u ζ 0) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
        fun ζ hζ ↦ hu0 ζ (ball_subset_closedBall hζ)
    have hfd_zero : HasFDerivAt (fun ζ ↦ u ζ 0) 0 z :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hev
    have hmk : HasFDerivAt (fun ζ : ℂ ↦ (ζ, (0 : ℝ))) (.inl ℝ ℂ ℝ) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z)
    have hfd_u : HasFDerivAt (F_u ∘ fun ζ : ℂ ↦ (ζ, (0 : ℝ)))
        ((D_u (z, 0)).comp (.inl ℝ ℂ ℝ)) z :=
      (hu.differentiableOn (by norm_num) (z, 0)
        ⟨mem_univ _, le_rfl, hT⟩).hasFDerivWithinAt.comp_hasFDerivAt z hmk
        (Eventually.of_forall fun ζ ↦ (⟨mem_univ ζ, le_rfl, hT⟩ : (ζ, (0 : ℝ)) ∈ U_co))
    have hclm : (D_u (z, 0)).comp (.inl ℝ ℂ ℝ) = 0 := hfd_u.unique hfd_zero
    exact ⟨congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hclm, congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hclm⟩
  have hgrad_zero : ∀ z ∈ closedBall z₀ t₀, ux (z, 0) = 0 ∧ uy (z, 0) = 0 := by
    have hcx : Continuous (fun ζ : ℂ ↦ ux (ζ, 0)) :=
      hux.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, le_rfl, hT⟩
    have hcy : Continuous (fun ζ : ℂ ↦ uy (ζ, 0)) :=
      huy.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, le_rfl, hT⟩
    intro z hz
    rw [← closure_ball z₀ ht₀_pos.ne'] at hz
    exact ⟨(isClosed_eq hcx continuous_const).closure_subset_iff.mpr
        (fun ζ hζ ↦ (hux_ball_zero ζ hζ).1) hz,
      (isClosed_eq hcy continuous_const).closure_subset_iff.mpr
        (fun ζ hζ ↦ (hux_ball_zero ζ hζ).2) hz⟩
  let edens : ℂ × ℝ → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * (ut p ^ 2 + ux p ^ 2 + uy p ^ 2 + F_u p ^ 2)
  let et : ℂ × ℝ → ℝ :=
    fun p ↦ ut p * utt p + ux p * utx p + uy p * uty p + F_u p * ut p
  have hedens_cont : ContinuousOn edens U_co :=
    continuousOn_const.mul ((((hut.continuousOn.pow 2).add (hux.continuousOn.pow 2)).add
      (huy.continuousOn.pow 2)).add (hu.continuousOn.pow 2))
  have het_cont : ContinuousOn et U_oo :=
    (((hut_oo.continuousOn.mul hutt_cont).add (hux_oo.continuousOn.mul hutx_cont)).add
      (huy_oo.continuousOn.mul huty_cont)).add (hu_oo.continuousOn.mul hut_oo.continuousOn)
  have hedens_nonneg : ∀ p, 0 ≤ edens p := fun p ↦ by dsimp [edens]; positivity
  let E : ℝ → ℝ := fun s ↦ ∫ z in closedBall z₀ (t₀ - s), edens (z, s)
  let E' : ℝ → ℝ := fun s ↦
    -((t₀ - s) * ∫ θ in -Real.pi..Real.pi, edens (circleMap z₀ (t₀ - s) θ, s)) +
      ∫ z in closedBall z₀ (t₀ - s), et (z, s)
  have hE0 : E 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [sub_zero] at hz
    simp only [edens, hut_zero z hz, (hgrad_zero z hz).1, (hgrad_zero z hz).2, hu0 z hz, F_u,
      Function.uncurry_apply_pair]
    norm_num
  have hE_polar : ∀ s ∈ Icc 0 t₀, E s = ∫ r in (0 : ℝ)..(t₀ - s),
      r * ∫ θ in -Real.pi..Real.pi, edens (circleMap z₀ r θ, s) := by
    intro s hs
    have hsub : 0 ≤ t₀ - s := sub_nonneg.mpr hs.2
    have hcont_z : ContinuousOn (fun z : ℂ ↦ edens (z, s))
        {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ t₀ - s} :=
      hedens_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨mem_univ _, hs.1, hs.2.trans_lt ht₀.2⟩
    have hint_z : IntegrableOn (fun z : ℂ ↦ edens (z, s))
        {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ t₀ - s} :=
      hcont_z.integrableOn_compact
        (closedBall_eq_annulus_zero z₀ hsub ▸ isCompact_closedBall _ _)
    dsimp [E]
    rw [closedBall_eq_annulus_zero z₀ hsub,
      integral_annulus_eq_integral_circleMap le_rfl hsub hint_z]
    simp_rw [smul_eq_mul]
  have hE_cont : ContinuousOn E (Icc 0 t₀) := by
    have hF_pol := continuousOn_radial_circleMap_integral ht₀_pos.le (z₀ := z₀)
      (hedens_cont.mono fun p hp ↦ ⟨mem_univ _, hp.2.1, hp.2.2.trans_lt ht₀.2⟩)
    exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF_pol
      ⟨le_rfl, ht₀_pos.le⟩ (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t₀ hs.1⟩).congr fun s hs ↦ hE_polar s hs
  have hE_deriv : ∀ s ∈ Ioo 0 t₀, HasDerivAt E (E' s) s := by
    intro s hs
    set δ : ℝ := min (s / 2) ((t₀ - s) / 2)
    have hδ : 0 < δ := lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2))
    have hI_sub : Icc (s - δ) (s + δ) ⊆ Ioo 0 t₀ := fun τ hτ ↦
      ⟨by dsimp [δ] at hτ; linarith [hτ.1, min_le_left (s / 2) ((t₀ - s) / 2), hs.1],
        by dsimp [δ] at hτ; linarith [hτ.2, min_le_right (s / 2) ((t₀ - s) / 2), hs.2]⟩
    have hI_sub_T : Icc (s - δ) (s + δ) ⊆ Ioo 0 T := fun τ hτ ↦
      ⟨(hI_sub hτ).1, (hI_sub hτ).2.trans ht₀.2⟩
    have hF_pol := continuousOn_radial_circleMap_integral ht₀_pos.le (z₀ := z₀)
      (hedens_cont.mono fun p hp ↦ ⟨mem_univ _, (hI_sub_T hp.2).1.le, (hI_sub_T hp.2).2⟩)
    have hFt_pol := continuousOn_radial_circleMap_integral ht₀_pos.le (z₀ := z₀)
      (het_cont.mono fun p hp ↦ ⟨mem_univ _, hI_sub_T hp.2⟩)
    have hderiv_r : ∀ r ∈ Icc 0 t₀, ∀ τ ∈ Icc (s - δ) (s + δ),
        HasDerivAt (fun τ' ↦ r * ∫ θ in -Real.pi..Real.pi, edens (circleMap z₀ r θ, τ'))
          (r * ∫ θ in -Real.pi..Real.pi, et (circleMap z₀ r θ, τ)) τ := by
      intro r _ τ hτ
      have hτ_oo : τ ∈ Ioo 0 T := hI_sub_T hτ
      let G_pol : ℝ × ℝ → ℝ := fun q ↦ edens (circleMap z₀ r q.2, q.1)
      have hG_cd : ContDiffOn ℝ 1 G_pol (Ioo 0 T ×ˢ Set.univ) := by
        have hcm : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (circleMap z₀ r q.2, q.1)) :=
          (contDiff_const.add (contDiff_const.mul
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
              contDiff_const).cexp)).prodMk contDiff_fst
        have hedens_cd : ContDiffOn ℝ 1 edens U_oo :=
          contDiffOn_const.mul ((((hut_oo.pow 2).add (hux_oo.pow 2)).add (huy_oo.pow 2)).add
            ((hu_oo.of_le (by norm_num)).pow 2))
        exact hedens_cd.comp hcm.contDiffOn fun q hq ↦ ⟨mem_univ _, hq.1⟩
      have hpara := hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioo.prod isOpen_univ) hG_cd
        (a := -Real.pi) (b := Real.pi) (x₀ := τ) fun q hq ↦
        ⟨(Set.mem_singleton_iff.mp hq.1).symm ▸ hτ_oo, mem_univ _⟩
      have hd_t : ∀ {Φ : ℂ × ℝ → ℝ}, ContDiffOn ℝ 1 Φ U_oo → ∀ ζ : ℂ,
          HasDerivAt (fun τ' ↦ Φ (ζ, τ')) (fderiv ℝ Φ (ζ, τ) (0, 1)) τ := by
        intro Φ hΦ ζ
        have hdiff := (hΦ.differentiableOn one_ne_zero (ζ, τ) ⟨mem_univ _, hτ_oo⟩).differentiableAt
          (hU_oo_open.mem_nhds ⟨mem_univ _, hτ_oo⟩)
        exact hdiff.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ ζ).prodMk (hasDerivAt_id' τ))
      have hd_eq : ∀ θ : ℝ, fderiv ℝ G_pol (τ, θ) (1, 0) = et (circleMap z₀ r θ, τ) := by
        intro θ
        let ζ := circleMap z₀ r θ
        have hζ_mem : (ζ, τ) ∈ U_oo := ⟨mem_univ _, hτ_oo⟩
        have hd_g : HasDerivAt (fun τ' ↦ G_pol (τ', θ)) (fderiv ℝ G_pol (τ, θ) (1, 0)) τ := by
          have hdiff := (hG_cd.differentiableOn one_ne_zero (τ, θ)
            ⟨hτ_oo, mem_univ _⟩).differentiableAt
            ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ_oo, mem_univ _⟩)
          simpa only [Function.comp_def] using
            hdiff.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ θ))
        have hd_ed : HasDerivAt (fun τ' ↦ G_pol (τ', θ)) (et (ζ, τ)) τ := by
          have hpow := (((((hutt_deriv_t ζ τ hτ_oo).pow 2).add ((hd_t hux_oo ζ).pow 2)).add
            ((hd_t huy_oo ζ).pow 2)).add ((hut_deriv_t ζ τ hτ_oo).pow 2)).const_mul (1 / 2 : ℝ)
          refine hpow.congr_deriv ?_
          dsimp [et, F_u]
          rw [show fderiv ℝ ux (ζ, τ) (0, 1) = utx (ζ, τ) from hutx_symm (ζ, τ) hζ_mem,
            show fderiv ℝ uy (ζ, τ) (0, 1) = uty (ζ, τ) from huty_symm (ζ, τ) hζ_mem]
          ring
        exact hd_g.unique hd_ed
      have hcongr : (∫ θ in -Real.pi..Real.pi, fderiv ℝ G_pol (τ, θ) (1, 0)) =
          ∫ θ in -Real.pi..Real.pi, et (circleMap z₀ r θ, τ) :=
        intervalIntegral.integral_congr fun θ _ ↦ hd_eq θ
      rw [hcongr] at hpara
      exact hpara.2.const_mul r
    have hmem_s : ∀ᶠ τ in 𝓝 s, t₀ - τ ∈ Icc (0 : ℝ) t₀ := by
      filter_upwards [Icc_mem_nhds
        (by dsimp [δ]; linarith [min_le_left (s / 2) ((t₀ - s) / 2), hs.1] : s - δ < s)
        (by dsimp [δ]; linarith [min_le_right (s / 2) ((t₀ - s) / 2), hs.2] : s < s + δ)]
        with τ hτ
      have hτ_oo := hI_sub hτ
      exact ⟨sub_nonneg.mpr hτ_oo.2.le, sub_le_self t₀ hτ_oo.1.le⟩
    have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF_pol hFt_pol
      hderiv_r ⟨le_rfl, ht₀_pos.le⟩ hmem_s ((hasDerivAt_id' s).const_sub t₀)
    have hev_E : (fun τ ↦ ∫ r in (0 : ℝ)..(t₀ - τ),
        r * ∫ θ in -Real.pi..Real.pi, edens (circleMap z₀ r θ, τ)) =ᶠ[𝓝 s] E :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦
        (hE_polar τ (Ioo_subset_Icc_self hτ)).symm
    have hE_pol_s : (∫ r in (0 : ℝ)..(t₀ - s),
        r * ∫ θ in -Real.pi..Real.pi, et (circleMap z₀ r θ, s)) =
        ∫ z in closedBall z₀ (t₀ - s), et (z, s) := by
      have hsub : 0 ≤ t₀ - s := sub_nonneg.mpr hs.2.le
      have hcont_z : ContinuousOn (fun z : ℂ ↦ et (z, s))
          {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ t₀ - s} :=
        het_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨mem_univ _, hs.1, hs.2.trans ht₀.2⟩
      have hint_z : IntegrableOn (fun z : ℂ ↦ et (z, s))
          {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ t₀ - s} :=
        hcont_z.integrableOn_compact
          (closedBall_eq_annulus_zero z₀ hsub ▸ isCompact_closedBall _ _)
      rw [closedBall_eq_annulus_zero z₀ hsub,
        integral_annulus_eq_integral_circleMap le_rfl hsub hint_z]
      simp_rw [smul_eq_mul]
    rw [hev_E.hasDerivAt_iff, hE_pol_s] at hleib
    convert hleib using 1
    dsimp [E']
    ring
  have hE'_ineq : ∀ s ∈ Ioo 0 t₀, E' s ≤ (M + 1) * E s := by
    intro s hs
    have hs_T : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht₀.2⟩
    have hslice_cd : ∀ {Φ : ℂ × ℝ → ℝ}, ContDiffOn ℝ 1 Φ U_oo →
        ContDiff ℝ 1 (fun z ↦ Φ (z, s)) := fun hΦ ↦ contDiffOn_univ.mp
      (hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, hs_T⟩)
    have hslice_c : ∀ {Φ : ℂ × ℝ → ℝ}, ContinuousOn Φ U_oo → Continuous (fun z ↦ Φ (z, s)) :=
      fun hΦ ↦ hΦ.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hs_T⟩
    have hlap_c : Continuous (fun z ↦ Δ (fun ζ ↦ u ζ s) z) := by
      simp_rw [hlap_u _ s hs_T]
      exact (hslice_c huxx_cont).add (hslice_c huyy_cont)
    dsimp only [E', E, et, edens]
    exact waveEnergy_slice_deriv_le (sub_nonneg.mpr hs.2.le) hM
      (ft := fun z ↦ ut (z, s)) (fx := fun z ↦ ux (z, s)) (fy := fun z ↦ uy (z, s))
      (ftt := fun z ↦ utt (z, s)) (ftx := fun z ↦ utx (z, s)) (fty := fun z ↦ uty (z, s))
      (f₀ := fun z ↦ F_u (z, s)) (lapf := fun z ↦ Δ (fun ζ ↦ u ζ s) z)
      (hslice_cd hut_oo) (hslice_cd hux_oo) (hslice_cd huy_oo) (hslice_c hutt_cont)
      (hslice_c hutx_cont) (hslice_c huty_cont)
      (hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, hs_T.1.le, hs_T.2⟩) hlap_c
      (fun z ↦ by rw [← huxx_slice z s hs_T, ← huyy_slice z s hs_T, hlap_u z s hs_T])
      (fun z ↦ (hfderiv_space hut_oo z s hs_T 1).symm)
      (fun z ↦ (hfderiv_space hut_oo z s hs_T Complex.I).symm)
      (fun z hz ↦ by
        simpa only [← hutt_eq z s hs_T, F_u, Function.uncurry_apply_pair] using hupde s hs z hz)
  have hE_zero : ∀ s ∈ Ioo 0 t₀, E s = 0 := fun s hs ↦ by
    have hbd : ∀ ε ∈ Ioo 0 s, E s ≤ E ε * Real.exp ((M + 1) * (s - ε)) := fun ε hε ↦ by
      have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := E')
        (δ := E ε) (K := M + 1) (ε := 0) (a := ε) (b := s)
        (hE_cont.mono (Icc_subset_Icc hε.1.le hs.2.le)) (fun τ hτ r hr ↦ (hE_deriv τ
          ⟨hε.1.trans_le hτ.1, hτ.2.trans hs.2⟩).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
        (fun τ hτ ↦ by simpa only [add_zero] using hE'_ineq τ ⟨hε.1.trans_le hτ.1, hτ.2.trans hs.2⟩)
        s ⟨hε.2.le, le_rfl⟩
      rwa [gronwallBound_ε0] at hgr
    have htend_rhs : Tendsto (fun ε ↦ E ε * Real.exp ((M + 1) * (s - ε))) (𝓝[>] 0)
        (𝓝 (E 0 * Real.exp ((M + 1) * (s - 0)))) :=
      ((hE_cont 0 ⟨le_rfl, ht₀_pos.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_pos) fun _ h ↦ ⟨h.1.le, h.2.le⟩))).mul
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt
          (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt).tendsto
    rw [hE0, zero_mul] at htend_rhs
    have hE_le : E s ≤ 0 :=
      ge_of_tendsto htend_rhs (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε ↦ hbd ε hε)
    have hE_nn : 0 ≤ E s :=
      setIntegral_nonneg measurableSet_closedBall fun z _ ↦ hedens_nonneg (z, s)
    linarith
  have hu_oo_zero : ∀ s ∈ Ioo 0 t₀, u z₀ s = 0 := fun s hs ↦ by
    have hed_c : Continuous (fun z ↦ edens (z, s)) :=
      hedens_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, hs.1.le, hs.2.trans ht₀.2⟩
    have hEs : ∫ z in closedBall z₀ (t₀ - s), edens (z, s) = 0 := hE_zero s hs
    have hed0 := @eq_zero_of_integral_closedBall_eq_zero (fun z ↦ edens (z, s)) z₀ (t₀ - s)
      (sub_pos.mpr hs.2) hed_c (fun z ↦ hedens_nonneg (z, s)) hEs
    exact sq_eq_zero_of_half_sum_four_sq_eq_zero (by dsimp only [edens] at hed0; exact hed0)
  have htend_u : Tendsto (fun s ↦ u z₀ s) (𝓝[<] t₀) (𝓝 (u z₀ t₀)) :=
    ((hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨mem_univ _, hs⟩) t₀ ht₀).tendsto.mono_left (nhdsWithin_le_of_mem
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦ ⟨hs.1.le, hs.2.trans ht₀.2⟩))
  simpa only [u, z₀, e.symm_apply_apply] using tendsto_nhds_unique htend_u
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦
      (hu_oo_zero s hs).symm))

end LightConeUniqueness

/-! ### Duhamel representation and finite propagation speed -/

section RepresentationAndFiniteSpeed

/-- **Duhamel representation theorem.** Any classical solution `u ∈ C^2(ℝ² × [0, T))` of the
inhomogeneous wave Cauchy problem `∂ₜ² u - Δₓ u = v` with `u(·, 0) = f ∈ C^3(ℝ²)` and
`∂ₜ u(·, 0) = g ∈ C^2(ℝ²)` coincides with `wavePoisson2D f g t x + waveDuhamel2D v x t`. -/
theorem eq_wavePoisson2D_add_waveDuhamel2D {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T))
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (hu0 : ∀ x, u x 0 = f x)
    (hu1 : ∀ x, derivWithin (u x) (Set.Ici 0) 0 = g x)
    (hpde : ∀ x, ∀ t ∈ Set.Ioo 0 T, deriv (deriv (u x)) t - Δ (fun y ↦ u y t) x = v x t) :
    ∀ x, ∀ t ∈ Set.Ico 0 T, u x t = wavePoisson2D f g t x + waveDuhamel2D v x t := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun x t ↦ u x t - (wavePoisson2D f g t x + waveDuhamel2D v x t)
  have hp_cd : ContDiff ℝ 2 (Function.uncurry fun x t ↦ wavePoisson2D f g t x) :=
    (contDiff_wavePoisson2D (k := 2) hf hg).comp (contDiff_snd.prodMk contDiff_fst)
  have hd_cd : ContDiffOn ℝ 2 (Function.uncurry fun x t ↦ waveDuhamel2D v x t)
      (Set.univ ×ˢ Set.Ico 0 T) := contDiffOn_waveDuhamel2D hT hv
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Set.univ ×ˢ Set.Ico 0 T) :=
    hu.sub (hp_cd.contDiffOn.add hd_cd)
  have hIco_nhds : Set.Ico (0 : ℝ) T ∈ 𝓝[Set.Ici 0] 0 :=
    Ici_inter_Iio (b := T) ▸ inter_mem_nhdsWithin _ (Iio_mem_nhds hT)
  have hw0 : ∀ y, w y 0 = 0 := fun y ↦ by
    simp [w, hu0 y, wavePoisson2D_self (hf.of_le (by norm_num)) hg.continuous y]
  have hw1 : ∀ y, derivWithin (w y) (Set.Ici 0) 0 = 0 := fun y ↦ by
    have hdw : ∀ {φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ},
        ContDiffOn ℝ 2 φ (Set.univ ×ˢ Set.Ico 0 T) →
        DifferentiableWithinAt ℝ (fun τ ↦ φ (y, τ)) (Set.Ici 0) 0 := fun hφ ↦
      ((hφ.comp (contDiff_const (c := y) |>.prodMk contDiff_id).contDiffOn
        fun _ h ↦ ⟨mem_univ _, h⟩).differentiableOn (by norm_num) 0
        ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin hIco_nhds
    have hdu' : HasDerivWithinAt (u y) (g y) (Set.Ici 0) 0 := by
      simpa [hu1 y] using (hdw hu).hasDerivWithinAt
    have hdp : DifferentiableAt ℝ (fun t ↦ wavePoisson2D f g t y) 0 :=
      ((contDiff_wavePoisson2D (k := 2) hf hg).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) 0
    have hdp' : HasDerivWithinAt (fun t ↦ wavePoisson2D f g t y) (g y) (Set.Ici 0) 0 := by
      simpa [deriv_wavePoisson2D_self (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) y] using
        hdp.hasDerivAt.hasDerivWithinAt
    have hdd' : HasDerivWithinAt (waveDuhamel2D v y) 0 (Set.Ici 0) 0 := by
      simpa [derivWithin_waveDuhamel2D_zero hT hv y] using (hdw hd_cd).hasDerivWithinAt
    change derivWithin (u y - ((fun t ↦ wavePoisson2D f g t y) + waveDuhamel2D v y))
      (Set.Ici 0) 0 = 0
    simpa only [sub_self, add_zero] using
      (hdu'.sub (hdp'.add hdd')).derivWithin (uniqueDiffWithinAt_Ici 0)
  intro x t ht
  refine sub_eq_zero.mp (eq_zero_of_abs_waveOp_le hT hw_cd ht le_rfl (fun y _ ↦ hw0 y)
    (fun y _ ↦ hw1 y) fun s hs y _ ↦ ?_)
  have hs_T : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hdt : deriv (deriv (w y)) s = deriv (deriv (u y)) s -
      (deriv (deriv (fun τ ↦ wavePoisson2D f g τ y)) s + deriv (deriv (waveDuhamel2D v y)) s) := by
    have h1_cd : ContDiffOn ℝ 2 (u y) (Ioo 0 T) := hu.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h ↦ ⟨mem_univ _, Ioo_subset_Ico_self h⟩
    have h2_cd : ContDiffOn ℝ 2 (fun τ ↦ wavePoisson2D f g τ y) (Ioo 0 T) :=
      (hp_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have h3_cd : ContDiffOn ℝ 2 (waveDuhamel2D v y) (Ioo 0 T) := hd_cd.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h ↦ ⟨mem_univ _, Ioo_subset_Ico_self h⟩
    have hev1 : ∀ {φ : ℝ → ℝ}, ContDiffOn ℝ 2 φ (Ioo 0 T) →
        ∀ τ ∈ Ioo 0 T, DifferentiableAt ℝ φ τ ∧ DifferentiableAt ℝ (deriv φ) τ := fun hφ τ hτ ↦
      ⟨(hφ.differentiableOn (by norm_num) τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ),
        ((hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
          one_ne_zero τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)⟩
    have hev_d : deriv (w y) =ᶠ[𝓝 s] fun τ ↦ deriv (u y) τ -
        (deriv (fun r ↦ wavePoisson2D f g r y) τ + deriv (waveDuhamel2D v y) τ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_T) fun τ hτ ↦
        ((hev1 h1_cd τ hτ).1.hasDerivAt.sub
          ((hev1 h2_cd τ hτ).1.hasDerivAt.add (hev1 h3_cd τ hτ).1.hasDerivAt)).deriv
    rw [hev_d.deriv_eq]
    exact ((hev1 h1_cd s hs_T).2.hasDerivAt.sub
      ((hev1 h2_cd s hs_T).2.hasDerivAt.add (hev1 h3_cd s hs_T).2.hasDerivAt)).deriv
  have hsp : Δ (fun z' ↦ w z' s) y = Δ (fun z' ↦ u z' s) y -
      (Δ (fun z' ↦ wavePoisson2D f g s z') y + Δ (fun z' ↦ waveDuhamel2D v z' s) y) := by
    have hsp_cd : ∀ {Φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ},
        ContDiffOn ℝ 2 Φ (Set.univ ×ˢ Set.Ico 0 T) → ContDiff ℝ 2 (fun z' ↦ Φ (z', s)) :=
      fun hΦ ↦ contDiffOn_univ.mp (hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨mem_univ _, Ioo_subset_Ico_self hs_T⟩)
    have hc1 : ContDiff ℝ 2 (fun z' ↦ u z' s) := hsp_cd hu
    have hc2 : ContDiff ℝ 2 (fun z' ↦ wavePoisson2D f g s z') := hsp_cd hp_cd.contDiffOn
    have hc3 : ContDiff ℝ 2 (fun z' ↦ waveDuhamel2D v z' s) := hsp_cd hd_cd
    have hfd_ev : fderiv ℝ (fun z' ↦ w z' s) =ᶠ[𝓝 y] fun z' ↦
        fderiv ℝ (fun a ↦ u a s) z' -
          (fderiv ℝ (fun a ↦ wavePoisson2D f g s a) z' +
            fderiv ℝ (fun a ↦ waveDuhamel2D v a s) z') :=
      Eventually.of_forall fun z' ↦ ((hc1.differentiable (by norm_num) z').hasFDerivAt.sub
        ((hc2.differentiable (by norm_num) z').hasFDerivAt.add
          (hc3.differentiable (by norm_num) z').hasFDerivAt)).fderiv
    have hfd2 : ∀ {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 2 ψ →
        DifferentiableAt ℝ (fderiv ℝ ψ) y := fun hψ ↦
      (hψ.contDiffAt.fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hfd_sub : fderiv ℝ (fun z' ↦ fderiv ℝ (fun a ↦ u a s) z' -
          (fderiv ℝ (fun a ↦ wavePoisson2D f g s a) z' +
            fderiv ℝ (fun a ↦ waveDuhamel2D v a s) z')) y =
        fderiv ℝ (fderiv ℝ fun z' ↦ u z' s) y -
          (fderiv ℝ (fderiv ℝ fun z' ↦ wavePoisson2D f g s z') y +
            fderiv ℝ (fderiv ℝ fun z' ↦ waveDuhamel2D v z' s) y) :=
      ((hfd2 hc1).hasFDerivAt.sub ((hfd2 hc2).hasFDerivAt.add (hfd2 hc3).hasFDerivAt)).fderiv
    rw [laplacian_eq_traceL, laplacian_eq_traceL, laplacian_eq_traceL, laplacian_eq_traceL,
      hfd_ev.fderiv_eq, hfd_sub, map_sub, map_add]
  rw [hdt, hsp]
  simp [show (deriv (deriv (u y)) s - (deriv (deriv (fun τ ↦ wavePoisson2D f g τ y)) s +
      deriv (deriv (waveDuhamel2D v y)) s)) - (Δ (fun z' ↦ u z' s) y -
      (Δ (fun z' ↦ wavePoisson2D f g s z') y +
        Δ (fun z' ↦ waveDuhamel2D v z' s) y)) = 0 by
    linarith [wavePoisson2D_waveEq hf hg s y, waveDuhamel2D_waveEq hT hv y hs_T, hpde y s hs_T]]

/-- **Finite speed of propagation** for the semilinear wave equation `∂ₜ² u - Δₓ u = u²`:
if `u ∈ C^2(ℝ² × [0, T))` solves `∂ₜ² u - Δₓ u = u²` inside the backward light cone
`{(y, s) : s ∈ (0, t₀), y ∈ closedBall x₀ (t₀ - s)}` and has vanishing initial data `(u, ∂ₜ u)` on
`closedBall x₀ t₀`, then `u x₀ t₀ = 0`. -/
theorem eq_zero_of_waveOp_eq_sq_of_lt {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T)
    (hu0 : ∀ y ∈ Metric.closedBall x₀ t₀, u y 0 = 0)
    (hu1 : ∀ y ∈ Metric.closedBall x₀ t₀, derivWithin (u y) (Set.Ici 0) 0 = 0)
    (hpde : ∀ s ∈ Set.Ioo 0 t₀, ∀ y ∈ Metric.closedBall x₀ (t₀ - s),
      deriv (deriv (u y)) s - Δ (fun z ↦ u z s) y = u y s ^ 2) :
    u x₀ t₀ = 0 := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ t₀).prod isCompact_Icc).exists_bound_of_continuousOn
    (hu.continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2.1, hp.2.2.trans_lt ht₀.2⟩)
  refine eq_zero_of_abs_waveOp_le hT hu ht₀ ((norm_nonneg _).trans
    (hM (x₀, 0) ⟨mem_closedBall_self ht₀.1, left_mem_Icc.mpr ht₀.1⟩)) hu0 hu1 fun s hs y hy ↦ ?_
  have hbd := hM (y, s) ⟨closedBall_subset_closedBall (sub_le_self t₀ hs.1.le) hy, hs.1.le, hs.2.le⟩
  rw [hpde s hs y hy, abs_pow, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using hbd) (abs_nonneg _)

end RepresentationAndFiniteSpeed

/-! ### Non-vacuity witness -/

section Witness

/-- **Non-vacuity witness** for `PlanarWave.waveDuhamel2D`: for `v = 1`, `u(x, t) = t ^ 2 / 2`
solves `∂ₜ² u - Δₓ u = 1`. -/
theorem waveDuhamel2D_witness_const_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) x t = t ^ 2 / 2 ∧
      deriv (deriv (waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) x)) t -
        Δ (fun y ↦ waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y t) x = 1 := by
  have heval : ∀ (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y τ = τ ^ 2 / 2 := fun y τ ↦ by
    rw [waveDuhamel2D_def, smul_eq_mul]
    simp_rw [smul_eq_mul, mul_one, integral_ball_inv_sqrt_one_sub_norm_sq,
      intervalIntegral.integral_mul_const, show (∫ s in (0 : ℝ)..τ, τ - s) =
        ∫ s in (0 : ℝ)..τ, (fun _ ↦ τ) s - id s from rfl,
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, id_eq, integral_id,
      zero_pow two_ne_zero]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨heval x t, ?_⟩
  rw [show waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) x = fun τ : ℝ ↦ τ ^ 2 / 2 from funext (heval x),
    show deriv (fun τ : ℝ ↦ τ ^ 2 / 2) = fun τ : ℝ ↦ τ from funext fun τ ↦
      (by simpa using (hasDerivAt_pow 2 τ).div_const 2 :
        HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) τ τ).deriv,
    deriv_id'', show (fun y ↦ waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y t) = fun _ ↦ t ^ 2 / 2 from
      funext fun y ↦ heval y t, laplacian_eq_traceL]
  simp

end Witness
end PlanarWave
end

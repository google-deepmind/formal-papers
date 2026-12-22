/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Single-Layer Heat Potentials on Moving Curves and Unified Normal-Derivative Jump

Single-layer heat potentials `curvePotential T γ μ` along moving curves `γ` with bounded measurable
densities `μ` on `[0, T]`, off-curve `C^{2,1}` regularity via causal kernel vanishing across
`t = τ`, and the unified two-sided normal-derivative jump formula along Lipschitz curves
(under standard Lean axioms):

1. **Weakly singular square-root integrals** (`intervalIntegrable_inv_sqrt_sub`,
   `integral_inv_sqrt_sub`) and Lipschitz spatial difference bound for `causalHeatKernelX`.
2. **Causal single-layer curve potential and derivatives** (`curvePotential`, `curvePotentialX`,
   `curvePotentialXX`): horizon truncation `[0, T] → [0, t]`, horizon invariance, reflection
   symmetry, joint continuity on `ℝ × (-∞, T]`, and uniform spatial decay as `x → +∞`.
3. **Off-curve `C^{2,1}` smoothness and heat equation**: at every `(x₀, t₀)` with `x₀ ≠ γ(t₀)`,
   `curvePotentialX` and `curvePotentialXX` are jointly continuous and `∂_t S = ∂_{xx} S`.
4. **Unified normal-derivative jump along Lipschitz curves** (`tendsto_curvePotentialX_gt`,
   `tendsto_curvePotentialX_lt`): joint non-tangential/parabolic limits
   `∓(1/2) μ(t₀) + S_x(γ(t₀), t₀)` from `{x > γ(t)}` and `{x < γ(t)}` at continuity points
   `t₀ ∈ (0, T]` of `μ`.

## Main declarations

- `PaperLib.PDE.integral_inv_sqrt_sub`.
- `PaperLib.PDE.curvePotential`,
  `PaperLib.PDE.curvePotentialX`,
  `PaperLib.PDE.curvePotentialXX`.
- `PaperLib.PDE.continuousOn_curvePotential`,
  `PaperLib.PDE.abs_curvePotential_le_div_sub`,
  `PaperLib.PDE.offCurve_c21_curvePotential`.
- `PaperLib.PDE.tendsto_curvePotentialX_gt`,
  `PaperLib.PDE.tendsto_curvePotentialX_lt`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Weakly Singular Square-Root Integrals and Kernel Difference Bounds -/

/-- Interval integrability of `τ ↦ (√(b - τ))⁻¹` on `[a, b]` for `a ≤ b`. -/
theorem intervalIntegrable_inv_sqrt_sub {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.sqrt (b - τ))⁻¹) volume a b := by
  have hrpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume (b - a) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hcomp : IntervalIntegrable (fun τ : ℝ ↦ (b - τ) ^ (-1 / 2 : ℝ)) volume a b := by
    have h1 := hrpow.comp_sub_left b
    rwa [sub_sub_cancel, sub_zero] at h1
  refine hcomp.congr_ae ?_
  have hae : ∀ᵐ τ : ℝ ∂volume, τ ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hae] with τ hne hτ
  rw [Set.uIoc_of_le hab] at hτ
  have hpos : 0 < b - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]

/-- Exact weakly singular integral `∫ τ in a..b, (√(b - τ))⁻¹ = 2 * √(b - a)` for `a ≤ b`. -/
theorem integral_inv_sqrt_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in a..b, (Real.sqrt (b - τ))⁻¹ = 2 * Real.sqrt (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let Φ : ℝ → ℝ := fun τ ↦ -2 * Real.sqrt (b - τ)
    have hΦ_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt Φ ((Real.sqrt (b - τ))⁻¹) τ := by
      intro τ hτ
      have hpos : 0 < b - τ := sub_pos.mpr hτ.2
      have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1) τ := by
        simpa using (hasDerivAt_id' τ).const_sub b
      have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (b - s))
          (-1 / (2 * Real.sqrt (b - τ))) τ := by
        simpa [div_eq_mul_inv, mul_comm] using hsub.sqrt hpos.ne'
      refine (hsq.const_mul (-2)).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hΦ_cont : Continuous Φ :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    have hta : Tendsto Φ (𝓝[>] a) (𝓝 (Φ a)) :=
      (hΦ_cont.tendsto a).mono_left nhdsWithin_le_nhds
    have htb : Tendsto Φ (𝓝[<] b) (𝓝 (Φ b)) :=
      (hΦ_cont.tendsto b).mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hΦ_deriv
      (intervalIntegrable_inv_sqrt_sub hlt.le) hta htb
    rw [hftc]
    simp [Φ]

/-- Spatial difference bound on `causalHeatKernelX` via `abs_causalHeatKernelXX_le`: for `0 < σ`,
`|causalHeatKernelX w₁ σ - causalHeatKernelX w₂ σ| ≤ |w₁ - w₂| / (2 * √π * σ * √σ)`. -/
theorem abs_causalHeatKernelX_sub_le (w₁ w₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    |causalHeatKernelX w₁ σ - causalHeatKernelX w₂ σ| ≤
      |w₁ - w₂| / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y ↦ causalHeatKernelX y σ)
    (f' := fun y ↦ causalHeatKernelXX y σ)
    (s := Set.univ) (x := w₂) (y := w₁)
    (C := 1 / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ))
    (fun y _ ↦ (hasDerivAt_causalHeatKernelX_x y σ).hasDerivWithinAt)
    (fun y _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_causalHeatKernelXX_le y hσ)
    convex_univ trivial trivial
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |causalHeatKernelX w₁ σ - causalHeatKernelX w₂ σ| ≤
        (1 / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ)) * |w₁ - w₂| := hmvt
    _ = |w₁ - w₂| / (2 * Real.sqrt Real.pi * σ * Real.sqrt σ) := by ring


/-! ### 2. Single-Layer Curve Potentials, Measurability, Continuity, and Spatial Decay -/

/-- Causal single-layer heat potential on horizon `[0, T]` along curve `γ` with density `μ`. -/
noncomputable def curvePotential (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, causalHeatKernel (x - γ τ) (t - τ) * μ τ

/-- Definitional unfolding of `curvePotential`. -/
theorem curvePotential_def (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotential T γ μ x t =
      ∫ τ in (0 : ℝ)..T, causalHeatKernel (x - γ τ) (t - τ) * μ τ := by rfl

/-- First spatial derivative integral (and on-curve direct value at `x = γ t`) of
`curvePotential`. -/
noncomputable def curvePotentialX (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, causalHeatKernelX (x - γ τ) (t - τ) * μ τ

/-- Definitional unfolding of `curvePotentialX`. -/
theorem curvePotentialX_def (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotentialX T γ μ x t =
      ∫ τ in (0 : ℝ)..T, causalHeatKernelX (x - γ τ) (t - τ) * μ τ := by rfl

/-- Second spatial (and off-curve temporal) derivative integral of `curvePotential`. -/
noncomputable def curvePotentialXX (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, causalHeatKernelXX (x - γ τ) (t - τ) * μ τ

/-- Definitional unfolding of `curvePotentialXX`. -/
theorem curvePotentialXX_def (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotentialXX T γ μ x t =
      ∫ τ in (0 : ℝ)..T, causalHeatKernelXX (x - γ τ) (t - τ) * μ τ := by rfl

/-- `curvePotential` vanishes identically for `t ≤ 0` when `0 ≤ T`. -/
@[simp]
theorem curvePotential_of_nonpos {T : ℝ} (hT : 0 ≤ T) (γ μ : ℝ → ℝ) (x : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    curvePotential T γ μ x t = 0 := by
  rw [curvePotential_def, intervalIntegral.integral_of_le hT]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  rw [causalHeatKernel_of_nonpos _ (by linarith [hτ.1]), zero_mul]

/-- `curvePotentialX` vanishes identically for `t ≤ 0` when `0 ≤ T`. -/
@[simp]
theorem curvePotentialX_of_nonpos {T : ℝ} (hT : 0 ≤ T) (γ μ : ℝ → ℝ) (x : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    curvePotentialX T γ μ x t = 0 := by
  rw [curvePotentialX_def, intervalIntegral.integral_of_le hT]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  rw [causalHeatKernelX_of_nonpos _ (by linarith [hτ.1]), zero_mul]

/-- Reflection identity `curvePotential T γ μ (-x) t = curvePotential T (-γ) μ x t`. -/
theorem curvePotential_neg_x (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotential T γ μ (-x) t = curvePotential T (fun τ ↦ -γ τ) μ x t := by
  rw [curvePotential_def, curvePotential_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have harg : -x - γ τ = -(x - -γ τ) := by ring
  rw [harg, causalHeatKernel_neg]

/-- Odd reflection identity `curvePotentialX T γ μ (-x) t = -curvePotentialX T (-γ) μ x t`. -/
theorem curvePotentialX_neg_x (T : ℝ) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotentialX T γ μ (-x) t = -curvePotentialX T (fun τ ↦ -γ τ) μ x t := by
  rw [curvePotentialX_def, curvePotentialX_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have harg : -x - γ τ = -(x - -γ τ) := by ring
  rw [harg, causalHeatKernelX_neg, neg_mul]

/-- Every `IsPiecewiseContinuousOnIci` flux is `AEStronglyMeasurable` on `(0, T]` (`0 ≤ T`). -/
theorem aestronglyMeasurable_of_isPiecewiseContinuousOnIci {q : ℝ → ℝ}
    (hq : PDE.IsPiecewiseContinuousOnIci q) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 T)) :=
  (hq.intervalIntegrable le_rfl hT).1.aestronglyMeasurable

private theorem aestronglyMeasurable_causalKernel_comp {T a b : ℝ} {γ : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hγ : ContinuousOn γ (Set.Icc 0 T)) (x t : ℝ) :
    AEStronglyMeasurable (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ))
      (volume.restrict (Set.Ioc a b)) ∧
    AEStronglyMeasurable (fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ))
      (volume.restrict (Set.Ioc a b)) ∧
    AEStronglyMeasurable (fun τ ↦ causalHeatKernelXX (x - γ τ) (t - τ))
      (volume.restrict (Set.Ioc a b)) := by
  let S : Set ℝ := Set.Ioc a b ∩ Set.Iio t
  have hS_meas : MeasurableSet S := measurableSet_Ioc.inter measurableSet_Iio
  have hS_sub : S ⊆ Set.Icc 0 T := fun τ hτ ↦ ⟨ha.trans hτ.1.1.le, hτ.1.2.trans hb⟩
  have hmap_cont : ContinuousOn (fun τ : ℝ ↦ (x - γ τ, t - τ)) S :=
    (continuousOn_const.sub (hγ.mono hS_sub)).prodMk (continuousOn_const.sub continuousOn_id)
  have hc0 : ContinuousOn (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ)) S := fun τ hτ ↦
    ((continuousAt_causalHeatKernel_of_pos (x - γ τ)
      (sub_pos.mpr hτ.2)).1).comp_continuousWithinAt_of_eq
      (hmap_cont τ hτ) rfl
  have hc1 : ContinuousOn (fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ)) S := fun τ hτ ↦
    ((continuousAt_causalHeatKernel_of_pos (x - γ τ)
      (sub_pos.mpr hτ.2)).2.1).comp_continuousWithinAt_of_eq
      (hmap_cont τ hτ) rfl
  have hc2 : ContinuousOn (fun τ ↦ causalHeatKernelXX (x - γ τ) (t - τ)) S := fun τ hτ ↦
    ((continuousAt_causalHeatKernel_of_pos (x - γ τ)
      (sub_pos.mpr hτ.2)).2.2).comp_continuousWithinAt_of_eq
      (hmap_cont τ hτ) rfl
  have hind0 : Set.EqOn ((Set.Iio t).indicator fun τ ↦ causalHeatKernel (x - γ τ) (t - τ))
      (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ)) (Set.Ioc a b) := fun τ _ ↦ by
    dsimp only
    by_cases hlt : τ < t
    · exact Set.indicator_of_mem hlt _
    · rw [Set.indicator_of_notMem hlt, causalHeatKernel_of_nonpos _ (by linarith)]
  have hind1 : Set.EqOn ((Set.Iio t).indicator fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ))
      (fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ)) (Set.Ioc a b) := fun τ _ ↦ by
    dsimp only
    by_cases hlt : τ < t
    · exact Set.indicator_of_mem hlt _
    · rw [Set.indicator_of_notMem hlt, causalHeatKernelX_of_nonpos _ (by linarith)]
  have hind2 : Set.EqOn ((Set.Iio t).indicator fun τ ↦ causalHeatKernelXX (x - γ τ) (t - τ))
      (fun τ ↦ causalHeatKernelXX (x - γ τ) (t - τ)) (Set.Ioc a b) := fun τ _ ↦ by
    dsimp only
    by_cases hlt : τ < t
    · exact Set.indicator_of_mem hlt _
    · rw [Set.indicator_of_notMem hlt, causalHeatKernelXX_of_nonpos _ (by linarith)]
  have hm0 : AEStronglyMeasurable ((Set.Iio t).indicator
      fun τ ↦ causalHeatKernel (x - γ τ) (t - τ)) (volume.restrict (Set.Ioc a b)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio, Measure.restrict_restrict
      measurableSet_Iio, Set.inter_comm]
    exact hc0.aestronglyMeasurable hS_meas
  have hm1 : AEStronglyMeasurable ((Set.Iio t).indicator
      fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ)) (volume.restrict (Set.Ioc a b)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio, Measure.restrict_restrict
      measurableSet_Iio, Set.inter_comm]
    exact hc1.aestronglyMeasurable hS_meas
  have hm2 : AEStronglyMeasurable ((Set.Iio t).indicator
      fun τ ↦ causalHeatKernelXX (x - γ τ) (t - τ)) (volume.restrict (Set.Ioc a b)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio, Measure.restrict_restrict
      measurableSet_Iio, Set.inter_comm]
    exact hc2.aestronglyMeasurable hS_meas
  exact ⟨hm0.congr (ae_restrict_of_forall_mem measurableSet_Ioc hind0),
    hm1.congr (ae_restrict_of_forall_mem measurableSet_Ioc hind1),
    hm2.congr (ae_restrict_of_forall_mem measurableSet_Ioc hind2)⟩

/-- Interval integrability of the `curvePotential` integrand on any subinterval `[a, b] ⊆ [0, T]`.
-/
theorem intervalIntegrable_curveKernel_mul {T M a b : ℝ} {γ μ : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) (x t : ℝ) :
    IntervalIntegrable (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) volume a b := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, ha.trans (hab.trans hb)⟩)
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) (volume.restrict (Set.Ioc a b)) :=
    (aestronglyMeasurable_causalKernel_comp ha hb hγ x t).1.mul
      (hμ_meas.mono_set (Set.Ioc_subset_Ioc ha hb))
  rcases le_or_gt t a with hta | hat
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioc a b) volume := integrableOn_zero
    refine hzero.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
    rw [causalHeatKernel_of_nonpos _ (by linarith [hτ.1]), zero_mul]
  · set c : ℝ := min b t
    have hac : a ≤ c := le_min hab hat.le
    have hcb : c ≤ b := min_le_left b t
    have hic : IntervalIntegrable
        (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) volume a c := by
      have hdom : IntervalIntegrable
          (fun τ ↦ ((2 * Real.sqrt Real.pi)⁻¹ * M) * (Real.sqrt (t - τ))⁻¹) volume a c := by
        have hfull := (intervalIntegrable_inv_sqrt_sub hat.le).const_mul
          ((2 * Real.sqrt Real.pi)⁻¹ * M)
        refine hfull.mono_set (Set.uIcc_subset_uIcc_left ?_)
        rw [Set.uIcc_of_le hat.le]
        exact ⟨hac, min_le_right b t⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac] at hdom ⊢
      refine hdom.mono' (hmeas.mono_set (Set.Ioc_subset_Ioc_right hcb))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (causalHeatKernel_nonneg _ _)]
      by_cases hlt : τ < t
      · have hk_le : causalHeatKernel (x - γ τ) (t - τ) ≤
            (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t - τ))⁻¹ := by
          refine (causalHeatKernel_le (x - γ τ) (sub_pos.mpr hlt)).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            mul_inv]
        calc
          causalHeatKernel (x - γ τ) (t - τ) * |μ τ| ≤
              ((2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t - τ))⁻¹) * M :=
            mul_le_mul hk_le (hμ_bdd τ ⟨ha.trans hτ.1.le, (hτ.2.trans hcb).trans hb⟩)
              (abs_nonneg _) (by positivity)
          _ = ((2 * Real.sqrt Real.pi)⁻¹ * M) * (Real.sqrt (t - τ))⁻¹ := by ring
      · rw [causalHeatKernel_of_nonpos _ (by linarith), zero_mul]
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hcb_int : IntervalIntegrable
        (fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) volume c b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb]
      rcases le_total b t with hbt | htb
      · have h_eq : c = b := min_eq_left hbt
        rw [h_eq, Set.Ioc_self]
        exact integrableOn_empty
      · have h_eq : c = t := min_eq_right htb
        rw [h_eq]
        refine integrableOn_zero.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
        rw [causalHeatKernel_of_nonpos _ (by linarith [hτ.1]), zero_mul]
    exact hic.trans hcb_int

/-- Truncation identity `curvePotential T γ μ x t = ∫ τ in 0..t, K(x - γ τ, t - τ) μ τ` for
`t ∈ [0, T]`. -/
theorem curvePotential_eq_integral_t {T M : ℝ} {γ μ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    curvePotential T γ μ x t =
      ∫ τ in (0 : ℝ)..t, causalHeatKernel (x - γ τ) (t - τ) * μ τ := by
  rw [curvePotential_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_curveKernel_mul le_rfl ht.1 ht.2 hγ hμ_meas hμ_bdd x t)
    (intervalIntegrable_curveKernel_mul ht.1 ht.2 le_rfl hγ hμ_meas hμ_bdd x t)]
  have htail : ∫ τ in t..T, causalHeatKernel (x - γ τ) (t - τ) * μ τ = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [causalHeatKernel_of_nonpos _ (by linarith [hτ.1]), zero_mul]
  rw [htail, add_zero]

/-- Horizon and causal past invariance of `curvePotential` when `0 ≤ t ≤ T₁ ≤ T₂`. -/
theorem curvePotential_congr_horizon {T₁ T₂ M : ℝ} {γ₁ γ₂ μ₁ μ₂ : ℝ → ℝ}
    (hT₁₂ : T₁ ≤ T₂)
    (hγ₁ : ContinuousOn γ₁ (Set.Icc 0 T₁)) (hγ₂ : ContinuousOn γ₂ (Set.Icc 0 T₂))
    (hμ₁_meas : AEStronglyMeasurable μ₁ (volume.restrict (Set.Ioc 0 T₁)))
    (hμ₂_meas : AEStronglyMeasurable μ₂ (volume.restrict (Set.Ioc 0 T₂)))
    (hμ₁_bdd : ∀ τ ∈ Set.Icc 0 T₁, |μ₁ τ| ≤ M)
    (hμ₂_bdd : ∀ τ ∈ Set.Icc 0 T₂, |μ₂ τ| ≤ M)
    (hγ_eq : Set.EqOn γ₁ γ₂ (Set.Icc 0 T₁)) (hμ_eq : Set.EqOn μ₁ μ₂ (Set.Icc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    curvePotential T₁ γ₁ μ₁ x t = curvePotential T₂ γ₂ μ₂ x t := by
  rw [curvePotential_eq_integral_t hγ₁ hμ₁_meas hμ₁_bdd x ht,
    curvePotential_eq_integral_t hγ₂ hμ₂_meas hμ₂_bdd x ⟨ht.1, ht.2.trans hT₁₂⟩]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hτ
  have hmem : τ ∈ Set.Icc 0 T₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hγ_eq hmem, hμ_eq hmem]

/-- Square-root growth bound `|curvePotential T γ μ x t| ≤ (M / √π) * √(t - a)` when `μ = 0` on
`[0, a]` or for the tail integral `∫ τ in a..t` (`0 ≤ a ≤ t ≤ T`). -/
theorem abs_integral_curveKernel_le_sqrt {T M a t : ℝ} {γ μ : ℝ → ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) (x : ℝ) :
    |∫ τ in a..t, causalHeatKernel (x - γ τ) (t - τ) * μ τ| ≤
      (M / Real.sqrt Real.pi) * Real.sqrt (t - a) := by
  have _hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, ha.trans (hat.trans htT)⟩)
  have hdom : IntervalIntegrable
      (fun τ ↦ ((2 * Real.sqrt Real.pi)⁻¹ * M) * (Real.sqrt (t - τ))⁻¹) volume a t :=
    (intervalIntegrable_inv_sqrt_sub hat).const_mul ((2 * Real.sqrt Real.pi)⁻¹ * M)
  rw [← Real.norm_eq_abs]
  have hae_ne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) hat
    (hae_ne.mono fun τ hne hτ ↦ by
      have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos _ hpos)]
      have hk_le : causalHeatKernel (x - γ τ) (t - τ) ≤
          (2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t - τ))⁻¹ := by
        refine (causalHeatKernel_le (x - γ τ) hpos).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          mul_inv]
      calc
        causalHeatKernel (x - γ τ) (t - τ) * |μ τ| ≤
            ((2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt (t - τ))⁻¹) * M :=
          mul_le_mul hk_le (hμ_bdd τ ⟨ha.trans hτ.1.le, hτ.2.trans htT⟩) (abs_nonneg _)
            (by positivity)
        _ = ((2 * Real.sqrt Real.pi)⁻¹ * M) * (Real.sqrt (t - τ))⁻¹ := by ring)
    hdom
  calc
    ‖∫ τ in a..t, causalHeatKernel (x - γ τ) (t - τ) * μ τ‖ ≤
        ∫ τ in a..t, ((2 * Real.sqrt Real.pi)⁻¹ * M) * (Real.sqrt (t - τ))⁻¹ := h1
    _ = (M / Real.sqrt Real.pi) * Real.sqrt (t - a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hat]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Joint continuity of `(x, t) ↦ curvePotential T γ μ x t` on `ℝ × (-∞, T]`. -/
theorem continuousOn_curvePotential {T M : ℝ} {γ μ : ℝ → ℝ} (hT : 0 ≤ T)
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ curvePotential T γ μ p.1 p.2)
      {p : ℝ × ℝ | p.2 ≤ T} := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  rintro ⟨x₀, t₀⟩ (ht₀ : t₀ ≤ T)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases le_or_gt t₀ 0 with ht₀_np | ht₀_pos
  · set δ : ℝ := min (T + 1) (((ε / 2) / (M / Real.sqrt Real.pi + 1)) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun p hp_mem hp_dist ↦ ?_⟩
    rw [curvePotential_of_nonpos hT γ μ x₀ ht₀_np, Real.dist_eq, sub_zero]
    rcases le_or_gt p.2 0 with hp2_np | hp2_pos
    · rw [curvePotential_of_nonpos hT γ μ p.1 hp2_np, abs_zero]
      exact hε
    · have hp2_lt : p.2 < δ := by
        have h1 : |p.2 - t₀| < δ := (le_max_right _ _).trans_lt hp_dist
        linarith [(abs_lt.mp h1).2]
      rw [curvePotential_eq_integral_t hγ hμ_meas hμ_bdd p.1 ⟨hp2_pos.le, hp_mem⟩]
      have hsq_le : Real.sqrt p.2 ≤ (ε / 2) / (M / Real.sqrt Real.pi + 1) := by
        have h1 : p.2 ≤ ((ε / 2) / (M / Real.sqrt Real.pi + 1)) ^ 2 :=
          hp2_lt.le.trans (min_le_right _ _)
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hb := abs_integral_curveKernel_le_sqrt le_rfl hp2_pos.le hp_mem (γ := γ) hμ_bdd p.1
      rw [sub_zero] at hb
      have hlt_eps : (M / Real.sqrt Real.pi) * Real.sqrt p.2 < ε := by
        have h1 : (M / Real.sqrt Real.pi) * Real.sqrt p.2 ≤
            (M / Real.sqrt Real.pi + 1) * ((ε / 2) / (M / Real.sqrt Real.pi + 1)) := by
          refine mul_le_mul ?_ hsq_le (Real.sqrt_nonneg _) (by positivity)
          linarith
        have h2 : (M / Real.sqrt Real.pi + 1) * ((ε / 2) / (M / Real.sqrt Real.pi + 1)) =
            ε / 2 := mul_div_cancel₀ _ (by positivity)
        linarith
      exact hb.trans_lt hlt_eps
  · set η : ℝ := min (t₀ / 2) (((ε / 4) / (M / Real.sqrt Real.pi + 1)) ^ 2 / 2)
    have hη_pos : 0 < η := by positivity
    set a : ℝ := t₀ - η with ha_def
    have ha_nn : 0 ≤ a := by
      have : η ≤ t₀ / 2 := min_le_left _ _
      linarith [ha_def]
    have ha_lt_t₀ : a < t₀ := by linarith [ha_def]
    have ha_le_T : a ≤ T := ha_lt_t₀.le.trans ht₀
    have htrunk_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..a, causalHeatKernel (p.1 - γ τ) (p.2 - τ) * μ τ)
        (x₀, t₀) := by
      let C₀ : ℝ := (Real.sqrt (4 * Real.pi * (η / 2)))⁻¹ * M
      have hnhds : {p : ℝ × ℝ | t₀ - η / 2 < p.2} ∈ 𝓝 (x₀, t₀) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (show t₀ - η / 2 < t₀ by linarith)
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₀) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hnhds] with p _
        rw [Set.uIoc_of_le ha_nn]
        exact (aestronglyMeasurable_causalKernel_comp le_rfl ha_le_T hγ p.1 p.2).1.mul
          (hμ_meas.mono_set (Set.Ioc_subset_Ioc_right ha_le_T))
      · filter_upwards [hnhds] with p (hp : t₀ - η / 2 < p.2)
        refine ae_of_all _ fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ha_nn] at hτ
        have hdiff_ge : η / 2 ≤ p.2 - τ := by linarith [ha_def, hτ.2]
        have hdiff_pos : 0 < p.2 - τ := (half_pos hη_pos).trans_le hdiff_ge
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos _ hdiff_pos)]
        have hk_le : causalHeatKernel (p.1 - γ τ) (p.2 - τ) ≤
            (Real.sqrt (4 * Real.pi * (η / 2)))⁻¹ :=
          (causalHeatKernel_le _ hdiff_pos).trans
            (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiff_ge (by positivity))))
        exact mul_le_mul hk_le (hμ_bdd τ ⟨hτ.1.le, hτ.2.trans ha_le_T⟩) (abs_nonneg _)
          (by positivity)
      · refine ae_of_all _ fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ha_nn] at hτ
        have hdiff_pos : 0 < t₀ - τ := by linarith [hτ.2]
        have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - γ τ, p.2 - τ)) (x₀, t₀) :=
          ((continuous_fst.sub continuous_const).prodMk
            (continuous_snd.sub continuous_const)).continuousAt
        exact (((continuousAt_causalHeatKernel_of_pos (x₀ - γ τ) hdiff_pos).1).comp_of_eq
          hshift rfl).mul
          continuousAt_const
    obtain ⟨δ₁, hδ₁, htrunk_close⟩ := Metric.continuousAt_iff.mp htrunk_cont (ε / 3) (by positivity)
    set δ : ℝ := min δ₁ (η / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁ (half_pos hη_pos)
    refine ⟨δ, hδ_pos, fun p (hp_mem : p.2 ≤ T) hp_dist ↦ ?_⟩
    have hp_t_close : |p.2 - t₀| < η / 2 :=
      ((le_max_right _ _).trans_lt hp_dist).trans_le (min_le_right _ _)
    have hp_ge_a : a ≤ p.2 := by linarith [ha_def, (abs_lt.mp hp_t_close).1]
    have hp_nn : 0 ≤ p.2 := ha_nn.trans hp_ge_a
    rw [curvePotential_eq_integral_t hγ hμ_meas hμ_bdd p.1 ⟨hp_nn, hp_mem⟩,
      curvePotential_eq_integral_t hγ hμ_meas hμ_bdd x₀ ⟨ht₀_pos.le, ht₀⟩,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_curveKernel_mul le_rfl ha_nn ha_le_T hγ hμ_meas hμ_bdd p.1 p.2)
        (intervalIntegrable_curveKernel_mul ha_nn hp_ge_a hp_mem hγ hμ_meas hμ_bdd p.1 p.2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_curveKernel_mul le_rfl ha_nn ha_le_T hγ hμ_meas hμ_bdd x₀ t₀)
        (intervalIntegrable_curveKernel_mul ha_nn ha_lt_t₀.le ht₀ hγ hμ_meas hμ_bdd x₀ t₀)]
    have htr_lt : |(∫ τ in (0 : ℝ)..a, causalHeatKernel (p.1 - γ τ) (p.2 - τ) * μ τ) -
        ∫ τ in (0 : ℝ)..a, causalHeatKernel (x₀ - γ τ) (t₀ - τ) * μ τ| < ε / 3 := by
      simpa only [Real.dist_eq] using htrunk_close (hp_dist.trans_le (min_le_left _ _))
    have h_sqrt_2η : (M / Real.sqrt Real.pi) * Real.sqrt (2 * η) ≤ ε / 4 := by
      have h2η : 2 * η ≤ ((ε / 4) / (M / Real.sqrt Real.pi + 1)) ^ 2 := by
        have : η ≤ ((ε / 4) / (M / Real.sqrt Real.pi + 1)) ^ 2 / 2 := min_le_right _ _
        linarith
      have hsq : Real.sqrt (2 * η) ≤ (ε / 4) / (M / Real.sqrt Real.pi + 1) :=
        (Real.sqrt_le_sqrt h2η).trans_eq (Real.sqrt_sq (by positivity))
      calc
        (M / Real.sqrt Real.pi) * Real.sqrt (2 * η) ≤
            (M / Real.sqrt Real.pi + 1) * ((ε / 4) / (M / Real.sqrt Real.pi + 1)) :=
          mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
    have htail_p : |∫ τ in a..p.2, causalHeatKernel (p.1 - γ τ) (p.2 - τ) * μ τ| ≤ ε / 4 := by
      refine (abs_integral_curveKernel_le_sqrt ha_nn hp_ge_a hp_mem (γ := γ) hμ_bdd p.1).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)).trans h_sqrt_2η
      linarith [ha_def, (abs_lt.mp hp_t_close).2, hη_pos]
    have htail_0 : |∫ τ in a..t₀, causalHeatKernel (x₀ - γ τ) (t₀ - τ) * μ τ| ≤ ε / 4 := by
      refine (abs_integral_curveKernel_le_sqrt ha_nn ha_lt_t₀.le ht₀ (γ := γ) hμ_bdd x₀).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)).trans h_sqrt_2η
      linarith [ha_def, hη_pos]
    rw [Real.dist_eq]
    set I_p := ∫ τ in (0 : ℝ)..a, causalHeatKernel (p.1 - γ τ) (p.2 - τ) * μ τ
    set I_0 := ∫ τ in (0 : ℝ)..a, causalHeatKernel (x₀ - γ τ) (t₀ - τ) * μ τ
    set J_p := ∫ τ in a..p.2, causalHeatKernel (p.1 - γ τ) (p.2 - τ) * μ τ
    set J_0 := ∫ τ in a..t₀, causalHeatKernel (x₀ - γ τ) (t₀ - τ) * μ τ
    have hrew : (I_p + J_p) - (I_0 + J_0) = (I_p - I_0) + J_p + (-J_0) := by ring
    rw [hrew]
    have htri1 := abs_add_le ((I_p - I_0) + J_p) (-J_0)
    have htri2 := abs_add_le (I_p - I_0) J_p
    rw [abs_neg] at htri1
    linarith

/-- Uniform spatial decay of `curvePotential`: if `|γ| ≤ Γ` and `|μ| ≤ M` on `[0, T]` (`0 ≤ T`),
then for all `x > Γ` and all `t ∈ ℝ`, `|curvePotential T γ μ x t| ≤ (T * M / √π) / (x - Γ)`. -/
theorem abs_curvePotential_le_div_sub {T Γ M : ℝ} {γ μ : ℝ → ℝ} (hT : 0 ≤ T)
    (hΓ : ∀ τ ∈ Set.Icc 0 T, |γ τ| ≤ Γ)
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) {x : ℝ} (hx : Γ < x) (t : ℝ) :
    |curvePotential T γ μ x t| ≤ (T * M / Real.sqrt Real.pi) / (x - Γ) := by
  have _hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  have hsub_pos : 0 < x - Γ := sub_pos.mpr hx
  rw [curvePotential_def, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := (Real.sqrt Real.pi * (x - Γ))⁻¹ * M)
    (f := fun τ ↦ causalHeatKernel (x - γ τ) (t - τ) * μ τ) fun τ hτ ↦ by
      rw [Set.uIoc_of_le hT] at hτ
      have hmem : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2⟩
      have hγ_le : γ τ ≤ Γ := (le_abs_self _).trans (hΓ τ hmem)
      have hxz_ge : x - Γ ≤ x - γ τ := by linarith
      have hxz_pos : 0 < x - γ τ := hsub_pos.trans_le hxz_ge
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (causalHeatKernel_nonneg _ _)]
      have hk_le : causalHeatKernel (x - γ τ) (t - τ) ≤ (Real.sqrt Real.pi * (x - Γ))⁻¹ := by
        refine (causalHeatKernel_le_inv_abs_mul hxz_pos.ne' (t - τ)).trans ?_
        rw [abs_of_pos hxz_pos]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hxz_ge (Real.sqrt_nonneg _))
      exact mul_le_mul hk_le (hμ_bdd τ hmem) (abs_nonneg _) (by positivity)
  calc
    ‖∫ τ in (0 : ℝ)..T, causalHeatKernel (x - γ τ) (t - τ) * μ τ‖ ≤
        (Real.sqrt Real.pi * (x - Γ))⁻¹ * M * |T - 0| := h1
    _ = (T * M / Real.sqrt Real.pi) / (x - Γ) := by
      rw [sub_zero, abs_of_nonneg hT]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsub_pos.ne']

/-! ### 3. Off-Curve `C^{2,1}` Smoothness and Heat Equation -/

private theorem offCurve_c21_and_int {T M x₀ t₀ : ℝ} {γ μ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hne : x₀ ≠ γ t₀) :
    ((ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialX T γ μ p.1 p.2) (x₀, t₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialXX T γ μ p.1 p.2) (x₀, t₀)) ∧
    HasDerivAt (fun y ↦ curvePotential T γ μ y t₀) (curvePotentialX T γ μ x₀ t₀) x₀ ∧
    HasDerivAt (fun y ↦ curvePotentialX T γ μ y t₀) (curvePotentialXX T γ μ x₀ t₀) x₀ ∧
    HasDerivAt (fun s ↦ curvePotential T γ μ x₀ s) (curvePotentialXX T γ μ x₀ t₀) t₀) ∧
    IntervalIntegrable (fun τ ↦ causalHeatKernelX (x₀ - γ τ) (t₀ - τ) * μ τ) volume 0 T := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  obtain ⟨τmax, _, hmax_γ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (continuous_abs.comp_continuousOn hγ)
  set Γ : ℝ := |γ τmax|
  have hΓ : ∀ τ ∈ Set.Icc 0 T, |γ τ| ≤ Γ := fun τ hτ ↦ isMaxOn_iff.mp hmax_γ τ hτ
  set δ : ℝ := |x₀ - γ t₀| / 4 with hδ_def
  have hδ_pos : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨r₀, hr₀_pos, hγ_osc⟩ := Metric.continuousWithinAt_iff.mp (hγ t₀ ht₀) δ hδ_pos
  set r : ℝ := min δ (r₀ / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (half_pos hr₀_pos)
  obtain ⟨B_off, hB_off_pos, hB_off⟩ := exists_causalHeatKernel_offDiag_bounds hδ_pos
  let W_max : ℝ := |x₀| + r + Γ + 1
  let K₁_far : ℝ := W_max / (4 * Real.sqrt Real.pi * (r / 2) * Real.sqrt (r / 2))
  let K₂_far : ℝ := 1 / (2 * Real.sqrt Real.pi * (r / 2) * Real.sqrt (r / 2))
  let C_unif : ℝ := (B_off * (1 + W_max + W_max ^ 2) + K₁_far + K₂_far) * M
  have hpoint_bound : ∀ p : ℝ × ℝ, |p.1 - x₀| < r → |p.2 - t₀| < r →
      ∀ τ ∈ Set.Icc 0 T,
        |causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ| ≤ C_unif ∧
          |causalHeatKernelXX (p.1 - γ τ) (p.2 - τ) * μ τ| ≤ C_unif := by
    intro p hp_x hp_t τ hτ
    have hw_le : |p.1 - γ τ| ≤ W_max := by
      have ha := abs_add_le (p.1 - x₀) (x₀ - γ τ)
      have hb := abs_sub x₀ (γ τ)
      rw [sub_add_sub_cancel] at ha
      have hγτ := hΓ τ hτ
      dsimp only [W_max]
      linarith
    have hW_nn : 0 ≤ W_max := (abs_nonneg _).trans hw_le
    by_cases hnear_τ : |τ - t₀| < r₀
    · have hγ_close : |γ τ - γ t₀| < δ := by
        simpa only [Real.dist_eq] using hγ_osc hτ hnear_τ
      have hsep : δ ≤ |p.1 - γ τ| := by
        have h1 : x₀ - γ t₀ = (x₀ - p.1) + (p.1 - γ τ) + (γ τ - γ t₀) := by ring
        have ha := abs_add_le ((x₀ - p.1) + (p.1 - γ τ)) (γ τ - γ t₀)
        have hb := abs_add_le (x₀ - p.1) (p.1 - γ τ)
        rw [← h1] at ha
        rw [abs_sub_comm x₀ p.1] at hb
        have hr_le : r ≤ δ := min_le_left _ _
        linarith [hδ_def]
      obtain ⟨_, hX, hXX⟩ := hB_off hsep (p.2 - τ)
      have hX_le : |causalHeatKernelX (p.1 - γ τ) (p.2 - τ)| ≤
          B_off * (1 + W_max + W_max ^ 2) + K₁_far + K₂_far := by
        have h1 : B_off * |p.1 - γ τ| ≤ B_off * W_max :=
          mul_le_mul_of_nonneg_left hw_le hB_off_pos.le
        nlinarith [sq_nonneg W_max, show 0 ≤ K₁_far by positivity,
          show 0 ≤ K₂_far by positivity]
      have hXX_le : |causalHeatKernelXX (p.1 - γ τ) (p.2 - τ)| ≤
          B_off * (1 + W_max + W_max ^ 2) + K₁_far + K₂_far := by
        have hsq : (p.1 - γ τ) ^ 2 ≤ W_max ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hw_le 2
          rwa [sq_abs] at this
        have h1 : B_off * (1 + (p.1 - γ τ) ^ 2) ≤ B_off * (1 + W_max ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hB_off_pos.le
        nlinarith [show 0 ≤ K₁_far by positivity, show 0 ≤ K₂_far by positivity]
      rw [abs_mul, abs_mul]
      exact ⟨mul_le_mul hX_le (hμ_bdd τ hτ) (abs_nonneg _) (by positivity),
        mul_le_mul hXX_le (hμ_bdd τ hτ) (abs_nonneg _) (by positivity)⟩
    · have hfar_τ : r₀ ≤ |τ - t₀| := not_lt.mp hnear_τ
      have hr_le : r ≤ r₀ / 2 := min_le_right _ _
      rcases le_or_gt τ t₀ with hτ_le | hτ_gt
      · have hτ_lo : r₀ ≤ t₀ - τ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hτ_le)] at hfar_τ
          linarith
        have hσ_ge : r / 2 ≤ p.2 - τ := by linarith [(abs_lt.mp hp_t).1]
        have hσ_pos : 0 < p.2 - τ := (half_pos hr_pos).trans_le hσ_ge
        have hX_le : |causalHeatKernelX (p.1 - γ τ) (p.2 - τ)| ≤ K₁_far := by
          rw [abs_causalHeatKernelX_eq _ hσ_pos]
          have hexp : Real.exp (-(p.1 - γ τ) ^ 2 / (4 * (p.2 - τ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have hden : 4 * Real.sqrt Real.pi * (r / 2) * Real.sqrt (r / 2) ≤
              4 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ_ge (by positivity))
              (Real.sqrt_le_sqrt hσ_ge) (by positivity) (by positivity)
          exact (mul_le_of_le_one_right (by positivity) hexp).trans
            ((div_le_div_of_nonneg_right hw_le (by positivity)).trans
              (div_le_div_of_nonneg_left hW_nn (by positivity) hden))
        have hXX_le : |causalHeatKernelXX (p.1 - γ τ) (p.2 - τ)| ≤ K₂_far := by
          have hden : 2 * Real.sqrt Real.pi * (r / 2) * Real.sqrt (r / 2) ≤
              2 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ_ge (by positivity))
              (Real.sqrt_le_sqrt hσ_ge) (by positivity) (by positivity)
          exact (abs_causalHeatKernelXX_le _ hσ_pos).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
        rw [abs_mul, abs_mul]
        have hsum_pos : 0 ≤ B_off * (1 + W_max + W_max ^ 2) := by positivity
        exact ⟨mul_le_mul (by linarith [show 0 ≤ K₂_far by positivity]) (hμ_bdd τ hτ)
            (abs_nonneg _) (by positivity),
          mul_le_mul (by linarith [show 0 ≤ K₁_far by positivity]) (hμ_bdd τ hτ)
            (abs_nonneg _) (by positivity)⟩
      · have hτ_hi : r₀ ≤ τ - t₀ := by rwa [abs_of_pos (sub_pos.mpr hτ_gt)] at hfar_τ
        have hσ_np : p.2 - τ ≤ 0 := by linarith [(abs_lt.mp hp_t).2, hr_pos]
        rw [causalHeatKernelX_of_nonpos _ hσ_np, causalHeatKernelXX_of_nonpos _ hσ_np,
          zero_mul, abs_zero]
        have hC_nn : 0 ≤ C_unif := by positivity
        exact ⟨hC_nn, hC_nn⟩
  have hfar_of_zero : ∀ τ ∈ Set.Icc 0 T, x₀ - γ τ = 0 → τ ≠ t₀ ∧ ¬ |τ - t₀| < r₀ := by
    intro τ hτ hxτ
    have hne_τ : τ ≠ t₀ := fun heq ↦ hne (sub_eq_zero.mp (heq ▸ hxτ))
    refine ⟨hne_τ, fun hlt ↦ ?_⟩
    have hosc : |γ τ - γ t₀| < δ := by simpa only [Real.dist_eq] using hγ_osc hτ hlt
    rw [(sub_eq_zero.mp hxτ).symm] at hosc
    linarith [hδ_def, abs_pos.mpr (sub_ne_zero.mpr hne)]
  have hker_contAt : ∀ τ ∈ Set.Icc 0 T,
      ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ) (x₀, t₀) ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXX (p.1 - γ τ) (p.2 - τ) * μ τ) (x₀, t₀) := by
    intro τ hτ
    have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - γ τ, p.2 - τ)) (x₀, t₀) :=
      ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const)).continuousAt
    by_cases hxτ : x₀ - γ τ = 0
    · rcases lt_or_gt_of_ne (hfar_of_zero τ hτ hxτ).1 with hlt | hgt
      · obtain ⟨_, hc1, hc2⟩ := continuousAt_causalHeatKernel_of_pos (x₀ - γ τ) (sub_pos.mpr hlt)
        exact ⟨(hc1.comp_of_eq hshift rfl).mul continuousAt_const,
          (hc2.comp_of_eq hshift rfl).mul continuousAt_const⟩
      · have hop : {p : ℝ × ℝ | p.2 - τ < 0} ∈ 𝓝 (x₀, t₀) :=
          (isOpen_lt (continuous_snd.sub continuous_const) continuous_const).mem_nhds
            (sub_neg.mpr hgt)
        have hev1 : (fun p : ℝ × ℝ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ) =ᶠ[𝓝 (x₀, t₀)]
            fun _ ↦ 0 := by
          filter_upwards [hop] with p (hp : p.2 - τ < 0)
          rw [causalHeatKernelX_of_nonpos _ hp.le, zero_mul]
        have hev2 : (fun p : ℝ × ℝ ↦ causalHeatKernelXX (p.1 - γ τ) (p.2 - τ) * μ τ) =ᶠ[𝓝 (x₀, t₀)]
            fun _ ↦ 0 := by
          filter_upwards [hop] with p (hp : p.2 - τ < 0)
          rw [causalHeatKernelXX_of_nonpos _ hp.le, zero_mul]
        exact ⟨(continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (x₀, t₀)).congr
            hev1.symm,
          (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (x₀, t₀)).congr hev2.symm⟩
    · obtain ⟨_, hc1, hc2⟩ := continuousAt_causalHeatKernel_offDiag hxτ (t₀ - τ)
      exact ⟨(hc1.comp_of_eq hshift rfl).mul continuousAt_const,
        (hc2.comp_of_eq hshift rfl).mul continuousAt_const⟩
  have hnhds_2d : {p : ℝ × ℝ | |p.1 - x₀| < r ∧ |p.2 - t₀| < r} ∈ 𝓝 (x₀, t₀) :=
    Filter.inter_mem
      ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).mem_nhds (by simp [hr_pos]))
      ((isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
        continuous_const).mem_nhds (by simp [hr_pos]))
  have hc_X : ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialX T γ μ p.1 p.2) (x₀, t₀) := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C_unif) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hnhds_2d] with p _
      rw [Set.uIoc_of_le hT]
      exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ p.1 p.2).2.1.mul hμ_meas
    · filter_upwards [hnhds_2d] with p ⟨hpx, hpt⟩
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hT] at hτ
      rw [Real.norm_eq_abs]
      exact (hpoint_bound p hpx hpt τ ⟨hτ.1.le, hτ.2⟩).1
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hT] at hτ
      exact (hker_contAt τ ⟨hτ.1.le, hτ.2⟩).1
  have hc_XX : ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialXX T γ μ p.1 p.2) (x₀, t₀) := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C_unif) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hnhds_2d] with p _
      rw [Set.uIoc_of_le hT]
      exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ p.1 p.2).2.2.mul hμ_meas
    · filter_upwards [hnhds_2d] with p ⟨hpx, hpt⟩
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hT] at hτ
      rw [Real.norm_eq_abs]
      exact (hpoint_bound p hpx hpt τ ⟨hτ.1.le, hτ.2⟩).2
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hT] at hτ
      exact (hker_contAt τ ⟨hτ.1.le, hτ.2⟩).2
  have hball_x : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr_pos
  have hd_x : HasDerivAt (fun y ↦ curvePotential T γ μ y t₀)
      (curvePotentialX T γ μ x₀ t₀) x₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun y τ ↦ causalHeatKernel (y - γ τ) (t₀ - τ) * μ τ)
      (F' := fun y τ ↦ causalHeatKernelX (y - γ τ) (t₀ - τ) * μ τ)
      (bound := fun _ ↦ C_unif) hball_x
      (Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le hT]
        exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ y t₀).1.mul hμ_meas)
      (intervalIntegrable_curveKernel_mul le_rfl hT le_rfl hγ hμ_meas hμ_bdd x₀ t₀)
      (by rw [Set.uIoc_of_le hT]
          exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ x₀ t₀).2.1.mul hμ_meas)
      (ae_of_all _ fun τ hτ y hy ↦ by
        rw [Set.uIoc_of_le hT] at hτ
        rw [Metric.mem_ball, Real.dist_eq] at hy
        rw [Real.norm_eq_abs]
        exact (hpoint_bound (y, t₀) hy (by simp [hr_pos]) τ ⟨hτ.1.le, hτ.2⟩).1)
      intervalIntegrable_const
      (ae_of_all _ fun τ _ y _ ↦ by
        have hk : HasDerivAt (fun w ↦ causalHeatKernel w (t₀ - τ))
            (causalHeatKernelX (y - γ τ) (t₀ - τ)) (y - γ τ) :=
          hasDerivAt_causalHeatKernel_x (y - γ τ) (t₀ - τ)
        have hsub : HasDerivAt (fun w ↦ w - γ τ) 1 y := (hasDerivAt_id' y).sub_const (γ τ)
        have hcomp : HasDerivAt (fun w ↦ causalHeatKernel (w - γ τ) (t₀ - τ))
            (causalHeatKernelX (y - γ τ) (t₀ - τ)) y := by
          refine (hk.comp y hsub).congr_deriv ?_
          ring
        exact hcomp.mul_const (μ τ))).2
  have hX_int : IntervalIntegrable
      (fun τ ↦ causalHeatKernelX (x₀ - γ τ) (t₀ - τ) * μ τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (integrableOn_const (C := C_unif) (hs := measure_Ioc_lt_top.ne)).mono'
      ((aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ x₀ t₀).2.1.mul hμ_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact (hpoint_bound (x₀, t₀) (by simp [hr_pos]) (by simp [hr_pos]) τ ⟨hτ.1.le, hτ.2⟩).1)
  have hd_xx : HasDerivAt (fun y ↦ curvePotentialX T γ μ y t₀)
      (curvePotentialXX T γ μ x₀ t₀) x₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun y τ ↦ causalHeatKernelX (y - γ τ) (t₀ - τ) * μ τ)
      (F' := fun y τ ↦ causalHeatKernelXX (y - γ τ) (t₀ - τ) * μ τ)
      (bound := fun _ ↦ C_unif) hball_x
      (Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le hT]
        exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ y t₀).2.1.mul hμ_meas)
      hX_int
      (by rw [Set.uIoc_of_le hT]
          exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ x₀ t₀).2.2.mul hμ_meas)
      (ae_of_all _ fun τ hτ y hy ↦ by
        rw [Set.uIoc_of_le hT] at hτ
        rw [Metric.mem_ball, Real.dist_eq] at hy
        rw [Real.norm_eq_abs]
        exact (hpoint_bound (y, t₀) hy (by simp [hr_pos]) τ ⟨hτ.1.le, hτ.2⟩).2)
      intervalIntegrable_const
      (ae_of_all _ fun τ _ y _ ↦ by
        have hk : HasDerivAt (fun w ↦ causalHeatKernelX w (t₀ - τ))
            (causalHeatKernelXX (y - γ τ) (t₀ - τ)) (y - γ τ) :=
          hasDerivAt_causalHeatKernelX_x (y - γ τ) (t₀ - τ)
        have hsub : HasDerivAt (fun w ↦ w - γ τ) 1 y := (hasDerivAt_id' y).sub_const (γ τ)
        have hcomp : HasDerivAt (fun w ↦ causalHeatKernelX (w - γ τ) (t₀ - τ))
            (causalHeatKernelXX (y - γ τ) (t₀ - τ)) y := by
          refine (hk.comp y hsub).congr_deriv ?_
          ring
        exact hcomp.mul_const (μ τ))).2
  have hball_t : Metric.ball t₀ r ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hr_pos
  have hd_t : HasDerivAt (fun s ↦ curvePotential T γ μ x₀ s)
      (curvePotentialXX T γ μ x₀ t₀) t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s τ ↦ causalHeatKernel (x₀ - γ τ) (s - τ) * μ τ)
      (F' := fun s τ ↦ causalHeatKernelXX (x₀ - γ τ) (s - τ) * μ τ)
      (bound := fun _ ↦ C_unif) hball_t
      (Eventually.of_forall fun s ↦ by
        rw [Set.uIoc_of_le hT]
        exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ x₀ s).1.mul hμ_meas)
      (intervalIntegrable_curveKernel_mul le_rfl hT le_rfl hγ hμ_meas hμ_bdd x₀ t₀)
      (by rw [Set.uIoc_of_le hT]
          exact (aestronglyMeasurable_causalKernel_comp le_rfl le_rfl hγ x₀ t₀).2.2.mul hμ_meas)
      (ae_of_all _ fun τ hτ s hs ↦ by
        rw [Set.uIoc_of_le hT] at hτ
        rw [Metric.mem_ball, Real.dist_eq] at hs
        rw [Real.norm_eq_abs]
        exact (hpoint_bound (x₀, s) (by simp [hr_pos]) hs τ ⟨hτ.1.le, hτ.2⟩).2)
      intervalIntegrable_const
      (ae_of_all _ fun τ hτ s hs ↦ by
        rw [Set.uIoc_of_le hT] at hτ
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2⟩
        have hsub : HasDerivAt (fun u ↦ u - τ) 1 s := (hasDerivAt_id' s).sub_const τ
        by_cases hxτ : x₀ - γ τ = 0
        · obtain ⟨hne_τ, hnot_near⟩ := hfar_of_zero τ hτ_mem hxτ
          have hr_le : r ≤ r₀ / 2 := min_le_right _ _
          have hs_dist : |s - t₀| < r := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
          rcases lt_or_gt_of_ne hne_τ with hlt | hgt
          · have hfar : r₀ ≤ t₀ - τ := by
              have h1 := not_lt.mp hnot_near
              rwa [abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub] at h1
            have hpos : 0 < s - τ := by linarith [(abs_lt.mp hs_dist).1, hr_pos]
            have hk : HasDerivAt (fun σ ↦ causalHeatKernel (x₀ - γ τ) σ)
                (causalHeatKernelXX (x₀ - γ τ) (s - τ)) (s - τ) :=
              hasDerivAt_causalHeatKernel_t_pos (x₀ - γ τ) hpos
            have hcomp : HasDerivAt (fun u ↦ causalHeatKernel (x₀ - γ τ) (u - τ))
                (causalHeatKernelXX (x₀ - γ τ) (s - τ)) s := by
              refine (hk.comp s hsub).congr_deriv ?_
              ring
            exact hcomp.mul_const (μ τ)
          · have hfar : r₀ ≤ τ - t₀ := by
              have h1 := not_lt.mp hnot_near
              rwa [abs_of_pos (sub_pos.mpr hgt)] at h1
            have hneg : s - τ < 0 := by linarith [(abs_lt.mp hs_dist).2, hr_pos]
            have hev : (fun u ↦ causalHeatKernel (x₀ - γ τ) (u - τ) * μ τ) =ᶠ[𝓝 s] fun _ ↦ 0 := by
              filter_upwards [(isOpen_lt (continuous_id.sub continuous_const)
                continuous_const).mem_nhds hneg] with u (hu : u - τ < 0)
              rw [causalHeatKernel_of_nonpos _ hu.le, zero_mul]
            rw [causalHeatKernelXX_of_nonpos _ hneg.le, zero_mul]
            exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
        · have hk : HasDerivAt (fun σ ↦ causalHeatKernel (x₀ - γ τ) σ)
              (causalHeatKernelXX (x₀ - γ τ) (s - τ)) (s - τ) :=
            hasDerivAt_causalHeatKernel_t_of_ne_zero hxτ (s - τ)
          have hcomp : HasDerivAt (fun u ↦ causalHeatKernel (x₀ - γ τ) (u - τ))
              (causalHeatKernelXX (x₀ - γ τ) (s - τ)) s := by
            refine (hk.comp s hsub).congr_deriv ?_
            ring
          exact hcomp.mul_const (μ τ))).2
  exact ⟨⟨⟨hc_X, hc_XX⟩, hd_x, hd_xx, hd_t⟩, hX_int⟩

/-- Off-curve classical smoothness and heat equation: at any `(x₀, t₀)` with `t₀ ∈ [0, T]` and
`x₀ ≠ γ t₀` (`0 ≤ T`), `curvePotentialX` and `curvePotentialXX` are jointly continuous at
`(x₀, t₀)`, and `(y, s) ↦ curvePotential T γ μ y s` has spatial derivatives `curvePotentialX`,
`curvePotentialXX` and two-sided temporal derivative `curvePotentialXX` at `(x₀, t₀)`. -/
theorem offCurve_c21_curvePotential {T M x₀ t₀ : ℝ} {γ μ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hne : x₀ ≠ γ t₀) :
    (ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialX T γ μ p.1 p.2) (x₀, t₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialXX T γ μ p.1 p.2) (x₀, t₀)) ∧
    HasDerivAt (fun y ↦ curvePotential T γ μ y t₀) (curvePotentialX T γ μ x₀ t₀) x₀ ∧
    HasDerivAt (fun y ↦ curvePotentialX T γ μ y t₀) (curvePotentialXX T γ μ x₀ t₀) x₀ ∧
    HasDerivAt (fun s ↦ curvePotential T γ μ x₀ s) (curvePotentialXX T γ μ x₀ t₀) t₀ :=
  (offCurve_c21_and_int hγ hμ_meas hμ_bdd ht₀ hne).1

/-! ### 4. Lipschitz On-Curve Integrability and Unified Normal-Derivative Jump -/

/-- Continuity on `[0, T]` from a Lipschitz bound on `[0, T]`. -/
theorem continuousOn_of_lipschitz_Icc {T L : ℝ} {γ : ℝ → ℝ}
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|) :
    ContinuousOn γ (Set.Icc 0 T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L' : ℝ := max L 0 + 1
  have hL'_pos : 0 < L' := by positivity
  refine ⟨ε / L', div_pos hε hL'_pos, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc
    |γ t - γ t₀| ≤ L * |t - t₀| := hγ_lip t ht t₀ ht₀
    _ ≤ L' * |t - t₀| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [L']
      linarith [le_max_left L 0]
    _ < L' * (ε / L') := mul_lt_mul_of_pos_left hdist hL'_pos
    _ = ε := mul_div_cancel₀ ε hL'_pos.ne'

/-- Interval integrability of `τ ↦ causalHeatKernelX (x - γ τ) (t - τ) * μ τ` on any `[a, b] ⊆
[0, T]` when `γ` is Lipschitz on `[0, T]` and `t ∈ [0, T]`. -/
theorem intervalIntegrable_curveKernelX_mul {T L M a b : ℝ} {γ μ : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun τ ↦ causalHeatKernelX (x - γ τ) (t - τ) * μ τ) volume a b := by
  have hT : 0 ≤ T := ha.trans (hab.trans hb)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hγ_lip
  by_cases hne : x ≠ γ t
  · have hsub_u : Set.uIcc a b ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc ha hb
    exact (offCurve_c21_and_int hγ_cont hμ_meas hμ_bdd ht hne).2.mono_set hsub_u
  · rw [not_ne_iff] at hne
    rw [hne]
    set L' : ℝ := max L 0
    have _hL'_nn : 0 ≤ L' := le_max_right L 0
    have hmeas : AEStronglyMeasurable
        (fun τ ↦ causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ) (volume.restrict (Set.Ioc a b)) :=
      (aestronglyMeasurable_causalKernel_comp ha hb hγ_cont (γ t) t).2.1.mul
        (hμ_meas.mono_set (Set.Ioc_subset_Ioc ha hb))
    rcases le_or_gt t a with hta | hat
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine integrableOn_zero.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
      rw [causalHeatKernelX_of_nonpos _ (by linarith [hτ.1]), zero_mul]
    · set c : ℝ := min b t with hc_def
      have hac : a ≤ c := le_min hab hat.le
      have hcb : c ≤ b := min_le_left b t
      have hic : IntervalIntegrable
          (fun τ ↦ causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ) volume a c := by
        have hdom : IntervalIntegrable
            (fun τ ↦ (L' * M / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹) volume a c := by
          have hfull := (intervalIntegrable_inv_sqrt_sub hat.le).const_mul
            (L' * M / (4 * Real.sqrt Real.pi))
          refine hfull.mono_set (Set.uIcc_subset_uIcc_left ?_)
          rw [Set.uIcc_of_le hat.le]
          exact ⟨hac, min_le_right b t⟩
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac] at hdom ⊢
        refine hdom.mono' (hmeas.mono_set (Set.Ioc_subset_Ioc_right hcb))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨ha.trans hτ.1.le, (hτ.2.trans hcb).trans hb⟩
        by_cases hlt : τ < t
        · have hσ_pos : 0 < t - τ := sub_pos.mpr hlt
          have hchord : |γ t - γ τ| ≤ L' * (t - τ) := by
            calc
              |γ t - γ τ| ≤ L * |t - τ| := hγ_lip t ht τ hτ_mem
              _ ≤ L' * |t - τ| := mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _)
              _ = L' * (t - τ) := by rw [abs_of_pos hσ_pos]
          have hk_le := abs_causalHeatKernelX_le_of_abs_le hσ_pos hchord
          calc
            |causalHeatKernelX (γ t - γ τ) (t - τ)| * |μ τ| ≤
                (L' / (4 * Real.sqrt Real.pi * Real.sqrt (t - τ))) * M :=
              mul_le_mul hk_le (hμ_bdd τ hτ_mem) (abs_nonneg _) (by positivity)
            _ = (L' * M / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by ring
        · rw [causalHeatKernelX_of_nonpos _ (by linarith), abs_zero, zero_mul]
          exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hcb_int : IntervalIntegrable
          (fun τ ↦ causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ) volume c b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb]
        rcases le_total b t with hbt | htb
        · rw [hc_def, min_eq_left hbt, Set.Ioc_self]
          exact integrableOn_empty
        · rw [hc_def, min_eq_right htb]
          refine integrableOn_zero.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
          rw [causalHeatKernelX_of_nonpos _ (by linarith [hτ.1]), zero_mul]
      exact hic.trans hcb_int

/-- Truncation identity `curvePotentialX T γ μ x t = ∫ τ in 0..t, K_x(x - γ τ, t - τ) μ τ` for
Lipschitz `γ` and `t ∈ [0, T]`. -/
theorem curvePotentialX_eq_integral_t {T L M : ℝ} {γ μ : ℝ → ℝ}
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    curvePotentialX T γ μ x t =
      ∫ τ in (0 : ℝ)..t, causalHeatKernelX (x - γ τ) (t - τ) * μ τ := by
  rw [curvePotentialX_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_curveKernelX_mul le_rfl ht.1 ht.2 hγ_lip hμ_meas hμ_bdd x ht)
    (intervalIntegrable_curveKernelX_mul ht.1 ht.2 le_rfl hγ_lip hμ_meas hμ_bdd x ht)]
  have htail : ∫ τ in t..T, causalHeatKernelX (x - γ τ) (t - τ) * μ τ = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [causalHeatKernelX_of_nonpos _ (by linarith [hτ.1]), zero_mul]
  rw [htail, add_zero]

/-- Horizon and causal past invariance of `curvePotentialX` when `0 ≤ t ≤ T₁ ≤ T₂`. -/
theorem curvePotentialX_congr_horizon {T₁ T₂ L M : ℝ} {γ₁ γ₂ μ₁ μ₂ : ℝ → ℝ}
    (hT₁₂ : T₁ ≤ T₂)
    (hγ₁ : ∀ t₁ ∈ Set.Icc 0 T₁, ∀ t₂ ∈ Set.Icc 0 T₁, |γ₁ t₁ - γ₁ t₂| ≤ L * |t₁ - t₂|)
    (hγ₂ : ∀ t₁ ∈ Set.Icc 0 T₂, ∀ t₂ ∈ Set.Icc 0 T₂, |γ₂ t₁ - γ₂ t₂| ≤ L * |t₁ - t₂|)
    (hμ₁_meas : AEStronglyMeasurable μ₁ (volume.restrict (Set.Ioc 0 T₁)))
    (hμ₂_meas : AEStronglyMeasurable μ₂ (volume.restrict (Set.Ioc 0 T₂)))
    (hμ₁_bdd : ∀ τ ∈ Set.Icc 0 T₁, |μ₁ τ| ≤ M)
    (hμ₂_bdd : ∀ τ ∈ Set.Icc 0 T₂, |μ₂ τ| ≤ M)
    (hγ_eq : Set.EqOn γ₁ γ₂ (Set.Icc 0 T₁)) (hμ_eq : Set.EqOn μ₁ μ₂ (Set.Icc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    curvePotentialX T₁ γ₁ μ₁ x t = curvePotentialX T₂ γ₂ μ₂ x t := by
  rw [curvePotentialX_eq_integral_t hγ₁ hμ₁_meas hμ₁_bdd x ht,
    curvePotentialX_eq_integral_t hγ₂ hμ₂_meas hμ₂_bdd x ⟨ht.1, ht.2.trans hT₁₂⟩]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hτ
  have hmem : τ ∈ Set.Icc 0 T₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hγ_eq hmem, hμ_eq hmem]

/-- Weakly singular tail estimate on the direct integral: for `0 ≤ a ≤ t ≤ T`,
`|∫ τ in a..t, K_x(γ t - γ τ, t - τ) μ τ| ≤ (max L 0 * M / (2 √π)) * √(t - a)`. -/
theorem abs_integral_onCurveKernelX_le_sqrt {T L M a t : ℝ} {γ μ : ℝ → ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) :
    |∫ τ in a..t, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ| ≤
      (max L 0 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt (t - a) := by
  have _hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, ha.trans (hat.trans htT)⟩)
  set L' : ℝ := max L 0
  have _hL'_nn : 0 ≤ L' := le_max_right L 0
  have hdom : IntervalIntegrable
      (fun τ ↦ (L' * M / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹) volume a t :=
    (intervalIntegrable_inv_sqrt_sub hat).const_mul (L' * M / (4 * Real.sqrt Real.pi))
  rw [← Real.norm_eq_abs]
  have hae_ne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hat
    (hae_ne.mono fun τ hne hτ ↦ by
      have hσ_pos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
      have hτ_mem : τ ∈ Set.Icc 0 T := ⟨ha.trans hτ.1.le, hτ.2.trans htT⟩
      have hchord : |γ t - γ τ| ≤ L' * (t - τ) := by
        calc
          |γ t - γ τ| ≤ L * |t - τ| := hγ_lip t ⟨ha.trans hat, htT⟩ τ hτ_mem
          _ ≤ L' * |t - τ| := mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _)
          _ = L' * (t - τ) := by rw [abs_of_pos hσ_pos]
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |causalHeatKernelX (γ t - γ τ) (t - τ)| * |μ τ| ≤
            (L' / (4 * Real.sqrt Real.pi * Real.sqrt (t - τ))) * M :=
          mul_le_mul (abs_causalHeatKernelX_le_of_abs_le hσ_pos hchord) (hμ_bdd τ hτ_mem)
            (abs_nonneg _) (by positivity)
        _ = (L' * M / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by ring)
    hdom
  calc
    ‖∫ τ in a..t, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ‖ ≤
        ∫ τ in a..t, (L' * M / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := h1
    _ = (L' * M / (2 * Real.sqrt Real.pi)) * Real.sqrt (t - a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hat]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      ring

/-- **Unified right-sided single-layer jump theorem**: for `L`-Lipschitz `γ` on `[0, T]` and
measurable `μ` bounded by `M` on `[0, T]`, at any `t₀ ∈ (0, T]` where `μ` is continuous within
`[0, T]`, `curvePotentialX T γ μ x t → -(1/2) * μ t₀ + curvePotentialX T γ μ (γ t₀) t₀` jointly as
`(x, t) → (γ t₀, t₀)` within `{t ∈ [0, T], x > γ t}`. -/
theorem tendsto_curvePotentialX_gt {T L M t₀ : ℝ} {γ μ : ℝ → ℝ}
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (ht₀ : t₀ ∈ Set.Ioc 0 T)
    (hμ_cont : ContinuousWithinAt μ (Set.Icc 0 T) t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ curvePotentialX T γ μ p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ γ p.2 < p.1}] (γ t₀, t₀))
      (𝓝 (-(1 / 2) * μ t₀ + curvePotentialX T γ μ (γ t₀) t₀)) := by
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hγ_lip
  obtain ⟨τmax, _, hmax_γ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (continuous_abs.comp_continuousOn hγ_cont)
  set Γ : ℝ := |γ τmax|
  set L' : ℝ := max L 0
  have _hL'_nn : 0 ≤ L' := le_max_right L 0
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ_μ, hδ_μ_pos, hμ_osc⟩ := Metric.continuousWithinAt_iff.mp hμ_cont (ε / 5)
    (by positivity)
  set K_lip : ℝ := L' * M / Real.sqrt Real.pi + 1 with hK_lip_def
  have hK_lip_pos : 0 < K_lip := by
    rw [hK_lip_def]
    positivity
  set η : ℝ := min (min (t₀ / 4) (δ_μ / 3)) (((ε / 6) / K_lip) ^ 2 / 2)
  have hη_pos : 0 < η := lt_min
    (lt_min (div_pos ht₀.1 (by norm_num)) (div_pos hδ_μ_pos (by norm_num)))
    (half_pos (sq_pos_of_pos (div_pos (div_pos hε (by norm_num)) hK_lip_pos)))
  set a : ℝ := t₀ - η with ha_def
  have ha_nn : 0 ≤ a := by
    have : η ≤ t₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [ha_def, ht₀.1]
  have ha_lt_t₀ : a < t₀ := by linarith [ha_def]
  have ha_le_T : a ≤ T := ha_lt_t₀.le.trans ht₀.2
  have hsqrt_2η : (L' * M / Real.sqrt Real.pi) * Real.sqrt (2 * η) < ε / 5 := by
    have h2η : 2 * η ≤ ((ε / 6) / K_lip) ^ 2 := by
      have : η ≤ ((ε / 6) / K_lip) ^ 2 / 2 := min_le_right _ _
      linarith
    have hsq : Real.sqrt (2 * η) ≤ (ε / 6) / K_lip :=
      (Real.sqrt_le_sqrt h2η).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : (L' * M / Real.sqrt Real.pi) * Real.sqrt (2 * η) ≤ ε / 6 := calc
      (L' * M / Real.sqrt Real.pi) * Real.sqrt (2 * η) ≤ K_lip * ((ε / 6) / K_lip) :=
        mul_le_mul (by linarith [hK_lip_def]) hsq (Real.sqrt_nonneg _) hK_lip_pos.le
      _ = ε / 6 := mul_div_cancel₀ _ hK_lip_pos.ne'
    linarith
  have htrunk_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..a, causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ)
      (γ t₀, t₀) := by
    let W₀ : ℝ := |γ t₀| + 1 + Γ
    let C₁ : ℝ := (W₀ / (4 * Real.sqrt Real.pi * (η / 2) * Real.sqrt (η / 2))) * M
    have hnhds : {p : ℝ × ℝ | |p.1 - γ t₀| < 1 ∧ t₀ - η / 2 < p.2} ∈ 𝓝 (γ t₀, t₀) :=
      Filter.inter_mem
        ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
          continuous_const).mem_nhds (by simp))
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (show t₀ - η / 2 < t₀ by linarith))
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₁) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hnhds] with p _
      rw [Set.uIoc_of_le ha_nn]
      exact (aestronglyMeasurable_causalKernel_comp le_rfl ha_le_T hγ_cont p.1 p.2).2.1.mul
        (hμ_meas.mono_set (Set.Ioc_subset_Ioc_right ha_le_T))
    · filter_upwards [hnhds] with p ⟨hpx, hpt⟩
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ha_nn] at hτ
      have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ha_le_T⟩
      have hσ_ge : η / 2 ≤ p.2 - τ := by linarith [ha_def, hτ.2]
      have hσ_pos : 0 < p.2 - τ := (half_pos hη_pos).trans_le hσ_ge
      rw [Real.norm_eq_abs, abs_mul, abs_causalHeatKernelX_eq _ hσ_pos]
      have hexp : Real.exp (-(p.1 - γ τ) ^ 2 / (4 * (p.2 - τ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      have hw : |p.1 - γ τ| ≤ W₀ := by
        have ha1 := abs_add_le (p.1 - γ t₀) (γ t₀ - γ τ)
        have hb1 := abs_sub (γ t₀) (γ τ)
        rw [sub_add_sub_cancel] at ha1
        have hγτ : |γ τ| ≤ Γ := isMaxOn_iff.mp hmax_γ τ hτ_mem
        dsimp only [W₀]
        linarith
      have hden : 4 * Real.sqrt Real.pi * (η / 2) * Real.sqrt (η / 2) ≤
          4 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hσ_ge (by positivity))
          (Real.sqrt_le_sqrt hσ_ge) (by positivity) (by positivity)
      have hk_le : (|p.1 - γ τ| / (4 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ))) *
          Real.exp (-(p.1 - γ τ) ^ 2 / (4 * (p.2 - τ))) ≤
          W₀ / (4 * Real.sqrt Real.pi * (η / 2) * Real.sqrt (η / 2)) :=
        (mul_le_of_le_one_right (by positivity) hexp).trans
          ((div_le_div_of_nonneg_right hw (by positivity)).trans
            (div_le_div_of_nonneg_left ((abs_nonneg _).trans hw) (by positivity) hden))
      exact mul_le_mul hk_le (hμ_bdd τ hτ_mem) (abs_nonneg _) (by positivity)
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ha_nn] at hτ
      have hpos : 0 < t₀ - τ := by linarith [hτ.2]
      have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - γ τ, p.2 - τ)) (γ t₀, t₀) :=
        ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const)).continuousAt
      exact (((continuousAt_causalHeatKernel_of_pos (γ t₀ - γ τ) hpos).2.1).comp_of_eq
        hshift rfl).mul
        continuousAt_const
  obtain ⟨δ_tr, hδ_tr_pos, htr_close⟩ := Metric.continuousAt_iff.mp htrunk_cont (ε / 5)
    (by positivity)
  set C_jump : ℝ := (|μ t₀| + 1) * (1 / Real.sqrt (Real.pi * (η / 2))) with hC_jump_def
  have hC_jump_pos : 0 < C_jump := by
    rw [hC_jump_def]
    positivity
  obtain ⟨δ_γ, hδ_γ_pos, hγ_jump_osc⟩ := Metric.continuousWithinAt_iff.mp
    (hγ_cont t₀ ⟨ht₀.1.le, ht₀.2⟩) ((ε / 10) / C_jump) (div_pos (by positivity) hC_jump_pos)
  set δ : ℝ := min (min δ_tr (η / 2)) (min δ_γ ((ε / 10) / C_jump))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ_tr_pos (half_pos hη_pos))
    (lt_min hδ_γ_pos (div_pos (by positivity) hC_jump_pos))
  refine ⟨δ, hδ_pos, fun p hp_mem hp_dist ↦ ?_⟩
  obtain ⟨hp_Icc, hp_gt⟩ := hp_mem
  set h : ℝ := p.1 - γ p.2 with hh_def
  have hh_pos : 0 < h := sub_pos.mpr hp_gt
  have hp_x_dist : |p.1 - γ t₀| < δ := (le_max_left _ _).trans_lt hp_dist
  have hp_t_dist : |p.2 - t₀| < δ := (le_max_right _ _).trans_lt hp_dist
  have hp_t_η : |p.2 - t₀| < η / 2 :=
    hp_t_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hp_ge_a : a ≤ p.2 := by linarith [ha_def, (abs_lt.mp hp_t_η).1]
  have hd_lo : η / 2 ≤ p.2 - a := by linarith [ha_def, (abs_lt.mp hp_t_η).1]
  have hd_hi : p.2 - a ≤ 2 * η := by linarith [ha_def, (abs_lt.mp hp_t_η).2, hη_pos]
  have hh_small : C_jump * h < ε / 5 := by
    have hγ_d : |γ p.2 - γ t₀| < (ε / 10) / C_jump := by
      have ht_d : dist p.2 t₀ < δ_γ := by
        rw [Real.dist_eq]
        exact hp_t_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa only [Real.dist_eq] using hγ_jump_osc hp_Icc ht_d
    have hx_d : |p.1 - γ t₀| < (ε / 10) / C_jump :=
      hp_x_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh_lt : h < 2 * ((ε / 10) / C_jump) := by
      have ha1 := abs_sub_le p.1 (γ t₀) (γ p.2)
      rw [abs_sub_comm (γ t₀) (γ p.2), abs_of_pos hh_pos] at ha1
      linarith
    calc
      C_jump * h < C_jump * (2 * ((ε / 10) / C_jump)) := mul_lt_mul_of_pos_left hh_lt hC_jump_pos
      _ = ε / 5 := by
        field_simp [hC_jump_pos.ne']
        ring
  rw [curvePotentialX_eq_integral_t hγ_lip hμ_meas hμ_bdd p.1 hp_Icc,
    curvePotentialX_eq_integral_t hγ_lip hμ_meas hμ_bdd (γ t₀) ⟨ht₀.1.le, ht₀.2⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_curveKernelX_mul le_rfl ha_nn ha_le_T hγ_lip hμ_meas hμ_bdd p.1 hp_Icc)
      (intervalIntegrable_curveKernelX_mul ha_nn hp_ge_a hp_Icc.2 hγ_lip hμ_meas hμ_bdd p.1 hp_Icc),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_curveKernelX_mul le_rfl ha_nn ha_le_T hγ_lip hμ_meas hμ_bdd (γ t₀)
        ⟨ht₀.1.le, ht₀.2⟩)
      (intervalIntegrable_curveKernelX_mul ha_nn ha_lt_t₀.le ht₀.2 hγ_lip hμ_meas hμ_bdd (γ t₀)
        ⟨ht₀.1.le, ht₀.2⟩)]
  have herr_tr : |(∫ τ in (0 : ℝ)..a, causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ) -
      ∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ| < ε / 5 := by
    have hd_tr : dist p (γ t₀, t₀) < δ_tr :=
      hp_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    simpa only [Real.dist_eq] using htr_close hd_tr
  have herr_tail0 : |∫ τ in a..t₀, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ| < ε / 5 := by
    have h1 := abs_integral_onCurveKernelX_le_sqrt ha_nn ha_lt_t₀.le ht₀.2 hγ_lip hμ_bdd
    have hsub_eq : t₀ - a = η := by linarith [ha_def]
    rw [hsub_eq] at h1
    have h2 : (L' * M / (2 * Real.sqrt Real.pi)) * Real.sqrt η ≤
        (L' * M / Real.sqrt Real.pi) * Real.sqrt (2 * η) := by
      have hs : Real.sqrt η ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt (by linarith)
      have hc : L' * M / (2 * Real.sqrt Real.pi) ≤ L' * M / Real.sqrt Real.pi :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr Real.pi_pos)
          (by linarith [Real.sqrt_pos.mpr Real.pi_pos])
      exact mul_le_mul hc hs (Real.sqrt_nonneg _) (by positivity)
    exact (h1.trans h2).trans_lt hsqrt_2η
  have hint_full : IntervalIntegrable
      (fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ) volume a p.2 :=
    intervalIntegrable_curveKernelX_mul ha_nn hp_ge_a hp_Icc.2 hγ_lip hμ_meas hμ_bdd p.1 hp_Icc
  have hint_flat_μ : IntervalIntegrable
      (fun τ ↦ causalHeatKernelX h (p.2 - τ) * μ τ) volume a p.2 :=
    intervalIntegrable_curveKernelX_mul ha_nn hp_ge_a hp_Icc.2
      (L := 0) (γ := fun _ ↦ γ p.2) (fun _ _ _ _ ↦ by simp) hμ_meas hμ_bdd p.1 hp_Icc
  have hint_flat_const : IntervalIntegrable
      (fun τ ↦ causalHeatKernelX h (p.2 - τ) * μ t₀) volume a p.2 :=
    intervalIntegrable_curveKernelX_mul ha_nn hp_ge_a hp_Icc.2
      (L := 0) (γ := fun _ ↦ γ p.2) (M := |μ t₀|) (fun _ _ _ _ ↦ by simp)
      aestronglyMeasurable_const (fun _ _ ↦ le_rfl) p.1 hp_Icc
  have hsplit_near : (∫ τ in a..p.2, causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ) =
      (∫ τ in a..p.2, (causalHeatKernelX (p.1 - γ τ) (p.2 - τ) -
          causalHeatKernelX h (p.2 - τ)) * μ τ) +
        (∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * (μ τ - μ t₀)) +
        (∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * μ t₀) := by
    have h1 := intervalIntegral.integral_sub (μ := volume) hint_full hint_flat_μ
    have h2 := intervalIntegral.integral_sub (μ := volume) hint_flat_μ hint_flat_const
    have hc1 : (fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ -
        causalHeatKernelX h (p.2 - τ) * μ τ) =
        fun τ ↦ (causalHeatKernelX (p.1 - γ τ) (p.2 - τ) - causalHeatKernelX h (p.2 - τ)) * μ τ :=
      funext fun τ ↦ (sub_mul _ _ _).symm
    have hc2 : (fun τ ↦ causalHeatKernelX h (p.2 - τ) * μ τ -
        causalHeatKernelX h (p.2 - τ) * μ t₀) =
        fun τ ↦ causalHeatKernelX h (p.2 - τ) * (μ τ - μ t₀) :=
      funext fun τ ↦ (mul_sub _ _ _).symm
    rw [hc1] at h1
    rw [hc2] at h2
    linarith
  have hae_p2 : ∀ᵐ τ : ℝ ∂volume, τ ≠ p.2 := compl_mem_ae_iff.mpr (measure_singleton p.2)
  have herr_chord : |∫ τ in a..p.2, (causalHeatKernelX (p.1 - γ τ) (p.2 - τ) -
      causalHeatKernelX h (p.2 - τ)) * μ τ| < ε / 5 := by
    have hdom : IntervalIntegrable
        (fun τ ↦ (L' * M / (2 * Real.sqrt Real.pi)) * (Real.sqrt (p.2 - τ))⁻¹) volume a p.2 :=
      (intervalIntegrable_inv_sqrt_sub hp_ge_a).const_mul (L' * M / (2 * Real.sqrt Real.pi))
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hp_ge_a
      (hae_p2.mono fun τ hne hτ ↦ by
        have hσ_pos : 0 < p.2 - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨ha_nn.trans hτ.1.le, hτ.2.trans hp_Icc.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hmvt := abs_causalHeatKernelX_sub_le (p.1 - γ τ) h hσ_pos
        have hdiff_eq : (p.1 - γ τ) - h = γ p.2 - γ τ := by linarith [hh_def]
        rw [hdiff_eq] at hmvt
        have hlip_τ : |γ p.2 - γ τ| ≤ L' * (p.2 - τ) := by
          calc
            |γ p.2 - γ τ| ≤ L * |p.2 - τ| := hγ_lip p.2 hp_Icc τ hτ_mem
            _ ≤ L' * |p.2 - τ| := mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _)
            _ = L' * (p.2 - τ) := by rw [abs_of_pos hσ_pos]
        have hk_le : |causalHeatKernelX (p.1 - γ τ) (p.2 - τ) - causalHeatKernelX h (p.2 - τ)| ≤
            L' / (2 * Real.sqrt Real.pi * Real.sqrt (p.2 - τ)) := by
          refine hmvt.trans ?_
          calc
            |γ p.2 - γ τ| / (2 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ)) ≤
                (L' * (p.2 - τ)) / (2 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ)) :=
              div_le_div_of_nonneg_right hlip_τ (by positivity)
            _ = L' / (2 * Real.sqrt Real.pi * Real.sqrt (p.2 - τ)) := by
              field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
                (Real.sqrt_pos.mpr hσ_pos).ne']
        calc
          |causalHeatKernelX (p.1 - γ τ) (p.2 - τ) - causalHeatKernelX h (p.2 - τ)| * |μ τ| ≤
              (L' / (2 * Real.sqrt Real.pi * Real.sqrt (p.2 - τ))) * M :=
            mul_le_mul hk_le (hμ_bdd τ hτ_mem) (abs_nonneg _) (by positivity)
          _ = (L' * M / (2 * Real.sqrt Real.pi)) * (Real.sqrt (p.2 - τ))⁻¹ := by ring)
      hdom
    have h2 : ∫ τ in a..p.2, (L' * M / (2 * Real.sqrt Real.pi)) * (Real.sqrt (p.2 - τ))⁻¹ =
        (L' * M / Real.sqrt Real.pi) * Real.sqrt (p.2 - a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hp_ge_a]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have h3 : (L' * M / Real.sqrt Real.pi) * Real.sqrt (p.2 - a) ≤
        (L' * M / Real.sqrt Real.pi) * Real.sqrt (2 * η) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_hi) (by positivity)
    exact ((h1.trans_eq h2).trans h3).trans_lt hsqrt_2η
  have hflat_int_eq : (∫ τ in a..p.2, -2 * causalHeatKernelX h (p.2 - τ)) =
      ∫ σ in (0 : ℝ)..(p.2 - a), -2 * causalHeatKernelX h σ := by
    have h1 := intervalIntegral.mul_integral_comp_sub_mul (a := a) (b := p.2) (c := (1 : ℝ))
      (d := p.2) (f := fun σ ↦ -2 * causalHeatKernelX h σ)
    simpa only [one_mul, sub_self] using h1
  obtain ⟨hjump_nn, hjump_le1, hjump_def⟩ :=
    causalHeatKernelX_jump_integral_bounds hh_pos (half_pos hη_pos) hd_lo
  have herr_osc : |∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * (μ τ - μ t₀)| < ε / 5 := by
    have hdom : IntervalIntegrable
        (fun τ ↦ (ε / 10) * (-2 * causalHeatKernelX h (p.2 - τ))) volume a p.2 :=
      (((intervalIntegrable_curveKernelX_mul ha_nn hp_ge_a hp_Icc.2
        (L := 0) (γ := fun _ ↦ γ p.2) (μ := fun _ ↦ (1 : ℝ)) (M := 1) (fun _ _ _ _ ↦ by simp)
        aestronglyMeasurable_const (fun _ _ ↦ by norm_num) p.1 hp_Icc).const_mul (-2)).const_mul
        (ε / 10)).congr fun τ _ ↦ by
          dsimp only [h]
          ring
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ causalHeatKernelX h (p.2 - τ) * (μ τ - μ t₀)) hp_ge_a
      (hae_p2.mono fun τ hne hτ ↦ by
        have hσ_pos : 0 < p.2 - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨ha_nn.trans hτ.1.le, hτ.2.trans hp_Icc.2⟩
        have hτ_dist : dist τ t₀ < δ_μ := by
          rw [Real.dist_eq]
          have hη_δ : η ≤ δ_μ / 3 := (min_le_left _ _).trans (min_le_right _ _)
          have habs : |τ - t₀| < 2 * η := abs_lt.mpr
            ⟨by linarith [ha_def, hτ.1, hη_pos],
              by linarith [ha_def, hτ.2, (abs_lt.mp hp_t_η).2, hη_pos]⟩
          linarith
        have hμ_lt : |μ τ - μ t₀| < ε / 5 := by
          simpa only [Real.dist_eq] using hμ_osc hτ_mem hτ_dist
        have hk_neg : causalHeatKernelX h (p.2 - τ) ≤ 0 := by
          rw [causalHeatKernelX_of_pos h hσ_pos]
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_pos hh_pos (by positivity)).le)
            (causalHeatKernel_pos h hσ_pos).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hk_neg]
        calc
          -causalHeatKernelX h (p.2 - τ) * |μ τ - μ t₀| ≤
              -causalHeatKernelX h (p.2 - τ) * (ε / 5) :=
            mul_le_mul_of_nonneg_left hμ_lt.le (neg_nonneg.mpr hk_neg)
          _ = (ε / 10) * (-2 * causalHeatKernelX h (p.2 - τ)) := by ring)
      hdom
    have h2 : ∫ τ in a..p.2, (ε / 10) * (-2 * causalHeatKernelX h (p.2 - τ)) ≤ ε / 10 := by
      rw [intervalIntegral.integral_const_mul, hflat_int_eq]
      calc
        (ε / 10) * (∫ σ in (0 : ℝ)..(p.2 - a), -2 * causalHeatKernelX h σ) ≤ (ε / 10) * 1 :=
          mul_le_mul_of_nonneg_left hjump_le1 (by positivity)
        _ = ε / 10 := mul_one _
    exact (h1.trans h2).trans_lt (by linarith)
  have herr_jump : |(∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * μ t₀) -
      (-(1 / 2) * μ t₀)| < ε / 5 := by
    have hrew_j : (∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * μ t₀) =
        -(1 / 2) * μ t₀ * ∫ σ in (0 : ℝ)..(p.2 - a), -2 * causalHeatKernelX h σ := by
      have hcongr : (fun τ ↦ causalHeatKernelX h (p.2 - τ) * μ t₀) =
          fun τ ↦ (-(1 / 2) * μ t₀) * (-2 * causalHeatKernelX h (p.2 - τ)) :=
        funext fun τ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul, hflat_int_eq]
    rw [hrew_j]
    set J := ∫ σ in (0 : ℝ)..(p.2 - a), -2 * causalHeatKernelX h σ
    have hdiff_j : |-(1 / 2) * μ t₀ * J - (-(1 / 2) * μ t₀)| =
        (1 / 2) * |μ t₀| * (1 - J) := by
      have h1 : -(1 / 2) * μ t₀ * J - (-(1 / 2) * μ t₀) = (1 / 2) * μ t₀ * (1 - J) := by ring
      rw [h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sub_nonneg.mpr hjump_le1)]
    rw [hdiff_j]
    have hle_j : (1 / 2) * |μ t₀| * (1 - J) ≤ C_jump * h := by
      calc
        (1 / 2) * |μ t₀| * (1 - J) ≤
            (|μ t₀| + 1) * ((1 / Real.sqrt (Real.pi * (η / 2))) * h) := by
          refine mul_le_mul ?_ hjump_def (sub_nonneg.mpr hjump_le1) (by positivity)
          linarith [abs_nonneg (μ t₀)]
        _ = C_jump * h := by
          rw [hC_jump_def]
          ring
    exact hle_j.trans_lt hh_small
  rw [hsplit_near, Real.dist_eq]
  set I_tr := ∫ τ in (0 : ℝ)..a, causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ
  set I_tr0 := ∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ
  set I_t0 := ∫ τ in a..t₀, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ
  set E_ch := ∫ τ in a..p.2,
    (causalHeatKernelX (p.1 - γ τ) (p.2 - τ) - causalHeatKernelX h (p.2 - τ)) * μ τ
  set E_osc := ∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * (μ τ - μ t₀)
  set E_jmp := ∫ τ in a..p.2, causalHeatKernelX h (p.2 - τ) * μ t₀
  have hcomb_eq : (I_tr + (E_ch + E_osc + E_jmp)) - (-(1 / 2) * μ t₀ + (I_tr0 + I_t0)) =
      (I_tr - I_tr0) + (-I_t0) + E_ch + E_osc + (E_jmp - (-(1 / 2) * μ t₀)) := by ring
  rw [hcomb_eq]
  have ht1 := abs_add_le ((I_tr - I_tr0) + (-I_t0) + E_ch + E_osc) (E_jmp - (-(1 / 2) * μ t₀))
  have ht2 := abs_add_le ((I_tr - I_tr0) + (-I_t0) + E_ch) E_osc
  have ht3 := abs_add_le ((I_tr - I_tr0) + (-I_t0)) E_ch
  have ht4 := abs_add_le (I_tr - I_tr0) (-I_t0)
  rw [abs_neg] at ht4
  linarith

/-- **Unified left-sided single-layer jump theorem**: under the same hypotheses as
`tendsto_curvePotentialX_gt`, `curvePotentialX T γ μ x t → (1/2) * μ t₀ +
curvePotentialX T γ μ (γ t₀) t₀` jointly as `(x, t) → (γ t₀, t₀)` within `{t ∈ [0, T], x < γ t}`.
-/
theorem tendsto_curvePotentialX_lt {T L M t₀ : ℝ} {γ μ : ℝ → ℝ}
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (ht₀ : t₀ ∈ Set.Ioc 0 T)
    (hμ_cont : ContinuousWithinAt μ (Set.Icc 0 T) t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ curvePotentialX T γ μ p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < γ p.2}] (γ t₀, t₀))
      (𝓝 ((1 / 2) * μ t₀ + curvePotentialX T γ μ (γ t₀) t₀)) := by
  have hneg_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |(-γ t₁) - (-γ t₂)| ≤ L * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have heq : (-γ t₁) - (-γ t₂) = -(γ t₁ - γ t₂) := by ring
    rw [heq, abs_neg]
    exact hγ_lip t₁ ht₁ t₂ ht₂
  have hgt := tendsto_curvePotentialX_gt hneg_lip hμ_meas hμ_bdd ht₀ hμ_cont
  have hrefl_cont : Continuous (fun p : ℝ × ℝ ↦ (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < γ p.2}
      {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ -γ q.2 < q.1} :=
    fun p ⟨hp1, hp2⟩ ↦ ⟨hp1, neg_lt_neg hp2⟩
  have hcomp := (hgt.comp
    ((hrefl_cont.continuousWithinAt (x := (γ t₀, t₀))).tendsto_nhdsWithin hmaps)).neg
  have hlim_eq : -(-(1 / 2) * μ t₀ + curvePotentialX T (fun τ ↦ -γ τ) μ (-γ t₀) t₀) =
      (1 / 2) * μ t₀ + curvePotentialX T γ μ (γ t₀) t₀ := by
    have hdir := curvePotentialX_neg_x T (fun τ ↦ -γ τ) μ (γ t₀) t₀
    simp only [neg_neg] at hdir
    rw [hdir]
    ring
  rw [hlim_eq] at hcomp
  refine hcomp.congr fun p ↦ ?_
  have hp_eq := curvePotentialX_neg_x T (fun τ ↦ -γ τ) μ p.1 p.2
  simp only [neg_neg] at hp_eq
  dsimp only [Function.comp_apply]
  rw [hp_eq, neg_neg]

end PaperLib.PDE

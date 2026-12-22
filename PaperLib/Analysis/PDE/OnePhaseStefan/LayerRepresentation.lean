/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
public import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
public import PaperLib.Analysis.PDE.OnePhaseStefan.MaximumPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Layer-Potential Representation, Jump Traces, and Exterior Vanishing for Volterra Pairs

Combined single-layer and initial heat potential representation for the normalized (`α = β = k = 1`,
`Tm = 0`) one-phase Stefan problem on `[0, T]`, equivalence with boundary/exterior jump traces, and
exact exterior vanishing on `{t ∈ [0, T], x ≥ s t}` (under standard Lean axioms):

1. **Combined Stefan layer potential and horizon Volterra predicate** (`stefanLayerTemp`,
   `stefanLayerTempX`, `stefanLayerTempXX`, `IsHorizonVolterraPair`): regularity and Lipschitz
   bounds on `s`, `HasDerivWithinAt s (-v t)`, and horizon congruence.
2. **Off-curve heat equation, two-sided jump limits, and exterior vanishing**: `C^{2,1}` interior
   and exterior heat equation, boundary traces at `x = s t` and `x = 0`, 1D slope-limit boundary
   differentiability, and exact vanishing `stefanLayerTemp = 0` on `{t ∈ [0, T], x ≥ s t}`.

## Main declarations

- `PaperLib.PDE.stefanLayerTemp`,
  `PaperLib.PDE.stefanLayerTempX`,
  `PaperLib.PDE.stefanLayerTempXX`,
  `PaperLib.PDE.IsHorizonVolterraPair`.
- `PaperLib.PDE.offCurve_c21_stefanLayerTemp`,
  `PaperLib.PDE.tendsto_stefanLayerTempX_interface`,
  `PaperLib.PDE.boundary_derivs_stefanLayerTemp`,
  `PaperLib.PDE.stefanLayerTemp_eq_zero_of_ge`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Combined Layer Potential and Horizon Volterra Predicate -/

/-- Combined initial + boundary-flux + symmetric moving-front single-layer temperature potential on
horizon `[0, T]` for normalized Stefan parameters (`α = β = k = 1`, `Tm = 0`). -/
noncomputable def stefanLayerTemp (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  initPotential s₀ u₀ x t + 2 * curvePotential T (fun _ ↦ 0) q x t +
    curvePotential T s v x t + curvePotential T (fun τ ↦ -s τ) v x t

/-- Definitional unfolding of `stefanLayerTemp`. -/
theorem stefanLayerTemp_def (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) :
    stefanLayerTemp T s₀ u₀ q s v x t =
      initPotential s₀ u₀ x t + 2 * curvePotential T (fun _ ↦ 0) q x t +
        curvePotential T s v x t + curvePotential T (fun τ ↦ -s τ) v x t := by rfl

/-- Spatial derivative / direct-value integral associated with `stefanLayerTemp`. -/
noncomputable def stefanLayerTempX (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  initPotentialX s₀ u₀ x t + 2 * curvePotentialX T (fun _ ↦ 0) q x t +
    curvePotentialX T s v x t + curvePotentialX T (fun τ ↦ -s τ) v x t

/-- Definitional unfolding of `stefanLayerTempX`. -/
theorem stefanLayerTempX_def (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) :
    stefanLayerTempX T s₀ u₀ q s v x t =
      initPotentialX s₀ u₀ x t + 2 * curvePotentialX T (fun _ ↦ 0) q x t +
        curvePotentialX T s v x t + curvePotentialX T (fun τ ↦ -s τ) v x t := by rfl

/-- Second spatial / temporal derivative integral associated with `stefanLayerTemp`. -/
noncomputable def stefanLayerTempXX (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  initPotentialXX s₀ u₀ x t + 2 * curvePotentialXX T (fun _ ↦ 0) q x t +
    curvePotentialXX T s v x t + curvePotentialXX T (fun τ ↦ -s τ) v x t

/-- Definitional unfolding of `stefanLayerTempXX`. -/
theorem stefanLayerTempXX_def (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) :
    stefanLayerTempXX T s₀ u₀ q s v x t =
      initPotentialXX s₀ u₀ x t + 2 * curvePotentialXX T (fun _ ↦ 0) q x t +
        curvePotentialXX T s v x t + curvePotentialXX T (fun τ ↦ -s τ) v x t := by rfl

/-- Predicate for a classical Cannon–Fasano–Primicerio Volterra free-boundary pair `(v, s)` on
`[0, T]`, where `v(t) = u_x(s(t)⁻, t)` and `s(t) = s₀ - ∫₀ᵗ v(τ) dτ > 0`. -/
@[expose]
def IsHorizonVolterraPair (T s₀ : ℝ) (u₀ q v s : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Icc 0 T) ∧
  v 0 = derivWithin u₀ (Set.Icc 0 s₀) s₀ ∧
  (∀ t ∈ Set.Icc 0 T, s t = s₀ - ∫ τ in (0 : ℝ)..t, v τ ∧ 0 < s t) ∧
  (∀ t ∈ Set.Ioc 0 T, v t = 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t)

/-- Definitional unfolding of `IsHorizonVolterraPair`. -/
theorem isHorizonVolterraPair_def (T s₀ : ℝ) (u₀ q v s : ℝ → ℝ) :
    IsHorizonVolterraPair T s₀ u₀ q v s =
      (ContinuousOn v (Set.Icc 0 T) ∧
      v 0 = derivWithin u₀ (Set.Icc 0 s₀) s₀ ∧
      (∀ t ∈ Set.Icc 0 T, s t = s₀ - ∫ τ in (0 : ℝ)..t, v τ ∧ 0 < s t) ∧
      (∀ t ∈ Set.Ioc 0 T, v t = 2 * stefanLayerTempX T s₀ u₀ q s v (s t) t)) := by rfl

/-- Initial interface value `s 0 = s₀` for any `IsHorizonVolterraPair` (`0 ≤ T`). -/
theorem IsHorizonVolterraPair.s_zero {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ} (hT : 0 ≤ T)
    (hp : IsHorizonVolterraPair T s₀ u₀ q v s) : s 0 = s₀ := by
  have h0 := (hp.2.2.1 0 ⟨le_rfl, hT⟩).1
  simpa using h0

/-- Existence of a uniform bound `|v τ| ≤ V` on `[0, T]` and Lipschitz bound
`|s t₁ - s t₂| ≤ V * |t₁ - t₂|` on `[0, T]` (`0 ≤ T`). -/
theorem IsHorizonVolterraPair.exists_lipschitz_bounds {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    ∃ V ≥ 0, (∀ τ ∈ Set.Icc 0 T, |v τ| ≤ V) ∧
      ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ V * |t₁ - t₂| := by
  obtain ⟨τm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (continuous_abs.comp_continuousOn hp.1)
  set V : ℝ := |v τm|
  have hV_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ V := fun τ hτ ↦ isMaxOn_iff.mp hmax τ hτ
  refine ⟨V, abs_nonneg _, hV_bdd, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hs₁ := (hp.2.2.1 t₁ ht₁).1
  have hs₂ := (hp.2.2.1 t₂ ht₂).1
  have hi₁ : IntervalIntegrable v volume 0 t₁ :=
    (hp.1.mono (Set.Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
  have hi₁₂ : IntervalIntegrable v volume t₁ t₂ := by
    rcases le_total t₁ t₂ with hle | hge
    · exact (hp.1.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    · exact ((hp.1.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2)).intervalIntegrable_of_Icc hge).symm
  have hdiff : s t₁ - s t₂ = ∫ τ in t₁..t₂, v τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₁₂
    linarith
  rw [hdiff, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := V)
    (f := v) fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      have hmem : τ ∈ Set.uIcc t₁ t₂ := Set.uIoc_subset_uIcc hτ
      have hsub : Set.uIcc t₁ t₂ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht₁ ht₂
      exact hV_bdd τ (hsub hmem)
  rwa [abs_sub_comm t₂ t₁] at hnorm

/-- Relative differentiability `HasDerivWithinAt s (-v t) (Icc 0 T) t` on `[0, T]` (`0 ≤ T`). -/
theorem IsHorizonVolterraPair.hasDerivWithinAt_s {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt s (-v t) (Set.Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun τ ↦ max 0 (min T τ)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_maps : MapsTo clamp Set.univ (Set.Icc 0 T) := fun τ _ ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T τ)⟩
  have hclamp_id : ∀ τ ∈ Set.Icc 0 T, clamp τ = τ := fun τ hτ ↦ by
    dsimp only [clamp]
    rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let v_ext : ℝ → ℝ := fun τ ↦ v (clamp τ)
  have hv_ext_cont : Continuous v_ext :=
    hp.1.comp_continuous hclamp_cont fun _ ↦ hclamp_maps trivial
  have hint_deriv : HasDerivAt (fun u : ℝ ↦ s₀ - ∫ τ in (0 : ℝ)..u, v_ext τ) (-v t) t := by
    have hd := (intervalIntegral.integral_hasStrictDerivAt_right
      (hv_ext_cont.intervalIntegrable 0 t)
      (hv_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hv_ext_cont.continuousAt).hasDerivAt
    have hd_sub := (hasDerivAt_const t s₀).sub hd
    dsimp only [v_ext] at hd_sub
    rwa [hclamp_id t ht, zero_sub] at hd_sub
  have heq_s : ∀ u ∈ Set.Icc 0 T, s u = s₀ - ∫ τ in (0 : ℝ)..u, v_ext τ := by
    intro u hu
    rw [(hp.2.2.1 u hu).1]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hτ
    dsimp only [v_ext]
    rw [hclamp_id τ ⟨hτ.1, hτ.2.trans hu.2⟩]
  exact hint_deriv.hasDerivWithinAt.congr (fun u hu ↦ heq_s u hu) (heq_s t ht)

/-- Continuity of `s` on `[0, T]` (`0 ≤ T`). -/
theorem IsHorizonVolterraPair.continuousOn_s {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    ContinuousOn s (Set.Icc 0 T) :=
  fun _ ht ↦ (hp.hasDerivWithinAt_s hT ht).continuousWithinAt

/-- At `x = 0`, `curvePotentialX T (fun _ ↦ 0) q 0 t = 0` for all `T, t ∈ ℝ`. -/
@[simp]
theorem curvePotentialX_zero_curve_zero (T : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    curvePotentialX T (fun _ ↦ 0) q 0 t = 0 := by
  have h := curvePotentialX_neg_x T (fun _ ↦ (0 : ℝ)) q 0 t
  simp only [neg_zero] at h
  linarith

/-- Spatial evenness `stefanLayerTemp T s₀ u₀ q s v (-x) t = stefanLayerTemp T s₀ u₀ q s v x t`. -/
theorem stefanLayerTemp_neg_x (T s₀ : ℝ) (u₀ q s v : ℝ → ℝ) (x t : ℝ) :
    stefanLayerTemp T s₀ u₀ q s v (-x) t = stefanLayerTemp T s₀ u₀ q s v x t := by
  rw [stefanLayerTemp_def, stefanLayerTemp_def, initPotential_neg]
  have h0 := curvePotential_neg_x T (fun _ ↦ (0 : ℝ)) q x t
  simp only [neg_zero] at h0
  have hs1 := curvePotential_neg_x T s v x t
  have hs2 := curvePotential_neg_x T (fun τ ↦ -s τ) v x t
  simp only [neg_neg] at hs2
  rw [h0, hs1, hs2]
  ring

/-- Horizon and causal-past congruence for `stefanLayerTemp` (`0 ≤ t ≤ T₁ ≤ T₂`). -/
theorem stefanLayerTemp_congr_horizon {T₁ T₂ s₀ : ℝ} {u₀ q s₁ s₂ v₁ v₂ : ℝ → ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hs₁ : ContinuousOn s₁ (Set.Icc 0 T₁)) (hs₂ : ContinuousOn s₂ (Set.Icc 0 T₂))
    (hv₁ : ContinuousOn v₁ (Set.Icc 0 T₁)) (hv₂ : ContinuousOn v₂ (Set.Icc 0 T₂))
    (hs_eq : Set.EqOn s₁ s₂ (Set.Icc 0 T₁)) (hv_eq : Set.EqOn v₁ v₂ (Set.Icc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    stefanLayerTemp T₁ s₀ u₀ q s₁ v₁ x t = stefanLayerTemp T₂ s₀ u₀ q s₂ v₂ x t := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans hT₁₂
  obtain ⟨Mq, _, hMq⟩ := hq.exists_abs_le_on_Icc hT₂
  obtain ⟨τ1, _, hm1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₁⟩
    (continuous_abs.comp_continuousOn hv₁)
  obtain ⟨τ2, _, hm2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₂⟩
    (continuous_abs.comp_continuousOn hv₂)
  set Mv : ℝ := max |v₁ τ1| |v₂ τ2|
  have hv₁_bdd : ∀ τ ∈ Set.Icc 0 T₁, |v₁ τ| ≤ Mv :=
    fun τ hτ ↦ (isMaxOn_iff.mp hm1 τ hτ).trans (le_max_left _ _)
  have hv₂_bdd : ∀ τ ∈ Set.Icc 0 T₂, |v₂ τ| ≤ Mv :=
    fun τ hτ ↦ (isMaxOn_iff.mp hm2 τ hτ).trans (le_max_right _ _)
  have hv₁_meas : AEStronglyMeasurable v₁ (volume.restrict (Set.Ioc 0 T₁)) :=
    (hv₁.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hv₂_meas : AEStronglyMeasurable v₂ (volume.restrict (Set.Ioc 0 T₂)) :=
    (hv₂.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hc0 := curvePotential_congr_horizon (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) hT₁₂
    continuousOn_const continuousOn_const
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT₁)
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT₂)
    (fun τ hτ ↦ hMq τ ⟨hτ.1, hτ.2.trans hT₁₂⟩) hMq
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x ht
  have hcs := curvePotential_congr_horizon hT₁₂ hs₁ hs₂ hv₁_meas hv₂_meas hv₁_bdd hv₂_bdd
    hs_eq hv_eq x ht
  have hcns := curvePotential_congr_horizon (γ₁ := fun τ ↦ -s₁ τ) (γ₂ := fun τ ↦ -s₂ τ)
    hT₁₂ hs₁.neg hs₂.neg hv₁_meas hv₂_meas hv₁_bdd hv₂_bdd
    (fun τ hτ ↦ congrArg Neg.neg (hs_eq hτ)) hv_eq x ht
  rw [stefanLayerTemp_def, stefanLayerTemp_def, hc0, hcs, hcns]

/-- Horizon and causal-past congruence for `stefanLayerTempX` (`0 ≤ t ≤ T₁ ≤ T₂`). -/
theorem stefanLayerTempX_congr_horizon {T₁ T₂ L s₀ : ℝ} {u₀ q s₁ s₂ v₁ v₂ : ℝ → ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hs₁ : ∀ a ∈ Set.Icc 0 T₁, ∀ b ∈ Set.Icc 0 T₁, |s₁ a - s₁ b| ≤ L * |a - b|)
    (hs₂ : ∀ a ∈ Set.Icc 0 T₂, ∀ b ∈ Set.Icc 0 T₂, |s₂ a - s₂ b| ≤ L * |a - b|)
    (hv₁ : ContinuousOn v₁ (Set.Icc 0 T₁)) (hv₂ : ContinuousOn v₂ (Set.Icc 0 T₂))
    (hs_eq : Set.EqOn s₁ s₂ (Set.Icc 0 T₁)) (hv_eq : Set.EqOn v₁ v₂ (Set.Icc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    stefanLayerTempX T₁ s₀ u₀ q s₁ v₁ x t = stefanLayerTempX T₂ s₀ u₀ q s₂ v₂ x t := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans hT₁₂
  obtain ⟨Mq, _, hMq⟩ := hq.exists_abs_le_on_Icc hT₂
  obtain ⟨τ1, _, hm1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₁⟩
    (continuous_abs.comp_continuousOn hv₁)
  obtain ⟨τ2, _, hm2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₂⟩
    (continuous_abs.comp_continuousOn hv₂)
  set Mv : ℝ := max |v₁ τ1| |v₂ τ2|
  have hv₁_bdd : ∀ τ ∈ Set.Icc 0 T₁, |v₁ τ| ≤ Mv :=
    fun τ hτ ↦ (isMaxOn_iff.mp hm1 τ hτ).trans (le_max_left _ _)
  have hv₂_bdd : ∀ τ ∈ Set.Icc 0 T₂, |v₂ τ| ≤ Mv :=
    fun τ hτ ↦ (isMaxOn_iff.mp hm2 τ hτ).trans (le_max_right _ _)
  have hv₁_meas : AEStronglyMeasurable v₁ (volume.restrict (Set.Ioc 0 T₁)) :=
    (hv₁.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hv₂_meas : AEStronglyMeasurable v₂ (volume.restrict (Set.Ioc 0 T₂)) :=
    (hv₂.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hc0 := curvePotentialX_congr_horizon (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) hT₁₂ (L := 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT₁)
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT₂)
    (fun τ hτ ↦ hMq τ ⟨hτ.1, hτ.2.trans hT₁₂⟩) hMq
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x ht
  have hcs := curvePotentialX_congr_horizon hT₁₂ hs₁ hs₂ hv₁_meas hv₂_meas hv₁_bdd hv₂_bdd
    hs_eq hv_eq x ht
  have hs₁_neg : ∀ a ∈ Set.Icc 0 T₁, ∀ b ∈ Set.Icc 0 T₁, |-s₁ a - -s₁ b| ≤ L * |a - b| := by
    intro a ha b hb
    rw [show -s₁ a - -s₁ b = -(s₁ a - s₁ b) by ring, abs_neg]
    exact hs₁ a ha b hb
  have hs₂_neg : ∀ a ∈ Set.Icc 0 T₂, ∀ b ∈ Set.Icc 0 T₂, |-s₂ a - -s₂ b| ≤ L * |a - b| := by
    intro a ha b hb
    rw [show -s₂ a - -s₂ b = -(s₂ a - s₂ b) by ring, abs_neg]
    exact hs₂ a ha b hb
  have hcns := curvePotentialX_congr_horizon hT₁₂ hs₁_neg hs₂_neg hv₁_meas hv₂_meas hv₁_bdd hv₂_bdd
    (fun τ hτ ↦ congrArg Neg.neg (hs_eq hτ)) hv_eq x ht
  rw [stefanLayerTempX_def, stefanLayerTempX_def, hc0, hcs, hcns]

/-- Restricting `IsHorizonVolterraPair` from `[0, T₂]` to `[0, T₁]` (`0 ≤ T₁ ≤ T₂`). -/
theorem IsHorizonVolterraPair.mono_horizon {T₁ T₂ s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hp : IsHorizonVolterraPair T₂ s₀ u₀ q v s) :
    IsHorizonVolterraPair T₁ s₀ u₀ q v s := by
  obtain ⟨L, _, _, hs_lip⟩ := hp.exists_lipschitz_bounds (hT₁.trans hT₁₂)
  refine ⟨hp.1.mono (Set.Icc_subset_Icc_right hT₁₂), hp.2.1,
    fun t ht ↦ hp.2.2.1 t ⟨ht.1, ht.2.trans hT₁₂⟩, fun t ht ↦ ?_⟩
  rw [hp.2.2.2 t ⟨ht.1, ht.2.trans hT₁₂⟩]
  congr 1
  exact (stefanLayerTempX_congr_horizon hT₁ hT₁₂ hq
    (fun a ha b hb ↦ hs_lip a ⟨ha.1, ha.2.trans hT₁₂⟩ b ⟨hb.1, hb.2.trans hT₁₂⟩)
    hs_lip (hp.1.mono (Set.Icc_subset_Icc_right hT₁₂)) hp.1
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (s t) ⟨ht.1.le, ht.2⟩).symm

/-! ### 2. Smoothness, Boundary Jump Traces, and Exterior Vanishing -/

/-- Right-hand endpoint differentiability on `[a, b]` from derivative convergence on `(a, b)`. -/
theorem hasDerivWithinAt_Icc_left_of_tendsto_deriv {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[>] a) (𝓝 L)) :
    HasDerivWithinAt f L (Set.Icc a b) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsub : Set.Icc a b \ {a} = Set.Ioc a b := by
    ext x
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
  rw [hsub, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf'_close⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  set δ : ℝ := min δ₁ (b - a)
  refine ⟨δ, lt_min hδ₁ (sub_pos.mpr hab), fun x hx hdist ↦ ?_⟩
  have hxb : x < b := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)] at hdist
    linarith [min_le_right δ₁ (b - a)]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx.1
    (hf_cont.mono (Set.Icc_subset_Icc_right hxb.le))
    (fun y hy ↦ hf_deriv y ⟨hy.1, hy.2.trans hxb⟩)
  rw [slope_def_field, ← hc_eq]
  refine hf'_close hc_mem.1 ?_
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)] at hdist
  exact (sub_lt_sub_right hc_mem.2 a).trans (hdist.trans_le (min_le_left _ _))

/-- Left-hand endpoint differentiability on `[a, b]` from derivative convergence on `(a, b)`. -/
theorem hasDerivWithinAt_Icc_right_of_tendsto_deriv {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[<] b) (𝓝 L)) :
    HasDerivWithinAt f L (Set.Icc a b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsub : Set.Icc a b \ {b} = Set.Ico a b := by
    ext x
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩⟩
  rw [hsub, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf'_close⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  set δ : ℝ := min δ₁ (b - a)
  refine ⟨δ, lt_min hδ₁ (sub_pos.mpr hab), fun x hx hdist ↦ ?_⟩
  have hax : a < x := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)] at hdist
    linarith [min_le_right δ₁ (b - a)]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx.2
    (hf_cont.mono (Set.Icc_subset_Icc_left hax.le))
    (fun y hy ↦ hf_deriv y ⟨hax.trans hy.1, hy.2⟩)
  have hsl_symm : slope f b x = (f b - f x) / (b - x) := by
    rw [slope_def_field]
    have hne : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hne' : x - b ≠ 0 := (sub_neg.mpr hx.2).ne
    field_simp [hne, hne']
    ring
  rw [hsl_symm, ← hc_eq]
  refine hf'_close hc_mem.2 ?_
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)] at hdist
  linarith [hc_mem.1, min_le_left δ₁ (b - a)]

private theorem volterraPair_layer_inputs {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ} (hT : 0 ≤ T)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    ∃ Mq Mv L : ℝ,
      (∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq) ∧
      (∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv) ∧
      (∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, |s a - s b| ≤ L * |a - b|) ∧
      ContinuousOn s (Set.Icc 0 T) ∧
      AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 T)) := by
  obtain ⟨Mq, _, hMq⟩ := hq.exists_abs_le_on_Icc hT
  obtain ⟨Mv, _, hMv, hs_lip⟩ := hp.exists_lipschitz_bounds hT
  exact ⟨Mq, Mv, Mv, hMq, hMv, hs_lip, hp.continuousOn_s hT,
    (hp.1.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩

/-- Joint continuity of `stefanLayerTemp T s₀ u₀ q s v` on `ℝ × (-∞, T]`. -/
theorem continuousOn_stefanLayerTemp {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 ≤ s₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stefanLayerTemp T s₀ u₀ q s v p.1 p.2)
      {p : ℝ × ℝ | p.2 ≤ T} := by
  obtain ⟨Mq, Mv, _, hMq, hMv, _, hs_cont, hv_meas⟩ := volterraPair_layer_inputs hT hq hp
  have hc_init : ContinuousOn (fun p : ℝ × ℝ ↦ initPotential s₀ u₀ p.1 p.2)
      {p : ℝ × ℝ | p.2 ≤ T} := (continuous_initPotential hs₀ hu₀ hbc).continuousOn
  have hc_q := continuousOn_curvePotential (γ := fun _ ↦ 0) hT continuousOn_const
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT) hMq
  have hc_s := continuousOn_curvePotential hT hs_cont hv_meas hMv
  have hc_ns := continuousOn_curvePotential (γ := fun τ ↦ -s τ) hT hs_cont.neg hv_meas hMv
  exact ((hc_init.add (continuousOn_const.mul hc_q)).add hc_s).add hc_ns

/-- Initial slice evaluation of `stefanLayerTemp` (`0 ≤ T`): equals `u₀ x` on `[0, s₀]` and `0` on
`[s₀, ∞)`. -/
theorem stefanLayerTemp_zero {T s₀ : ℝ} {u₀ q s v : ℝ → ℝ} (hT : 0 ≤ T) (hbc : u₀ s₀ = 0) :
    (∀ x ∈ Set.Icc 0 s₀, stefanLayerTemp T s₀ u₀ q s v x 0 = u₀ x) ∧
      ∀ x ≥ s₀, stefanLayerTemp T s₀ u₀ q s v x 0 = 0 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [stefanLayerTemp_def, initPotential_zero_of_mem_Icc u₀ hx,
      curvePotential_of_nonpos hT _ _ x le_rfl, curvePotential_of_nonpos hT _ _ x le_rfl,
      curvePotential_of_nonpos hT _ _ x le_rfl]
    ring
  · rw [stefanLayerTemp_def, initPotential_zero_of_ge hbc hx,
      curvePotential_of_nonpos hT _ _ x le_rfl, curvePotential_of_nonpos hT _ _ x le_rfl,
      curvePotential_of_nonpos hT _ _ x le_rfl]
    ring

/-- Off-curve `C^{2,1}` smoothness and heat equation `∂_t u = ∂_{xx} u` at `(x₀, t₀)` whenever
`t₀ ∈ (0, T]`, `x₀ ≠ 0`, `x₀ ≠ s t₀`, and `x₀ ≠ -s t₀`. -/
theorem offCurve_c21_stefanLayerTemp {T s₀ x₀ t₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hs₀ : 0 ≤ s₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hx0 : x₀ ≠ 0) (hxs : x₀ ≠ s t₀) (hxns : x₀ ≠ -s t₀) :
    (ContinuousAt (fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2) (x₀, t₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ stefanLayerTempXX T s₀ u₀ q s v p.1 p.2) (x₀, t₀)) ∧
    HasDerivAt (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t₀)
      (stefanLayerTempX T s₀ u₀ q s v x₀ t₀) x₀ ∧
    HasDerivAt (fun y ↦ stefanLayerTempX T s₀ u₀ q s v y t₀)
      (stefanLayerTempXX T s₀ u₀ q s v x₀ t₀) x₀ ∧
    HasDerivAt (fun τ ↦ stefanLayerTemp T s₀ u₀ q s v x₀ τ)
      (stefanLayerTempXX T s₀ u₀ q s v x₀ t₀) t₀ := by
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  have ht_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
  obtain ⟨Mq, Mv, _, hMq, hMv, _, hs_cont, hv_meas⟩ := volterraPair_layer_inputs hT hq hp
  obtain ⟨hci1, hci2⟩ := continuousAt_initPotential_derivs_pos hs₀ hu₀ hbc x₀ ht₀.1
  obtain ⟨hdi1, hdi2, hdit⟩ := hasDerivAt_initPotential_pos hs₀ hu₀ hbc x₀ ht₀.1
  obtain ⟨⟨hc0_1, hc0_2⟩, hd0_1, hd0_2, hd0_t⟩ := offCurve_c21_curvePotential (γ := fun _ ↦ 0)
    continuousOn_const (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT) hMq ht_Icc hx0
  obtain ⟨⟨hcs_1, hcs_2⟩, hds_1, hds_2, hds_t⟩ := offCurve_c21_curvePotential
    hs_cont hv_meas hMv ht_Icc hxs
  obtain ⟨⟨hcns_1, hcns_2⟩, hdns_1, hdns_2, hdns_t⟩ :=
    offCurve_c21_curvePotential (γ := fun τ ↦ -s τ) hs_cont.neg hv_meas hMv ht_Icc hxns
  exact ⟨⟨((hci1.add (continuousAt_const.mul hc0_1)).add hcs_1).add hcns_1,
      ((hci2.add (continuousAt_const.mul hc0_2)).add hcs_2).add hcns_2⟩,
    ((hdi1.add (hd0_1.const_mul 2)).add hds_1).add hdns_1,
    ((hdi2.add (hd0_2.const_mul 2)).add hds_2).add hdns_2,
    ((hdit.add (hd0_t.const_mul 2)).add hds_t).add hdns_t⟩

/-- Joint interior/exterior jump limits of `stefanLayerTempX` at `(s t₀, t₀)` (`t₀ ∈ (0, T]`):
from `x < s t` the limit is `v t₀`, and from `x > s t` the limit is `0`. -/
theorem tendsto_stefanLayerTempX_interface {T s₀ t₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hs₀ : 0 ≤ s₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) :
    Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < s p.2}] (s t₀, t₀)) (𝓝 (v t₀)) ∧
    Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ s p.2 < p.1}] (s t₀, t₀)) (𝓝 0) := by
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  have ht_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
  have hs_pos : 0 < s t₀ := (hp.2.2.1 t₀ ht_Icc).2
  obtain ⟨Mq, Mv, L, hMq, hMv, hs_lip, hs_cont, hv_meas⟩ := volterraPair_layer_inputs hT hq hp
  have hc_init := (continuousAt_initPotential_derivs_pos hs₀ hu₀ hbc (s t₀) ht₀.1).1
  have hc_0 := (offCurve_c21_curvePotential (γ := fun _ ↦ 0) continuousOn_const
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT) hMq ht_Icc hs_pos.ne').1.1
  have hc_ns := (offCurve_c21_curvePotential (γ := fun τ ↦ -s τ) hs_cont.neg hv_meas hMv ht_Icc
    (by linarith : s t₀ ≠ -s t₀)).1.1
  have hc_smooth : ContinuousAt (fun p : ℝ × ℝ ↦
      initPotentialX s₀ u₀ p.1 p.2 + 2 * curvePotentialX T (fun _ ↦ 0) q p.1 p.2 +
        curvePotentialX T (fun τ ↦ -s τ) v p.1 p.2) (s t₀, t₀) :=
    (hc_init.add (continuousAt_const.mul hc_0)).add hc_ns
  have hj_lt := tendsto_curvePotentialX_lt hs_lip hv_meas hMv ht₀ (hp.1 t₀ ht_Icc)
  have hj_gt := tendsto_curvePotentialX_gt hs_lip hv_meas hMv ht₀ (hp.1 t₀ ht_Icc)
  have hvolt := hp.2.2.2 t₀ ht₀
  have hsum_lt := (hc_smooth.tendsto.mono_left nhdsWithin_le_nhds).add hj_lt
  have hsum_gt := (hc_smooth.tendsto.mono_left nhdsWithin_le_nhds).add hj_gt
  have hval_lt : (initPotentialX s₀ u₀ (s t₀) t₀ +
      2 * curvePotentialX T (fun _ ↦ 0) q (s t₀) t₀ +
      curvePotentialX T (fun τ ↦ -s τ) v (s t₀) t₀) +
      ((1 / 2) * v t₀ + curvePotentialX T s v (s t₀) t₀) = v t₀ := by
    rw [stefanLayerTempX_def] at hvolt
    linarith
  have hval_gt : (initPotentialX s₀ u₀ (s t₀) t₀ +
      2 * curvePotentialX T (fun _ ↦ 0) q (s t₀) t₀ +
      curvePotentialX T (fun τ ↦ -s τ) v (s t₀) t₀) +
      (-(1 / 2) * v t₀ + curvePotentialX T s v (s t₀) t₀) = 0 := by
    rw [stefanLayerTempX_def] at hvolt
    linarith
  rw [hval_lt] at hsum_lt
  rw [hval_gt] at hsum_gt
  have hcongr : (fun p : ℝ × ℝ ↦ (initPotentialX s₀ u₀ p.1 p.2 +
      2 * curvePotentialX T (fun _ ↦ 0) q p.1 p.2 +
      curvePotentialX T (fun τ ↦ -s τ) v p.1 p.2) + curvePotentialX T s v p.1 p.2) =
      fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2 :=
    funext fun p ↦ by
      rw [stefanLayerTempX_def]
      ring
  rw [hcongr] at hsum_lt hsum_gt
  exact ⟨hsum_lt, hsum_gt⟩

/-- Joint right-sided limit `stefanLayerTempX → -q t₀` at `(0, t₀)` when `t₀ ∈ (0, T]` and
`ContinuousAt q t₀`. -/
theorem tendsto_stefanLayerTempX_zero_gt {T s₀ t₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hs₀ : 0 ≤ s₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hq_at : ContinuousAt q t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀)) (𝓝 (-q t₀)) := by
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  have ht_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
  have hs_pos : 0 < s t₀ := (hp.2.2.1 t₀ ht_Icc).2
  obtain ⟨Mq, Mv, _, hMq, hMv, _, hs_cont, hv_meas⟩ := volterraPair_layer_inputs hT hq hp
  have hc_init := (continuousAt_initPotential_derivs_pos hs₀ hu₀ hbc 0 ht₀.1).1
  have hc_s := (offCurve_c21_curvePotential hs_cont hv_meas hMv ht_Icc hs_pos.ne).1.1
  have hc_ns : ContinuousAt (fun p : ℝ × ℝ ↦ curvePotentialX T (fun τ ↦ -s τ) v p.1 p.2)
      (0, t₀) := (offCurve_c21_curvePotential hs_cont.neg hv_meas hMv ht_Icc
    (by linarith : (0 : ℝ) ≠ -s t₀)).1.1
  have hj_0 := tendsto_curvePotentialX_gt (L := 0) (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp)
    (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT) hMq ht₀ hq_at.continuousWithinAt
  have hcomb : Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T s₀ u₀ q s v p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀))
      (𝓝 (initPotentialX s₀ u₀ 0 t₀ +
        2 * (-(1 / 2) * q t₀ + curvePotentialX T (fun _ ↦ 0) q 0 t₀) +
        curvePotentialX T s v 0 t₀ + curvePotentialX T (fun τ ↦ -s τ) v 0 t₀)) :=
    (((hc_init.tendsto.mono_left nhdsWithin_le_nhds).add
      (hj_0.const_mul 2)).add (hc_s.tendsto.mono_left nhdsWithin_le_nhds)).add
      (hc_ns.tendsto.mono_left nhdsWithin_le_nhds)
  have hcancel_s : curvePotentialX T s v 0 t₀ + curvePotentialX T (fun τ ↦ -s τ) v 0 t₀ = 0 := by
    have hodd := curvePotentialX_neg_x T s v 0 t₀
    rw [neg_zero] at hodd
    linarith
  have hval : initPotentialX s₀ u₀ 0 t₀ +
      2 * (-(1 / 2) * q t₀ + curvePotentialX T (fun _ ↦ 0) q 0 t₀) +
      curvePotentialX T s v 0 t₀ + curvePotentialX T (fun τ ↦ -s τ) v 0 t₀ = -q t₀ := by
    rw [initPotentialX_zero_left, curvePotentialX_zero_curve_zero]
    linarith
  rwa [hval] at hcomb

/-- Boundary spatial derivatives of `stefanLayerTemp` at `x = s t` (`t ∈ [0, T]`) and at `x = 0`
(`t ∈ (0, T]` with `ContinuousAt q t`). -/
theorem boundary_derivs_stefanLayerTemp {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s) :
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (v t) (Set.Icc 0 (s t)) (s t)) ∧
    ∀ t ∈ Set.Ioc 0 T, ContinuousAt q t →
      HasDerivWithinAt (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (-q t) (Set.Icc 0 (s t)) 0 := by
  have hu_cont := continuousOn_stefanLayerTemp hT hs₀.le hu₀.continuousOn hbc hq hp
  refine ⟨fun t ht ↦ ?_, fun t ht hq_at ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
    · rw [← ht0, hp.s_zero hT, hp.2.1]
      have hd_u₀ : HasDerivWithinAt u₀ (derivWithin u₀ (Set.Icc 0 s₀) s₀) (Set.Icc 0 s₀) s₀ :=
        (hu₀.differentiableOn one_ne_zero s₀ ⟨hs₀.le, le_rfl⟩).hasDerivWithinAt
      have heq := (stefanLayerTemp_zero (q := q) (s := s) (v := v) hT hbc).1
      exact hd_u₀.congr (fun y hy ↦ heq y hy) (heq s₀ ⟨hs₀.le, le_rfl⟩)
    · have hs_pos : 0 < s t := (hp.2.2.1 t ht).2
      have hslice_cont : ContinuousOn (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t)
          (Set.Icc 0 (s t)) :=
        (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ht.2).congr
          fun _ _ ↦ rfl
      have hlim_lt := (tendsto_stefanLayerTempX_interface hs₀.le hu₀.continuousOn hbc hq hp
        ⟨ht_pos, ht.2⟩).1
      have hmap_lt : Tendsto (fun y : ℝ ↦ (y, t)) (𝓝[<] (s t))
          (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < s p.2}] (s t, t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_id'.prodMk continuous_const).tendsto (s t)).mono_left nhdsWithin_le_nhds,
            Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ ⟨ht, hy⟩⟩
      have hslice_lim : Tendsto (fun y ↦ stefanLayerTempX T s₀ u₀ q s v y t)
          (𝓝[<] (s t)) (𝓝 (v t)) := (hlim_lt.comp hmap_lt).congr fun _ ↦ rfl
      exact hasDerivWithinAt_Icc_right_of_tendsto_deriv hs_pos hslice_cont
        (fun y hy ↦ (offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn hbc hq hp
          ⟨ht_pos, ht.2⟩ hy.1.ne' hy.2.ne (by linarith [hy.1])).2.1) hslice_lim
  · have hs_pos : 0 < s t := (hp.2.2.1 t ⟨ht.1.le, ht.2⟩).2
    have hslice_cont : ContinuousOn (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t)
        (Set.Icc 0 (s t)) :=
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ht.2).congr
        fun _ _ ↦ rfl
    have hlim_0 := tendsto_stefanLayerTempX_zero_gt hs₀.le hu₀.continuousOn hbc hq hp ht hq_at
    have hmap_0 : Tendsto (fun y : ℝ ↦ (y, t)) (𝓝[>] 0)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id'.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ ⟨⟨ht.1.le, ht.2⟩, hy⟩⟩
    have hslice_lim : Tendsto (fun y ↦ stefanLayerTempX T s₀ u₀ q s v y t)
        (𝓝[>] 0) (𝓝 (-q t)) := (hlim_0.comp hmap_0).congr fun _ ↦ rfl
    exact hasDerivWithinAt_Icc_left_of_tendsto_deriv hs_pos hslice_cont
      (fun y hy ↦ (offCurve_c21_stefanLayerTemp hs₀.le hu₀.continuousOn hbc hq hp
        ht hy.1.ne' hy.2.ne (by linarith [hy.1])).2.1) hslice_lim

/-- Nonnegativity criterion: if `-ε * C ≤ u` for every `ε > 0`, then `0 ≤ u`. -/
theorem nonneg_of_forall_pos_ge_neg_mul {u C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → -ε * C ≤ u) : 0 ≤ u := by
  by_contra! hu
  set ε : ℝ := (-u) / (2 * (|C| + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hu) (by positivity)
  have hle := h ε hε
  have hC1 : |C| + 1 ≠ 0 := by positivity
  have hmul : ε * C ≤ (-u) / 2 := calc
    ε * C ≤ ε * (|C| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hε.le
    _ = (-u) / 2 := by
      dsimp only [ε]
      field_simp [hC1]
  linarith

/-- Left-endpoint minimum sign rule: if `g` attains its minimum on `[a, b]` (`a < b`) at `a`,
its relative derivative within `[a, b]` at `a` is nonnegative. -/
theorem derivWithin_Icc_left_nonneg_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) a)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) a) : 0 ≤ g' := by
  have hne : (𝓝[Set.Ioo a b] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ left_mem_Icc.mpr hab.le)
  have htend : Tendsto (slope g a) (𝓝[Set.Ioo a b] a) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono a fun x hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩)) (sub_pos.mpr hx.1).le

/-- Right-endpoint minimum sign rule: if `g` attains its minimum on `[a, b]` (`a < b`) at `b`,
its relative derivative within `[a, b]` at `b` is nonpositive. -/
theorem derivWithin_Icc_right_nonpos_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) b)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) b) : g' ≤ 0 := by
  have hne : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)
  have htend : Tendsto (slope g b) (𝓝[Set.Ioo a b] b) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono b fun x hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩))
    (sub_neg.mpr hx.2).le

/-- Interior minimum second-derivative sign rule: at an interior minimum `x₀ ∈ (a, b)`, the
second derivative `gxx` is nonnegative. -/
theorem second_deriv_nonneg_of_isMinOn_Ioo {g gx : ℝ → ℝ} {a b x₀ gxx : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmin : IsMinOn g (Set.Ioo a b) x₀)
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (gx x) x) (hgx : HasDerivAt gx gxx x₀) :
    0 ≤ gxx := by
  have hgx0 : gx x₀ = 0 :=
    (hmin.isLocalMin (Ioo_mem_nhds hx₀.1 hx₀.2)).hasDerivAt_eq_zero (hg x₀ hx₀)
  by_contra! hneg
  obtain ⟨δ, hδ, hslope_neg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp hgx).eventually (Iio_mem_nhds hneg)))
  set η : ℝ := min (δ / 2) ((b - x₀) / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀.2))
  set x₁ : ℝ := x₀ + η with hx₁_def
  have hx₁_lt : x₀ < x₁ := by linarith [hx₁_def]
  have hsub : Set.Icc x₀ x₁ ⊆ Set.Ioo a b := fun y hy ↦
    ⟨hx₀.1.trans_le hy.1, hy.2.trans_lt (by
      have : η ≤ (b - x₀) / 2 := min_le_right _ _
      linarith [hx₁_def, hx₀.2])⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g gx hx₁_lt
    (fun y hy ↦ (hg y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hg y (hsub ⟨hy.1.le, hy.2.le⟩))
  have hc_dist : dist c x₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have : η ≤ δ / 2 := min_le_left _ _
    linarith [hx₁_def, hc_mem.2]
  have hsl : slope gx x₀ c < 0 := hslope_neg hc_dist hc_mem.1.ne'
  rw [slope_def_field, hgx0, sub_zero, div_lt_iff₀ (sub_pos.mpr hc_mem.1), zero_mul] at hsl
  have hdiff_neg : g x₁ - g x₀ < 0 := by
    have h := (div_lt_iff₀ (sub_pos.mpr hx₁_lt)).mp (hc_eq ▸ hsl)
    linarith
  have hge : g x₀ ≤ g x₁ := isMinOn_iff.mp hmin x₁ (hsub ⟨hx₁_lt.le, le_rfl⟩)
  linarith

private theorem exterior_nonneg_of_homogeneous_neumann {T R C : ℝ} {s : ℝ → ℝ}
    {w wx wxx : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t)
    (hw_cont : ContinuousOn (Function.uncurry w) {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ s p.2 ≤ p.1})
    (hw_init : ∀ x ≥ s 0, 0 ≤ w x 0)
    (hw_decay : ∀ t ∈ Set.Icc 0 T, ∀ x > R, |w x t| ≤ C / (x - R))
    (hw_pde : ∀ t ∈ Set.Ioc 0 T, ∀ x > s t,
      HasDerivAt (fun y ↦ w y t) (wx x t) x ∧
      HasDerivAt (fun y ↦ wx y t) (wxx x t) x ∧
      HasDerivAt (fun τ ↦ w x τ) (wxx x t) t)
    (hw_bc : ∀ t ∈ Set.Ioc 0 T, ∀ X > s t,
      HasDerivWithinAt (fun y ↦ w y t) 0 (Set.Icc (s t) X) (s t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x₀ : ℝ} (hx₀ : s t₀ ≤ x₀) :
    0 ≤ w x₀ t₀ := by
  rcases eq_or_lt_of_le ht₀.1 with ht0 | _ht_pos
  · rw [← ht0] at hx₀ ⊢
    exact hw_init x₀ hx₀
  refine nonneg_of_forall_pos_ge_neg_mul (C := 1 + 2 * t₀ + Real.exp (-x₀)) fun ε hε ↦ ?_
  obtain ⟨tm, _, hmax_s⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hs_cont
  set X : ℝ := max (max x₀ (s tm + 1)) (R + C / ε + 1)
  have hs_lt_X : ∀ t ∈ Set.Icc 0 T, s t < X := fun t ht ↦ by
    have h1 : s t ≤ s tm := isMaxOn_iff.mp hmax_s t ht
    have h2 : s tm + 1 ≤ X := (le_max_right x₀ _).trans (le_max_left _ _)
    linarith
  have hx₀_le_X : x₀ ≤ X := (le_max_left x₀ _).trans (le_max_left _ _)
  have hX_gt_R : R < X := by
    have h1 : R + C / ε + 1 ≤ X := le_max_right _ _
    have h2 : 0 ≤ C / ε := div_nonneg hC hε.le
    linarith
  let K : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc (s p.2) X}
  have hK_comp : IsCompact K := by
    let rect : Set (ℝ × ℝ) := Set.Icc 0 X ×ˢ Set.Icc 0 T
    have hfg : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2 - p.1) rect :=
      (hs_cont.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_fst
    have hcl : IsClosed (rect ∩ (fun p : ℝ × ℝ ↦ s p.2 - p.1) ⁻¹' Set.Iic 0) :=
      hfg.preimage_isClosed_of_isClosed (isCompact_Icc.prod isCompact_Icc).isClosed isClosed_Iic
    have heq : K = rect ∩ (fun p : ℝ × ℝ ↦ s p.2 - p.1) ⁻¹' Set.Iic 0 := by
      ext ⟨x, t⟩
      simp only [K, rect, mem_ofPred, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, mem_Iic,
        sub_nonpos]
      exact ⟨fun ⟨ht, hxs, hxX⟩ ↦ ⟨⟨⟨(hs_pos t ht).le.trans hxs, hxX⟩, ht⟩, hxs⟩,
        fun ⟨⟨⟨_, hxX⟩, ht⟩, hxs⟩ ↦ ⟨ht, hxs, hxX⟩⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl inter_subset_left
  let ψ : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 + ε * (2 * p.2 + Real.exp (-p.1))
  have hψ_cont : ContinuousOn ψ K :=
    (hw_cont.mono fun p (hp : p ∈ K) ↦ ⟨hp.1, hp.2.1⟩).add
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_snd).add
        (Real.continuous_exp.comp continuous_fst.neg).continuousOn))
  obtain ⟨⟨xs, ts⟩, hmem_s, hmin_s⟩ := hK_comp.exists_isMinOn ⟨(x₀, t₀), ⟨ht₀, hx₀, hx₀_le_X⟩⟩
    hψ_cont
  obtain ⟨hts_Icc, hxs_ge_s, hxs_le_X⟩ : ts ∈ Set.Icc 0 T ∧ s ts ≤ xs ∧ xs ≤ X := hmem_s
  have hψ_le : ψ (xs, ts) ≤ ψ (x₀, t₀) := isMinOn_iff.mp hmin_s (x₀, t₀) ⟨ht₀, hx₀, hx₀_le_X⟩
  have hψ_ge : -ε ≤ ψ (xs, ts) := by
    rcases eq_or_lt_of_le hts_Icc.1 with hts0 | hts_pos
    · rw [← hts0] at hxs_ge_s ⊢
      have hw0 := hw_init xs hxs_ge_s
      dsimp only [ψ]
      nlinarith [Real.exp_pos (-xs)]
    · rcases eq_or_lt_of_le hxs_le_X with hxsX | hxs_lt_X
      · rw [hxsX]
        have hdec := hw_decay ts hts_Icc X hX_gt_R
        have hXR_ge : C / ε + 1 ≤ X - R := by
          have : R + C / ε + 1 ≤ X := le_max_right _ _
          linarith
        have hdiv_le : C / (X - R) ≤ ε := by
          rw [div_le_iff₀ (sub_pos.mpr hX_gt_R)]
          have h1 : C = (C / ε) * ε := (div_mul_cancel₀ C hε.ne').symm
          nlinarith
        have hw_ge : -ε ≤ w X ts := by linarith [(abs_le.mp hdec).1]
        dsimp only [ψ]
        nlinarith [Real.exp_pos (-X)]
      · rcases eq_or_lt_of_le hxs_ge_s with hxs_eq | hxs_gt
        · exfalso
          rw [← hxs_eq] at hmin_s
          have hsX : s ts < X := hs_lt_X ts hts_Icc
          have hmin_x : IsMinOn (fun y ↦ ψ (y, ts)) (Set.Icc (s ts) X) (s ts) :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨hts_Icc, hy⟩
          have hd_exp : HasDerivAt (fun y : ℝ ↦ ε * (2 * ts + Real.exp (-y)))
              (-ε * Real.exp (-s ts)) (s ts) := by
            have h1 := ((hasDerivAt_neg (s ts)).exp.const_add (2 * ts)).const_mul ε
            refine h1.congr_deriv ?_
            ring
          have hd_tot : HasDerivWithinAt (fun y ↦ ψ (y, ts)) (-ε * Real.exp (-s ts))
              (Set.Icc (s ts) X) (s ts) := by
            have h1 := (hw_bc ts ⟨hts_pos, hts_Icc.2⟩ X hsX).add hd_exp.hasDerivWithinAt
            rwa [zero_add] at h1
          have hnn := derivWithin_Icc_left_nonneg_of_isMinOn hsX hmin_x hd_tot
          linarith [mul_pos hε (Real.exp_pos (-s ts))]
        · exfalso
          have hmin_x : IsMinOn (fun y ↦ ψ (y, ts)) (Set.Ioo (s ts) X) xs :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨hts_Icc, hy.1.le, hy.2.le⟩
          have hd_x : ∀ y ∈ Set.Ioo (s ts) X,
              HasDerivAt (fun z ↦ ψ (z, ts)) (wx y ts - ε * Real.exp (-y)) y := by
            intro y hy
            have h1 := (hw_pde ts ⟨hts_pos, hts_Icc.2⟩ y hy.1).1
            have h2 := ((hasDerivAt_neg y).exp.const_add (2 * ts)).const_mul ε
            refine (h1.add h2).congr_deriv ?_
            ring
          have hd_xx : HasDerivAt (fun y ↦ wx y ts - ε * Real.exp (-y))
              (wxx xs ts + ε * Real.exp (-xs)) xs := by
            have h1 := (hw_pde ts ⟨hts_pos, hts_Icc.2⟩ xs hxs_gt).2.1
            have h2 := ((hasDerivAt_neg xs).exp).const_mul ε
            refine (h1.sub h2).congr_deriv ?_
            ring
          have hxx_nn := second_deriv_nonneg_of_isMinOn_Ioo ⟨hxs_gt, hxs_lt_X⟩ hmin_x hd_x hd_xx
          obtain ⟨δ_t, hδ_t, hs_osc⟩ := Metric.continuousWithinAt_iff.mp (hs_cont ts hts_Icc)
            (xs - s ts) (sub_pos.mpr hxs_gt)
          set η_t : ℝ := min (ts / 2) (δ_t / 2)
          have hη_t : 0 < η_t := lt_min (half_pos hts_pos) (half_pos hδ_t)
          have ht_lo : ts - η_t < ts := by linarith
          have hmin_t : IsMinOn (fun τ ↦ ψ (xs, τ)) (Set.Icc (ts - η_t) ts) ts := by
            intro τ hτ
            have hτ_Icc : τ ∈ Set.Icc 0 T :=
              ⟨by linarith [min_le_left (ts / 2) (δ_t / 2), hτ.1], hτ.2.trans hts_Icc.2⟩
            have hd_τ : dist τ ts < δ_t := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
              linarith [min_le_right (ts / 2) (δ_t / 2), hτ.1]
            have hosc := hs_osc hτ_Icc hd_τ
            rw [Real.dist_eq] at hosc
            have hsτ_le : s τ ≤ xs := by linarith [(abs_lt.mp hosc).2]
            exact isMinOn_iff.mp hmin_s (xs, τ) ⟨hτ_Icc, hsτ_le, hxs_lt_X.le⟩
          have hd_t : HasDerivWithinAt (fun τ ↦ ψ (xs, τ)) (wxx xs ts + 2 * ε)
              (Set.Icc (ts - η_t) ts) ts := by
            have h1 := (hw_pde ts ⟨hts_pos, hts_Icc.2⟩ xs hxs_gt).2.2
            have h2 : HasDerivAt (fun τ : ℝ ↦ ε * (2 * τ + Real.exp (-xs))) (2 * ε) ts := by
              have ha := (((hasDerivAt_id' ts).const_mul 2).add_const (Real.exp (-xs))).const_mul ε
              refine ha.congr_deriv ?_
              ring
            exact (h1.add h2).hasDerivWithinAt
          have ht_np := derivWithin_Icc_right_nonpos_of_isMinOn ht_lo hmin_t hd_t
          have hxs_pos : 0 < xs := (hs_pos ts hts_Icc).trans hxs_gt
          have hexp_lt1 : Real.exp (-xs) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hxs_pos)
          nlinarith
  dsimp only [ψ] at hψ_le
  linarith

/-- **Exterior vanishing theorem**: for any `IsHorizonVolterraPair` on `[0, T]` (`0 ≤ T`),
`stefanLayerTemp T s₀ u₀ q s v x t = 0` for all `t ∈ [0, T]` and `x ≥ s t`. In particular,
`stefanLayerTemp T s₀ u₀ q s v (s t) t = 0` for all `t ∈ [0, T]`. -/
theorem stefanLayerTemp_eq_zero_of_ge {T s₀ : ℝ} {u₀ q v s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 ≤ s₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hp : IsHorizonVolterraPair T s₀ u₀ q v s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : ℝ} (hx : s t ≤ x) :
    stefanLayerTemp T s₀ u₀ q s v x t = 0 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_evenSupportExt_le hs₀ hu₀
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq.exists_abs_le_on_Icc hT
  obtain ⟨Mv, hMv_nn, hMv, _⟩ := hp.exists_lipschitz_bounds hT
  have hs_cont := hp.continuousOn_s hT
  have hs_pos : ∀ τ ∈ Set.Icc 0 T, 0 < s τ := fun τ hτ ↦ (hp.2.2.1 τ hτ).2
  obtain ⟨τs, _, hmax_s⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (continuous_abs.comp_continuousOn hs_cont)
  set R : ℝ := max s₀ |s τs|
  have hR_ge_s₀ : s₀ ≤ R := le_max_left s₀ |s τs|
  have hR_ge_s : |s τs| ≤ R := le_max_right s₀ |s τs|
  have hR_nn : 0 ≤ R := hs₀.trans hR_ge_s₀
  let C_dec : ℝ := (2 * s₀ * M₀ + 2 * T * Mq + 2 * T * Mv) / Real.sqrt Real.pi
  have hC_nn : 0 ≤ C_dec := by positivity
  have hs_bdd : ∀ a ∈ Set.Icc 0 T, |s a| ≤ |s τs| := fun a ha ↦ isMaxOn_iff.mp hmax_s a ha
  have hns_bdd : ∀ a ∈ Set.Icc 0 T, |-s a| ≤ |s τs| := by
    intro a ha
    rw [abs_neg]
    exact hs_bdd a ha
  have hdecay : ∀ τ ∈ Set.Icc 0 T, ∀ y > R,
      |stefanLayerTemp T s₀ u₀ q s v y τ| ≤ C_dec / (y - R) := by
    intro τ _ y hy
    have hsub_pos : 0 < y - R := sub_pos.mpr hy
    have hy_s₀ : s₀ < y := hR_ge_s₀.trans_lt hy
    have hy_0 : 0 < y := hR_nn.trans_lt hy
    have hy_s : |s τs| < y := hR_ge_s.trans_lt hy
    have hb_init : |initPotential s₀ u₀ y τ| ≤
        (2 * s₀ * M₀ / Real.sqrt Real.pi) / (y - R) :=
      (abs_initPotential_le_div_sub hs₀ hu₀ hbc hM₀ hy_s₀ τ).trans
        (div_le_div_of_nonneg_left (by positivity) hsub_pos (by linarith))
    have hb_0 : |curvePotential T (fun _ ↦ 0) q y τ| ≤
        (T * Mq / Real.sqrt Real.pi) / (y - R) :=
      (abs_curvePotential_le_div_sub hT (Γ := 0) (fun _ _ ↦ by simp) hMq hy_0 τ).trans
        (div_le_div_of_nonneg_left (by positivity) hsub_pos (by linarith))
    have hb_s : |curvePotential T s v y τ| ≤ (T * Mv / Real.sqrt Real.pi) / (y - R) :=
      (abs_curvePotential_le_div_sub hT (Γ := |s τs|) hs_bdd hMv hy_s τ).trans
        (div_le_div_of_nonneg_left (by positivity) hsub_pos (by linarith))
    have hb_ns : |curvePotential T (fun a ↦ -s a) v y τ| ≤
        (T * Mv / Real.sqrt Real.pi) / (y - R) :=
      (abs_curvePotential_le_div_sub hT (Γ := |s τs|) hns_bdd hMv hy_s τ).trans
        (div_le_div_of_nonneg_left (by positivity) hsub_pos (by linarith))
    rw [stefanLayerTemp_def]
    have ht1 := abs_add_le
      (initPotential s₀ u₀ y τ + 2 * curvePotential T (fun _ ↦ 0) q y τ + curvePotential T s v y τ)
      (curvePotential T (fun a ↦ -s a) v y τ)
    have ht2 := abs_add_le
      (initPotential s₀ u₀ y τ + 2 * curvePotential T (fun _ ↦ 0) q y τ)
      (curvePotential T s v y τ)
    have ht3 : |initPotential s₀ u₀ y τ + 2 * curvePotential T (fun _ ↦ 0) q y τ| ≤
        |initPotential s₀ u₀ y τ| + 2 * |curvePotential T (fun _ ↦ 0) q y τ| := by
      have h := abs_add_le (initPotential s₀ u₀ y τ) (2 * curvePotential T (fun _ ↦ 0) q y τ)
      rwa [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    have hsum_eq : (2 * s₀ * M₀ / Real.sqrt Real.pi) / (y - R) +
        2 * ((T * Mq / Real.sqrt Real.pi) / (y - R)) +
        (T * Mv / Real.sqrt Real.pi) / (y - R) +
        (T * Mv / Real.sqrt Real.pi) / (y - R) = C_dec / (y - R) := by
      dsimp only [C_dec]
      ring
    linarith
  have hpde : ∀ τ ∈ Set.Ioc 0 T, ∀ y > s τ,
      HasDerivAt (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z τ)
        (stefanLayerTempX T s₀ u₀ q s v y τ) y ∧
      HasDerivAt (fun z ↦ stefanLayerTempX T s₀ u₀ q s v z τ)
        (stefanLayerTempXX T s₀ u₀ q s v y τ) y ∧
      HasDerivAt (fun u ↦ stefanLayerTemp T s₀ u₀ q s v y u)
        (stefanLayerTempXX T s₀ u₀ q s v y τ) τ := by
    intro τ hτ y hy
    have hsτ : 0 < s τ := hs_pos τ ⟨hτ.1.le, hτ.2⟩
    exact (offCurve_c21_stefanLayerTemp hs₀ hu₀ hbc hq hp hτ
      (hsτ.trans hy).ne' hy.ne' (by linarith)).2
  have hbc_ext : ∀ τ ∈ Set.Ioc 0 T, ∀ X > s τ,
      HasDerivWithinAt (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z τ) 0 (Set.Icc (s τ) X) (s τ) := by
    intro τ hτ X hX
    have hu_cont_slice : ContinuousOn (fun z ↦ stefanLayerTemp T s₀ u₀ q s v z τ)
        (Set.Icc (s τ) X) :=
      ((continuousOn_stefanLayerTemp hT hs₀ hu₀ hbc hq hp).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ hτ.2).congr fun _ _ ↦ rfl
    have hlim_gt := (tendsto_stefanLayerTempX_interface hs₀ hu₀ hbc hq hp hτ).2
    have hmap_gt : Tendsto (fun z : ℝ ↦ (z, τ)) (𝓝[>] (s τ))
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ s p.2 < p.1}] (s τ, τ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id'.prodMk continuous_const).tendsto (s τ)).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hz ↦ ⟨⟨hτ.1.le, hτ.2⟩, hz⟩⟩
    have hslice_lim : Tendsto (fun z ↦ stefanLayerTempX T s₀ u₀ q s v z τ) (𝓝[>] (s τ)) (𝓝 0) :=
      (hlim_gt.comp hmap_gt).congr fun _ ↦ rfl
    exact hasDerivWithinAt_Icc_left_of_tendsto_deriv hX hu_cont_slice
      (fun z hz ↦ (hpde τ hτ z hz.1).1) hslice_lim
  have hu_cont_ext : ContinuousOn (Function.uncurry (stefanLayerTemp T s₀ u₀ q s v))
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ s p.2 ≤ p.1} :=
    (continuousOn_stefanLayerTemp hT hs₀ hu₀ hbc hq hp).mono
      fun p (hp' : p.2 ∈ Set.Icc 0 T ∧ s p.2 ≤ p.1) ↦ hp'.1.2
  have hu_init0 : ∀ y ≥ s 0, stefanLayerTemp T s₀ u₀ q s v y 0 = 0 := by
    rw [hp.s_zero hT]
    exact (stefanLayerTemp_zero hT hbc).2
  have hneg_decay : ∀ τ ∈ Set.Icc 0 T, ∀ y > R,
      |-stefanLayerTemp T s₀ u₀ q s v y τ| ≤ C_dec / (y - R) := by
    intro τ hτ y hy
    rw [abs_neg]
    exact hdecay τ hτ y hy
  have hge0 := exterior_nonneg_of_homogeneous_neumann hT hC_nn hs_cont hs_pos hu_cont_ext
    (fun y hy ↦ (hu_init0 y hy).ge) hdecay hpde hbc_ext ht hx
  have hle0 : 0 ≤ -stefanLayerTemp T s₀ u₀ q s v x t :=
    exterior_nonneg_of_homogeneous_neumann (w := fun a b ↦ -stefanLayerTemp T s₀ u₀ q s v a b)
      (wx := fun a b ↦ -stefanLayerTempX T s₀ u₀ q s v a b)
      (wxx := fun a b ↦ -stefanLayerTempXX T s₀ u₀ q s v a b)
      hT hC_nn hs_cont hs_pos (hu_cont_ext.neg.congr fun _ _ ↦ rfl)
      (fun y hy ↦ by simp [hu_init0 y hy]) hneg_decay
      (fun τ hτ y hy ↦ ⟨(hpde τ hτ y hy).1.neg.congr_of_eventuallyEq (Eventually.of_forall
          fun _ ↦ rfl),
        (hpde τ hτ y hy).2.1.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
        (hpde τ hτ y hy).2.2.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩)
      (fun τ hτ X hX ↦ ((hbc_ext τ hτ X hX).neg.congr_deriv neg_zero).congr (fun _ _ ↦ rfl) rfl)
      ht hx
  linarith

end PaperLib.PDE

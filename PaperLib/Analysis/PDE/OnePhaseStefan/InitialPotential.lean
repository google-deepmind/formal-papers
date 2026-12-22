/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Even Compactly Supported Initial Heat Potential for the One-Phase Stefan Problem

Even reflection across `x = 0` with compact support on `[-s₀, s₀]` for `C¹([0, s₀])` initial
profiles `u₀` vanishing at `s₀`, and the resulting Cauchy heat potential `initPotential`
(under standard Lean axioms):

1. **Even compactly supported extension** (`evenSupportExt`): global continuity from
   `u₀(s₀) = 0`, evenness, nonnegativity, and uniform boundedness.
2. **Initial heat potential and derivatives** (`initPotential`, `initPotentialX`,
   `initPotentialXX`): global joint continuity on `ℝ × ℝ` via `TauCeti.heatCauchyPotential`,
   compact-interval integral formula for `t > 0`, homogeneous Neumann symmetry at `x = 0`,
   spatial decay uniform in `t ∈ ℝ`, and the `C^{2,1}` heat equation on `ℝ × (0, ∞)`.
3. **`C¹([0, s₀])` gradient representation and parabolic front trace**: integration-by-parts
   identity `initPotentialX_eq_integral_derivWithin`, uniform `4 G` front-gradient bound,
   `O(t^(-1/2))` spatial Lipschitz estimate, and parabolic front limit
   `2 * initPotentialX s₀ u₀ (s t) t → derivWithin u₀ (Icc 0 s₀) s₀` as `t → 0⁺`.

## Main declarations

- `PaperLib.PDE.evenSupportExt`,
  `PaperLib.PDE.continuous_evenSupportExt`.
- `PaperLib.PDE.initPotential`,
  `PaperLib.PDE.initPotentialX`,
  `PaperLib.PDE.initPotentialXX`.
- `PaperLib.PDE.continuous_initPotential`,
  `PaperLib.PDE.abs_initPotential_le_div_sub`,
  `PaperLib.PDE.hasDerivAt_initPotential_pos`.
- `PaperLib.PDE.initPotentialX_eq_integral_derivWithin`,
  `PaperLib.PDE.abs_two_mul_initPotentialX_sub_le`,
  `PaperLib.PDE.tendsto_two_mul_initPotentialX_at_zero`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology Convolution

/-! ### 1. Even Compactly Supported Extension of Initial Data -/

/-- Even extension of `u₀ : ℝ → ℝ` from `[0, s₀]` to `[-s₀, s₀]`, extended by `0` outside
`[-s₀, s₀]`. -/
noncomputable def evenSupportExt (s₀ : ℝ) (u₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if |y| ≤ s₀ then u₀ |y| else 0

/-- Definitional unfolding of `evenSupportExt`. -/
theorem evenSupportExt_def (s₀ : ℝ) (u₀ : ℝ → ℝ) (y : ℝ) :
    evenSupportExt s₀ u₀ y = if |y| ≤ s₀ then u₀ |y| else 0 := by rfl

/-- Spatial evenness `evenSupportExt s₀ u₀ (-y) = evenSupportExt s₀ u₀ y`. -/
@[simp]
theorem evenSupportExt_neg (s₀ : ℝ) (u₀ : ℝ → ℝ) (y : ℝ) :
    evenSupportExt s₀ u₀ (-y) = evenSupportExt s₀ u₀ y := by
  simp [evenSupportExt_def]

/-- Agreement with `u₀` on `[0, s₀]`. -/
theorem evenSupportExt_of_mem_Icc {s₀ : ℝ} (u₀ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 s₀) :
    evenSupportExt s₀ u₀ y = u₀ y := by
  rw [evenSupportExt_def, abs_of_nonneg hy.1]
  simp only [hy.2, ↓reduceIte]

/-- Vanishing strictly outside `[-s₀, s₀]`. -/
theorem evenSupportExt_of_lt_abs {s₀ : ℝ} (u₀ : ℝ → ℝ) {y : ℝ} (hy : s₀ < |y|) :
    evenSupportExt s₀ u₀ y = 0 := by
  simp only [evenSupportExt_def, not_le.mpr hy, ↓reduceIte]

/-- Vanishing for `s₀ ≤ |y|` whenever `u₀ s₀ = 0`. -/
theorem evenSupportExt_of_s₀_le {s₀ : ℝ} {u₀ : ℝ → ℝ} (hbc : u₀ s₀ = 0)
    {y : ℝ} (hy : s₀ ≤ |y|) :
    evenSupportExt s₀ u₀ y = 0 := by
  rcases eq_or_lt_of_le hy with heq | hlt
  · rw [evenSupportExt_def, ← heq]
    simp only [le_rfl, ↓reduceIte, hbc]
  · exact evenSupportExt_of_lt_abs u₀ hlt

/-- Global nonnegativity of `evenSupportExt` when `u₀ ≥ 0` on `[0, s₀]`. -/
theorem evenSupportExt_nonneg {s₀ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (y : ℝ) :
    0 ≤ evenSupportExt s₀ u₀ y := by
  rw [evenSupportExt_def]
  split_ifs with hy
  · exact hu₀ |y| ⟨abs_nonneg y, hy⟩
  · exact le_rfl

/-- Global continuity of `evenSupportExt s₀ u₀` on `ℝ` when `0 ≤ s₀`, `u₀` is continuous on
`[0, s₀]`, and `u₀ s₀ = 0`. -/
theorem continuous_evenSupportExt {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) :
    Continuous (evenSupportExt s₀ u₀) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases lt_trichotomy |y₀| s₀ with hlt | heq | hgt
  · have hopen : {y : ℝ | |y| < s₀} ∈ 𝓝 y₀ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hcomp : ContinuousOn (fun y : ℝ ↦ u₀ |y|) {y : ℝ | |y| ≤ s₀} :=
      hu₀.comp continuous_abs.continuousOn fun y hy ↦ ⟨abs_nonneg y, hy⟩
    have hc_at : ContinuousAt (fun y : ℝ ↦ u₀ |y|) y₀ :=
      (hcomp y₀ hlt.le).continuousAt
        (Filter.mem_of_superset hopen fun y (hy : |y| < s₀) ↦ (hy.le : |y| ≤ s₀))
    refine hc_at.congr ?_
    filter_upwards [hopen] with y (hy : |y| < s₀)
    simp only [evenSupportExt_def, hy.le, ↓reduceIte]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hc_s₀ : ContinuousWithinAt u₀ (Set.Icc 0 s₀) s₀ := hu₀ s₀ ⟨hs₀, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hc_s₀
    obtain ⟨δ, hδ, hδ_u⟩ := hc_s₀ ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hy₀_zero : evenSupportExt s₀ u₀ y₀ = 0 :=
      evenSupportExt_of_s₀_le hbc heq.symm.le
    rw [hy₀_zero, Real.dist_eq, sub_zero]
    by_cases hle : |y| ≤ s₀
    · simp only [evenSupportExt_def, hle, ↓reduceIte]
      have hdist_abs : dist |y| s₀ < δ := by
        rw [Real.dist_eq, ← heq]
        exact (abs_abs_sub_abs_le_abs_sub y y₀).trans_lt (by rwa [Real.dist_eq] at hy)
      have hval := hδ_u ⟨abs_nonneg y, hle⟩ hdist_abs
      rwa [hbc, Real.dist_eq, sub_zero] at hval
    · simp only [evenSupportExt_def, hle, ↓reduceIte, abs_zero]
      exact hε
  · have hopen : {y : ℝ | s₀ < |y|} ∈ 𝓝 y₀ :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y₀).congr ?_
    filter_upwards [hopen] with y (hy : s₀ < |y|)
    exact (evenSupportExt_of_lt_abs u₀ hy).symm

/-- Global uniform bound on `|evenSupportExt s₀ u₀|` from continuity on `[0, s₀]`. -/
theorem exists_abs_evenSupportExt_le {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y : ℝ, |evenSupportExt s₀ u₀ y| ≤ M₀ := by
  obtain ⟨ymax, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀⟩ (continuous_abs.comp_continuousOn hu₀)
  refine ⟨|u₀ ymax|, abs_nonneg _, fun y ↦ ?_⟩
  rw [evenSupportExt_def]
  split_ifs with hy
  · exact isMaxOn_iff.mp hmax |y| ⟨abs_nonneg y, hy⟩
  · simp

/-! ### 2. Initial Heat Potential, Continuity, Decay, and Positive-Time Heat Equation -/

private theorem continuous_causalHeatKernel_left (t : ℝ) :
    Continuous (fun y ↦ causalHeatKernel y t) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_causalHeatKernel_x y t).continuousAt

private theorem continuous_causalHeatKernelX_left (t : ℝ) :
    Continuous (fun y ↦ causalHeatKernelX y t) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_causalHeatKernelX_x y t).continuousAt

private theorem continuous_causalHeatKernelXX_left (t : ℝ) :
    Continuous (fun y ↦ causalHeatKernelXX y t) := by
  by_cases ht : 0 < t
  · have hfn : (fun y ↦ causalHeatKernelXX y t) =
        fun y ↦ (y ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * causalHeatKernel y t :=
      funext fun y ↦ causalHeatKernelXX_of_pos y ht
    rw [hfn]
    exact (((continuous_pow 2).div_const _).sub continuous_const).mul
      (continuous_causalHeatKernel_left t)
  · have hfn : (fun y ↦ causalHeatKernelXX y t) = fun _ ↦ 0 :=
      funext fun y ↦ causalHeatKernelXX_of_nonpos y (not_lt.mp ht)
    rw [hfn]
    exact continuous_const

/-- Cauchy heat potential of `evenSupportExt s₀ u₀` evaluated at space `x` and time `t`. -/
noncomputable def initPotential (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential (evenSupportExt s₀ u₀) t x

/-- Definitional unfolding of `initPotential`. -/
theorem initPotential_def (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotential s₀ u₀ x t = TauCeti.heatCauchyPotential (evenSupportExt s₀ u₀) t x := by rfl

/-- For `t ≤ 0`, `initPotential s₀ u₀ x t` equals `evenSupportExt s₀ u₀ x`. -/
theorem initPotential_of_nonpos (s₀ : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    initPotential s₀ u₀ x t = evenSupportExt s₀ u₀ x :=
  TauCeti.heatCauchyPotential_of_nonpos (evenSupportExt s₀ u₀) ht x

/-- Initial trace `initPotential s₀ u₀ x 0 = u₀ x` on `[0, s₀]`. -/
theorem initPotential_zero_of_mem_Icc {s₀ : ℝ} (u₀ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 s₀) :
    initPotential s₀ u₀ x 0 = u₀ x := by
  rw [initPotential_of_nonpos s₀ u₀ x le_rfl, evenSupportExt_of_mem_Icc u₀ hx]

/-- Exterior initial trace `initPotential s₀ u₀ x 0 = 0` for `x ≥ s₀` when `u₀ s₀ = 0`. -/
theorem initPotential_zero_of_ge {s₀ : ℝ} {u₀ : ℝ → ℝ} (hbc : u₀ s₀ = 0)
    {x : ℝ} (hx : s₀ ≤ x) :
    initPotential s₀ u₀ x 0 = 0 := by
  rw [initPotential_of_nonpos s₀ u₀ x le_rfl]
  exact evenSupportExt_of_s₀_le hbc (hx.trans (le_abs_self x))

/-- Spatial evenness `initPotential s₀ u₀ (-x) t = initPotential s₀ u₀ x t`. -/
@[simp]
theorem initPotential_neg (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotential s₀ u₀ (-x) t = initPotential s₀ u₀ x t := by
  rw [initPotential_def, initPotential_def, TauCeti.heatCauchyPotential_def,
    TauCeti.heatCauchyPotential_def]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hk : TauCeti.heatKernel 1 (-y) = TauCeti.heatKernel 1 y := by
    rw [← causalHeatKernel_eq_heatKernel (-y) one_pos,
      ← causalHeatKernel_eq_heatKernel y one_pos, causalHeatKernel_neg]
  have hg : evenSupportExt s₀ u₀ (-x - Real.sqrt t * (-y)) =
      evenSupportExt s₀ u₀ (x - Real.sqrt t * y) := by
    have harg : -x - Real.sqrt t * (-y) = -(x - Real.sqrt t * y) := by ring
    rw [harg, evenSupportExt_neg]
  simp only [smul_eq_mul]
  rw [hk, hg]

/-- Joint continuity of `(x, t) ↦ initPotential s₀ u₀ x t` on all of `ℝ × ℝ`. -/
theorem continuous_initPotential {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) :
    Continuous (fun p : ℝ × ℝ ↦ initPotential s₀ u₀ p.1 p.2) := by
  obtain ⟨M₀, _, hM₀⟩ := exists_abs_evenSupportExt_le hs₀ hu₀
  have hc := TauCeti.continuous_heatCauchyPotential (continuous_evenSupportExt hs₀ hu₀ hbc)
    (M := M₀) fun y ↦ by
      rw [Real.norm_eq_abs]
      exact hM₀ y
  exact hc.comp (continuous_snd.prodMk continuous_fst)

/-- Global nonnegativity of `initPotential` when `u₀ ≥ 0` on `[0, s₀]`. -/
theorem initPotential_nonneg {s₀ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (x t : ℝ) :
    0 ≤ initPotential s₀ u₀ x t := by
  rw [initPotential_def, TauCeti.heatCauchyPotential_def]
  refine integral_nonneg fun y ↦ ?_
  simp only [smul_eq_mul]
  exact mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (evenSupportExt_nonneg hu₀_nn _)

/-- Compact-interval representation of `initPotential s₀ u₀ x t` for `0 < t`. -/
theorem initPotential_eq_intervalIntegral {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    initPotential s₀ u₀ x t =
      ∫ z in (-s₀)..s₀, causalHeatKernel (x - z) t * evenSupportExt s₀ u₀ z := by
  rw [initPotential_def, TauCeti.heatCauchyPotential_eq_convolution _ ht x,
    MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel t y * evenSupportExt s₀ u₀ (x - y))
    volume x]
  have hcongr : (fun z : ℝ ↦ TauCeti.heatKernel t (x - z) * evenSupportExt s₀ u₀ (x - (x - z))) =
      fun z : ℝ ↦ causalHeatKernel (x - z) t * evenSupportExt s₀ u₀ z := by
    ext z
    rw [sub_sub_cancel, causalHeatKernel_eq_heatKernel (x - z) ht]
  rw [hcongr]
  let h : ℝ → ℝ := fun z ↦ causalHeatKernel (x - z) t * evenSupportExt s₀ u₀ z
  obtain ⟨M₀, _, hM₀⟩ := exists_abs_evenSupportExt_le hs₀ hu₀
  have hh_int : Integrable h := by
    have hK_int : Integrable (fun z : ℝ ↦ causalHeatKernel (x - z) t * M₀) :=
      ((integrable_causalHeatKernel ht).comp_sub_left x).mul_const M₀
    refine hK_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hcK : Continuous (fun z : ℝ ↦ causalHeatKernel (x - z) t) :=
        (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
      exact (hcK.mul (continuous_evenSupportExt hs₀ hu₀ hbc)).aestronglyMeasurable
    · dsimp only [h]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos (x - z) ht)]
      exact mul_le_mul_of_nonneg_left (hM₀ z) (causalHeatKernel_pos (x - z) ht).le
  have hsplit1 : (∫ z : ℝ, h z) =
      (∫ z in Set.Iic (-s₀), h z) + ∫ z in Set.Ioi (-s₀), h z := by
    rw [← integral_add_compl measurableSet_Iic hh_int, Set.compl_Iic]
  have hsplit2 : (∫ z in Set.Ioi (-s₀), h z) =
      (∫ z in Set.Ioc (-s₀) s₀, h z) + ∫ z in Set.Ioi s₀, h z := by
    have hunion : Set.Ioc (-s₀) s₀ ∪ Set.Ioi s₀ = Set.Ioi (-s₀) :=
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)
    have hdisj : Disjoint (Set.Ioc (-s₀) s₀) (Set.Ioi s₀) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2
    have hsum := setIntegral_union hdisj measurableSet_Ioi hh_int.integrableOn hh_int.integrableOn
    rwa [hunion] at hsum
  have hzero_left : ∫ z in Set.Iic (-s₀), h z = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have habs : s₀ < |z| := by
      have hz_lt : z < -s₀ := hz
      have hz_neg : z < 0 := by linarith
      rw [abs_of_neg hz_neg]
      linarith
    simp [h, evenSupportExt_of_lt_abs u₀ habs]
  have hzero_right : ∫ z in Set.Ioi s₀, h z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have habs : s₀ < |z| := lt_of_lt_of_le hz (le_abs_self z)
    simp [h, evenSupportExt_of_lt_abs u₀ habs]
  rw [hsplit1, hsplit2, hzero_left, hzero_right, zero_add, add_zero,
    ← intervalIntegral.integral_of_le (by linarith : -s₀ ≤ s₀)]


/-- Spatial decay bound uniform over all times `t ∈ ℝ`: for `x > s₀`,
`|initPotential s₀ u₀ x t| ≤ (2 * s₀ * M₀ / √π) / (x - s₀)`. -/
theorem abs_initPotential_le_div_sub {s₀ M₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hM₀ : ∀ y : ℝ, |evenSupportExt s₀ u₀ y| ≤ M₀)
    {x : ℝ} (hx : s₀ < x) (t : ℝ) :
    |initPotential s₀ u₀ x t| ≤ (2 * s₀ * M₀ / Real.sqrt Real.pi) / (x - s₀) := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  by_cases ht : 0 < t
  · rw [initPotential_eq_intervalIntegral hs₀ hu₀ hbc x ht, ← Real.norm_eq_abs]
    have hsub_pos : 0 < x - s₀ := sub_pos.mpr hx
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -s₀) (b := s₀)
      (C := (Real.sqrt Real.pi * (x - s₀))⁻¹ * M₀)
      (f := fun z ↦ causalHeatKernel (x - z) t * evenSupportExt s₀ u₀ z) fun z hz ↦ by
        rw [Set.uIoc_of_le (by linarith : -s₀ ≤ s₀)] at hz
        have hxz_ge : x - s₀ ≤ x - z := by linarith [hz.2]
        have hxz_pos : 0 < x - z := hsub_pos.trans_le hxz_ge
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos (x - z) ht)]
        have hk_le : causalHeatKernel (x - z) t ≤ (Real.sqrt Real.pi * (x - s₀))⁻¹ := by
          refine (causalHeatKernel_le_inv_abs_mul hxz_pos.ne' t).trans ?_
          rw [abs_of_pos hxz_pos]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left hxz_ge (Real.sqrt_nonneg _))
        exact mul_le_mul hk_le (hM₀ z) (abs_nonneg _) (by positivity)
    calc
      ‖∫ z in (-s₀)..s₀, causalHeatKernel (x - z) t * evenSupportExt s₀ u₀ z‖
          ≤ (Real.sqrt Real.pi * (x - s₀))⁻¹ * M₀ * |s₀ - -s₀| := h1
      _ = (2 * s₀ * M₀ / Real.sqrt Real.pi) / (x - s₀) := by
        rw [show s₀ - -s₀ = 2 * s₀ by ring, abs_of_nonneg (by positivity)]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsub_pos.ne']
  · rw [initPotential_of_nonpos s₀ u₀ x (not_lt.mp ht),
      evenSupportExt_of_lt_abs u₀ (hx.trans_le (le_abs_self x)), abs_zero]
    have _hsub_pos : 0 < x - s₀ := sub_pos.mpr hx
    positivity

/-- First spatial derivative of `initPotential` for `0 < t`, expressed on `[-s₀, s₀]`. -/
noncomputable def initPotentialX (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ z in (-s₀)..s₀, causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z

/-- Definitional unfolding of `initPotentialX`. -/
theorem initPotentialX_def (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotentialX s₀ u₀ x t =
      ∫ z in (-s₀)..s₀, causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z := by rfl

/-- Second spatial (and temporal) derivative of `initPotential` for `0 < t`. -/
noncomputable def initPotentialXX (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ z in (-s₀)..s₀, causalHeatKernelXX (x - z) t * evenSupportExt s₀ u₀ z

/-- Definitional unfolding of `initPotentialXX`. -/
theorem initPotentialXX_def (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotentialXX s₀ u₀ x t =
      ∫ z in (-s₀)..s₀, causalHeatKernelXX (x - z) t * evenSupportExt s₀ u₀ z := by rfl

/-- Spatial oddness `initPotentialX s₀ u₀ (-x) t = -initPotentialX s₀ u₀ x t`. -/
@[simp]
theorem initPotentialX_neg (s₀ : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    initPotentialX s₀ u₀ (-x) t = -initPotentialX s₀ u₀ x t := by
  rw [initPotentialX_def, initPotentialX_def, ← intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_neg
    (f := fun z ↦ -(causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z)) (a := -s₀) (b := s₀)
  simp only [neg_neg] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  have harg : -x - z = -(x - (-z)) := by ring
  rw [harg, causalHeatKernelX_neg, evenSupportExt_neg]
  ring

/-- Homogeneous Neumann condition `initPotentialX s₀ u₀ 0 t = 0` at `x = 0` for all `t ∈ ℝ`. -/
@[simp]
theorem initPotentialX_zero_left (s₀ : ℝ) (u₀ : ℝ → ℝ) (t : ℝ) :
    initPotentialX s₀ u₀ 0 t = 0 := by
  have h := initPotentialX_neg s₀ u₀ 0 t
  rw [neg_zero] at h
  linarith

/-- Joint continuity of `initPotentialX` and `initPotentialXX` at every `(x₀, t₀)` with
`0 < t₀`. -/
theorem continuousAt_initPotential_derivs_pos {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) (x₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ initPotentialX s₀ u₀ p.1 p.2) (x₀, t₀) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ initPotentialXX s₀ u₀ p.1 p.2) (x₀, t₀) := by
  obtain ⟨M₀, _hM₀_nn, hM₀⟩ := exists_abs_evenSupportExt_le hs₀ hu₀
  have hge_cont := continuous_evenSupportExt hs₀ hu₀ hbc
  have hnhds : {p : ℝ × ℝ | |p.1 - x₀| < 1 ∧ t₀ / 2 < p.2} ∈ 𝓝 (x₀, t₀) :=
    Filter.inter_mem
      ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).mem_nhds (by simp))
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self ht₀))
  let C₁ : ℝ := ((|x₀| + 1 + s₀) / (2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2))) * M₀
  let C₂ : ℝ := (1 / (2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2))) * M₀
  have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ initPotentialX s₀ u₀ p.1 p.2) (x₀, t₀) := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₁) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hnhds] with p _
      have hcK : Continuous (fun z : ℝ ↦ causalHeatKernelX (p.1 - z) p.2) :=
        (continuous_causalHeatKernelX_left p.2).comp (continuous_const.sub continuous_id)
      exact (hcK.mul hge_cont).aestronglyMeasurable
    · filter_upwards [hnhds] with p hp
      refine ae_of_all _ fun z hz ↦ ?_
      rw [Set.uIoc_of_le (by linarith : -s₀ ≤ s₀)] at hz
      have hp2_pos : 0 < p.2 := (half_pos ht₀).trans hp.2
      rw [Real.norm_eq_abs, abs_mul, abs_causalHeatKernelX_eq (p.1 - z) hp2_pos]
      have hexp : Real.exp (-(p.1 - z) ^ 2 / (4 * p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      have hxz : |p.1 - z| ≤ |x₀| + 1 + s₀ := by
        have h1 : |p.1 - z| ≤ |p.1 - x₀| + |x₀| + |z| := by
          have ha := abs_add_le (p.1 - x₀) (x₀ - z)
          have hb := abs_sub x₀ z
          rw [sub_add_sub_cancel] at ha
          linarith
        have hz_abs : |z| ≤ s₀ := abs_le.mpr ⟨hz.1.le, hz.2⟩
        linarith [hp.1]
      have hden : 2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2) ≤
          4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2 := by
        have hs_le : Real.sqrt (t₀ / 2) ≤ Real.sqrt p.2 := Real.sqrt_le_sqrt hp.2.le
        have h4_le : 2 * Real.sqrt Real.pi * (t₀ / 2) ≤ 4 * Real.sqrt Real.pi * p.2 := by
          nlinarith [Real.sqrt_pos.mpr Real.pi_pos, hp.2]
        exact mul_le_mul h4_le hs_le (by positivity) (by positivity)
      have hk_le : (|p.1 - z| / (4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2)) *
          Real.exp (-(p.1 - z) ^ 2 / (4 * p.2)) ≤
          (|x₀| + 1 + s₀) / (2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2)) := by
        calc
          (|p.1 - z| / (4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2)) *
              Real.exp (-(p.1 - z) ^ 2 / (4 * p.2))
              ≤ |p.1 - z| / (4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2) :=
            mul_le_of_le_one_right (by positivity) hexp
          _ ≤ (|x₀| + 1 + s₀) / (4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2) :=
            div_le_div_of_nonneg_right hxz (by positivity)
          _ ≤ (|x₀| + 1 + s₀) / (2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      exact mul_le_mul hk_le (hM₀ z) (abs_nonneg _) (by positivity)
    · refine ae_of_all _ fun z _ ↦ ?_
      have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - z, p.2)) (x₀, t₀) :=
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousAt
      have hf0 : ContinuousAt (fun q : ℝ × ℝ ↦ causalHeatKernelX q.1 q.2) (x₀ - z, t₀) :=
        (continuousAt_causalHeatKernel_of_pos (x₀ - z) ht₀).2.1
      exact (hf0.comp_of_eq hshift rfl).mul continuousAt_const
  have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ initPotentialXX s₀ u₀ p.1 p.2) (x₀, t₀) := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₂) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hnhds] with p _
      have hcK : Continuous (fun z : ℝ ↦ causalHeatKernelXX (p.1 - z) p.2) :=
        (continuous_causalHeatKernelXX_left p.2).comp (continuous_const.sub continuous_id)
      exact (hcK.mul hge_cont).aestronglyMeasurable
    · filter_upwards [hnhds] with p hp
      refine ae_of_all _ fun z _ ↦ ?_
      have hp2_pos : 0 < p.2 := (half_pos ht₀).trans hp.2
      rw [Real.norm_eq_abs, abs_mul]
      have hden : 2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2) ≤
          2 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2 := by
        have hs_le : Real.sqrt (t₀ / 2) ≤ Real.sqrt p.2 := Real.sqrt_le_sqrt hp.2.le
        have h2_le : 2 * Real.sqrt Real.pi * (t₀ / 2) ≤ 2 * Real.sqrt Real.pi * p.2 :=
          mul_le_mul_of_nonneg_left hp.2.le (by positivity)
        exact mul_le_mul h2_le hs_le (by positivity) (by positivity)
      have hk_le : |causalHeatKernelXX (p.1 - z) p.2| ≤
          1 / (2 * Real.sqrt Real.pi * (t₀ / 2) * Real.sqrt (t₀ / 2)) :=
        (abs_causalHeatKernelXX_le (p.1 - z) hp2_pos).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
      exact mul_le_mul hk_le (hM₀ z) (abs_nonneg _) (by positivity)
    · refine ae_of_all _ fun z _ ↦ ?_
      have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - z, p.2)) (x₀, t₀) :=
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousAt
      have hf0 : ContinuousAt (fun q : ℝ × ℝ ↦ causalHeatKernelXX q.1 q.2) (x₀ - z, t₀) :=
        (continuousAt_causalHeatKernel_of_pos (x₀ - z) ht₀).2.2
      exact (hf0.comp_of_eq hshift rfl).mul continuousAt_const
  exact ⟨hc1, hc2⟩

/-- Classical `C^{2,1}` derivatives and heat equation `∂_t U₀ = ∂_{xx} U₀` at every `(x, t)` with
`0 < t`. -/
theorem hasDerivAt_initPotential_pos {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 ≤ s₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y ↦ initPotential s₀ u₀ y t) (initPotentialX s₀ u₀ x t) x ∧
      HasDerivAt (fun y ↦ initPotentialX s₀ u₀ y t) (initPotentialXX s₀ u₀ x t) x ∧
      HasDerivAt (fun τ ↦ initPotential s₀ u₀ x τ) (initPotentialXX s₀ u₀ x t) t := by
  obtain ⟨M₀, _, hM₀⟩ := exists_abs_evenSupportExt_le hs₀ hu₀
  have hge_cont := continuous_evenSupportExt hs₀ hu₀ hbc
  have hfun_x : (fun y ↦ initPotential s₀ u₀ y t) =
      fun y ↦ ∫ z in (-s₀)..s₀, causalHeatKernel (y - z) t * evenSupportExt s₀ u₀ z :=
    funext fun y ↦ initPotential_eq_intervalIntegral hs₀ hu₀ hbc y ht
  have hx1 : HasDerivAt (fun y ↦ initPotential s₀ u₀ y t) (initPotentialX s₀ u₀ x t) x := by
    rw [hfun_x, initPotentialX_def]
    let B₁ : ℝ := ((|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t)) * M₀
    have hs_mem : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
    have hcF : ∀ y : ℝ, Continuous (fun z : ℝ ↦ causalHeatKernel (y - z) t *
        evenSupportExt s₀ u₀ z) := fun y ↦
      ((continuous_causalHeatKernel_left t).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    have hcF' : Continuous (fun z : ℝ ↦ causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z) :=
      ((continuous_causalHeatKernelX_left t).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z ↦ causalHeatKernel (y - z) t * evenSupportExt s₀ u₀ z)
      (F' := fun y z ↦ causalHeatKernelX (y - z) t * evenSupportExt s₀ u₀ z)
      (bound := fun _ ↦ B₁)
      hs_mem (Eventually.of_forall fun y ↦ (hcF y).aestronglyMeasurable)
      ((hcF x).intervalIntegrable (-s₀) s₀) hcF'.aestronglyMeasurable
      (ae_of_all _ fun z hz y hy ↦ by
        rw [Set.uIoc_of_le (by linarith : -s₀ ≤ s₀)] at hz
        rw [Metric.mem_ball, Real.dist_eq] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_causalHeatKernelX_eq (y - z) ht]
        have hexp : Real.exp (-(y - z) ^ 2 / (4 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        have hyz : |y - z| ≤ |x| + 1 + s₀ := by
          have ha := abs_add_le (y - x) (x - z)
          have hb := abs_sub x z
          rw [sub_add_sub_cancel] at ha
          have hz_abs : |z| ≤ s₀ := abs_le.mpr ⟨hz.1.le, hz.2⟩
          linarith
        have hk_le : (|y - z| / (4 * Real.sqrt Real.pi * t * Real.sqrt t)) *
            Real.exp (-(y - z) ^ 2 / (4 * t)) ≤
            (|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t) :=
          (mul_le_of_le_one_right (by positivity) hexp).trans
            (div_le_div_of_nonneg_right hyz (by positivity))
        exact mul_le_mul hk_le (hM₀ z) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun z _ y _ ↦ by
        have hk_d : HasDerivAt (fun w : ℝ ↦ causalHeatKernel w t)
            (causalHeatKernelX (y - z) t) (y - z) :=
          hasDerivAt_causalHeatKernel_x (y - z) t
        have hsub_d : HasDerivAt (fun w : ℝ ↦ w - z) 1 y :=
          (hasDerivAt_id' y).sub_const z
        have hcomp_d : HasDerivAt (fun w : ℝ ↦ causalHeatKernel (w - z) t)
            (causalHeatKernelX (y - z) t) y := by
          refine (hk_d.comp y hsub_d).congr_deriv ?_
          ring
        exact hcomp_d.mul_const (evenSupportExt s₀ u₀ z))).2
  have hx2 : HasDerivAt (fun y ↦ initPotentialX s₀ u₀ y t) (initPotentialXX s₀ u₀ x t) x := by
    let B₂ : ℝ := (1 / (2 * Real.sqrt Real.pi * t * Real.sqrt t)) * M₀
    have hcF : ∀ y : ℝ, Continuous (fun z : ℝ ↦ causalHeatKernelX (y - z) t *
        evenSupportExt s₀ u₀ z) := fun y ↦
      ((continuous_causalHeatKernelX_left t).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    have hcF' : Continuous (fun z : ℝ ↦ causalHeatKernelXX (x - z) t * evenSupportExt s₀ u₀ z) :=
      ((continuous_causalHeatKernelXX_left t).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z ↦ causalHeatKernelX (y - z) t * evenSupportExt s₀ u₀ z)
      (F' := fun y z ↦ causalHeatKernelXX (y - z) t * evenSupportExt s₀ u₀ z)
      (bound := fun _ ↦ B₂)
      Filter.univ_mem (Eventually.of_forall fun y ↦ (hcF y).aestronglyMeasurable)
      ((hcF x).intervalIntegrable (-s₀) s₀) hcF'.aestronglyMeasurable
      (ae_of_all _ fun z _ y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_causalHeatKernelXX_le (y - z) ht) (hM₀ z) (abs_nonneg _)
          (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun z _ y _ ↦ by
        have hk_d : HasDerivAt (fun w : ℝ ↦ causalHeatKernelX w t)
            (causalHeatKernelXX (y - z) t) (y - z) :=
          hasDerivAt_causalHeatKernelX_x (y - z) t
        have hsub_d : HasDerivAt (fun w : ℝ ↦ w - z) 1 y :=
          (hasDerivAt_id' y).sub_const z
        have hcomp_d : HasDerivAt (fun w : ℝ ↦ causalHeatKernelX (w - z) t)
            (causalHeatKernelXX (y - z) t) y := by
          refine (hk_d.comp y hsub_d).congr_deriv ?_
          ring
        exact hcomp_d.mul_const (evenSupportExt s₀ u₀ z))).2
  have ht1 : HasDerivAt (fun τ ↦ initPotential s₀ u₀ x τ) (initPotentialXX s₀ u₀ x t) t := by
    have hev_t : (fun τ ↦ initPotential s₀ u₀ x τ) =ᶠ[𝓝 t]
        fun τ ↦ ∫ z in (-s₀)..s₀, causalHeatKernel (x - z) τ * evenSupportExt s₀ u₀ z := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact initPotential_eq_intervalIntegral hs₀ hu₀ hbc x hτ
    let B₂ : ℝ := (1 / (2 * Real.sqrt Real.pi * (t / 2) * Real.sqrt (t / 2))) * M₀
    have hs_mem : Set.Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
    have hcF : ∀ τ : ℝ, Continuous (fun z : ℝ ↦ causalHeatKernel (x - z) τ *
        evenSupportExt s₀ u₀ z) := fun τ ↦
      ((continuous_causalHeatKernel_left τ).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    have hcF' : Continuous (fun z : ℝ ↦ causalHeatKernelXX (x - z) t * evenSupportExt s₀ u₀ z) :=
      ((continuous_causalHeatKernelXX_left t).comp
        (continuous_const.sub continuous_id)).mul hge_cont
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun τ z ↦ causalHeatKernel (x - z) τ * evenSupportExt s₀ u₀ z)
      (F' := fun τ z ↦ causalHeatKernelXX (x - z) τ * evenSupportExt s₀ u₀ z)
      (bound := fun _ ↦ B₂) hs_mem
      (Eventually.of_forall fun τ ↦ (hcF τ).aestronglyMeasurable)
      ((hcF t).intervalIntegrable (-s₀) s₀) hcF'.aestronglyMeasurable
      (ae_of_all _ fun z _ τ hτ ↦ by
        have hτ_pos : 0 < τ := (half_pos ht).trans hτ
        rw [Real.norm_eq_abs, abs_mul]
        have hden : 2 * Real.sqrt Real.pi * (t / 2) * Real.sqrt (t / 2) ≤
            2 * Real.sqrt Real.pi * τ * Real.sqrt τ := by
          have hs_le : Real.sqrt (t / 2) ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ.out.le
          have h2_le : 2 * Real.sqrt Real.pi * (t / 2) ≤ 2 * Real.sqrt Real.pi * τ :=
            mul_le_mul_of_nonneg_left hτ.out.le (by positivity)
          exact mul_le_mul h2_le hs_le (by positivity) (by positivity)
        have hk_le : |causalHeatKernelXX (x - z) τ| ≤
            1 / (2 * Real.sqrt Real.pi * (t / 2) * Real.sqrt (t / 2)) :=
          (abs_causalHeatKernelXX_le (x - z) hτ_pos).trans
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
        exact mul_le_mul hk_le (hM₀ z) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun z _ τ hτ ↦
        (hasDerivAt_causalHeatKernel_t_pos (x - z) ((half_pos ht).trans hτ)).mul_const
          (evenSupportExt s₀ u₀ z))).2
    exact hd.congr_of_eventuallyEq hev_t
  exact ⟨hx1, hx2, ht1⟩

/-! ### 3. `C¹([0, s₀])` Gradient Representation, Lipschitz Bound, and Parabolic Front Trace -/

/-- Integration-by-parts representation of `initPotentialX s₀ u₀ x t` in terms of
`derivWithin u₀ (Icc 0 s₀)` when `u₀ ∈ C¹([0, s₀])` and `u₀(s₀) = 0`. -/
theorem initPotentialX_eq_integral_derivWithin {s₀ : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0) (x t : ℝ) :
    initPotentialX s₀ u₀ x t =
      ∫ y in (0 : ℝ)..s₀,
        (causalHeatKernel (x - y) t - causalHeatKernel (x + y) t) *
          derivWithin u₀ (Set.Icc 0 s₀) y := by
  have hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀) := hu₀.continuousOn
  have hu₀'_cont : ContinuousOn (derivWithin u₀ (Set.Icc 0 s₀)) (Set.Icc 0 s₀) :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl
  have hge_cont := continuous_evenSupportExt hs₀.le hu₀_cont hbc
  have hc_int : Continuous (fun z : ℝ ↦ causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z) :=
    ((continuous_causalHeatKernelX_left t).comp
      (continuous_const.sub continuous_id)).mul hge_cont
  rw [initPotentialX_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hc_int.intervalIntegrable (-s₀) 0) (hc_int.intervalIntegrable 0 s₀)]
  have hleft : (∫ z in (-s₀)..(0 : ℝ), causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z) =
      ∫ y in (0 : ℝ)..s₀, causalHeatKernelX (x + y) t * u₀ y := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun z ↦ causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z) (a := (0 : ℝ)) (b := s₀)
    simp only [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hs₀.le] at hy
    rw [sub_neg_eq_add, evenSupportExt_neg, evenSupportExt_of_mem_Icc u₀ hy]
  have hright : (∫ z in (0 : ℝ)..s₀, causalHeatKernelX (x - z) t * evenSupportExt s₀ u₀ z) =
      ∫ y in (0 : ℝ)..s₀, causalHeatKernelX (x - y) t * u₀ y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hs₀.le] at hy
    rw [evenSupportExt_of_mem_Icc u₀ hy]
  rw [hleft, hright]
  have hc1 : ContinuousOn (fun y ↦ causalHeatKernelX (x + y) t * u₀ y) (Set.Icc 0 s₀) :=
    ((continuous_causalHeatKernelX_left t).comp
      (continuous_const.add continuous_id)).continuousOn.mul hu₀_cont
  have hc2 : ContinuousOn (fun y ↦ causalHeatKernelX (x - y) t * u₀ y) (Set.Icc 0 s₀) :=
    ((continuous_causalHeatKernelX_left t).comp
      (continuous_const.sub continuous_id)).continuousOn.mul hu₀_cont
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hs₀.le)
    (hc2.intervalIntegrable_of_Icc hs₀.le)]
  let Φ : ℝ → ℝ := fun y ↦ (-causalHeatKernel (x - y) t + causalHeatKernel (x + y) t) * u₀ y
  let Φ' : ℝ → ℝ := fun y ↦
    (causalHeatKernelX (x + y) t * u₀ y + causalHeatKernelX (x - y) t * u₀ y) -
      (causalHeatKernel (x - y) t - causalHeatKernel (x + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y
  have hk_m : Continuous (fun y : ℝ ↦ causalHeatKernel (x - y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
  have hk_p : Continuous (fun y : ℝ ↦ causalHeatKernel (x + y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.add continuous_id)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 s₀) :=
    (hk_m.neg.add hk_p).continuousOn.mul hu₀_cont
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc 0 s₀) :=
    (hc1.add hc2).sub ((hk_m.sub hk_p).continuousOn.mul hu₀'_cont)
  have hΦ_deriv : ∀ y ∈ Set.Ioo 0 s₀, HasDerivAt Φ (Φ' y) y := by
    intro y hy
    have hk_dm : HasDerivAt (fun w : ℝ ↦ causalHeatKernel w t)
        (causalHeatKernelX (x - y) t) (x - y) :=
      hasDerivAt_causalHeatKernel_x (x - y) t
    have hsub_dm : HasDerivAt (fun w : ℝ ↦ x - w) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub x
    have hd_m : HasDerivAt (fun w ↦ -causalHeatKernel (x - w) t)
        (causalHeatKernelX (x - y) t) y := by
      refine ((hk_dm.comp y hsub_dm).neg).congr_deriv ?_
      ring
    have hk_dp : HasDerivAt (fun w : ℝ ↦ causalHeatKernel w t)
        (causalHeatKernelX (x + y) t) (x + y) :=
      hasDerivAt_causalHeatKernel_x (x + y) t
    have hadd_dp : HasDerivAt (fun w : ℝ ↦ x + w) 1 y := by
      simpa using (hasDerivAt_id' y).const_add x
    have hd_p : HasDerivAt (fun w ↦ causalHeatKernel (x + w) t)
        (causalHeatKernelX (x + y) t) y := by
      refine (hk_dp.comp y hadd_dp).congr_deriv ?_
      ring
    have hsum_d : HasDerivAt (fun w ↦ -causalHeatKernel (x - w) t + causalHeatKernel (x + w) t)
        (causalHeatKernelX (x - y) t + causalHeatKernelX (x + y) t) y :=
      hd_m.add hd_p
    have hdu : HasDerivAt u₀ (derivWithin u₀ (Set.Icc 0 s₀) y) y :=
      ((hu₀.differentiableOn one_ne_zero y ⟨hy.1.le, hy.2.le⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hy.1 hy.2)
    refine (hsum_d.mul hdu).congr_deriv ?_
    dsimp only [Φ']
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀.le hΦ_cont hΦ_deriv
    (hΦ'_cont.intervalIntegrable_of_Icc hs₀.le)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦs₀ : Φ s₀ = 0 := by simp [Φ, hbc]
  rw [hΦs₀, hΦ0, sub_zero] at hftc
  have hi_lhs : IntervalIntegrable
      (fun y ↦ causalHeatKernelX (x + y) t * u₀ y + causalHeatKernelX (x - y) t * u₀ y)
      volume 0 s₀ :=
    (hc1.add hc2).intervalIntegrable_of_Icc hs₀.le
  have hi_rhs : IntervalIntegrable
      (fun y ↦ (causalHeatKernel (x - y) t - causalHeatKernel (x + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y) volume 0 s₀ :=
    ((hk_m.sub hk_p).continuousOn.mul hu₀'_cont).intervalIntegrable_of_Icc hs₀.le
  dsimp only [Φ'] at hftc
  rw [intervalIntegral.integral_sub hi_lhs hi_rhs] at hftc
  linarith

/-- Uniform time-independent bound `|2 * initPotentialX s₀ u₀ x t| ≤ 4 * G` for all `x ∈ ℝ` and
`0 < t` when `|derivWithin u₀ (Icc 0 s₀)| ≤ G` on `[0, s₀]`. -/
theorem abs_two_mul_initPotentialX_le {s₀ G : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |2 * initPotentialX s₀ u₀ x t| ≤ 4 * G := by
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, hs₀.le⟩)
  rw [initPotentialX_eq_integral_derivWithin hs₀ hu₀ hbc x t, abs_mul, abs_of_pos two_pos]
  have hk_m : Continuous (fun y : ℝ ↦ causalHeatKernel (x - y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
  have hk_p : Continuous (fun y : ℝ ↦ causalHeatKernel (x + y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.add continuous_id)
  have hint_dom : IntervalIntegrable
      (fun y ↦ G * (causalHeatKernel (x - y) t + causalHeatKernel (x + y) t)) volume 0 s₀ :=
    (continuous_const.mul (hk_m.add hk_p)).intervalIntegrable 0 s₀
  have hmod : |∫ y in (0 : ℝ)..s₀,
      (causalHeatKernel (x - y) t - causalHeatKernel (x + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y| ≤
      ∫ y in (0 : ℝ)..s₀, G * (causalHeatKernel (x - y) t + causalHeatKernel (x + y) t) := by
    rw [intervalIntegral.integral_of_le hs₀.le, intervalIntegral.integral_of_le hs₀.le,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint_dom.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm G]
    have htri : |causalHeatKernel (x - y) t - causalHeatKernel (x + y) t| ≤
        causalHeatKernel (x - y) t + causalHeatKernel (x + y) t := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (causalHeatKernel_pos _ ht), abs_of_pos (causalHeatKernel_pos _ ht)]
    exact mul_le_mul htri (hG y ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
      (add_nonneg (causalHeatKernel_nonneg _ _) (causalHeatKernel_nonneg _ _))
  have hm_le1 : ∫ y in (0 : ℝ)..s₀, causalHeatKernel (x - y) t ≤ 1 := by
    rw [intervalIntegral.integral_of_le hs₀.le]
    have hsub_int : Integrable (fun y : ℝ ↦ causalHeatKernel (x - y) t) :=
      (integrable_causalHeatKernel ht).comp_sub_left x
    have hle_univ : ∫ y in Set.Ioc 0 s₀, causalHeatKernel (x - y) t ≤
        ∫ y : ℝ, causalHeatKernel (x - y) t :=
      calc
        ∫ y in Set.Ioc 0 s₀, causalHeatKernel (x - y) t ≤
            ∫ y in Set.univ, causalHeatKernel (x - y) t :=
          setIntegral_mono_set hsub_int.integrableOn
            (ae_of_all _ fun y ↦ causalHeatKernel_nonneg (x - y) t)
            (Eventually.of_forall fun y _ ↦ Set.mem_univ y)
        _ = ∫ y : ℝ, causalHeatKernel (x - y) t := setIntegral_univ
    have hall : ∫ y : ℝ, causalHeatKernel (x - y) t = 1 := by
      rw [integral_sub_left_eq_self (fun w ↦ causalHeatKernel w t) volume x,
        integral_causalHeatKernel ht]
    linarith
  have hp_le1 : ∫ y in (0 : ℝ)..s₀, causalHeatKernel (x + y) t ≤ 1 := by
    rw [intervalIntegral.integral_of_le hs₀.le]
    have hadd_int : Integrable (fun y : ℝ ↦ causalHeatKernel (x + y) t) :=
      (integrable_causalHeatKernel ht).comp_add_left x
    have hle_univ : ∫ y in Set.Ioc 0 s₀, causalHeatKernel (x + y) t ≤
        ∫ y : ℝ, causalHeatKernel (x + y) t :=
      calc
        ∫ y in Set.Ioc 0 s₀, causalHeatKernel (x + y) t ≤
            ∫ y in Set.univ, causalHeatKernel (x + y) t :=
          setIntegral_mono_set hadd_int.integrableOn
            (ae_of_all _ fun y ↦ causalHeatKernel_nonneg (x + y) t)
            (Eventually.of_forall fun y _ ↦ Set.mem_univ y)
        _ = ∫ y : ℝ, causalHeatKernel (x + y) t := setIntegral_univ
    have hall : ∫ y : ℝ, causalHeatKernel (x + y) t = 1 := by
      rw [integral_add_left_eq_self (fun w ↦ causalHeatKernel w t) x,
        integral_causalHeatKernel ht]
    linarith
  have hsum_dom : (∫ y in (0 : ℝ)..s₀,
      G * (causalHeatKernel (x - y) t + causalHeatKernel (x + y) t)) ≤ 2 * G := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hk_m.intervalIntegrable 0 s₀) (hk_p.intervalIntegrable 0 s₀)]
    nlinarith
  linarith

/-- Second-derivative bound `|initPotentialXX s₀ u₀ x t| ≤ 2 * G / √(π * t)` for `C¹([0, s₀])`
initial data vanishing at `s₀`. -/
theorem abs_initPotentialXX_le_of_contDiffOn {s₀ G : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |initPotentialXX s₀ u₀ x t| ≤ 2 * G / Real.sqrt (Real.pi * t) := by
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, hs₀.le⟩)
  have hd_orig := (hasDerivAt_initPotential_pos hs₀.le hu₀.continuousOn hbc x ht).2.1
  have hfun : (fun z ↦ initPotentialX s₀ u₀ z t) =
      fun z ↦ ∫ y in (0 : ℝ)..s₀,
        (causalHeatKernel (z - y) t - causalHeatKernel (z + y) t) *
          derivWithin u₀ (Set.Icc 0 s₀) y :=
    funext fun z ↦ initPotentialX_eq_integral_derivWithin hs₀ hu₀ hbc z t
  have hu₀'_cont : ContinuousOn (derivWithin u₀ (Set.Icc 0 s₀)) (Set.Icc 0 s₀) :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl
  let B₁ : ℝ := 2 * (((|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t)) * G)
  have hs_mem : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
  have hcF : ∀ z : ℝ, ContinuousOn (fun y : ℝ ↦
      (causalHeatKernel (z - y) t - causalHeatKernel (z + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y) (Set.Icc 0 s₀) := fun z ↦
    (((continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)).sub
      ((continuous_causalHeatKernel_left t).comp
        (continuous_const.add continuous_id))).continuousOn.mul hu₀'_cont
  have hcF' : ContinuousOn (fun y : ℝ ↦
      (causalHeatKernelX (x - y) t - causalHeatKernelX (x + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y) (Set.Icc 0 s₀) :=
    (((continuous_causalHeatKernelX_left t).comp (continuous_const.sub continuous_id)).sub
      ((continuous_causalHeatKernelX_left t).comp
        (continuous_const.add continuous_id))).continuousOn.mul hu₀'_cont
  have hd_ibp : HasDerivAt (fun z ↦ initPotentialX s₀ u₀ z t)
      (∫ y in (0 : ℝ)..s₀,
        (causalHeatKernelX (x - y) t - causalHeatKernelX (x + y) t) *
          derivWithin u₀ (Set.Icc 0 s₀) y) x := by
    rw [hfun]
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z y ↦ (causalHeatKernel (z - y) t - causalHeatKernel (z + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y)
      (F' := fun z y ↦ (causalHeatKernelX (z - y) t - causalHeatKernelX (z + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y)
      (bound := fun _ ↦ B₁) hs_mem
      (Eventually.of_forall fun z ↦ by
        rw [Set.uIoc_of_le hs₀.le]
        exact ((hcF z).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hcF x).intervalIntegrable_of_Icc hs₀.le)
      (by rw [Set.uIoc_of_le hs₀.le]
          exact (hcF'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_of_all _ fun y hy z hz ↦ by
        rw [Set.uIoc_of_le hs₀.le] at hy
        rw [Metric.mem_ball, Real.dist_eq] at hz
        rw [Real.norm_eq_abs, abs_mul]
        have hm_le : |causalHeatKernelX (z - y) t| ≤
            (|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t) := by
          rw [abs_causalHeatKernelX_eq (z - y) ht]
          have hexp : Real.exp (-(z - y) ^ 2 / (4 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          have hzy : |z - y| ≤ |x| + 1 + s₀ := by
            have ha := abs_add_le (z - x) (x - y)
            have hb := abs_sub x y
            rw [sub_add_sub_cancel] at ha
            have hy_abs : |y| ≤ s₀ := by
              rw [abs_of_pos hy.1]
              exact hy.2
            linarith
          exact (mul_le_of_le_one_right (by positivity) hexp).trans
            (div_le_div_of_nonneg_right hzy (by positivity))
        have hp_le : |causalHeatKernelX (z + y) t| ≤
            (|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t) := by
          rw [abs_causalHeatKernelX_eq (z + y) ht]
          have hexp : Real.exp (-(z + y) ^ 2 / (4 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          have hzy : |z + y| ≤ |x| + 1 + s₀ := by
            have ha := abs_add_le (z - x) (x + y)
            have hb := abs_add_le x y
            have heq : z - x + (x + y) = z + y := by ring
            rw [heq] at ha
            have hy_abs : |y| ≤ s₀ := by
              rw [abs_of_pos hy.1]
              exact hy.2
            linarith
          exact (mul_le_of_le_one_right (by positivity) hexp).trans
            (div_le_div_of_nonneg_right hzy (by positivity))
        have htri : |causalHeatKernelX (z - y) t - causalHeatKernelX (z + y) t| ≤
            2 * ((|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t)) := by
          have := abs_sub (causalHeatKernelX (z - y) t) (causalHeatKernelX (z + y) t)
          linarith
        have hGy : |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G := hG y ⟨hy.1.le, hy.2⟩
        calc
          |causalHeatKernelX (z - y) t - causalHeatKernelX (z + y) t| *
              |derivWithin u₀ (Set.Icc 0 s₀) y|
              ≤ (2 * ((|x| + 1 + s₀) / (4 * Real.sqrt Real.pi * t * Real.sqrt t))) * G :=
            mul_le_mul htri hGy (abs_nonneg _) (by positivity)
          _ = B₁ := by
            dsimp [B₁]
            ring)
      intervalIntegrable_const
      (ae_of_all _ fun y _ z _ ↦ by
        have hk1 : HasDerivAt (fun w : ℝ ↦ causalHeatKernel w t)
            (causalHeatKernelX (z - y) t) (z - y) :=
          hasDerivAt_causalHeatKernel_x (z - y) t
        have hs1 : HasDerivAt (fun w : ℝ ↦ w - y) 1 z := (hasDerivAt_id' z).sub_const y
        have h1 : HasDerivAt (fun w ↦ causalHeatKernel (w - y) t)
            (causalHeatKernelX (z - y) t) z := by
          refine (hk1.comp z hs1).congr_deriv ?_
          ring
        have hk2 : HasDerivAt (fun w : ℝ ↦ causalHeatKernel w t)
            (causalHeatKernelX (z + y) t) (z + y) :=
          hasDerivAt_causalHeatKernel_x (z + y) t
        have hs2 : HasDerivAt (fun w : ℝ ↦ w + y) 1 z := (hasDerivAt_id' z).add_const y
        have h2 : HasDerivAt (fun w ↦ causalHeatKernel (w + y) t)
            (causalHeatKernelX (z + y) t) z := by
          refine (hk2.comp z hs2).congr_deriv ?_
          ring
        exact (h1.sub h2).mul_const (derivWithin u₀ (Set.Icc 0 s₀) y))).2
  rw [hd_orig.unique hd_ibp]
  have hkm : Continuous (fun y : ℝ ↦ |causalHeatKernelX (x - y) t|) :=
    continuous_abs.comp
      ((continuous_causalHeatKernelX_left t).comp (continuous_const.sub continuous_id))
  have hkp : Continuous (fun y : ℝ ↦ |causalHeatKernelX (x + y) t|) :=
    continuous_abs.comp
      ((continuous_causalHeatKernelX_left t).comp (continuous_const.add continuous_id))
  have hint_dom : IntervalIntegrable
      (fun y ↦ G * (|causalHeatKernelX (x - y) t| + |causalHeatKernelX (x + y) t|)) volume 0 s₀ :=
    (continuous_const.mul (hkm.add hkp)).intervalIntegrable 0 s₀
  have hmod : |∫ y in (0 : ℝ)..s₀,
      (causalHeatKernelX (x - y) t - causalHeatKernelX (x + y) t) *
        derivWithin u₀ (Set.Icc 0 s₀) y| ≤
      ∫ y in (0 : ℝ)..s₀,
        G * (|causalHeatKernelX (x - y) t| + |causalHeatKernelX (x + y) t|) := by
    rw [intervalIntegral.integral_of_le hs₀.le, intervalIntegral.integral_of_le hs₀.le,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint_dom.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm G]
    exact mul_le_mul (abs_sub _ _) (hG y ⟨hy.1.le, hy.2⟩) (abs_nonneg _) (by positivity)
  have hm_le : ∫ y in (0 : ℝ)..s₀, |causalHeatKernelX (x - y) t| ≤
      1 / Real.sqrt (Real.pi * t) := by
    rw [intervalIntegral.integral_of_le hs₀.le]
    have hsub_int : Integrable (fun y : ℝ ↦ |causalHeatKernelX (x - y) t|) :=
      (integrable_abs_causalHeatKernelX ht).comp_sub_left x
    have hle_univ : ∫ y in Set.Ioc 0 s₀, |causalHeatKernelX (x - y) t| ≤
        ∫ y : ℝ, |causalHeatKernelX (x - y) t| :=
      calc
        ∫ y in Set.Ioc 0 s₀, |causalHeatKernelX (x - y) t| ≤
            ∫ y in Set.univ, |causalHeatKernelX (x - y) t| :=
          setIntegral_mono_set hsub_int.integrableOn (ae_of_all _ fun y ↦ abs_nonneg _)
            (Eventually.of_forall fun y _ ↦ Set.mem_univ y)
        _ = ∫ y : ℝ, |causalHeatKernelX (x - y) t| := setIntegral_univ
    have hall : ∫ y : ℝ, |causalHeatKernelX (x - y) t| = 1 / Real.sqrt (Real.pi * t) := by
      rw [integral_sub_left_eq_self (fun w ↦ |causalHeatKernelX w t|) volume x,
        integral_abs_causalHeatKernelX ht]
    linarith
  have hp_le : ∫ y in (0 : ℝ)..s₀, |causalHeatKernelX (x + y) t| ≤
      1 / Real.sqrt (Real.pi * t) := by
    rw [intervalIntegral.integral_of_le hs₀.le]
    have hadd_int : Integrable (fun y : ℝ ↦ |causalHeatKernelX (x + y) t|) :=
      (integrable_abs_causalHeatKernelX ht).comp_add_left x
    have hle_univ : ∫ y in Set.Ioc 0 s₀, |causalHeatKernelX (x + y) t| ≤
        ∫ y : ℝ, |causalHeatKernelX (x + y) t| :=
      calc
        ∫ y in Set.Ioc 0 s₀, |causalHeatKernelX (x + y) t| ≤
            ∫ y in Set.univ, |causalHeatKernelX (x + y) t| :=
          setIntegral_mono_set hadd_int.integrableOn (ae_of_all _ fun y ↦ abs_nonneg _)
            (Eventually.of_forall fun y _ ↦ Set.mem_univ y)
        _ = ∫ y : ℝ, |causalHeatKernelX (x + y) t| := setIntegral_univ
    have hall : ∫ y : ℝ, |causalHeatKernelX (x + y) t| = 1 / Real.sqrt (Real.pi * t) := by
      rw [integral_add_left_eq_self (fun w ↦ |causalHeatKernelX w t|) x,
        integral_abs_causalHeatKernelX ht]
    linarith
  calc
    |∫ y in (0 : ℝ)..s₀,
        (causalHeatKernelX (x - y) t - causalHeatKernelX (x + y) t) *
          derivWithin u₀ (Set.Icc 0 s₀) y|
        ≤ ∫ y in (0 : ℝ)..s₀,
            G * (|causalHeatKernelX (x - y) t| + |causalHeatKernelX (x + y) t|) := hmod
    _ = G * ((∫ y in (0 : ℝ)..s₀, |causalHeatKernelX (x - y) t|) +
          ∫ y in (0 : ℝ)..s₀, |causalHeatKernelX (x + y) t|) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hkm.intervalIntegrable 0 s₀) (hkp.intervalIntegrable 0 s₀)]
    _ ≤ G * (1 / Real.sqrt (Real.pi * t) + 1 / Real.sqrt (Real.pi * t)) :=
      mul_le_mul_of_nonneg_left (add_le_add hm_le hp_le) hG_nn
    _ = 2 * G / Real.sqrt (Real.pi * t) := by ring

/-- Spatial Lipschitz bound on `2 * initPotentialX s₀ u₀ · t` with constant `4 * G / √(π * t)`. -/
theorem abs_two_mul_initPotentialX_sub_le {s₀ G : ℝ} {u₀ : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    |2 * initPotentialX s₀ u₀ x₁ t - 2 * initPotentialX s₀ u₀ x₂ t| ≤
      (4 * G / Real.sqrt (Real.pi * t)) * |x₁ - x₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ 2 * initPotentialX s₀ u₀ x t)
    (f' := fun x ↦ 2 * initPotentialXX s₀ u₀ x t)
    (s := Set.univ) (x := x₂) (y := x₁) (C := 4 * G / Real.sqrt (Real.pi * t))
    (fun x _ ↦ ((hasDerivAt_initPotential_pos hs₀.le hu₀.continuousOn hbc x ht).2.1.const_mul
      2).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have hxx := abs_initPotentialXX_le_of_contDiffOn hs₀ hu₀ hbc hG x ht
      calc
        2 * |initPotentialXX s₀ u₀ x t| ≤ 2 * (2 * G / Real.sqrt (Real.pi * t)) :=
          mul_le_mul_of_nonneg_left hxx two_pos.le
        _ = 4 * G / Real.sqrt (Real.pi * t) := by ring)
    convex_univ trivial trivial
  simpa only [Real.norm_eq_abs] using hmvt

/-- Parabolic front-gradient limit as `t → 0⁺`: whenever `(s t - s₀) / √t → 0` as `t → 0⁺`,
`2 * initPotentialX s₀ u₀ (s t) t` converges to `derivWithin u₀ (Icc 0 s₀) s₀`. -/
theorem tendsto_two_mul_initPotentialX_at_zero {s₀ : ℝ} {u₀ s : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hs_rate : Tendsto (fun t : ℝ ↦ (s t - s₀) / Real.sqrt t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ 2 * initPotentialX s₀ u₀ (s t) t) (𝓝[>] 0)
      (𝓝 (derivWithin u₀ (Set.Icc 0 s₀) s₀)) := by
  set u₀' : ℝ → ℝ := derivWithin u₀ (Set.Icc 0 s₀)
  have hu₀'_cont : ContinuousOn u₀' (Set.Icc 0 s₀) :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl
  obtain ⟨ymax, _, hmax_G⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀.le⟩
      (continuous_abs.comp_continuousOn hu₀'_cont)
  set G : ℝ := |u₀' ymax|
  have hG_nn : 0 ≤ G := abs_nonneg _
  have hG_le : ∀ y ∈ Set.Icc 0 s₀, |u₀' y| ≤ G :=
    fun y hy ↦ isMaxOn_iff.mp hmax_G y hy
  have hs_lim : Tendsto s (𝓝[>] 0) (𝓝 s₀) := by
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsub0 : Tendsto (fun t : ℝ ↦ s t - s₀) (𝓝[>] 0) (𝓝 0) := by
      refine (by simpa using hs_rate.mul hsqrt0 :
        Tendsto (fun t : ℝ ↦ ((s t - s₀) / Real.sqrt t) * Real.sqrt t) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne'
    simpa using hsub0.add_const s₀
  have hI_plus : Tendsto
      (fun t : ℝ ↦ ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t + y) t * u₀' y)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hs_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, s₀ / 2 ≤ s t :=
      hs_lim.eventually (Ici_mem_nhds (half_lt_self hs₀))
    have hK_zero : Tendsto (fun t : ℝ ↦ causalHeatKernel (s₀ / 2) t) (𝓝[>] 0) (𝓝 0) := by
      have ht0 := (continuousAt_causalHeatKernel_offDiag (half_pos hs₀).ne' 0).1.tendsto
      rw [causalHeatKernel_of_nonpos _ le_rfl] at ht0
      have hin : Continuous (fun t : ℝ ↦ (s₀ / 2, t)) := continuous_const.prodMk continuous_id
      exact (ht0.comp (hin.tendsto 0)).mono_left nhdsWithin_le_nhds
    have hK_small : ∀ᶠ t : ℝ in 𝓝[>] 0,
        causalHeatKernel (s₀ / 2) t < ε / (s₀ * (G + 1) + 1) :=
      hK_zero.eventually (Iio_mem_nhds (div_pos hε (by positivity)))
    filter_upwards [self_mem_nhdsWithin, hs_ge, hK_small] with t (ht : 0 < t) hst hKt
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s₀)
      (C := causalHeatKernel (s₀ / 2) t * G)
      (f := fun y ↦ causalHeatKernel (s t + y) t * u₀' y) fun y hy ↦ by
        rw [Set.uIoc_of_le hs₀.le] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos _ ht)]
        have hk_mono : causalHeatKernel (s t + y) t ≤ causalHeatKernel (s₀ / 2) t := by
          rw [causalHeatKernel_of_pos _ ht, causalHeatKernel_of_pos _ ht]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsq : (s₀ / 2) ^ 2 ≤ (s t + y) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hy.1]) 2
          exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        exact mul_le_mul hk_mono (hG_le y ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
          (causalHeatKernel_pos _ ht).le
    rw [sub_zero, abs_of_pos hs₀] at h1
    have h2 : causalHeatKernel (s₀ / 2) t * G * s₀ < ε := by
      have hle1 : causalHeatKernel (s₀ / 2) t * G * s₀ ≤
          causalHeatKernel (s₀ / 2) t * (s₀ * (G + 1) + 1) := by
        have hk_nn := (causalHeatKernel_pos (s₀ / 2) ht).le
        nlinarith
      have hlt2 : causalHeatKernel (s₀ / 2) t * (s₀ * (G + 1) + 1) < ε :=
        (lt_div_iff₀ (by positivity)).mp hKt
      exact hle1.trans_lt hlt2
    exact h1.trans_lt h2
  have hI_mass : Tendsto
      (fun t : ℝ ↦ 2 * ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t)
      (𝓝[>] 0) (𝓝 1) := by
    let E : ℝ → ℝ := fun a ↦ ∫ w in (0 : ℝ)..a, Real.exp (-w ^ 2)
    have hE_cont : Continuous E := by
      have hg : Continuous (fun w : ℝ ↦ Real.exp (-w ^ 2)) := by fun_prop
      exact intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
    have hftc_ker : ∀ t : ℝ, 0 < t →
        (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t) =
          (1 / Real.sqrt Real.pi) *
            (E (s t / (2 * Real.sqrt t)) - E ((s t - s₀) / (2 * Real.sqrt t))) := by
      intro t ht
      let ψ : ℝ → ℝ := fun y ↦ -(1 / Real.sqrt Real.pi) * E ((s t - y) / (2 * Real.sqrt t))
      have hg : Continuous (fun w : ℝ ↦ Real.exp (-w ^ 2)) := by fun_prop
      have hψ_deriv : ∀ y : ℝ, HasDerivAt ψ (causalHeatKernel (s t - y) t) y := by
        intro y
        have hlin : HasDerivAt (fun w : ℝ ↦ (s t - w) / (2 * Real.sqrt t))
            (-1 / (2 * Real.sqrt t)) y := by
          have hfn : (fun w : ℝ ↦ (s t - w) / (2 * Real.sqrt t)) =
              fun w : ℝ ↦ s t / (2 * Real.sqrt t) + (-1 / (2 * Real.sqrt t)) * w :=
            funext fun w ↦ by ring
          rw [hfn]
          simpa using ((hasDerivAt_id' y).const_mul (-1 / (2 * Real.sqrt t))).const_add
            (s t / (2 * Real.sqrt t))
        have hE_d : HasDerivAt E (Real.exp (-((s t - y) / (2 * Real.sqrt t)) ^ 2))
            ((s t - y) / (2 * Real.sqrt t)) :=
          (intervalIntegral.integral_hasStrictDerivAt_right
            (hg.intervalIntegrable 0 _) (hg.stronglyMeasurableAtFilter volume _)
            hg.continuousAt).hasDerivAt
        refine (((hE_d.comp y hlin).const_mul (-(1 / Real.sqrt Real.pi)))).congr_deriv ?_
        rw [causalHeatKernel_of_pos (s t - y) ht]
        have hsqrt : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * Real.sqrt t := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hsq : -((s t - y) / (2 * Real.sqrt t)) ^ 2 = -(s t - y) ^ 2 / (4 * t) := by
          rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
          ring
        rw [hsqrt, hsq]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']
      have hk_cont : Continuous (fun y : ℝ ↦ causalHeatKernel (s t - y) t) :=
        (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀.le
        (continuous_iff_continuousAt.mpr fun y ↦ (hψ_deriv y).continuousAt).continuousOn
        (fun y _ ↦ hψ_deriv y) (hk_cont.intervalIntegrable 0 s₀)
      rw [h1]
      dsimp only [ψ]
      rw [sub_zero]
      ring
    have hE_top : Tendsto E atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
      have hg_int : Integrable (fun w : ℝ ↦ Real.exp (-w ^ 2)) := by
        simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
      have h_ind : ∀ᶠ a : ℝ in atTop,
          E a = ∫ w : ℝ, (Set.Ioc 0 a).indicator (fun z ↦ Real.exp (-z ^ 2)) w := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with a ha
        dsimp only [E]
        rw [intervalIntegral.integral_of_le ha, integral_indicator measurableSet_Ioc]
      refine (Tendsto.congr' (EventuallyEq.symm h_ind)) ?_
      have hgi : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) = Real.sqrt Real.pi / 2 := by
        simpa using integral_gaussian_Ioi (1 : ℝ)
      rw [← hgi, ← integral_indicator measurableSet_Ioi]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun w : ℝ ↦ Real.exp (-w ^ 2)) ?_ ?_ hg_int ?_
      · exact Eventually.of_forall fun a ↦
          hg_int.aestronglyMeasurable.indicator measurableSet_Ioc
      · refine Eventually.of_forall fun a ↦ ae_of_all _ fun w ↦ ?_
        by_cases hw : w ∈ Set.Ioc 0 a
        · simp [Set.indicator_of_mem hw, abs_of_pos (Real.exp_pos _)]
        · simp [Set.indicator_of_notMem hw, (Real.exp_pos _).le]
      · refine ae_of_all _ fun w ↦ ?_
        by_cases hw0 : 0 < w
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop w] with a ha
          have hmem : w ∈ Set.Ioc 0 a := ⟨hw0, ha⟩
          rw [Set.indicator_of_mem hw0, Set.indicator_of_mem hmem]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with a _
          have hnot1 : w ∉ Set.Ioi 0 := hw0
          have hnot2 : w ∉ Set.Ioc 0 a := fun h ↦ hw0 h.1
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    have harg1 : Tendsto (fun t : ℝ ↦ s t / (2 * Real.sqrt t)) (𝓝[>] 0) atTop := by
      have hsqrt_gt : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact mul_pos two_pos (Real.sqrt_pos.mpr ht)
      have hinv_top : Tendsto (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsqrt_gt
      have hprod := Tendsto.pos_mul_atTop hs₀ hs_lim hinv_top
      exact hprod.congr fun t ↦ (div_eq_mul_inv (s t) (2 * Real.sqrt t)).symm
    have harg2 : Tendsto (fun t : ℝ ↦ (s t - s₀) / (2 * Real.sqrt t)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hs_rate.div_const 2
      rw [zero_div] at h1
      refine h1.congr fun t ↦ ?_
      ring
    have hE1 : Tendsto (fun t : ℝ ↦ E (s t / (2 * Real.sqrt t))) (𝓝[>] 0)
        (𝓝 (Real.sqrt Real.pi / 2)) := hE_top.comp harg1
    have hE2 : Tendsto (fun t : ℝ ↦ E ((s t - s₀) / (2 * Real.sqrt t))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hE_cont.tendsto 0).comp harg2
      rwa [show E 0 = 0 by simp [E]] at h1
    have hcomb := ((hE1.sub hE2).const_mul (1 / Real.sqrt Real.pi)).const_mul 2
    have hval : 2 * ((1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2 - 0)) = 1 := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hftc_ker t ht]
  have hI_rem : Tendsto
      (fun t : ℝ ↦ ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc_s₀ : ContinuousWithinAt u₀' (Set.Icc 0 s₀) s₀ := hu₀'_cont s₀ ⟨hs₀.le, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hc_s₀
    obtain ⟨δ, hδ, hδ_u⟩ := hc_s₀ (ε / 2) (half_pos hε)
    set η : ℝ := min (δ / 2) (s₀ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hs₀)
    have hη_le_s₀ : η ≤ s₀ := (min_le_right _ _).trans (half_le_self hs₀.le)
    have hs_close : ∀ᶠ t : ℝ in 𝓝[>] 0, |s t - s₀| < η / 2 :=
      (Metric.tendsto_nhds.mp hs_lim (η / 2) (half_pos hη_pos)).mono fun t ht ↦ by
        rwa [Real.dist_eq] at ht
    have hK_zero : Tendsto (fun t : ℝ ↦ causalHeatKernel (η / 2) t) (𝓝[>] 0) (𝓝 0) := by
      have ht0 := (continuousAt_causalHeatKernel_offDiag (half_pos hη_pos).ne' 0).1.tendsto
      rw [causalHeatKernel_of_nonpos _ le_rfl] at ht0
      have hin : Continuous (fun t : ℝ ↦ (η / 2, t)) := continuous_const.prodMk continuous_id
      exact (ht0.comp (hin.tendsto 0)).mono_left nhdsWithin_le_nhds
    have hK_small : ∀ᶠ t : ℝ in 𝓝[>] 0,
        causalHeatKernel (η / 2) t < (ε / 2) / (s₀ * (2 * G + 1) + 1) :=
      hK_zero.eventually (Iio_mem_nhds (div_pos (half_pos hε) (by positivity)))
    filter_upwards [self_mem_nhdsWithin, hs_close, hK_small] with t (ht : 0 < t) hst hKt
    rw [Real.dist_eq, sub_zero]
    have hf_cont : ContinuousOn
        (fun y ↦ causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)) (Set.Icc 0 s₀) :=
      ((continuous_causalHeatKernel_left t).comp
        (continuous_const.sub continuous_id)).continuousOn.mul (hu₀'_cont.sub continuousOn_const)
    have hsub1 : Set.Icc 0 (s₀ - η) ⊆ Set.Icc 0 s₀ :=
      fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith)⟩
    have hsub2 : Set.Icc (s₀ - η) s₀ ⊆ Set.Icc 0 s₀ :=
      fun y hy ↦ ⟨(by linarith : 0 ≤ s₀ - η).trans hy.1, hy.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono hsub1).intervalIntegrable_of_Icc (by linarith))
      ((hf_cont.mono hsub2).intervalIntegrable_of_Icc (by linarith))]
    have hpart1 : |∫ y in (0 : ℝ)..(s₀ - η),
        causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)| < ε / 2 := by
      rw [← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := s₀ - η) (C := causalHeatKernel (η / 2) t * (2 * G))
        (f := fun y ↦ causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)) fun y hy ↦ by
          rw [Set.uIoc_of_le (by linarith : 0 ≤ s₀ - η)] at hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos _ ht)]
          have hdist_ge : η / 2 ≤ s t - y := by
            have := (abs_lt.mp hst).1
            linarith [hy.2]
          have hk_mono : causalHeatKernel (s t - y) t ≤ causalHeatKernel (η / 2) t := by
            rw [causalHeatKernel_of_pos _ ht, causalHeatKernel_of_pos _ ht]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hsq : (η / 2) ^ 2 ≤ (s t - y) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdist_ge 2
            exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
          have hdiff_G : |u₀' y - u₀' s₀| ≤ 2 * G := by
            have ha := hG_le y ⟨hy.1.le, hy.2.trans (by linarith)⟩
            have hb := hG_le s₀ ⟨hs₀.le, le_rfl⟩
            have hc := abs_sub (u₀' y) (u₀' s₀)
            linarith
          exact mul_le_mul hk_mono hdiff_G (abs_nonneg _) (causalHeatKernel_pos _ ht).le
      rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ s₀ - η)] at h1
      have hle_tot : causalHeatKernel (η / 2) t * (2 * G) * (s₀ - η) ≤
          causalHeatKernel (η / 2) t * (s₀ * (2 * G + 1) + 1) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (causalHeatKernel_pos (η / 2) ht).le
        nlinarith [mul_nonneg hG_nn hη_pos.le]
      have hlt_tot : causalHeatKernel (η / 2) t * (s₀ * (2 * G + 1) + 1) < ε / 2 :=
        (lt_div_iff₀ (by positivity)).mp hKt
      exact h1.trans_lt (hle_tot.trans_lt hlt_tot)
    have hpart2 : |∫ y in (s₀ - η)..s₀,
        causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)| ≤ ε / 2 := by
      have hk : Continuous (fun y : ℝ ↦ causalHeatKernel (s t - y) t) :=
        (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
      have hdom_int : IntervalIntegrable
          (fun y ↦ (ε / 2) * causalHeatKernel (s t - y) t) volume (s₀ - η) s₀ :=
        (continuous_const.mul hk).intervalIntegrable _ _
      rw [intervalIntegral.integral_of_le (by linarith : s₀ - η ≤ s₀), ← Real.norm_eq_abs]
      have h1 : ‖∫ y in Set.Ioc (s₀ - η) s₀,
          causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)‖ ≤
          ∫ y in Set.Ioc (s₀ - η) s₀, (ε / 2) * causalHeatKernel (s t - y) t := by
        refine norm_integral_le_of_norm_le hdom_int.1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (causalHeatKernel_pos _ ht), mul_comm (ε / 2)]
        have hy_mem : y ∈ Set.Icc 0 s₀ := ⟨(by linarith : 0 ≤ s₀ - η).trans hy.1.le, hy.2⟩
        have hydist : dist y s₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
          have : η ≤ δ / 2 := min_le_left _ _
          linarith [hy.1]
        have hu_lt : |u₀' y - u₀' s₀| < ε / 2 := by
          simpa [Real.dist_eq] using hδ_u hy_mem hydist
        exact mul_le_mul_of_nonneg_left hu_lt.le (causalHeatKernel_pos _ ht).le
      have h2 : ∫ y in Set.Ioc (s₀ - η) s₀, (ε / 2) * causalHeatKernel (s t - y) t ≤ ε / 2 := by
        rw [integral_const_mul]
        have hsub_int : Integrable (fun y : ℝ ↦ causalHeatKernel (s t - y) t) :=
          (integrable_causalHeatKernel ht).comp_sub_left (s t)
        have hle_u : ∫ y in Set.Ioc (s₀ - η) s₀, causalHeatKernel (s t - y) t ≤
            ∫ y : ℝ, causalHeatKernel (s t - y) t :=
          calc
            ∫ y in Set.Ioc (s₀ - η) s₀, causalHeatKernel (s t - y) t ≤
                ∫ y in Set.univ, causalHeatKernel (s t - y) t :=
              setIntegral_mono_set hsub_int.integrableOn
                (ae_of_all _ fun y ↦ causalHeatKernel_nonneg _ t)
                (Eventually.of_forall fun y _ ↦ Set.mem_univ y)
            _ = ∫ y : ℝ, causalHeatKernel (s t - y) t := setIntegral_univ
        have hall : ∫ y : ℝ, causalHeatKernel (s t - y) t = 1 := by
          rw [integral_sub_left_eq_self (fun w ↦ causalHeatKernel w t) volume (s t),
            integral_causalHeatKernel ht]
        rw [hall] at hle_u
        nlinarith
      exact h1.trans h2
    have htri := abs_add_le
      (∫ y in (0 : ℝ)..(s₀ - η), causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀))
      (∫ y in (s₀ - η)..s₀, causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀))
    linarith
  have htot : Tendsto
      (fun t : ℝ ↦
        (2 * ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t) * u₀' s₀ +
          2 * (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)) -
          2 * (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t + y) t * u₀' y))
      (𝓝[>] 0) (𝓝 (u₀' s₀)) := by
    have h := ((hI_mass.mul_const (u₀' s₀)).add (hI_rem.const_mul 2)).sub (hI_plus.const_mul 2)
    simpa using h
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have _ := ht
  rw [initPotentialX_eq_integral_derivWithin hs₀ hu₀ hbc (s t) t]
  have hkm : Continuous (fun y : ℝ ↦ causalHeatKernel (s t - y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.sub continuous_id)
  have hkp : Continuous (fun y : ℝ ↦ causalHeatKernel (s t + y) t) :=
    (continuous_causalHeatKernel_left t).comp (continuous_const.add continuous_id)
  have h_sub_int : (∫ y in (0 : ℝ)..s₀,
      (causalHeatKernel (s t - y) t - causalHeatKernel (s t + y) t) * u₀' y) =
      (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t * u₀' y) -
        ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t + y) t * u₀' y := by
    have hcongr : (fun y ↦ (causalHeatKernel (s t - y) t - causalHeatKernel (s t + y) t) * u₀' y) =
        fun y ↦ causalHeatKernel (s t - y) t * u₀' y - causalHeatKernel (s t + y) t * u₀' y :=
      funext fun y ↦ sub_mul _ _ _
    rw [hcongr]
    exact intervalIntegral.integral_sub
      ((hkm.continuousOn.mul hu₀'_cont).intervalIntegrable_of_Icc hs₀.le)
      ((hkp.continuousOn.mul hu₀'_cont).intervalIntegrable_of_Icc hs₀.le)
  have h_split_u : (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t * u₀' y) =
      (∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t) * u₀' s₀ +
        ∫ y in (0 : ℝ)..s₀, causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀) := by
    have hcongr : (fun y ↦ causalHeatKernel (s t - y) t * u₀' y) =
        fun y ↦ causalHeatKernel (s t - y) t * u₀' s₀ +
          causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀) :=
      funext fun y ↦ by ring
    have hi1 : IntervalIntegrable (fun y ↦ causalHeatKernel (s t - y) t * u₀' s₀) volume 0 s₀ :=
      (hkm.mul_const (u₀' s₀)).intervalIntegrable 0 s₀
    have hi2 : IntervalIntegrable
        (fun y ↦ causalHeatKernel (s t - y) t * (u₀' y - u₀' s₀)) volume 0 s₀ :=
      (hkm.continuousOn.mul (hu₀'_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hs₀.le
    rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
  dsimp only [u₀'] at h_sub_int h_split_u ⊢
  rw [h_sub_int, h_split_u]
  ring

end PaperLib.PDE
